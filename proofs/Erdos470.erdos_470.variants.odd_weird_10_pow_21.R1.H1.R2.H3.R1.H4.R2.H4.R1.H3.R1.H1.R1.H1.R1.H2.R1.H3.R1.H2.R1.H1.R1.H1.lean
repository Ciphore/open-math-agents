import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open ArithmeticFunction renaming sigma → 𝓂,sigma_apply → 𝓪,isMultiplicative_sigma → 𝓫
open Bool renaming and_self → 𝒯,and_eq_true → 𝒰,not_false → 𝒱,or_eq_true → 𝒷,false_or → 𝓖,or_true → 𝓘,not_eq_true' → 𝓨,not_true → 𝓯,true_or → 𝔗,and_true → 𝔘
open Finset renaming sum_insert → 𝓌,sdiff_subset → 𝓛,sum_sdiff → 𝓣,mem_image → 𝓥,sum_union → 𝓷,sum_range_succ → 𝓸,sum_image → 𝓹,subset_insert → 𝓺,range → 𝓻,mul_sum → 𝓼,mem_union → 𝓽,insert_subset_insert → 𝓾,empty_subset → 𝓿,disjoint_left → 𝔀
open List renaming forall_mem_cons → 𝒜,mem_range'_1 → 𝒥,range' → 𝒩,mem_filter → 𝒪,mem_flatMap → 𝒬,mem_map → 𝒳,mem_cons_of_mem → 𝒹,all_eq_true → 𝒾,mem_cons_self → 𝓀,contains_iff_mem → 𝓈,mem_cons → 𝓊,mem_toFinset → 𝓎,nodup_cons → 𝓑,nodup_nil → 𝓒,mem_singleton → 𝓢,any_eq_false → 𝓧,foldr_cons → 𝓮,toFinset_cons → 𝔁,sum_toFinset → 𝔂,range'_append → 𝔃,range → 𝔄,prod_nil → 𝔅,prod_cons → 𝔇,not_mem_nil → 𝔈,nil_append → 𝔉,mem_singleton_self → 𝔊,mem_reverse → 𝔍,mem_range' → 𝔎,mem_append → 𝔏,map_nil → 𝔐,map_cons → 𝔑,foldr_nil → 𝔒,cons_append → 𝔓,any_eq_true → 𝔔,all_append → 𝔖
open Nat renaming mul_le_mul_right → 𝒞,mul_le_mul_left → 𝒢,mul_le_mul → 𝒦,mul_pos → 𝒲,mem_properDivisors → 𝒴,le_self_pow → 𝒵,not_le → 𝒶,le_mul_of_pos_right → 𝒸,mul_lt_mul_of_pos_left → 𝒻,le_of_mul_le_mul_right → 𝒽,pow_le_pow_left → 𝒿,dvd_of_mod_eq_zero → 𝓁,pow_le_pow_right → 𝓃,Abundant → 𝓅,le_of_dvd → 𝓆,mul_div_cancel_left → 𝓇,mul_add → 𝓉,Deficient → 𝓋,eq_or_lt_of_le → 𝓍,self_notMem_properDivisors → 𝓏,insert_self_properDivisors → 𝓐,one_le_pow → 𝓓,lt_of_mul_lt_mul_right → 𝓔,lt_of_mul_lt_mul_left → 𝓗,mul_comm → 𝓙,lt_or_ge → 𝓚,le_div_iff_mul_le → 𝓜,mul_dvd_mul_left → 𝓠,eq_zero_or_pos → 𝓦,gcd_dvd_right → 𝓩,mem_divisors → 𝓬,gcd_dvd_left → 𝓭,sub_mul → 𝓱,dvd_sub → 𝓲,mod_lt → 𝓳


/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 6 more primes, the first at least 31. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 108, small sums other than 2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68, 101, 104, 107 come from divisors of 3861) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 33 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). -/
namespace Erdos470S210A140

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ 𝓻            (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, 𝓸                    , ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (𝓂                        1) (a * b) =
      (𝓂                        1) a * (𝓂                        1) b :=
    𝓫.map_mul_of_coprime                                         h
  simpa [𝓪                             ] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← 𝓐                              hn.ne', 𝓌                 𝓏                             ]; omega
  refine ⟨hn, n.properDivisors \ T, 𝓛                  , ?_⟩
  have hsdiff := 𝓣                (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, 𝓢                 ] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases 𝓊.mp             hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (𝓀                  ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (𝒹                    _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases 𝓊.mp             hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, 𝔏              ] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (𝒹                    _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (𝓀                  ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (𝒹                    _ hj))
      (validIvs_pushIv (hys y (𝓀                  ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (𝒹                    _ hj)) hys
        (validIvs_pushIv (hxs x (𝓀                  ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (𝒹                    _ hj))
        (validIvs_pushIv (hys y (𝓀                  ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (𝔍.mp                hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (𝓺                    x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := 𝒳.mp            hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, 𝓾                           x hT, ?_⟩
    rw [𝓌                 hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, 𝓢                 ] at hj
    subst hj
    refine ⟨∅, 𝓿                   _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := 𝓑.mp               hnd
    have hnot : x ∉ xs.toFinset := by simpa [𝓎                ] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, 𝔁                 ] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: xs, h => by
    simp only [nodupBool, 𝒰               , 𝓨                ] at h
    refine 𝓑.mpr               ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := 𝓈.mpr                     hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (𝔄          (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := 𝔔.mp                (𝒾.mp                hc iv hiv)
  simp only [𝒰               , decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← 𝓐                              hn.ne', 𝓌                 𝓏                             ]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases 𝓽.mp                hx with hx | hx
    · have hxA := 𝓬.mp                (hU hx)
      have h1 := 𝓆             hA hxA.1
      have h2 := 𝓆             hB hAB
      have h3 := hq.two_le
      rw [𝒴                     ]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := 𝓥.mp                hx
      have hv' := 𝒴.mp                      (hV hv)
      rw [𝒴                     ]
      exact ⟨𝓠                    q hv'.1, 𝒻                          hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [𝔀                   ]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := 𝓥.mp                hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (𝓬.mp                (hU hxU)).1)
    rw [𝓷                hdisj, 𝓹               
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), 𝓼             ]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 108) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68, 101, 104, 107]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [1, 3, 11]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | 20 => [9, 11]
  | 21 => [1, 9, 11]
  | 22 => [9, 13]
  | 23 => [1, 9, 13]
  | 24 => [11, 13]
  | 25 => [1, 11, 13]
  | 26 => [1, 3, 9, 13]
  | 27 => [27]
  | 28 => [1, 27]
  | 30 => [3, 27]
  | 31 => [1, 3, 27]
  | 33 => [33]
  | 34 => [1, 33]
  | 36 => [3, 33]
  | 37 => [1, 3, 33]
  | 38 => [11, 27]
  | 39 => [39]
  | 40 => [1, 39]
  | 41 => [1, 13, 27]
  | 42 => [3, 39]
  | 43 => [1, 3, 39]
  | 44 => [11, 33]
  | 45 => [1, 11, 33]
  | 46 => [13, 33]
  | 47 => [1, 13, 33]
  | 48 => [9, 39]
  | 49 => [1, 9, 39]
  | 50 => [11, 39]
  | 51 => [1, 11, 39]
  | 52 => [13, 39]
  | 53 => [1, 13, 39]
  | 54 => [1, 3, 11, 39]
  | 55 => [3, 13, 39]
  | 56 => [1, 3, 13, 39]
  | 57 => [11, 13, 33]
  | 58 => [1, 11, 13, 33]
  | 59 => [9, 11, 39]
  | 60 => [27, 33]
  | 61 => [1, 27, 33]
  | 62 => [1, 9, 13, 39]
  | 63 => [3, 27, 33]
  | 64 => [1, 3, 27, 33]
  | 65 => [1, 3, 9, 13, 39]
  | 66 => [27, 39]
  | 67 => [1, 27, 39]
  | 69 => [3, 27, 39]
  | 70 => [1, 3, 27, 39]
  | 71 => [11, 27, 33]
  | 72 => [33, 39]
  | 73 => [1, 33, 39]
  | 74 => [1, 13, 27, 33]
  | 75 => [3, 33, 39]
  | 76 => [1, 3, 33, 39]
  | 77 => [11, 27, 39]
  | 78 => [1, 11, 27, 39]
  | 79 => [13, 27, 39]
  | 80 => [1, 13, 27, 39]
  | 81 => [9, 33, 39]
  | 82 => [1, 9, 33, 39]
  | 83 => [11, 33, 39]
  | 84 => [1, 11, 33, 39]
  | 85 => [13, 33, 39]
  | 86 => [1, 13, 33, 39]
  | 87 => [1, 3, 11, 33, 39]
  | 88 => [3, 13, 33, 39]
  | 89 => [1, 3, 13, 33, 39]
  | 90 => [11, 13, 27, 39]
  | 91 => [1, 11, 13, 27, 39]
  | 92 => [9, 11, 33, 39]
  | 93 => [1, 9, 11, 33, 39]
  | 94 => [9, 13, 33, 39]
  | 95 => [1, 9, 13, 33, 39]
  | 96 => [11, 13, 33, 39]
  | 97 => [1, 11, 13, 33, 39]
  | 98 => [1, 3, 9, 13, 33, 39]
  | 99 => [99]
  | 100 => [1, 99]
  | 102 => [3, 99]
  | 103 => [1, 3, 99]
  | 105 => [9, 11, 13, 33, 39]
  | 106 => [1, 9, 11, 13, 33, 39]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 18 => 1
  | 19 => 2
  | 29 => 1
  | 32 => 1
  | 35 => 1
  | 68 => 1
  | 101 => 1
  | 104 => 1
  | 107 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 108 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 3861 % x = 0 ∧ x < 3861 := by decide

private lemma shift_ok : ∀ b, b < 108 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := 𝓈.mp                     hb
    have h2 := 𝒾.mp                hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 3861 ∣ B) (hB : 3861 ≤ B) (hb : b < 108) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (𝓎.mp                 hxm)
    rw [𝒴                     ]
    exact ⟨dvd_trans (𝓁                      hx'.1) hP0, by omega⟩
  · rw [𝔂                 _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 215 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 216 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 108 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 108) q
  have hml := 𝓳          (t - 108) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 108 ≤ a ∧ a ≤ 5 * q + 107 ∧
      (b < 108 → bad b = false) ∧ q * b + 108 ≤ t := by
    by_cases hbad : (t - 108) / q < 108 ∧ bad ((t - 108) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 108) / q) ≤ q * 4 := 𝒢                   q hb3
      have hqb : q * shf ((t - 108) / q) ≤ q * ((t - 108) / q) := 𝒢                   q hb2
      have hsub : q * ((t - 108) / q - shf ((t - 108) / q)) =
          q * ((t - 108) / q) - q * shf ((t - 108) / q) := Nat.mul_sub _ _ _
      exact ⟨108 + (t - 108) % q + q * shf ((t - 108) / q), (t - 108) / q - shf ((t - 108) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨108 + (t - 108) % q, (t - 108) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 108) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases 𝓚            b 108 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 108 + B) :=
        𝒻                          (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        𝒢                   q hmono
      simp only [𝓉          ] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 215 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 216 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := 𝓓              _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := 𝒲           (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := 𝒸                       A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        𝒢                   _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        𝒢                   _ hX
      rw [𝓱          , 𝓱          , mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := 𝒞                    _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact 𝒲           hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, 𝓛                  , ?_⟩
      have := 𝓣                (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1740/1000 -/

private lemma grow' {A q : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hP : PP A)
    (hr : 1740 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 5 * q + 215 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1740 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 216 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1740 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := 𝒢                   q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := 𝒞                    _ hlo
    have k3 : q * 3861 ≤ q * A := 𝒢                   q hA
    have e1 : q * (1740 * A) = 1740 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1740 * (A * q ^ e) = (1740 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := 𝒞                    _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := 𝒢                   _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hP : PP A)
    (hr : 1740 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 7 * q + 291 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1740 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 7 * QB + 291 ≤ M + 7) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 7 * q + 291 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := 𝒦              hM (𝒿                   hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hP : PP A)
    (hr0 : 1740 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 41 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 33 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := 𝓓              _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := 𝒲           hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact 𝒲           hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [𝒴                     , hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := 𝒞                    (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold 𝓋             at hBdef
  unfold 𝓅            at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓲           gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓆             (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝓲           gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    𝓆             (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := 𝒢                   r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← 𝓉          ]; congr 1; omega
  have k3 : r * 33 ≤ r * g := 𝒢                   r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 5 * r + 215 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 3861 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 3861 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 108 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, 𝒰               , Nat.blt_eq] at h
    rcases 𝓊.mp             hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => 𝓒             
  | x :: l, h => by
    refine 𝓑.mpr               ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact 𝓒             
    | cons y ys =>
      simp only [descB, 𝒰               ] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 216) ||
    containedB [(108, S - P - 108)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1740 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1740 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [𝒰               , 𝒷              ] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [𝓎                ] at hd
    have h4 := of_decide_eq_true (𝒾.mp                hdv d hd)
    have h5 := of_decide_eq_true (𝒪.mp               hd).2
    exact 𝒴.mpr                      ⟨𝓁                      h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (𝔊                       _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (𝒴.mpr                      ⟨hd, hlt⟩)
  unfold 𝓋             at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [𝓧                ]
  intro d _ hc
  simp only [𝒰               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := 𝓁                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [𝓧                ]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [𝓊            , 𝔈               , or_false] at hd; omega
  simp only [𝒰               , decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := 𝓁                      hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (33 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (5 * min cap ((2 * A - 1) / d) + 215 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, 𝒰               ] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1740 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := 𝒵               hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := 𝒿                   (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (𝒵               he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := 𝒦              k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 3861 ≤ A → 3861 ∣ A → 41 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 33 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := 𝓓              _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (𝒸                       A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := 𝒻                          K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact 𝒢                   S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := 𝓔                          k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← 𝓉          , Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, 𝒷              , 𝒰               , decide_eq_true_eq, 𝓨                ] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := 𝓃                    hr hfF
      omega
    · rcases 𝓍                  hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    5 * r + 215 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := 𝒵               hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (𝓜                     hd0).mpr (by omega)
  unfold leafD at hok
  simp only [𝒷              , 𝒰               , decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := 𝒢                   5 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← 𝓉          , show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := 𝒲           (by omega) hd0
  rcases 𝓚            f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := 𝓈.mp                     hb
      have h2 := 𝒾.mp                hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [𝒷              , decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := 𝓳          S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := 𝒞                    d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [𝓙            d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [𝓙            d r, 𝓉          , Nat.mul_one]; omega
      have := 𝓗                         c1
      have := 𝓗                         c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 3861 ≤ A) (hP0 : 3861 ∣ A) (hP : PP A)
    (hr0 : 1740 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := 𝒵               hf.ne' r
  have hNpos : 0 < A * r ^ f := 𝒲           hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [𝒴                     ]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := 𝒢                   A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold 𝓋             at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold 𝓅            at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := 𝒲           hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [𝒴                     ]
      have k1 : r ^ 2 ≤ r ^ f := 𝓃                    (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact 𝒢                   r hr2
      refine ⟨𝓠                    A (dvd_pow_self r (by omega)), ?_⟩
      have := 𝒢                   A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold 𝓋             at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 3861 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 3861 ≤ A * r ^ f := le_trans hA (𝒸                       A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 108 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact 𝒲           (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := 𝒢                   _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    𝒻                          (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (𝓔                          k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := 𝒢                   _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (𝒲           hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := 𝒞                    _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := 𝒢                   _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact 𝒽                          k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases 𝓦                  N with rfl | hN
  · simp [𝓅           ] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold 𝓅            at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := 𝒢                   _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := 𝒽                          h2 (𝒲           hA hD)
  omega

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := 𝒢                   _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (𝒲           hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := 𝒞                    _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := 𝒢                   _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact 𝒽                          k1 hpos

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases 𝓦                  N with rfl | hN
  · simp [𝓅           ] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold 𝓅            at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := 𝒢                   _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := 𝒽                          h2 (𝒲           hA hD)
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 3861 ≤ A → 3861 ∣ A → 31 ≤ lo → 41 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [𝓇                       _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, 𝓇                       _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (𝒿                   (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (𝒵               (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := 𝒢                   (A * q ^ e) hM2
      have := 𝒲           hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 3861 ≤ A * q ^ e := le_trans hA (𝒸                       A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [𝒷              , 𝒰               , decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (𝓭                _ _) (𝓩                 _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, 𝓇                       _ (𝒲           hApos hpos), 𝓜                     hpos,
          𝓙           ]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, 𝒷              , 𝒰               , decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := 𝓃                    hq.pos hee
          have c2 := 𝒦              c1 hqk
          omega
        · rcases 𝓍                  hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, 𝒷              , 𝒰               , decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := 𝒿                   hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact 𝒦              (𝒵               he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases 𝓍                  hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^e * 11^e * 13^e times 6 further primes, the first at least 31. -/

private def PF (b0 b1 b2 : ℕ) : ℕ := 3 ^ b0 * 11 ^ b1 * 13 ^ b2

private def SF (b0 b1 b2 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 11 b1 * sigmaPE 13 b2

private lemma sigPF (b0 b1 b2 : ℕ) : ∑ d ∈ (PF b0 b1 b2).divisors, d = SF b0 b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 11 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 q : ℕ} (hq : q.Prime) (h : 13 < q) : ¬ q ∣ PF b0 b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 3861 ≤ PF b0 b1 b2 := by
  unfold PF
  calc (3861 : ℕ) = 3 ^ 3 * 11 ^ 1 * 13 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 11 ^ b1 * 13 ^ b2 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 3861 ∣ PF b0 b1 b2 := by
  unfold PF
  rw [show (3861 : ℕ) = 3 ^ 3 * 11 ^ 1 * 13 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8) * (q + 10)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 _b1 _b2 _q : ℕ) : Bool :=
  false

private def caseOK (b0 b1 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b1 b2 q ||
  decide (SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 4 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 4) ||
  (decide (7 * q + 291 ≤ PF b0 b1 b2) && (
  (decide (33 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)))) ||
  gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e)))

private def qsR (b0 b1 b2 lo cnt : ℕ) : Bool :=
  (𝒩           lo cnt 2).all (fun q => smallDiv q || (𝒩           1 6).all (fun e => caseOK b0 b1 b2 q e))

private def qsOK (b0 b1 b2 : ℕ) : Bool := qsR b0 b1 b2 31 382

private def boxOK (b0 b1 b2 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 * 2118331215 < 10 ^ 21) || decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2) ||
    (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (11, b1), (13, b2)] && qsOK b0 b1 b2)

private def baseB (b0 b1 b2 : ℕ) : Bool := baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (11, b1), (13, b2)]

private lemma box_of {b0 b1 b2 : ℕ} (hb : baseB b0 b1 b2 = true) (hq : qsOK b0 b1 b2 = true) : boxOK b0 b1 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, 𝒯            , 𝓘           ]

private lemma qs_split {b0 b1 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b1 b2 lo a = true) (h2 : qsR b0 b1 b2 (lo + 2 * a) c = true) : qsR b0 b1 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← 𝔃                 , 𝔖              , h1, h2, 𝒯            ]

private lemma caseOK_of {b0 b1 b2 q e : ℕ} (hk : 7 * q + 291 ≤ PF b0 b1 b2) (h : gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true) : caseOK b0 b1 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, 𝓘           , 𝔘            ]

private def X0 : PLift (boxOK 3 1 1 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 2 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 1 3 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 1 4 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 3 1 5 = true) := ⟨by decide +kernel⟩
private def X5 : PLift (boxOK 3 1 6 = true) := ⟨by decide +kernel⟩
private def X6 : PLift (boxOK 3 1 7 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 3 1 8 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 3 2 1 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 3 2 2 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 3 2 3 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 2 4 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 3 2 5 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 3 2 6 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 3 2 7 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 3 1 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 3 3 2 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 3 3 3 = true) := ⟨by decide +kernel⟩
private def X18 : PLift (boxOK 3 3 4 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 3 3 5 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 3 6 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 3 4 1 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 3 4 2 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 3 4 3 = true) := ⟨by decide +kernel⟩
private def X24 : PLift (boxOK 3 4 4 = true) := ⟨by decide +kernel⟩
private def X25 : PLift (boxOK 3 4 5 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 3 5 1 = true) := ⟨by decide +kernel⟩
private def X27 : PLift (boxOK 3 5 2 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 3 5 3 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 3 5 4 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 3 6 1 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 3 6 2 = true) := ⟨by decide +kernel⟩
private def X32 : PLift (boxOK 3 6 3 = true) := ⟨by decide +kernel⟩
private def X33 : PLift (boxOK 3 7 1 = true) := ⟨by decide +kernel⟩
private def X34 : PLift (boxOK 3 7 2 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 3 8 1 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 4 1 1 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 4 1 2 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 4 1 3 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 4 1 4 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 4 1 5 = true) := ⟨by decide +kernel⟩
private def X41 : PLift (boxOK 4 1 6 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 4 1 7 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 4 2 1 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 4 2 2 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 4 2 3 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 4 2 4 = true) := ⟨by decide +kernel⟩
private def X47 : PLift (boxOK 4 2 5 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 4 2 6 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 4 3 1 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 4 3 2 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 4 3 3 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 4 3 4 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 4 3 5 = true) := ⟨by decide +kernel⟩
private def X54 : PLift (boxOK 4 4 1 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 4 4 2 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 4 4 3 = true) := ⟨by decide +kernel⟩
private def X57 : PLift (boxOK 4 4 4 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 4 4 5 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 4 5 1 = true) := ⟨by decide +kernel⟩
private def X60 : PLift (boxOK 4 5 2 = true) := ⟨by decide +kernel⟩
private def X61 : PLift (boxOK 4 5 3 = true) := ⟨by decide +kernel⟩
private def X62 : PLift (boxOK 4 5 4 = true) := ⟨by decide +kernel⟩
private def X63 : PLift (boxOK 4 6 1 = true) := ⟨by decide +kernel⟩
private def X64 : PLift (boxOK 4 6 2 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 4 6 3 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 4 7 1 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 4 7 2 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 4 8 1 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 5 1 1 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 5 1 2 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 5 1 3 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 5 1 4 = true) := ⟨by decide +kernel⟩
private def X73 : PLift (boxOK 5 1 5 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 5 1 6 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 5 1 7 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 5 2 1 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 5 2 2 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 5 2 3 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 5 2 4 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 5 2 5 = true) := ⟨by decide +kernel⟩
private def X81 : PLift (boxOK 5 2 6 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 5 3 1 = true) := ⟨by decide +kernel⟩
private def X83 : PLift (boxOK 5 3 2 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 5 3 3 = true) := ⟨by decide +kernel⟩
private def X85 : PLift (boxOK 5 3 4 = true) := ⟨by decide +kernel⟩
private def X86 : PLift (boxOK 5 3 5 = true) := ⟨by decide +kernel⟩
private def X87 : PLift (boxOK 5 4 1 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 5 4 2 = true) := ⟨by decide +kernel⟩
private def X89 : PLift (boxOK 5 4 3 = true) := ⟨by decide +kernel⟩
private def X90 : PLift (boxOK 5 4 4 = true) := ⟨by decide +kernel⟩
private def X91 : PLift (boxOK 5 5 1 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 5 5 2 = true) := ⟨by decide +kernel⟩
private def X93 : PLift (boxOK 5 5 3 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 5 6 1 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 5 6 2 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 5 7 1 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 6 1 1 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 6 1 2 = true) := ⟨by decide +kernel⟩
private def X99 : PLift (boxOK 6 1 3 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 6 1 4 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 6 1 5 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 6 1 6 = true) := ⟨by decide +kernel⟩
private def XB1 : PLift (baseB 6 2 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 6 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 6 2 1 37 379 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 6 2 1 = true) := ⟨box_of XB1.down (qs_split 31 3 379 QS2.down QS3.down)⟩

private def X104 : PLift (boxOK 6 2 2 = true) := ⟨by decide +kernel⟩
private def XB4 : PLift (baseB 6 2 3 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 6 2 3 31 279 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 6 2 3 589 103 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB4.down (qs_split 31 279 103 QS5.down QS6.down)⟩

private def X106 : PLift (boxOK 6 2 4 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 6 2 5 = true) := ⟨by decide +kernel⟩
private def X108 : PLift (boxOK 6 2 6 = true) := ⟨by decide +kernel⟩
private def X109 : PLift (boxOK 6 3 1 = true) := ⟨by decide +kernel⟩
private def X110 : PLift (boxOK 6 3 2 = true) := ⟨by decide +kernel⟩
private def X111 : PLift (boxOK 6 3 3 = true) := ⟨by decide +kernel⟩
private def X112 : PLift (boxOK 6 3 4 = true) := ⟨by decide +kernel⟩
private def X113 : PLift (boxOK 6 3 5 = true) := ⟨by decide +kernel⟩
private def X114 : PLift (boxOK 6 4 1 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 6 4 2 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 6 4 3 = true) := ⟨by decide +kernel⟩
private def X117 : PLift (boxOK 6 4 4 = true) := ⟨by decide +kernel⟩
private def X118 : PLift (boxOK 6 5 1 = true) := ⟨by decide +kernel⟩
private def X119 : PLift (boxOK 6 5 2 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 6 5 3 = true) := ⟨by decide +kernel⟩
private def X121 : PLift (boxOK 6 6 1 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 6 6 2 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 6 7 1 = true) := ⟨by decide +kernel⟩
private def X124 : PLift (boxOK 7 1 1 = true) := ⟨by decide +kernel⟩
private def X125 : PLift (boxOK 7 1 2 = true) := ⟨by decide +kernel⟩
private def X126 : PLift (boxOK 7 1 3 = true) := ⟨by decide +kernel⟩
private def X127 : PLift (boxOK 7 1 4 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 7 1 5 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 7 1 6 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 7 2 1 = true) := ⟨by decide +kernel⟩
private def X131 : PLift (boxOK 7 2 2 = true) := ⟨by decide +kernel⟩
private def X132 : PLift (boxOK 7 2 3 = true) := ⟨by decide +kernel⟩
private def X133 : PLift (boxOK 7 2 4 = true) := ⟨by decide +kernel⟩
private def X134 : PLift (boxOK 7 2 5 = true) := ⟨by decide +kernel⟩
private def X135 : PLift (boxOK 7 3 1 = true) := ⟨by decide +kernel⟩
private def X136 : PLift (boxOK 7 3 2 = true) := ⟨by decide +kernel⟩
private def X137 : PLift (boxOK 7 3 3 = true) := ⟨by decide +kernel⟩
private def X138 : PLift (boxOK 7 3 4 = true) := ⟨by decide +kernel⟩
private def X139 : PLift (boxOK 7 4 1 = true) := ⟨by decide +kernel⟩
private def X140 : PLift (boxOK 7 4 2 = true) := ⟨by decide +kernel⟩
private def X141 : PLift (boxOK 7 4 3 = true) := ⟨by decide +kernel⟩
private def X142 : PLift (boxOK 7 5 1 = true) := ⟨by decide +kernel⟩
private def X143 : PLift (boxOK 7 5 2 = true) := ⟨by decide +kernel⟩
private def X144 : PLift (boxOK 7 6 1 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 8 1 1 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 8 1 2 = true) := ⟨by decide +kernel⟩
private def X147 : PLift (boxOK 8 1 3 = true) := ⟨by decide +kernel⟩
private def X148 : PLift (boxOK 8 1 4 = true) := ⟨by decide +kernel⟩
private def X149 : PLift (boxOK 8 1 5 = true) := ⟨by decide +kernel⟩
private def X150 : PLift (boxOK 8 1 6 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 8 2 1 = true) := ⟨by decide +kernel⟩
private def X152 : PLift (boxOK 8 2 2 = true) := ⟨by decide +kernel⟩
private def X153 : PLift (boxOK 8 2 3 = true) := ⟨by decide +kernel⟩
private def X154 : PLift (boxOK 8 2 4 = true) := ⟨by decide +kernel⟩
private def X155 : PLift (boxOK 8 2 5 = true) := ⟨by decide +kernel⟩
private def X156 : PLift (boxOK 8 3 1 = true) := ⟨by decide +kernel⟩
private def X157 : PLift (boxOK 8 3 2 = true) := ⟨by decide +kernel⟩
private def X158 : PLift (boxOK 8 3 3 = true) := ⟨by decide +kernel⟩
private def X159 : PLift (boxOK 8 3 4 = true) := ⟨by decide +kernel⟩
private def X160 : PLift (boxOK 8 4 1 = true) := ⟨by decide +kernel⟩
private def X161 : PLift (boxOK 8 4 2 = true) := ⟨by decide +kernel⟩
private def X162 : PLift (boxOK 8 4 3 = true) := ⟨by decide +kernel⟩
private def X163 : PLift (boxOK 8 5 1 = true) := ⟨by decide +kernel⟩
private def X164 : PLift (boxOK 8 5 2 = true) := ⟨by decide +kernel⟩
private def X165 : PLift (boxOK 8 6 1 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 9 1 1 = true) := ⟨by decide +kernel⟩
private def X167 : PLift (boxOK 9 1 2 = true) := ⟨by decide +kernel⟩
private def X168 : PLift (boxOK 9 1 3 = true) := ⟨by decide +kernel⟩
private def X169 : PLift (boxOK 9 1 4 = true) := ⟨by decide +kernel⟩
private def X170 : PLift (boxOK 9 1 5 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 9 2 1 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 9 2 2 = true) := ⟨by decide +kernel⟩
private def X173 : PLift (boxOK 9 2 3 = true) := ⟨by decide +kernel⟩
private def X174 : PLift (boxOK 9 2 4 = true) := ⟨by decide +kernel⟩
private def X175 : PLift (boxOK 9 3 1 = true) := ⟨by decide +kernel⟩
private def X176 : PLift (boxOK 9 3 2 = true) := ⟨by decide +kernel⟩
private def X177 : PLift (boxOK 9 3 3 = true) := ⟨by decide +kernel⟩
private def X178 : PLift (boxOK 9 4 1 = true) := ⟨by decide +kernel⟩
private def X179 : PLift (boxOK 9 4 2 = true) := ⟨by decide +kernel⟩
private def X180 : PLift (boxOK 9 5 1 = true) := ⟨by decide +kernel⟩
private def X181 : PLift (boxOK 9 6 1 = true) := ⟨by decide +kernel⟩
private def X182 : PLift (boxOK 10 1 1 = true) := ⟨by decide +kernel⟩
private def X183 : PLift (boxOK 10 1 2 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 10 1 3 = true) := ⟨by decide +kernel⟩
private def X185 : PLift (boxOK 10 1 4 = true) := ⟨by decide +kernel⟩
private def X186 : PLift (boxOK 10 1 5 = true) := ⟨by decide +kernel⟩
private def X187 : PLift (boxOK 10 2 1 = true) := ⟨by decide +kernel⟩
private def X188 : PLift (boxOK 10 2 2 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 10 2 3 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 10 2 4 = true) := ⟨by decide +kernel⟩
private def X191 : PLift (boxOK 10 3 1 = true) := ⟨by decide +kernel⟩
private def X192 : PLift (boxOK 10 3 2 = true) := ⟨by decide +kernel⟩
private def X193 : PLift (boxOK 10 3 3 = true) := ⟨by decide +kernel⟩
private def X194 : PLift (boxOK 10 4 1 = true) := ⟨by decide +kernel⟩
private def X195 : PLift (boxOK 10 4 2 = true) := ⟨by decide +kernel⟩
private def X196 : PLift (boxOK 10 5 1 = true) := ⟨by decide +kernel⟩
private def X197 : PLift (boxOK 11 1 1 = true) := ⟨by decide +kernel⟩
private def X198 : PLift (boxOK 11 1 2 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 11 1 3 = true) := ⟨by decide +kernel⟩
private def X200 : PLift (boxOK 11 1 4 = true) := ⟨by decide +kernel⟩
private def X201 : PLift (boxOK 11 2 1 = true) := ⟨by decide +kernel⟩
private def X202 : PLift (boxOK 11 2 2 = true) := ⟨by decide +kernel⟩
private def X203 : PLift (boxOK 11 2 3 = true) := ⟨by decide +kernel⟩
private def X204 : PLift (boxOK 11 3 1 = true) := ⟨by decide +kernel⟩
private def X205 : PLift (boxOK 11 3 2 = true) := ⟨by decide +kernel⟩
private def X206 : PLift (boxOK 11 4 1 = true) := ⟨by decide +kernel⟩
private def X207 : PLift (boxOK 11 4 2 = true) := ⟨by decide +kernel⟩
private def X208 : PLift (boxOK 11 5 1 = true) := ⟨by decide +kernel⟩
private def X209 : PLift (boxOK 12 1 1 = true) := ⟨by decide +kernel⟩
private def X210 : PLift (boxOK 12 1 2 = true) := ⟨by decide +kernel⟩
private def X211 : PLift (boxOK 12 1 3 = true) := ⟨by decide +kernel⟩
private def X212 : PLift (boxOK 12 1 4 = true) := ⟨by decide +kernel⟩
private def X213 : PLift (boxOK 12 2 1 = true) := ⟨by decide +kernel⟩
private def X214 : PLift (boxOK 12 2 2 = true) := ⟨by decide +kernel⟩
private def X215 : PLift (boxOK 12 2 3 = true) := ⟨by decide +kernel⟩
private def X216 : PLift (boxOK 12 3 1 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 12 3 2 = true) := ⟨by decide +kernel⟩
private def X218 : PLift (boxOK 12 4 1 = true) := ⟨by decide +kernel⟩
private def X219 : PLift (boxOK 13 1 1 = true) := ⟨by decide +kernel⟩
private def X220 : PLift (boxOK 13 1 2 = true) := ⟨by decide +kernel⟩
private def X221 : PLift (boxOK 13 1 3 = true) := ⟨by decide +kernel⟩
private def X222 : PLift (boxOK 13 2 1 = true) := ⟨by decide +kernel⟩
private def X223 : PLift (boxOK 13 2 2 = true) := ⟨by decide +kernel⟩
private def X224 : PLift (boxOK 13 2 3 = true) := ⟨by decide +kernel⟩
private def X225 : PLift (boxOK 13 3 1 = true) := ⟨by decide +kernel⟩
private def X226 : PLift (boxOK 13 3 2 = true) := ⟨by decide +kernel⟩
private def X227 : PLift (boxOK 13 4 1 = true) := ⟨by decide +kernel⟩
private def X228 : PLift (boxOK 14 1 1 = true) := ⟨by decide +kernel⟩
private def X229 : PLift (boxOK 14 1 2 = true) := ⟨by decide +kernel⟩
private def X230 : PLift (boxOK 14 1 3 = true) := ⟨by decide +kernel⟩
private def X231 : PLift (boxOK 14 2 1 = true) := ⟨by decide +kernel⟩
private def X232 : PLift (boxOK 14 2 2 = true) := ⟨by decide +kernel⟩
private def X233 : PLift (boxOK 14 3 1 = true) := ⟨by decide +kernel⟩
private def X234 : PLift (boxOK 15 1 1 = true) := ⟨by decide +kernel⟩
private def X235 : PLift (boxOK 15 1 2 = true) := ⟨by decide +kernel⟩
private def X236 : PLift (boxOK 15 1 3 = true) := ⟨by decide +kernel⟩
private def X237 : PLift (boxOK 15 2 1 = true) := ⟨by decide +kernel⟩
private def X238 : PLift (boxOK 15 2 2 = true) := ⟨by decide +kernel⟩
private def X239 : PLift (boxOK 15 3 1 = true) := ⟨by decide +kernel⟩
private def X240 : PLift (boxOK 16 1 1 = true) := ⟨by decide +kernel⟩
private def X241 : PLift (boxOK 16 1 2 = true) := ⟨by decide +kernel⟩
private def X242 : PLift (boxOK 16 2 1 = true) := ⟨by decide +kernel⟩
private def X243 : PLift (boxOK 17 1 1 = true) := ⟨by decide +kernel⟩
private def X244 : PLift (boxOK 17 1 2 = true) := ⟨by decide +kernel⟩
private def X245 : PLift (boxOK 17 2 1 = true) := ⟨by decide +kernel⟩
private def X246 : PLift (boxOK 18 1 1 = true) := ⟨by decide +kernel⟩
private def X247 : PLift (boxOK 19 1 1 = true) := ⟨by decide +kernel⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2] => boxOK b0 b1 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2] => decide (PF b0 b1 b2 * 2118331215 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 ≤ SF b0 b1 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ 𝒪.mpr               ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 1], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 3, 1], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 4, 1], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 5, 1], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 6, 1], [3, 6, 2], [3, 6, 3], [3, 7, 1], [3, 7, 2], [3, 8, 1]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  𝒜.mpr                    ⟨X0.down, 𝒜.mpr                    ⟨X1.down, 𝒜.mpr                    ⟨X2.down, 𝒜.mpr                    ⟨X3.down, 𝒜.mpr                    ⟨X4.down, 𝒜.mpr                    ⟨X5.down, 𝒜.mpr                    ⟨X6.down, 𝒜.mpr                    ⟨X7.down, 𝒜.mpr                    ⟨X8.down, 𝒜.mpr                    ⟨X9.down, 𝒜.mpr                    ⟨X10.down, 𝒜.mpr                    ⟨X11.down, 𝒜.mpr                    ⟨X12.down, 𝒜.mpr                    ⟨X13.down, 𝒜.mpr                    ⟨X14.down, 𝒜.mpr                    ⟨X15.down, 𝒜.mpr                    ⟨X16.down, 𝒜.mpr                    ⟨X17.down, 𝒜.mpr                    ⟨X18.down, 𝒜.mpr                    ⟨X19.down, 𝒜.mpr                    ⟨X20.down, 𝒜.mpr                    ⟨X21.down, 𝒜.mpr                    ⟨X22.down, 𝒜.mpr                    ⟨X23.down, 𝒜.mpr                    ⟨X24.down, 𝒜.mpr                    ⟨X25.down, 𝒜.mpr                    ⟨X26.down, 𝒜.mpr                    ⟨X27.down, 𝒜.mpr                    ⟨X28.down, 𝒜.mpr                    ⟨X29.down, 𝒜.mpr                    ⟨X30.down, 𝒜.mpr                    ⟨X31.down, 𝒜.mpr                    ⟨X32.down, 𝒜.mpr                    ⟨X33.down, 𝒜.mpr                    ⟨X34.down, 𝒜.mpr                    ⟨X35.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (𝒩           1 8).flatMap (fun b1 => (𝒩           1 8).map (fun b2 => [3, b1, b2]))

private def cover3 : PLift ((allB3).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv3 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 3 b1 b2 < 2 * PF 3 b1 b2) (hs : PF 3 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 3 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [3, b1, b2] ∈ allB3 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [3, b1, b2] ∈ liveL0 := by
    rw [← cover3.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC0 [3, b1, b2] hlv

private def liveL1 : List (List ℕ) :=
  [[4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 2, 1], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 3, 1], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 4, 1], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 1], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 6, 1], [4, 6, 2], [4, 6, 3], [4, 7, 1], [4, 7, 2], [4, 8, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  𝒜.mpr                    ⟨X36.down, 𝒜.mpr                    ⟨X37.down, 𝒜.mpr                    ⟨X38.down, 𝒜.mpr                    ⟨X39.down, 𝒜.mpr                    ⟨X40.down, 𝒜.mpr                    ⟨X41.down, 𝒜.mpr                    ⟨X42.down, 𝒜.mpr                    ⟨X43.down, 𝒜.mpr                    ⟨X44.down, 𝒜.mpr                    ⟨X45.down, 𝒜.mpr                    ⟨X46.down, 𝒜.mpr                    ⟨X47.down, 𝒜.mpr                    ⟨X48.down, 𝒜.mpr                    ⟨X49.down, 𝒜.mpr                    ⟨X50.down, 𝒜.mpr                    ⟨X51.down, 𝒜.mpr                    ⟨X52.down, 𝒜.mpr                    ⟨X53.down, 𝒜.mpr                    ⟨X54.down, 𝒜.mpr                    ⟨X55.down, 𝒜.mpr                    ⟨X56.down, 𝒜.mpr                    ⟨X57.down, 𝒜.mpr                    ⟨X58.down, 𝒜.mpr                    ⟨X59.down, 𝒜.mpr                    ⟨X60.down, 𝒜.mpr                    ⟨X61.down, 𝒜.mpr                    ⟨X62.down, 𝒜.mpr                    ⟨X63.down, 𝒜.mpr                    ⟨X64.down, 𝒜.mpr                    ⟨X65.down, 𝒜.mpr                    ⟨X66.down, 𝒜.mpr                    ⟨X67.down, 𝒜.mpr                    ⟨X68.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (𝒩           1 8).flatMap (fun b1 => (𝒩           1 7).map (fun b2 => [4, b1, b2]))

private def cover4 : PLift ((allB4).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv4 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 4 b1 b2 < 2 * PF 4 b1 b2) (hs : PF 4 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 4 b1 b2 = true := by
  have u1 : b1 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 ≤ PF 4 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [4, b1, b2] ∈ allB4 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [4, b1, b2] ∈ liveL1 := by
    rw [← cover4.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC1 [4, b1, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[5, 1, 1], [5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 2, 1], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 3, 1], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 4, 1], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 5, 1], [5, 5, 2], [5, 5, 3], [5, 6, 1], [5, 6, 2], [5, 7, 1]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  𝒜.mpr                    ⟨X69.down, 𝒜.mpr                    ⟨X70.down, 𝒜.mpr                    ⟨X71.down, 𝒜.mpr                    ⟨X72.down, 𝒜.mpr                    ⟨X73.down, 𝒜.mpr                    ⟨X74.down, 𝒜.mpr                    ⟨X75.down, 𝒜.mpr                    ⟨X76.down, 𝒜.mpr                    ⟨X77.down, 𝒜.mpr                    ⟨X78.down, 𝒜.mpr                    ⟨X79.down, 𝒜.mpr                    ⟨X80.down, 𝒜.mpr                    ⟨X81.down, 𝒜.mpr                    ⟨X82.down, 𝒜.mpr                    ⟨X83.down, 𝒜.mpr                    ⟨X84.down, 𝒜.mpr                    ⟨X85.down, 𝒜.mpr                    ⟨X86.down, 𝒜.mpr                    ⟨X87.down, 𝒜.mpr                    ⟨X88.down, 𝒜.mpr                    ⟨X89.down, 𝒜.mpr                    ⟨X90.down, 𝒜.mpr                    ⟨X91.down, 𝒜.mpr                    ⟨X92.down, 𝒜.mpr                    ⟨X93.down, 𝒜.mpr                    ⟨X94.down, 𝒜.mpr                    ⟨X95.down, 𝒜.mpr                    ⟨X96.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (𝒩           1 7).flatMap (fun b1 => (𝒩           1 7).map (fun b2 => [5, b1, b2]))

private def cover5 : PLift ((allB5).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv5 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 5 b1 b2 < 2 * PF 5 b1 b2) (hs : PF 5 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 5 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 1 8 ≤ PF 5 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 8 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [5, b1, b2] ∈ allB5 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [5, b1, b2] ∈ liveL2 := by
    rw [← cover5.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC2 [5, b1, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[6, 1, 1], [6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 2, 1], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 2, 6], [6, 3, 1], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 3, 5], [6, 4, 1], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 5, 1], [6, 5, 2], [6, 5, 3], [6, 6, 1], [6, 6, 2], [6, 7, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  𝒜.mpr                    ⟨X97.down, 𝒜.mpr                    ⟨X98.down, 𝒜.mpr                    ⟨X99.down, 𝒜.mpr                    ⟨X100.down, 𝒜.mpr                    ⟨X101.down, 𝒜.mpr                    ⟨X102.down, 𝒜.mpr                    ⟨X103.down, 𝒜.mpr                    ⟨X104.down, 𝒜.mpr                    ⟨X105.down, 𝒜.mpr                    ⟨X106.down, 𝒜.mpr                    ⟨X107.down, 𝒜.mpr                    ⟨X108.down, 𝒜.mpr                    ⟨X109.down, 𝒜.mpr                    ⟨X110.down, 𝒜.mpr                    ⟨X111.down, 𝒜.mpr                    ⟨X112.down, 𝒜.mpr                    ⟨X113.down, 𝒜.mpr                    ⟨X114.down, 𝒜.mpr                    ⟨X115.down, 𝒜.mpr                    ⟨X116.down, 𝒜.mpr                    ⟨X117.down, 𝒜.mpr                    ⟨X118.down, 𝒜.mpr                    ⟨X119.down, 𝒜.mpr                    ⟨X120.down, 𝒜.mpr                    ⟨X121.down, 𝒜.mpr                    ⟨X122.down, 𝒜.mpr                    ⟨X123.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (𝒩           1 7).flatMap (fun b1 => (𝒩           1 6).map (fun b2 => [6, b1, b2]))

private def cover6 : PLift ((allB6).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv6 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 6 b1 b2 < 2 * PF 6 b1 b2) (hs : PF 6 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 6 b1 b2 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 ≤ PF 6 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [6, b1, b2] ∈ allB6 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [6, b1, b2] ∈ liveL3 := by
    rw [← cover6.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC3 [6, b1, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[7, 1, 1], [7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 1, 6], [7, 2, 1], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 2, 5], [7, 3, 1], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 4, 1], [7, 4, 2], [7, 4, 3], [7, 5, 1], [7, 5, 2], [7, 6, 1]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  𝒜.mpr                    ⟨X124.down, 𝒜.mpr                    ⟨X125.down, 𝒜.mpr                    ⟨X126.down, 𝒜.mpr                    ⟨X127.down, 𝒜.mpr                    ⟨X128.down, 𝒜.mpr                    ⟨X129.down, 𝒜.mpr                    ⟨X130.down, 𝒜.mpr                    ⟨X131.down, 𝒜.mpr                    ⟨X132.down, 𝒜.mpr                    ⟨X133.down, 𝒜.mpr                    ⟨X134.down, 𝒜.mpr                    ⟨X135.down, 𝒜.mpr                    ⟨X136.down, 𝒜.mpr                    ⟨X137.down, 𝒜.mpr                    ⟨X138.down, 𝒜.mpr                    ⟨X139.down, 𝒜.mpr                    ⟨X140.down, 𝒜.mpr                    ⟨X141.down, 𝒜.mpr                    ⟨X142.down, 𝒜.mpr                    ⟨X143.down, 𝒜.mpr                    ⟨X144.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (𝒩           1 6).flatMap (fun b1 => (𝒩           1 6).map (fun b2 => [7, b1, b2]))

private def cover7 : PLift ((allB7).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv7 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 7 b1 b2 < 2 * PF 7 b1 b2) (hs : PF 7 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 7 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 7 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 1 7 ≤ PF 7 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 7 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [7, b1, b2] ∈ allB7 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [7, b1, b2] ∈ liveL4 := by
    rw [← cover7.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC4 [7, b1, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[8, 1, 1], [8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 1, 5], [8, 1, 6], [8, 2, 1], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 2, 5], [8, 3, 1], [8, 3, 2], [8, 3, 3], [8, 3, 4], [8, 4, 1], [8, 4, 2], [8, 4, 3], [8, 5, 1], [8, 5, 2], [8, 6, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  𝒜.mpr                    ⟨X145.down, 𝒜.mpr                    ⟨X146.down, 𝒜.mpr                    ⟨X147.down, 𝒜.mpr                    ⟨X148.down, 𝒜.mpr                    ⟨X149.down, 𝒜.mpr                    ⟨X150.down, 𝒜.mpr                    ⟨X151.down, 𝒜.mpr                    ⟨X152.down, 𝒜.mpr                    ⟨X153.down, 𝒜.mpr                    ⟨X154.down, 𝒜.mpr                    ⟨X155.down, 𝒜.mpr                    ⟨X156.down, 𝒜.mpr                    ⟨X157.down, 𝒜.mpr                    ⟨X158.down, 𝒜.mpr                    ⟨X159.down, 𝒜.mpr                    ⟨X160.down, 𝒜.mpr                    ⟨X161.down, 𝒜.mpr                    ⟨X162.down, 𝒜.mpr                    ⟨X163.down, 𝒜.mpr                    ⟨X164.down, 𝒜.mpr                    ⟨X165.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (𝒩           1 6).flatMap (fun b1 => (𝒩           1 6).map (fun b2 => [8, b1, b2]))

private def cover8 : PLift ((allB8).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv8 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 8 b1 b2 < 2 * PF 8 b1 b2) (hs : PF 8 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 8 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 1 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 1 7 ≤ PF 8 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 7 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [8, b1, b2] ∈ allB8 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [8, b1, b2] ∈ liveL5 := by
    rw [← cover8.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC5 [8, b1, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[9, 1, 1], [9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 1, 5], [9, 2, 1], [9, 2, 2], [9, 2, 3], [9, 2, 4], [9, 3, 1], [9, 3, 2], [9, 3, 3], [9, 4, 1], [9, 4, 2], [9, 5, 1], [9, 6, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  𝒜.mpr                    ⟨X166.down, 𝒜.mpr                    ⟨X167.down, 𝒜.mpr                    ⟨X168.down, 𝒜.mpr                    ⟨X169.down, 𝒜.mpr                    ⟨X170.down, 𝒜.mpr                    ⟨X171.down, 𝒜.mpr                    ⟨X172.down, 𝒜.mpr                    ⟨X173.down, 𝒜.mpr                    ⟨X174.down, 𝒜.mpr                    ⟨X175.down, 𝒜.mpr                    ⟨X176.down, 𝒜.mpr                    ⟨X177.down, 𝒜.mpr                    ⟨X178.down, 𝒜.mpr                    ⟨X179.down, 𝒜.mpr                    ⟨X180.down, 𝒜.mpr                    ⟨X181.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (𝒩           1 6).flatMap (fun b1 => (𝒩           1 5).map (fun b2 => [9, b1, b2]))

private def cover9 : PLift ((allB9).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv9 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 9 b1 b2 < 2 * PF 9 b1 b2) (hs : PF 9 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 9 b1 b2 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 7 1 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 7 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 1 6 ≤ PF 9 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 6 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [9, b1, b2] ∈ allB9 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [9, b1, b2] ∈ liveL6 := by
    rw [← cover9.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC6 [9, b1, b2] hlv

private def liveL7 : List (List ℕ) :=
  [[10, 1, 1], [10, 1, 2], [10, 1, 3], [10, 1, 4], [10, 1, 5], [10, 2, 1], [10, 2, 2], [10, 2, 3], [10, 2, 4], [10, 3, 1], [10, 3, 2], [10, 3, 3], [10, 4, 1], [10, 4, 2], [10, 5, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  𝒜.mpr                    ⟨X182.down, 𝒜.mpr                    ⟨X183.down, 𝒜.mpr                    ⟨X184.down, 𝒜.mpr                    ⟨X185.down, 𝒜.mpr                    ⟨X186.down, 𝒜.mpr                    ⟨X187.down, 𝒜.mpr                    ⟨X188.down, 𝒜.mpr                    ⟨X189.down, 𝒜.mpr                    ⟨X190.down, 𝒜.mpr                    ⟨X191.down, 𝒜.mpr                    ⟨X192.down, 𝒜.mpr                    ⟨X193.down, 𝒜.mpr                    ⟨X194.down, 𝒜.mpr                    ⟨X195.down, 𝒜.mpr                    ⟨X196.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (𝒩           1 5).flatMap (fun b1 => (𝒩           1 5).map (fun b2 => [10, b1, b2]))

private def cover10 : PLift ((allB10).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv10 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 10 b1 b2 < 2 * PF 10 b1 b2) (hs : PF 10 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 10 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 1 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 1 6 ≤ PF 10 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 6 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [10, b1, b2] ∈ allB10 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [10, b1, b2] ∈ liveL7 := by
    rw [← cover10.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC7 [10, b1, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[11, 1, 1], [11, 1, 2], [11, 1, 3], [11, 1, 4], [11, 2, 1], [11, 2, 2], [11, 2, 3], [11, 3, 1], [11, 3, 2], [11, 4, 1], [11, 4, 2], [11, 5, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  𝒜.mpr                    ⟨X197.down, 𝒜.mpr                    ⟨X198.down, 𝒜.mpr                    ⟨X199.down, 𝒜.mpr                    ⟨X200.down, 𝒜.mpr                    ⟨X201.down, 𝒜.mpr                    ⟨X202.down, 𝒜.mpr                    ⟨X203.down, 𝒜.mpr                    ⟨X204.down, 𝒜.mpr                    ⟨X205.down, 𝒜.mpr                    ⟨X206.down, 𝒜.mpr                    ⟨X207.down, 𝒜.mpr                    ⟨X208.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (𝒩           1 5).flatMap (fun b1 => (𝒩           1 4).map (fun b2 => [11, b1, b2]))

private def cover11 : PLift ((allB11).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv11 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 11 b1 b2 < 2 * PF 11 b1 b2) (hs : PF 11 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 11 b1 b2 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 6 1 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 6 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 11 1 5 ≤ PF 11 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 5 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [11, b1, b2] ∈ allB11 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [11, b1, b2] ∈ liveL8 := by
    rw [← cover11.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC8 [11, b1, b2] hlv

private def liveL9 : List (List ℕ) :=
  [[12, 1, 1], [12, 1, 2], [12, 1, 3], [12, 1, 4], [12, 2, 1], [12, 2, 2], [12, 2, 3], [12, 3, 1], [12, 3, 2], [12, 4, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  𝒜.mpr                    ⟨X209.down, 𝒜.mpr                    ⟨X210.down, 𝒜.mpr                    ⟨X211.down, 𝒜.mpr                    ⟨X212.down, 𝒜.mpr                    ⟨X213.down, 𝒜.mpr                    ⟨X214.down, 𝒜.mpr                    ⟨X215.down, 𝒜.mpr                    ⟨X216.down, 𝒜.mpr                    ⟨X217.down, 𝒜.mpr                    ⟨X218.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (𝒩           1 4).flatMap (fun b1 => (𝒩           1 4).map (fun b2 => [12, b1, b2]))

private def cover12 : PLift ((allB12).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv12 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 12 b1 b2 < 2 * PF 12 b1 b2) (hs : PF 12 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 12 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 5 1 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 5 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 12 1 5 ≤ PF 12 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 5 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [12, b1, b2] ∈ allB12 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [12, b1, b2] ∈ liveL9 := by
    rw [← cover12.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC9 [12, b1, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[13, 1, 1], [13, 1, 2], [13, 1, 3], [13, 2, 1], [13, 2, 2], [13, 2, 3], [13, 3, 1], [13, 3, 2], [13, 4, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  𝒜.mpr                    ⟨X219.down, 𝒜.mpr                    ⟨X220.down, 𝒜.mpr                    ⟨X221.down, 𝒜.mpr                    ⟨X222.down, 𝒜.mpr                    ⟨X223.down, 𝒜.mpr                    ⟨X224.down, 𝒜.mpr                    ⟨X225.down, 𝒜.mpr                    ⟨X226.down, 𝒜.mpr                    ⟨X227.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (𝒩           1 4).flatMap (fun b1 => (𝒩           1 3).map (fun b2 => [13, b1, b2]))

private def cover13 : PLift ((allB13).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv13 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 13 b1 b2 < 2 * PF 13 b1 b2) (hs : PF 13 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 13 b1 b2 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 5 1 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 5 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 13 1 4 ≤ PF 13 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 4 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [13, b1, b2] ∈ allB13 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [13, b1, b2] ∈ liveL10 := by
    rw [← cover13.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC10 [13, b1, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[14, 1, 1], [14, 1, 2], [14, 1, 3], [14, 2, 1], [14, 2, 2], [14, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  𝒜.mpr                    ⟨X228.down, 𝒜.mpr                    ⟨X229.down, 𝒜.mpr                    ⟨X230.down, 𝒜.mpr                    ⟨X231.down, 𝒜.mpr                    ⟨X232.down, 𝒜.mpr                    ⟨X233.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (𝒩           1 3).flatMap (fun b1 => (𝒩           1 3).map (fun b2 => [14, b1, b2]))

private def cover14 : PLift ((allB14).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv14 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 14 b1 b2 < 2 * PF 14 b1 b2) (hs : PF 14 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 14 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 4 1 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 4 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 14 1 4 ≤ PF 14 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 4 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [14, b1, b2] ∈ allB14 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [14, b1, b2] ∈ liveL11 := by
    rw [← cover14.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC11 [14, b1, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[15, 1, 1], [15, 1, 2], [15, 1, 3], [15, 2, 1], [15, 2, 2], [15, 3, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  𝒜.mpr                    ⟨X234.down, 𝒜.mpr                    ⟨X235.down, 𝒜.mpr                    ⟨X236.down, 𝒜.mpr                    ⟨X237.down, 𝒜.mpr                    ⟨X238.down, 𝒜.mpr                    ⟨X239.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (𝒩           1 3).flatMap (fun b1 => (𝒩           1 3).map (fun b2 => [15, b1, b2]))

private def cover15 : PLift ((allB15).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv15 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 15 b1 b2 < 2 * PF 15 b1 b2) (hs : PF 15 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 15 b1 b2 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 4 1 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 4 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 1 4 ≤ PF 15 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 4 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [15, b1, b2] ∈ allB15 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [15, b1, b2] ∈ liveL12 := by
    rw [← cover15.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC12 [15, b1, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[16, 1, 1], [16, 1, 2], [16, 2, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  𝒜.mpr                    ⟨X240.down, 𝒜.mpr                    ⟨X241.down, 𝒜.mpr                    ⟨X242.down, fun _ h => nomatch h⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (𝒩           1 2).flatMap (fun b1 => (𝒩           1 2).map (fun b2 => [16, b1, b2]))

private def cover16 : PLift ((allB16).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv16 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 16 b1 b2 < 2 * PF 16 b1 b2) (hs : PF 16 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 16 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 3 1 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 3 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 16 1 3 ≤ PF 16 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 3 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [16, b1, b2] ∈ allB16 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [16, b1, b2] ∈ liveL13 := by
    rw [← cover16.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC13 [16, b1, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[17, 1, 1], [17, 1, 2], [17, 2, 1]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  𝒜.mpr                    ⟨X243.down, 𝒜.mpr                    ⟨X244.down, 𝒜.mpr                    ⟨X245.down, fun _ h => nomatch h⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (𝒩           1 2).flatMap (fun b1 => (𝒩           1 2).map (fun b2 => [17, b1, b2]))

private def cover17 : PLift ((allB17).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv17 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 17 b1 b2 < 2 * PF 17 b1 b2) (hs : PF 17 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 17 b1 b2 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 3 1 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 3 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 1 3 ≤ PF 17 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 3 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [17, b1, b2] ∈ allB17 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [17, b1, b2] ∈ liveL14 := by
    rw [← cover17.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC14 [17, b1, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[18, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  𝒜.mpr                    ⟨X246.down, fun _ h => nomatch h⟩

private def allB18 : List (List ℕ) :=
  (𝒩           1 1).flatMap (fun b1 => (𝒩           1 1).map (fun b2 => [18, b1, b2]))

private def cover18 : PLift ((allB18).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv18 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 18 b1 b2 < 2 * PF 18 b1 b2) (hs : PF 18 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 18 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 2 1 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 2 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 18 1 2 ≤ PF 18 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 2 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [18, b1, b2] ∈ allB18 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [18, b1, b2] ∈ liveL15 := by
    rw [← cover18.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC15 [18, b1, b2] hlv

private def liveL16 : List (List ℕ) :=
  [[19, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  𝒜.mpr                    ⟨X247.down, fun _ h => nomatch h⟩

private def allB19 : List (List ℕ) :=
  (𝒩           1 1).flatMap (fun b1 => (𝒩           1 1).map (fun b2 => [19, b1, b2]))

private def cover19 : PLift ((allB19).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv19 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hna : SF 19 b1 b2 < 2 * PF 19 b1 b2) (hs : PF 19 b1 b2 * 2118331215 < 10 ^ 21) : boxOK 19 b1 b2 = true := by
  have u1 : b1 ≤ 1 := by
    by_contra hc
    have k1 : PF 19 2 1 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 2 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 19 1 2 ≤ PF 19 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 2 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  have hm : [19, b1, b2] ∈ allB19 := 𝒬.mpr                ⟨b1, 𝒥.mpr                 ⟨hb1, by omega⟩, 𝒳.mpr            ⟨b2, 𝒥.mpr                 ⟨hb2, by omega⟩, rfl⟩⟩
  have hlv : [19, b1, b2] ∈ liveL16 := by
    rw [← cover19.down]
    refine 𝒪.mpr               ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒶.mpr          hna), 𝒱             , 𝒯            ]
  exact LC16 [19, b1, b2] hlv

private lemma box_all {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hs : PF b0 b1 b2 * 2118331215 < 10 ^ 21) : boxOK b0 b1 b2 = true := by
  have u0 : b0 ≤ 19 := by
    by_contra hc
    have k1 : PF 20 1 1 ≤ PF b0 b1 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 1 * 2118331215 := by norm_num [PF]
    have k3 := 𝒞                    2118331215 k1
    omega
  rcases 𝓚            (SF b0 b1 b2) (2 * PF b0 b1 b2) with hna | hab
  · interval_cases b0
    · exact boxv3 hb1 hb2 hna hs
    · exact boxv4 hb1 hb2 hna hs
    · exact boxv5 hb1 hb2 hna hs
    · exact boxv6 hb1 hb2 hna hs
    · exact boxv7 hb1 hb2 hna hs
    · exact boxv8 hb1 hb2 hna hs
    · exact boxv9 hb1 hb2 hna hs
    · exact boxv10 hb1 hb2 hna hs
    · exact boxv11 hb1 hb2 hna hs
    · exact boxv12 hb1 hb2 hna hs
    · exact boxv13 hb1 hb2 hna hs
    · exact boxv14 hb1 hb2 hna hs
    · exact boxv15 hb1 hb2 hna hs
    · exact boxv16 hb1 hb2 hna hs
    · exact boxv17 hb1 hb2 hna hs
    · exact boxv18 hb1 hb2 hna hs
    · exact boxv19 hb1 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, 𝓘           , 𝔗           ]

private lemma qs_dec {b0 b1 b2 q e : ℕ} (h : qsOK b0 b1 b2 = true) (hq : q.Prime) (hlo : 31 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 3861 ≤ PF b0 b1 b2) : caseOK b0 b1 b2 q e = true := by
  have k0 : q ≤ q ^ e := 𝒵               he.ne' q
  have hqhi : q ≤ 793 := by
    by_contra hc
    have k1 : 794 * RQ 794 ≤ q * RQ q := 𝒦              (by omega) (RQ_mono (by omega))
    have k3 : 3861 * (q * RQ q) ≤ PF b0 b1 b2 * q ^ e * RQ q := by
      calc 3861 * (q * RQ q) = 3861 * q * RQ q := by ring
        _ ≤ PF b0 b1 b2 * q ^ e * RQ q := 𝒞                    _ (𝒦              hP k0)
    have k4 : 10 ^ 21 ≤ 3861 * (794 * RQ 794) := by norm_num [RQ]
    have k5 := 𝒢                   3861 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 31 ^ 7 ≤ q ^ e := (𝒿                   hlo _).trans (𝓃                    (by omega) (by omega))
    have k2 : 3861 * 31 ^ 7 * RQ 31 ≤ PF b0 b1 b2 * q ^ e * RQ q :=
      𝒦              (𝒦              hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 3861 * 31 ^ 7 * RQ 31 := by norm_num [RQ]
    omega
  have hmem : q ∈ 𝒩           31 382 2 := 𝔎.mpr               ⟨(q - 31) / 2, by omega, by omega⟩
  have h1 := 𝒾.mp                h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, 𝓖            ] at h1
  exact 𝒾.mp                h1 e (𝒥.mpr                 ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 q e : ℕ} (h : caseOK b0 b1 b2 q e = true) (hs : PF b0 b1 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b1 b2 q = false) :
    SF b0 b1 b2 * sigmaPE q e * tN (q + 2) 4 ≤ 2 * (PF b0 b1 b2 * q ^ e) * tD (q + 2) 4 ∨ (7 * q + 291 ≤ PF b0 b1 b2 ∧ (
    (33 ≤ Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 * sigmaPE q e) (2 * (PF b0 b1 b2 * q ^ e))) = true) ∨
    gBB 4 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 * q ^ e)) (SF b0 b1 b2 * sigmaPE q e) (PF b0 b1 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [𝓯            , 𝓖            , 𝒷              , 𝒰               , decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 : ℕ} (h : boxOK b0 b1 b2 = true) (hs : PF b0 b1 b2 * 2118331215 < 10 ^ 21) :
    2 * PF b0 b1 b2 ≤ SF b0 b1 b2 ∨ (baseOK (PF b0 b1 b2) (SF b0 b1 b2) [(3, b0), (11, b1), (13, b2)] = true ∧ qsOK b0 b1 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [𝓯            , 𝓖            , 𝒷              , 𝒰               , decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 q1 q2 q3 q4 q5 q6 f1 f2 f3 f4 f5 f6 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime) (hp6 : q6.Prime)
    (l1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5) (hc6 : q5 + 2 ≤ q6)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5) (hf6 : 0 < f6)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b1 b2 q1 = false)
    (hlt : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 < 10 ^ 21) (hw : (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6).properDivisors, d.Deficient) : False := by
  have k1 := 𝒵               hf1.ne' q1
  have z1 := hp1.pos
  have k2 := 𝒵               hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 33 ≤ q2 := by omega
  have k3 := 𝒵               hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 35 ≤ q3 := by omega
  have k4 := 𝒵               hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 37 ≤ q4 := by omega
  have k5 := 𝒵               hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 39 ≤ q5 := by omega
  have k6 := 𝒵               hf6.ne' q6
  have z6 := hp6.pos
  have l6 : 41 ≤ q6 := by omega
  have hP := P0_le hb0 hb1 hb2
  have hPd := P0_dvd hb0 hb1 hb2
  have hPpos : 0 < PF b0 b1 b2 := by omega
  have s0 : PF b0 b1 b2 * 2118331215 < 10 ^ 21 := by
    calc PF b0 b1 b2 * 2118331215 = PF b0 b1 b2 * (31 * 33 * 35 * 37 * 39 * 41) := by norm_num
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              (𝒦              (𝒦              (𝒦              ((show 31 ≤ q1 ^ f1 by omega)) (show 33 ≤ q2 ^ f2 by omega)) (show 35 ≤ q3 ^ f3 by omega)) (show 37 ≤ q4 ^ f4 by omega)) (show 39 ≤ q5 ^ f5 by omega)) (show 41 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) * (q1 + 10)) := by rfl
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              (𝒦              (𝒦              ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega)) (show q1 + 10 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b1 b2 * q1 ^ 6 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ 6 = PF b0 b1 b2 * (q1 * q1 * q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b1 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              (𝒦              (𝒦              (𝒦              ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega)) (show q1 ≤ q5 ^ f5 by omega)) (show q1 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ 5 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ 5 = PF b0 b1 b2 * q1 ^ f1 * (q2 * q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              (𝒦              (𝒦              ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega)) (show q2 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 4 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              (𝒦              ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega)) (show q3 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 3 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              (𝒦              ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega)) (show q4 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have sz4 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ 2 = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 * q5) := by ring
      _ ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * (q5 ^ f5 * q6 ^ f6) := 𝒢                   _ (𝒦              ((show q5 ≤ q5 ^ f5 by omega)) (show q5 ≤ q6 ^ f6 by omega))
      _ = PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 3861 * 31 ≤ PF b0 b1 b2 * q1 ^ f1 := 𝒦              hP (show 31 ≤ q1 ^ f1 by omega)
  have M2 : 3861 * 31 * 33 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := 𝒦              M1 (show 33 ≤ q2 ^ f2 by omega)
  have M3 : 3861 * 31 * 33 * 35 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := 𝒦              M2 (show 35 ≤ q3 ^ f3 by omega)
  have M4 : 3861 * 31 * 33 * 35 * 37 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := 𝒦              M3 (show 37 ≤ q4 ^ f4 by omega)
  have M5 : 3861 * 31 * 33 * 35 * 37 * 39 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒦              M4 (show 39 ≤ q5 ^ f5 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have nd6 : ¬ q6 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega))
  have hApos : 0 < PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := 𝒲           (𝒲           (𝒲           (𝒲           (𝒲           (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)) (pow_pos z5 _)
  have hlt2 : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * 2 ≤ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := 𝒢                   _ (by omega)
  have hPA : PF b0 b1 b2 ∣ PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := 𝓆             hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b1 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d = SF b0 b1 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 4 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (𝒲           hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact 𝓭                _ _
    have g2 : Nat.gcd (SF b0 b1 b2 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 * q1 ^ f1) := 𝓩                 _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1529) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3989) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 19340) sz3 M3 (by norm_num) (by norm_num)) f4
    have c4 := carry (e := f5) hp5 nd5 c3.1 c3.2
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 442158) sz4 M4 (by norm_num) (by norm_num)) f5
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) _) G5.1 G5.2 hp6 nd6 (by omega) hf6 c4.1 c4.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 1529) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 3989) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 19340) sz3 M3 (by norm_num) (by norm_num)) f4
    have G5 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega)
      (size_ok (QB := 442158) sz4 M4 (by norm_num) (by norm_num)) f5
    rw [← hσ1] at hbb
    have ht : tailC 4 (q1 + 2) (PF b0 b1 b2 * q1 ^ f1) (PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, hp5, hc5, nd5, hf5, q6, f6, rfl, hp6, hc6, nd6, hf6, G5.1, G5.2⟩
    have hNle : PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 4 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (𝒸                       _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S210A140

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨-, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [𝓮              ] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S210A140.covB b0 b1 b2 q1 = true
  · simp [Erdos470S210A140.covB] at hcv
  · have hcv' : Erdos470S210A140.covB b0 b1 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | ⟨y7, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [𝓮              , 𝔒             ] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, hc6, -, hp6, -, hf6, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S210A140.PF b0 b1 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S210A140.PF, 𝔓               , 𝔉              , 𝔑            , 𝔐           ,
        𝔇             , 𝔅            ]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S210A140.mainC hb0 hb1 hb2 hp1 hp2 hp3 hp4 hp5 hp6 hc1 hc2 hc3 hc4 hc5 hc6 hf1 hf2 hf3 hf4 hf5 hf6 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
