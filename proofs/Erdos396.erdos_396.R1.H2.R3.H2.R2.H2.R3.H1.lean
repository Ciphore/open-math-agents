import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R3
-- Credit: @Ciphore
-- H1 := ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →     (∀ i ≤ k, padicValNat p (n - i) ≤ m) →     ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m

private lemma erdos396_large_prime_unique (p k n i j : ℕ)
    (hkp : k + 1 < p) (hkn : k < n) (hi : i ≤ k) (hj : j ≤ k)
    (hpi : p ∣ n - i) (hpj : p ∣ n - j) (hij : i < j) : False := by
  have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hpi hpj
  have he : (n - i) - (n - j) = j - i := by omega
  rw [he] at hd
  have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R3.H1 := by
  intro k n p m hp hkn hkp hbound
  by_cases hex : ∃ i0, i0 ≤ k ∧ p ∣ n - i0
  · obtain ⟨i0, hi0, hd0⟩ := hex
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.mpr (by omega))]
    · exact hbound i0 hi0
    · intro i hi hne
      have hik : i ≤ k := by
        have := Finset.mem_range.mp hi
        omega
      apply padicValNat.eq_zero_of_not_dvd
      intro hdi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact erdos396_large_prime_unique p k n i i0 hkp hkn hik hi0 hdi hd0 hlt
      · exact erdos396_large_prime_unique p k n i0 i hkp hkn hi0 hik hd0 hdi hgt
  · push_neg at hex
    have hz : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hik : i ≤ k := by
        have := Finset.mem_range.mp hi
        omega
      exact padicValNat.eq_zero_of_not_dvd (hex i hik)
    rw [hz]
    exact Nat.zero_le m

