import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1
-- Credit: @Ciphore
-- H1 := ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →     a ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p a n hp hn hdvd
  have hs : Finset.Icc 1 a ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hd : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hj.2) hdvd
    have hq : 2 ≤ p ^ j := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hl : p ^ j ≤ n + 1 := Nat.le_of_dvd (by omega) hd
    obtain ⟨c, hc⟩ := hd
    have hm : n % p ^ j = p ^ j - 1 := by
      rcases c with _ | d
      · simp at hc
      · rw [Nat.mul_succ] at hc
        have e : n = p ^ j * d + (p ^ j - 1) := by omega
        rw [e, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj.1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, ?_⟩
    rw [hm]
    omega
  calc a = (Finset.Icc 1 a).card := by simp
    _ ≤ _ := Finset.card_le_card hs

