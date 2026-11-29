import OMAStatements.S_oeis_a305314
import Mathlib

namespace OMA.P_oeis_a305314

lemma fib_skip_recurrence (n : ℕ) :
    Nat.fib (2 * n + 5) + Nat.fib (2 * n + 1) = 3 * Nat.fib (2 * n + 3) := by
  have h3 := Nat.fib_add_two (n := 2 * n + 1)
  have h4 := Nat.fib_add_two (n := 2 * n + 2)
  have h5 := Nat.fib_add_two (n := 2 * n + 3)
  rw [show 2 * n + 1 + 2 = 2 * n + 3 by omega] at h3
  rw [show 2 * n + 2 + 2 = 2 * n + 4 by omega] at h4
  rw [show 2 * n + 3 + 2 = 2 * n + 5 by omega] at h5
  rw [h5, h4, h3]
  ring

lemma markoff_eq (n : ℕ) :
    1 ^ 2 + Nat.fib (2 * n + 1) ^ 2 + Nat.fib (2 * n + 3) ^ 2 =
      3 * 1 * Nat.fib (2 * n + 1) * Nat.fib (2 * n + 3) := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
      have hstep := fib_skip_recurrence n
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
          show 2 * (n + 1) + 3 = 2 * n + 5 by omega]
      nlinarith [ih, hstep]

end OMA.P_oeis_a305314

theorem OMA.solution : type_of% @OMA.S_oeis_a305314.main := by
  intro n
  refine ⟨?_, ?_, OMA.P_oeis_a305314.markoff_eq n⟩
  · have hpos : 0 < Nat.fib (2 * n + 1) := by
      rw [Nat.fib_pos]
      omega
    omega
  · exact Nat.fib_mono (by omega)
