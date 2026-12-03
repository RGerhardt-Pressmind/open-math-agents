import Mathlib

/-!
# A winning criterion for the rational Banach series game

MathOverflow 509826 asks, among other things, for notable sufficient conditions
for either player to win. A player can force the series to sum into every member
of a countable family of sets, provided each member contains a punctured right
neighborhood of every positive rational.

A round below is one move by the player following the strategy followed by the
opponent's reply. The rational sum before the round is s and the opponent's
last move is the strict upper bound on the next move. This also covers player
II's first turn. Player I can start with 1 and use the same strategy on their
second and subsequent turns. Convergence of the pair-end sums is convergence
of the full positive series, since each intervening sum lies between them.
-/

namespace OMA.S_mo_509826

open Filter

/-- After any nonempty legal prefix, the player to move can force a convergent
sum in the target. A strategy may use the round, the accumulated sum and the
last opposing move. These positional strategies are sufficient here. -/
def CanForce (A : Set ℝ) : Prop :=
  ∃ play : ℕ → ℚ → ℚ → ℚ,
    (∀ n s p, 0 < s → 0 < p → 0 < play n s p ∧ play n s p < p) ∧
    ∀ (s a b p : ℕ → ℚ), 0 < s 0 → 0 < p 0 →
      (∀ n, a n = play n (s n) (p n)) →
      (∀ n, 0 < b n ∧ b n < a n) →
      (∀ n, s (n+1) = s n + a n + b n) →
      (∀ n, p (n+1) = b n) →
      ∃ L ∈ A, Tendsto (fun n => (s n : ℝ)) atTop (nhds L)

theorem main : ∀ (U : ℕ → Set ℝ),
    (∀ n (q : ℚ), 0 < q → ∃ d : ℚ, 0 < d ∧ Set.Ioo (q : ℝ) ((q+d : ℚ) : ℝ) ⊆ U n) →
    CanForce (⋂ n, U n) := by
  sorry

end OMA.S_mo_509826
