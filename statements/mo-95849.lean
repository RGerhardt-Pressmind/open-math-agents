import Mathlib

/-!
# Component probabilities in the uniform labelled random graph

Marina asks for the probability of exactly `c` connected components in a
uniform graph on `n` labelled vertices with `m` edges. Each edge set in the
sample space occurs once. The formula interpolates the number of choices of
`m` monochromatic pairs over all vertex colourings with 0 through `n` colours.
Source: https://mathoverflow.net/questions/95849/
-/

namespace OMA.S_mo_95849

open Finset Polynomial SimpleGraph

/-- All unordered pairs of distinct vertices of the complete graph. -/
def pairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset

/-- Uniform sample space of graphs with precisely `m` edges. -/
def samples (n m : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  (pairs n).powersetCard m

noncomputable def components {n : ℕ} (E : Finset (Sym2 (Fin n))) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).ConnectedComponent

/-- The event is counted directly in the uniform sample space. -/
noncomputable def componentProbability (n m c : ℕ) : ℚ := by
  classical
  exact ((((samples n m).filter fun E => components E = c).card : ℕ) : ℚ) /
    ((samples n m).card : ℚ)

/-- The admissible edges for a fixed colouring. -/
def monochromatic {n t : ℕ} (f : Fin n → Fin t) : Finset (Sym2 (Fin n)) :=
  (pairs n).filter fun e => (e.map f).IsDiag

/-- Graph-free evaluations used in the interpolation formula. -/
def colourTotal (n m t : ℕ) : ℕ :=
  ∑ f : Fin n → Fin t, (monochromatic f).card.choose m

noncomputable def distribution (n m : ℕ) : Polynomial ℚ :=
  Lagrange.interpolate (range (n + 1)) (fun t : ℕ => (t : ℚ))
    (fun t => (colourTotal n m t : ℚ))

theorem main : ∀ n m c : ℕ, m ≤ n.choose 2 →
    componentProbability n m c =
      (distribution n m).coeff c / ((n.choose 2).choose m : ℚ) := by
  sorry

end OMA.S_mo_95849
