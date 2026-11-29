import OMAStatements.S_mo_95849

namespace ComponentDistribution

open Finset Polynomial SimpleGraph OMA.S_mo_95849

private theorem constant_on_walk {V A : Type*} {G : SimpleGraph V} (f : V → A)
    (hedge : ∀ {u v}, G.Adj u v → f u = f v) {u v} (p : G.Walk u v) :
    f u = f v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hedge h).trans ih

private theorem constant_on_edge {n t : ℕ} {E : Finset (Sym2 (Fin n))}
    {f : Fin n → Fin t} (h : E ⊆ monochromatic f) {u v}
    (h' : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj u v) : f u = f v := by
  have hm := (Finset.mem_filter.mp (h ((SimpleGraph.fromEdgeSet_adj _).mp h').1)).2
  simpa using hm

/-- A colouring is monochromatic on every edge exactly when it descends
to a unique function on the connected components. -/
private def colouringEquiv {n t : ℕ} {E : Finset (Sym2 (Fin n))}
    (hE : E ⊆ pairs n) :
    {f : Fin n → Fin t // E ⊆ monochromatic f} ≃
      ((SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).ConnectedComponent → Fin t) where
  toFun f := ConnectedComponent.lift f.val fun _ _ p _ =>
    constant_on_walk f.val (constant_on_edge f.prop) p
  invFun g := ⟨fun v => g ((SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).connectedComponentMk v), by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro he
      refine Finset.mem_filter.mpr ⟨hE he, ?_⟩
      by_cases huv : u = v
      · subst v; simp
      · have ha : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Adj u v :=
          (SimpleGraph.fromEdgeSet_adj _).mpr ⟨he, huv⟩
        simpa using congrArg g (ConnectedComponent.connectedComponentMk_eq_of_adj ha)⟩
  left_inv _ := by apply Subtype.ext; rfl
  right_inv _ := by
    funext c
    induction c using ConnectedComponent.ind with
    | h v => rfl

private theorem fixed_graph {n t : ℕ} {E : Finset (Sym2 (Fin n))} (hE : E ⊆ pairs n) :
    (Finset.univ.filter (fun f : Fin n → Fin t => E ⊆ monochromatic f)).card =
      t ^ components E := by
  classical
  have h := Nat.card_congr (colouringEquiv (t := t) hE)
  rw [Nat.card_fun, Nat.card_fin] at h
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h

private theorem fixed_colouring {n t : ℕ} (f : Fin n → Fin t) (m : ℕ) :
    ((samples n m).filter (fun E => E ⊆ monochromatic f)).card =
      (monochromatic f).card.choose m := by
  have h : (samples n m).filter (fun E => E ⊆ monochromatic f) =
      (monochromatic f).powersetCard m := by
    ext E
    simp only [mem_filter, samples, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
      ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
  rw [h, card_powersetCard]

/-- Double counting of pairs consisting of an edge set and a colouring
constant on its edges. -/
private theorem double_count (n m t : ℕ) :
    ∑ E ∈ samples n m, t ^ components E = colourTotal n m t := by
  classical
  calc
    _ = ∑ E ∈ samples n m, ∑ f : Fin n → Fin t, if E ⊆ monochromatic f then 1 else 0 := by
      apply sum_congr rfl
      intro E hE
      rw [← fixed_graph (t := t) (mem_powersetCard.mp hE).1, card_filter]
    _ = ∑ f : Fin n → Fin t, ∑ E ∈ samples n m, if E ⊆ monochromatic f then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro f _
      rw [← card_filter, fixed_colouring]

private theorem components_le {n : ℕ} (E : Finset (Sym2 (Fin n))) : components E ≤ n := by
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have hs : Function.Surjective G.connectedComponentMk := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩
  simpa [components, G] using Nat.card_le_card_of_surjective _ hs

private noncomputable def graphPolynomial (n m : ℕ) : Polynomial ℚ :=
  ∑ E ∈ samples n m, X ^ components E

private theorem degree_graphPolynomial (n m : ℕ) :
    (graphPolynomial n m).degree ≤ n := by
  apply (Polynomial.degree_sum_le _ _).trans
  apply Finset.sup_le
  intro E _
  simpa using (components_le E)

private theorem interpolate_graphs (n m : ℕ) : graphPolynomial n m = distribution n m := by
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact Nat.cast_injective.injOn
  · rw [card_range]
    exact (degree_graphPolynomial n m).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  · intro t _
    simpa [graphPolynomial, Polynomial.eval_finsetSum] using
      congrArg (fun a : ℕ => (a : ℚ)) (double_count n m t)

private theorem graph_coeff (n m c : ℕ) :
    (graphPolynomial n m).coeff c =
      (((samples n m).filter (fun E => components E = c)).card : ℚ) := by
  classical
  rw [graphPolynomial, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro E _
  by_cases h : components E = c <;> simp [Polynomial.coeff_X_pow, h, Ne.symm]

end ComponentDistribution

open OMA.S_mo_95849 ComponentDistribution in
theorem OMA.solution : type_of% @OMA.S_mo_95849.main := by
  intro n m c _
  rw [← interpolate_graphs, graph_coeff]
  have hp : (pairs n).card = n.choose 2 := by
    simpa [pairs] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  simp [componentProbability, samples, hp]
