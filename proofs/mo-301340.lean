import OMAStatements.S_mo_301340

/-!
The uniform-draw probabilities increase to a bounded limit. The first-step
equation for this limit cancels its idle-pair term. Every positive-weight
reaction consumes three units of the integer potential used below. The
remaining recurrence therefore unfolds completely after at most `2 * n`
reactions from the specified initial state.
-/

namespace OMA.MO301340

open OMA.S_mo_301340 Filter
open scoped Topology

private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ, ih]
    simp
    ring

private theorem active_le_pairs (s : State) : active s ≤ pairs s := by
  simp [active, Fin.sum_univ_succ, weight, pairs, choose_two_add]
  ring_nf
  omega

private theorem pairs_pos {s : State} (ha : active s ≠ 0) : 0 < (pairs s : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (active_le_pairs s)

private theorem draw_mono {f g : State → ℝ} (h : ∀ x, f x ≤ g x) (s : State) :
    oneDraw f s ≤ oneDraw g s := by
  unfold oneDraw
  split
  · exact h s
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact add_le_add (mul_le_mul_of_nonneg_left (h s) (Nat.cast_nonneg _))
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))

private theorem draw_zero (s : State) : oneDraw (fun _ => 0) s = 0 := by
  simp [oneDraw]

private theorem draw_one (s : State) : oneDraw (fun _ => 1) s = 1 := by
  unfold oneDraw
  split
  · rfl
  · rename_i ha
    have hw : ∑ j, (weight s j : ℝ) = (active s : ℝ) := by simp [active]
    simp only [mul_one, hw, Nat.cast_sub (active_le_pairs s)]
    rw [sub_add_cancel, div_self (pairs_pos ha).ne']

private theorem bounds (n : ℕ) : ∀ t s, 0 ≤ afterDraws n t s ∧ afterDraws n t s ≤ 1 := by
  intro t
  induction t with
  | zero =>
    intro s
    simp only [afterDraws, success]
    split <;> norm_num
  | succ t ih =>
    intro s
    exact ⟨(draw_zero s) ▸ draw_mono (fun x => (ih x).1) s,
      (draw_one s) ▸ draw_mono (fun x => (ih x).2) s⟩

private theorem active_target (n : ℕ) : active (target n) = 0 := by
  simp [active, Fin.sum_univ_succ, weight, target]

private theorem increasing (n : ℕ) : ∀ t s, afterDraws n t s ≤ afterDraws n (t + 1) s := by
  intro t
  induction t with
  | zero =>
    intro s
    by_cases hs : s = target n
    · subst s
      simp [afterDraws, oneDraw, active_target]
    · rw [show afterDraws n 0 s = 0 by simp [afterDraws, success, hs]]
      exact (bounds n 1 s).1
  | succ t ih =>
    intro s
    exact draw_mono ih s

private noncomputable def eventual (n : ℕ) (s : State) : ℝ := ⨆ t, afterDraws n t s

private theorem converges (n : ℕ) (s : State) :
    Tendsto (fun t => afterDraws n t s) atTop (𝓝 (eventual n s)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => increasing n t s)
  exact ⟨1, fun _ ⟨t, ht⟩ => ht ▸ (bounds n t s).2⟩

private theorem draw_tendsto (n : ℕ) (s : State) :
    Tendsto (fun t => oneDraw (afterDraws n t) s) atTop (𝓝 (oneDraw (eventual n) s)) := by
  by_cases ha : active s = 0
  · simpa [oneDraw, ha] using converges n s
  · simp only [oneDraw, ha, if_false]
    apply Filter.Tendsto.div_const
    apply Filter.Tendsto.add
    · exact (converges n s).const_mul _
    · exact tendsto_finsetSum _ fun j _ => (converges n (react s j)).const_mul _

private theorem cancel_idle {n : ℕ} {s : State} (ha : active s ≠ 0) :
    eventual n s = (∑ j, (weight s j : ℝ) * eventual n (react s j)) / active s := by
  have fixed : eventual n s = oneDraw (eventual n) s :=
    tendsto_nhds_unique ((converges n s).comp (tendsto_add_atTop_nat 1)) (draw_tendsto n s)
  rw [oneDraw, if_neg ha, Nat.cast_sub (active_le_pairs s)] at fixed
  have relation := (eq_div_iff (pairs_pos ha).ne').mp fixed
  apply (eq_div_iff (by exact_mod_cast ha)).2
  linarith only [relation]

private theorem terminal {n : ℕ} {s : State} (ha : active s = 0) :
    eventual n s = (success n s : ℝ) := by
  have frozen (t : ℕ) : afterDraws n t s = success n s := by
    induction t with
    | zero => rfl
    | succ t ih => simpa [afterDraws, oneDraw, ha] using ih
  exact tendsto_nhds_unique (converges n s)
    (by simpa only [frozen] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (success n s : ℝ)) atTop (𝓝 _)))

/-- A successful pair formation and a successful triple formation each reduce this by three. -/
private def potential (s : State) : ℕ := 2 * (s.a + s.b + s.c) + s.ab + s.bc + s.ca

private theorem potential_drop (s : State) (j : Fin 6) (hj : weight s j ≠ 0) :
    potential (react s j) + 3 = potential s := by
  fin_cases j <;> simp [weight, react, potential] at * <;> omega

private theorem evaluate (n : ℕ) : ∀ t s, potential s ≤ 3 * t →
    eventual n s = ((reactionSum n t s : ℚ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have ha : active s = 0 := by
      by_contra hn
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ j, weight s j ≠ 0 from hn)
      have := potential_drop s j hj
      omega
    simpa [reactionSum] using terminal (n := n) ha
  | succ t ih =>
    intro s hs
    by_cases ha : active s = 0
    · simpa [reactionSum, ha] using terminal (n := n) ha
    · rw [cancel_idle ha, reactionSum, if_neg ha]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : weight s j = 0
      · simp [hj]
      · have hd := potential_drop s j hj
        have hb : potential (react s j) ≤ 3 * t := by omega
        simp [hj, ih (react s j) hb]

private theorem sum_paths (n : ℕ) : ∀ t s,
    (∑ w : Fin t → Fin 6, pathWeight n t s w) = reactionSum n t s := by
  intro t
  induction t with
  | zero =>
    intro s
    simp [pathWeight, reactionSum]
  | succ t ih =>
    intro s
    by_cases ha : active s = 0
    · simp [pathWeight, reactionSum, ha]
    · rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => Fin 6)).sum_comp (pathWeight n (t + 1) s),
        Fintype.sum_prod_type]
      change (∑ j, ∑ w : Fin t → Fin 6, pathWeight n (t + 1) s (Fin.cons j w)) = _
      simp only [pathWeight, ha, if_false, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum,
        ih, reactionSum]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : weight s j = 0
      · simp [hj]
      · simp [hj]
        ring

theorem answer (n : ℕ) :
    Tendsto (fun t => afterDraws n t (initial n)) atTop (𝓝 (conversionProbability n : ℝ)) ∧
    conversionProbability n = reactionSum n (2 * n) (initial n) := by
  have hp : conversionProbability n = reactionSum n (2 * n) (initial n) :=
    sum_paths n (2 * n) (initial n)
  refine ⟨?_, hp⟩
  have h : potential (initial n) ≤ 3 * (2 * n) := by simp [potential, initial]; omega
  simpa only [hp, evaluate n (2 * n) (initial n) h] using converges n (initial n)

/-- In the original example with two copies of each type the success probability is 17/21. -/
theorem two_of_each : conversionProbability 2 = 17 / 21 :=
  (answer 2).2.trans (by decide +kernel)

end OMA.MO301340

theorem OMA.solution : type_of% @OMA.S_mo_301340.main := OMA.MO301340.answer
