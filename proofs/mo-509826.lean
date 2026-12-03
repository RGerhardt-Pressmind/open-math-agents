import OMAStatements.S_mo_509826

open Filter Set OMA.S_mo_509826

/-- A rational response chosen on the controlled turns limits the remaining
sum to four times that response. Both moves in a round count towards the sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_509826.main := by
  intro U hU
  classical
  let width (n : ℕ) (s : ℚ) : ℚ :=
    if hs : 0 < s then (hU n s hs).choose else 1
  have hw (n : ℕ) (s : ℚ) (hs : 0 < s) :
      0 < width n s ∧ Ioo (s : ℝ) ((s + width n s : ℚ) : ℝ) ⊆ U n := by
    simpa [width, hs] using (hU n s hs).choose_spec
  let play (n : ℕ) (s p : ℚ) := min p (width n s) / 8
  have bounds (n : ℕ) (s p : ℚ) (hs : 0 < s) (hp : 0 < p) :
      0 < play n s p ∧ 8 * play n s p ≤ p ∧ 8 * play n s p ≤ width n s := by
    have hm := lt_min hp (hw n s hs).1
    dsimp [play]
    constructor
    · positivity
    · constructor <;> linarith [min_le_left p (width n s), min_le_right p (width n s)]
  refine ⟨play, ?_, ?_⟩
  · intro n s p hs hp
    obtain ⟨h,hh,-⟩ := bounds n s p hs hp
    exact ⟨h, by linarith⟩
  intro s a b p hs0 hp0 ha hb hs hp
  have hap (n : ℕ) : 0 < a n := lt_trans (hb n).1 (hb n).2
  have hspos (n : ℕ) : 0 < s n := by
    induction n with
    | zero => exact hs0
    | succ n ih => rw [hs]; positivity [hap n, (hb n).1]
  have hppos (n : ℕ) : 0 < p n := by
    cases n with
    | zero => exact hp0
    | succ n => rw [hp]; exact (hb n).1
  have haBound (n : ℕ) : 8 * a n ≤ p n ∧ 8 * a n ≤ width n (s n) := by
    rw [ha n]
    exact (bounds n _ _ (hspos n) (hppos n)).2
  have monoS : Monotone s := monotone_nat_of_le_succ (fun n => by
    rw [hs n]; linarith [hap n, (hb n).1])
  have antiUpper : Antitone (fun n => s n + 4 * a n) :=
    antitone_nat_of_succ_le (fun n => by
      have hh := (haBound (n+1)).1
      rw [hp n] at hh
      rw [hs n]
      linarith [(hb n).2, hap (n+1)])
  have cover (i j : ℕ) : s i ≤ s j + 4 * a j := by
    rcases le_total i j with hij | hji
    · linarith [monoS hij, hap j]
    · have h := antiUpper hji
      dsimp at h
      linarith [hap i]
  let S (n : ℕ) : ℝ := s n
  have hSm : Monotone S := fun i j h => by
    dsimp [S]
    exact_mod_cast monoS h
  have hbdd : BddAbove (range S) :=
    ⟨((s 0 + 4 * a 0 : ℚ) : ℝ), by
      rintro _ ⟨i,rfl⟩
      dsimp [S]
      exact_mod_cast cover i 0⟩
  refine ⟨⨆ i, S i, mem_iInter.mpr ?_, ?_⟩
  · intro j
    apply (hw j _ (hspos j)).2
    constructor
    · have hl : s j < s (j+1) := by rw [hs j]; linarith [hap j, (hb j).1]
      exact lt_of_lt_of_le (by dsimp [S]; exact_mod_cast hl : S j < S (j+1)) (le_ciSup hbdd (j+1))
    · have hsup : (⨆ i, S i) ≤ ((s j + 4 * a j : ℚ) : ℝ) := ciSup_le (fun i => by
        dsimp [S]
        exact_mod_cast cover i j)
      apply lt_of_le_of_lt hsup
      exact_mod_cast (show s j + 4 * a j < s j + width j (s j) by
        linarith [(haBound j).2, hap j])
  · exact tendsto_atTop_ciSup hSm hbdd
