import OMAStatements.S_mo_270358

namespace OMA.MO270358

open OMA.S_mo_270358 Set MeasureTheory

private theorem literal_iff {w p : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (hwp : w ≤ p) :
    (∃ f : ℝ → Prop, literalPulse w p f) ↔ w = p := by
  constructor
  · rintro ⟨f, hper, h⟩
    have hzero : f 0 := (h 0 ⟨le_rfl, hp.le⟩).2 ⟨le_rfl, hw⟩
    have hcopy : f p = f 0 := by simpa using hper 0
    have := ((h p ⟨hp.le, le_rfl⟩).1 (hcopy ▸ hzero)).2
    exact le_antisymm hwp this
  · rintro rfl
    exact ⟨fun _ => True, fun _ => rfl, fun _ hx => ⟨fun _ => hx, fun _ => trivial⟩⟩

private theorem full_pulse (p x : ℝ) (hp : 0 < p) : pulse p p x := by
  refine ⟨⌊x / p⌋, (le_div_iff₀ hp).1 (Int.floor_le _), ?_⟩
  have h := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (x / p))
  linarith

private theorem window_bounds {w p R : ℝ} (hp : 0 < p) {u : Window}
    (hu : u ∈ windows w p R) : 0 ≤ u.left ∧ u.right ≤ R := by
  by_cases hw : w = p
  · simp [windows, hw] at hu
    subst u
    exact ⟨le_rfl, le_rfl⟩
  · simp only [windows, if_neg hw, List.mem_map] at hu
    obtain ⟨i, _, rfl⟩ := hu
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hp.le, min_le_left _ _⟩

private theorem in_single_window {w p R x y : ℝ} (hp : 0 < p) (hw : 0 ≤ w)
    (hwp : w ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    (∀ z ∈ Icc x y, pulse w p z) ↔
      ∃ u ∈ windows w p R, u.left ≤ x ∧ y ≤ u.right := by
  by_cases hfull : w = p
  · subst w
    constructor
    · intro _
      exact ⟨⟨0, R⟩, by simp [windows], hx, hy⟩
    · intro _ z _
      exact full_pulse p z hp
  · have hwlt : w < p := lt_of_le_of_ne hwp hfull
    constructor
    · intro allOn
      obtain ⟨j, hjx, hxj⟩ := allOn x ⟨le_rfl, hxy⟩
      have hj : 0 ≤ j := by
        by_contra hn
        have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        have := mul_le_mul_of_nonneg_right hj' hp.le
        linarith
      have hyy : y ≤ (j : ℝ) * p + w := by
        by_contra hh
        let z := ((j : ℝ) * p + w + min y (((j : ℝ) + 1) * p)) / 2
        have low : (j : ℝ) * p + w < min y (((j : ℝ) + 1) * p) := by
          apply lt_min
          · linarith
          · nlinarith
        have lower : (j : ℝ) * p + w < z := by dsimp [z]; linarith
        have upper : z < min y (((j : ℝ) + 1) * p) := by dsimp [z]; linarith
        obtain ⟨i, hzi, hiz⟩ := allOn z
          ⟨le_trans hxj lower.le, (lt_of_lt_of_le upper (min_le_left _ _)).le⟩
        by_cases hij : i ≤ j
        · have := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ j by exact_mod_cast hij) hp.le
          linarith
        · have hi : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
          have := mul_le_mul_of_nonneg_right hi hp.le
          linarith [lt_of_lt_of_le upper (min_le_right _ _)]
      let i := j.toNat
      have hij : (i : ℝ) = (j : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hj)
      have hi : i ≤ ⌊R / p⌋₊ :=
        Nat.le_floor ((le_div_iff₀ hp).2 (by rw [hij]; linarith))
      refine ⟨⟨(i : ℝ) * p, min R ((i : ℝ) * p + w)⟩, ?_, ?_, ?_⟩
      · simp only [windows, if_neg hfull, List.mem_map]
        exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
      · simpa [hij] using hjx
      · exact le_min hy (by simpa [hij] using hyy)
    · rintro ⟨u, hu, hl, hr⟩ z hz
      simp only [windows, if_neg hfull, List.mem_map] at hu
      obtain ⟨i, _, rfl⟩ := hu
      exact ⟨(i : ℤ), by simpa using hl.trans hz.1,
        by simpa using hz.2.trans (hr.trans (min_le_right _ _))⟩

private def asSet (u : Window) := Icc u.left u.right

private def covered : List Window → Set ℝ
  | [] => ∅
  | u :: rest => asSet u ∪ covered rest

private theorem mem_covered {l : List Window} {r : ℝ} :
    r ∈ covered l ↔ ∃ u ∈ l, r ∈ asSet u := by
  induction l with
  | nil => simp [covered]
  | cons u rest ih => simp [covered, ih, Set.mem_union, or_and_right, exists_or]

private theorem measurable_covered (l : List Window) : MeasurableSet (covered l) := by
  induction l with
  | nil => exact MeasurableSet.empty
  | cons u rest ih => exact measurableSet_Icc.union ih

private theorem meet_asSet (u v : Window) : asSet (meet u v) = asSet u ∩ asSet v := by
  exact Set.Icc_inter_Icc.symm

private theorem volume_covered (l : List Window) (c : Window) :
    volume.real (asSet c ∩ covered l) = unionLength l c := by
  induction l generalizing c with
  | nil => simp [covered, unionLength]
  | cons u rest ih =>
    let v := meet c u
    have hv : asSet v = asSet c ∩ asSet u := meet_asSet _ _
    have hcap : asSet v ∩ (asSet c ∩ covered rest) = asSet v ∩ covered rest := by
      rw [hv]
      ext
      simp only [mem_inter_iff]
      tauto
    have identity := measureReal_union_add_inter (μ := (volume : Measure ℝ))
      (s := asSet v) (t := asSet c ∩ covered rest)
      (measurableSet_Icc.inter (measurable_covered rest))
      (measure_Icc_lt_top.ne)
      (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)
    rw [hcap, ih, ih, show volume.real (asSet v) = max (v.right - v.left) 0 from
      Real.volume_real_Icc] at identity
    change volume.real (asSet c ∩ (asSet u ∪ covered rest)) =
      max (v.right - v.left) 0 + unionLength rest c - unionLength rest v
    rw [inter_union_distrib_left, ← hv]
    linarith

private noncomputable def candidates (k a b T S : ℝ) : List Window :=
  (windows a T (2 * T)).flatMap fun u => (windows b S T).map fun v =>
    phases (max k 0) u v

private theorem phase_iff {K r : ℝ} {u v : Window} :
    r ∈ asSet (phases K u v) ↔
    u.left + K ≤ u.right ∧ v.left + K ≤ v.right ∧
      u.left - v.right + K ≤ r ∧ r ≤ u.right - v.left - K := by
  by_cases h : u.left + K ≤ u.right ∧ v.left + K ≤ v.right
  · simp [asSet, phases, h, mem_Icc]
  · constructor
    · intro hr
      change r ∈ Icc (phases K u v).left (phases K u v).right at hr
      simp only [phases, h, if_false, mem_Icc] at hr
      linarith [hr.1, hr.2]
    · rintro ⟨h₁, h₂, _⟩
      exact (h ⟨h₁,h₂⟩).elim

private theorem favourable_eq {k a b T S : ℝ}
    (hT : 0 < T) (hS : 0 < S) (ha : 0 ≤ a) (haT : a ≤ T) (hb : 0 ≤ b) (hbS : b ≤ S) :
    favourable k a b T S = asSet ⟨0,T⟩ ∩ covered (candidates k a b T S) := by
  ext r
  constructor
  · rintro ⟨hr, x, y, hx, hxy, hy, hk, both⟩
    refine ⟨hr, mem_covered.mpr ?_⟩
    obtain ⟨u, hu, hux, hyu⟩ := (in_single_window hT ha haT
      (show 0 ≤ x+r by linarith [hr.1]) (show x+r ≤ y+r by linarith)
      (show y+r ≤ 2*T by linarith [hr.2])).1 (by
        intro z hz
        have hxr : z-r ∈ Icc x y := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        simpa using (both (z-r) hxr).1)
    obtain ⟨v, hv, hvx, hyv⟩ := (in_single_window hS hb hbS hx hxy hy).1
      (fun z hz => (both z hz).2)
    refine ⟨phases (max k 0) u v, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩,
      phase_iff.mpr ?_⟩
    have hK : max k 0 ≤ y-x := max_le hk (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hr, hranges⟩
    obtain ⟨w, hw, hphase⟩ := mem_covered.mp hranges
    obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwu
    obtain ⟨hU,hV,hleft,hright⟩ := phase_iff.mp hphase
    let x := max v.left (u.left-r)
    let y := x + max k 0
    have hx0 : 0 ≤ x := (window_bounds hS hv).1.trans (le_max_left _ _)
    have hxy : x ≤ y := by dsimp [y]; linarith [le_max_right k 0]
    have yv : y ≤ v.right := by
      dsimp [y, x]
      exact (le_sub_iff_add_le).mp (max_le (by linarith) (by linarith))
    have yu : y + r ≤ u.right := by
      have h : x ≤ u.right - r - max k 0 := max_le (by linarith) (by linarith)
      dsimp [y]
      linarith
    have hyT := yv.trans (window_bounds hS hv).2
    have leftU : u.left ≤ x+r := by dsimp [x]; linarith [le_max_right v.left (u.left-r)]
    have allU := (in_single_window hT ha haT (show 0 ≤ x+r by linarith [hr.1])
      (show x+r ≤ y+r by linarith) (show y+r ≤ 2*T by linarith [hr.2])).2
      ⟨u,hu,leftU,yu⟩
    have allV := (in_single_window hS hb hbS hx0 hxy hyT).2
      ⟨v,hv,le_max_left _ _,yv⟩
    exact ⟨hr, x, y, hx0, hxy, hyT, by dsimp [y]; linarith [le_max_left k 0],
      fun z hz => ⟨allU (z+r) ⟨by linarith [hz.1], by linarith [hz.2]⟩, allV z hz⟩⟩

theorem answer (k a b T S : ℝ) (hT : 0 < T) (hS : 0 < S)
    (ha : 0 ≤ a) (haT : a ≤ T) (hb : 0 ≤ b) (hbS : b ≤ S) :
    volume.real (favourable k a b T S) / T = overlapProbability k a b T S ∧
    ((∃ f : ℝ → Prop, literalPulse a T f) ↔ a = T) ∧
    ((∃ f : ℝ → Prop, literalPulse b S f) ↔ b = S) := by
  refine ⟨?_, literal_iff hT ha haT, literal_iff hS hb hbS⟩
  rw [favourable_eq hT hS ha haT hb hbS, volume_covered]
  rfl

end OMA.MO270358

theorem OMA.solution : type_of% @OMA.S_mo_270358.main := OMA.MO270358.answer
