import OMAStatements.S_mo_402670

-- Problem: Enumerating simultaneous (s,s+1)-core binary partitions.
-- Credit: @RGerhardt-Pressmind

namespace Binary402670
open OMA.S_mo_402670

def children (s i : ℕ) (P : Multiset ℕ) : List (Multiset ℕ) :=
  (List.range (room s (2 ^ i) P + 1)).map (fun m => Multiset.replicate m (2 ^ i) + P)

def levels (s : ℕ) : ℕ → List (Multiset ℕ)
  | 0 => [0]
  | i + 1 => (levels s i).flatMap (children s i)

def Below (i : ℕ) (P : Multiset ℕ) : Prop :=
  ∀ p ∈ P, ∃ j : ℕ, j < i ∧ p = 2 ^ j

end Binary402670

namespace Binary402670
open OMA.S_mo_402670

/-- The hooks in one column of a new group form an interval of consecutive lengths. -/
private theorem avoidPair_iff (h m s : ℕ) :
    (∀ t < m, h + t ≠ s ∧ h + t ≠ s + 1) ↔ (h ≤ s + 1 → m ≤ s - h) := by
  constructor
  · intro ha hsmall
    by_contra! hlong
    by_cases hle : h ≤ s
    · have bad := (ha (s-h) (by omega)).1
      omega
    · have bad := (ha 0 (by omega)).2
      omega
  · intro hbound t ht
    by_cases hsmall : h ≤ s + 1
    · have hlen := hbound hsmall
      omega
    · omega

private theorem le_fold_map_min {α : Type*} (L : List α) (f : α → ℕ) (m s : ℕ) :
    m ≤ (L.map f).foldr min s ↔ m ≤ s ∧ ∀ a ∈ L, m ≤ f a := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.foldr_cons, le_min_iff, ih, List.mem_cons]
    grind

private theorem le_room_iff (s p m : ℕ) (P : Multiset ℕ) :
    m ≤ room s p P ↔ m ≤ s ∧ ∀ j < p,
      hookBase P p (j+1) ≤ s+1 → m ≤ s - hookBase P p (j+1) := by
  rw [room, le_fold_map_min]
  simp only [List.mem_range]
  constructor
  · rintro ⟨h, H⟩
    refine ⟨h, fun j hj hb => ?_⟩
    simpa only [if_pos hb] using H j hj
  · rintro ⟨h, H⟩
    refine ⟨h, fun j hj => ?_⟩
    split
    next hb => exact H j hj hb
    next => exact h

private theorem hookBase_add_top (P : Multiset ℕ) (p m q c : ℕ) (hq : q ≤ p) :
    hookBase (Multiset.replicate m p + P) q c = hookBase P q c := by
  have hf : (Multiset.replicate m p).filter (fun a => c ≤ a ∧ a < q) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    obtain rfl := Multiset.eq_of_mem_replicate ha
    omega
  simp only [hookBase, Multiset.filter_add, hf, zero_add]

private theorem hookBase_last (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  have hf : P.filter (fun a => p ≤ a ∧ a < p) = 0 :=
    Multiset.filter_eq_nil.mpr fun a _ e => (not_lt_of_ge e.1) e.2
  simp [hookBase, hf]

private theorem core_split {s p m : ℕ} {P : Multiset ℕ} (hP : ∀ q ∈ P, q < p) :
    IsCore s (Multiset.replicate m p + P) ↔ IsCore s P ∧
      ∀ j < p, ∀ r < m, hookBase P p (j+1) + r ≠ s ∧ hookBase P p (j+1) + r ≠ s+1 := by
  have hn : p ∉ P := fun h => (lt_irrefl p) (hP p h)
  have hpc : P.count p = 0 := Multiset.count_eq_zero.mpr hn
  constructor
  · intro H
    constructor
    · intro q hq c hc hcq r hr
      have hg := H q (Multiset.mem_add.mpr (Or.inr hq)) c hc hcq r
        (by rw [Multiset.count_add]; omega)
      simpa only [hookBase_add_top P p m q c (hP q hq).le] using hg
    · intro j hj r hr
      have hpm : p ∈ Multiset.replicate m p :=
        Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
      have hg := H p (Multiset.mem_add.mpr (Or.inl hpm)) (j+1) (by omega) (by omega) r
        (by simpa [Multiset.count_add, hpc] using hr)
      simpa only [hookBase_add_top P p m p (j+1) le_rfl] using hg
  · rintro ⟨H, hnew⟩ q hq c hc hcq r hr
    rcases Multiset.mem_add.mp hq with hrep | hold
    · obtain rfl := Multiset.eq_of_mem_replicate hrep
      rw [hookBase_add_top P q m q c le_rfl]
      have hr' : r < m := by simpa [Multiset.count_add, hpc] using hr
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
      exact hnew j (by omega) r hr'
    · have hlt := hP q hold
      rw [hookBase_add_top P p m q c hlt.le]
      apply H q hold c hc hcq r
      simpa only [Multiset.count_add, Multiset.count_replicate, if_neg (ne_of_gt hlt),
        zero_add] using hr

/-- Adding copies of a new largest part preserves the old hooks and contributes
    exactly one consecutive interval of hooks in each new column. -/
theorem isCore_replicate_add_iff {s p m : ℕ} {P : Multiset ℕ}
    (hs : 1 ≤ s) (hp : 0 < p) (hP : ∀ q ∈ P, q < p) :
    IsCore s (Multiset.replicate m p + P) ↔ IsCore s P ∧ m ≤ room s p P := by
  rw [core_split hP, le_room_iff]
  constructor
  · rintro ⟨H, hcol⟩
    have hlim (j : ℕ) (hj : j < p) := (avoidPair_iff _ _ _).mp (hcol j hj)
    have hlast := hlim (p-1) (by omega)
    rw [show p - 1 + 1 = p by omega, hookBase_last] at hlast
    exact ⟨H, by have := hlast (by omega); omega, hlim⟩
  · rintro ⟨H, _, hlim⟩
    exact ⟨H, fun j hj => (avoidPair_iff _ _ _).mpr (hlim j hj)⟩

end Binary402670

namespace Binary402670

open OMA.S_mo_402670

private theorem last_column (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  have h : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro q hq
    obtain ⟨_, h₁, h₂⟩ := Multiset.mem_filter.mp hq
    omega
  simp [hookBase, h]

theorem multiplicity_lt {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ}
    (hP : IsBinaryCore s P) (p : ℕ) : P.count p < s := by
  by_contra! h
  have hp : p ∈ P := Multiset.count_pos.mp (by omega)
  obtain ⟨e, he⟩ := hP.1 p hp
  have hp1 : 1 ≤ p := he ▸ Nat.one_le_pow e 2 (by decide)
  have hn := (hP.2 p hp p hp1 le_rfl (s - 1) (by omega)).1
  rw [last_column] at hn
  omega

theorem part_lt_twice {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ}
    (hP : IsBinaryCore s P) {p : ℕ} (hp : p ∈ P) : p < 2 * s := by
  by_contra! hlarge
  obtain ⟨j, hj⟩ := hP.1 p hp
  have hsmall : ∀ q ∈ P, q < p → 2 * q ≤ p := by
    intro q hq hlt
    obtain ⟨i, hi⟩ := hP.1 q hq
    rw [hi, hj] at hlt ⊢
    have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    calc
      2 * 2 ^ i = 2 ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
  have hnone : P.filter (fun q => p - s + 1 ≤ q ∧ q < p) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro q hq
    obtain ⟨hmem, hlow, hlt⟩ := Multiset.mem_filter.mp hq
    have := hsmall q hmem hlt
    omega
  have hlen : hookBase P p (p - s + 1) = s := by
    simp only [hookBase, hnone, Multiset.card_zero, Nat.add_zero]
    omega
  exact (hP.2 p hp (p - s + 1) (by omega) (by omega) 0
    (Multiset.count_pos.mpr hp)).1 (by simpa using hlen)

theorem exponent_lt {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ}
    (hP : IsBinaryCore s P) {j : ℕ} (hj : 2 ^ j ∈ P) :
    j < Nat.log 2 (2 * s - 1) + 1 := by
  have h := part_lt_twice hs hP hj
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by omega))

end Binary402670

namespace Binary402670

theorem below_of_mem_levels {s i : ℕ} {P : Multiset ℕ} (hP : P ∈ levels s i) : Below i P := by
  induction i generalizing P with
  | zero =>
    have he : P = 0 := by simpa [levels] using hP
    subst P
    simp [Below]
  | succ i ih =>
    obtain ⟨Q, hQ, m, _, rfl⟩ := by
      simpa only [levels, children, List.mem_flatMap, List.mem_map] using hP
    intro p hp
    rcases Multiset.mem_add.mp hp with hr | hq
    · exact ⟨i, Nat.lt_succ_self i, Multiset.eq_of_mem_replicate hr⟩
    · obtain ⟨j, hj, he⟩ := ih hQ p hq
      exact ⟨j, Nat.lt_succ_of_lt hj, he⟩

private theorem split_unique {w m n : ℕ} {P Q : Multiset ℕ} (hp : w ∉ P) (hq : w ∉ Q)
    (he : Multiset.replicate m w + P = Multiset.replicate n w + Q) : m = n ∧ P = Q := by
  have hm := congrArg (Multiset.count w) he
  simp only [Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem hp, Multiset.count_eq_zero_of_notMem hq,
    Nat.add_zero] at hm
  subst n
  exact ⟨rfl, add_left_cancel he⟩

private theorem nodup_extend (s i : ℕ) (L : List (Multiset ℕ)) (hd : L.Nodup)
    (hf : ∀ P ∈ L, 2 ^ i ∉ P) : (L.flatMap (children s i)).Nodup := by
  induction L with
  | nil => simp
  | cons P L ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hd
    have hp := hf P List.mem_cons_self
    have hq {Q : Multiset ℕ} (hQ : Q ∈ L) := hf Q (List.mem_cons_of_mem P hQ)
    rw [List.flatMap_cons]
    refine List.Nodup.append ?_ (ih hl (fun _ h => hq h)) ?_
    · unfold children
      exact List.Nodup.map (fun _ _ h => (split_unique hp hp h).1) List.nodup_range
    · intro X hx hy
      obtain ⟨m, _, hm⟩ := List.mem_map.mp hx
      obtain ⟨Q, hQ, hxQ⟩ := List.mem_flatMap.mp hy
      obtain ⟨n, _, hn'⟩ := List.mem_map.mp hxQ
      have he := (split_unique hp (hq hQ) (hm.trans hn'.symm)).2
      exact hn (he ▸ hQ)

/-- Each partition has a unique predecessor at every dyadic level. -/
theorem levels_nodup (s i : ℕ) : (levels s i).Nodup := by
  induction i with
  | zero => simp [levels]
  | succ i ih =>
    apply nodup_extend s i _ ih
    intro P hP hp
    obtain ⟨j, hj, he⟩ := below_of_mem_levels hP _ hp
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hj).ne' he

end Binary402670

namespace Binary402670

open OMA.S_mo_402670

private theorem less_than_next_part {i : ℕ} {P : Multiset ℕ} (hP : Below i P) :
    ∀ q ∈ P, q < 2 ^ i := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := hP q hq
  exact Nat.pow_lt_pow_right (by decide) hj

theorem mem_levels_iff {s i : ℕ} {P : Multiset ℕ} (hs : 1 ≤ s) :
    P ∈ levels s i ↔ Below i P ∧ IsCore s P := by
  induction i generalizing P with
  | zero =>
    constructor
    · intro h
      have he : P = 0 := by simpa [levels] using h
      subst P
      simp [Below, IsCore]
    · rintro ⟨hB, _⟩
      have he : P = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro q hq
        obtain ⟨j, hj, _⟩ := hB q hq
        omega
      simp [levels, he]
  | succ i ih =>
    constructor
    · intro h
      refine ⟨below_of_mem_levels h, ?_⟩
      obtain ⟨Q, hQ, m, hm, rfl⟩ := by
        simpa only [levels, children, List.mem_flatMap, List.mem_map, List.mem_range] using h
      obtain ⟨hQB, hQC⟩ := ih.mp hQ
      apply (isCore_replicate_add_iff hs (by positivity) (less_than_next_part hQB)).mpr
      exact ⟨hQC, by omega⟩
    · rintro ⟨hB, hC⟩
      let Q := P.filter (· ≠ 2 ^ i)
      have hsplit : Multiset.replicate (P.count (2 ^ i)) (2 ^ i) + Q = P := by
        rw [← Multiset.filter_eq' P (2 ^ i)]
        exact Multiset.filter_add_not (· = 2 ^ i) P
      have hQB : Below i Q := by
        intro q hq
        obtain ⟨hqP, hne⟩ := Multiset.mem_filter.mp hq
        obtain ⟨j, hj, rfl⟩ := hB q hqP
        refine ⟨j, ?_, rfl⟩
        have hji : j ≠ i := fun e => hne (congrArg (fun k : ℕ => (2 : ℕ) ^ k) e)
        omega
      have hQC := (isCore_replicate_add_iff (m := P.count (2 ^ i)) hs
        (by positivity) (less_than_next_part hQB)).mp (by rwa [hsplit])
      simp only [levels, children, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨Q, ih.mpr ⟨hQB, hQC.1⟩, P.count (2 ^ i), Nat.lt_succ_of_le hQC.2, hsplit⟩

end Binary402670

namespace Binary402670
open OMA.S_mo_402670

private theorem sum_continuations_step (s i k : ℕ) (ps : List (Multiset ℕ)) :
    ((ps.flatMap (children s i)).map (countFrom s k (i + 1))).sum =
      (ps.map (countFrom s (k + 1) i)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    rw [children, List.map_map]
    rfl

private theorem sum_continuations (s i k : ℕ) :
    ((levels s i).map (countFrom s k i)).sum = countFrom s (i + k) 0 0 := by
  induction i generalizing k with
  | zero => simp [levels]
  | succ i ih =>
    rw [levels, sum_continuations_step]
    have h : i + (k + 1) = i + 1 + k := by omega
    simpa only [h] using ih (k + 1)

theorem levels_length_eq_countFrom (s k : ℕ) :
    (levels s k).length = OMA.S_mo_402670.countFrom s k 0 0 := by
  simpa [countFrom, List.map_const] using sum_continuations s k 0

end Binary402670

namespace Binary402670

open OMA.S_mo_402670

theorem total_thirteen : total 13 = 1233 := by
  decide +kernel

end Binary402670

namespace Binary402670

open OMA.S_mo_402670

theorem mem_last_level_iff {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ} :
    P ∈ levels s (Nat.log 2 (2 * s - 1) + 1) ↔ IsBinaryCore s P := by
  rw [mem_levels_iff hs]
  constructor
  · rintro ⟨hbelow, hcore⟩
    refine ⟨?_, hcore⟩
    intro p hp
    obtain ⟨j, _, h⟩ := hbelow p hp
    exact ⟨j, h⟩
  · intro hP
    refine ⟨?_, hP.2⟩
    intro p hp
    obtain ⟨j, rfl⟩ := hP.1 p hp
    exact ⟨j, exponent_lt hs hP hp, rfl⟩

theorem ncard_binary_core (s : ℕ) (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s := by
  classical
  let k := Nat.log 2 (2 * s - 1) + 1
  have hset : {P : Multiset ℕ | IsBinaryCore s P} =
      ((levels s k).toFinset : Set (Multiset ℕ)) := by
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    exact (mem_last_level_iff hs).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (levels_nodup s k)]
  exact levels_length_eq_countFrom s k

end Binary402670

theorem OMA.solution : type_of% @OMA.S_mo_402670.main :=
  ⟨Binary402670.ncard_binary_core, Binary402670.total_thirteen⟩
