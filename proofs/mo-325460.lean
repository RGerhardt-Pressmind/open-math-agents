import OMAStatements.S_mo_325460
import Mathlib

/-!
# Partitions of the faces of the regular dodecahedron

Burnside's lemma acts on all face labelings by face symmetries and permutations of the color
names. The number of compatible labelings factors over the cycles of each face symmetry.
Grouping both sums by cycle type reduces the two sequences to finite calculations.
-/

namespace Dodeca325460

/-- A cycle length together with its multiplicity, omitting lengths of multiplicity zero. -/
abbrev CycleType := List (ℕ × ℕ)

/-- Cycle types on the twelve faces, weighted by numbers of rotations. -/
def rotations : List (ℕ × CycleType) :=
  [(1, [(1, 12)]), (15, [(2, 6)]), (20, [(3, 4)]), (24, [(1, 2), (5, 2)])]

/-- Add the compositions of the rotations with the central inversion. -/
def fullSymmetries : List (ℕ × CycleType) :=
  rotations ++ [(1, [(2, 6)]), (15, [(1, 4), (2, 4)]), (20, [(6, 2)]), (24, [(2, 1), (10, 1)])]

/-- Partitions of `weight` using parts of size at most `bound`, in decreasing order. -/
def colorTypes : (bound weight : ℕ) → List CycleType
  | 0, weight => if weight = 0 then [[]] else []
  | _ + 1, 0 => [[]]
  | bound + 1, weight + 1 =>
    (List.range ((weight + 1) / (bound + 1) + 1)).flatMap fun m =>
      (colorTypes bound (weight + 1 - (bound + 1) * m)).map fun tail =>
        if m = 0 then tail else (bound + 1, m) :: tail

/-- The centralizer of a permutation with `m` cycles of length `d` has size `∏ d^m m!`. -/
def centralizerSize (colors : CycleType) : ℕ :=
  (colors.map fun (d, m) => d ^ m * m.factorial).prod

/-- Fixed points of the `length`-th power of a color permutation. -/
def fixedColors (colors : CycleType) (length : ℕ) : ℕ :=
  (colors.map fun (d, m) => if d ∣ length then d * m else 0).sum

/-- On each face cycle, the initial color must be fixed by the corresponding power. -/
def fixedColorings (faces colors : CycleType) : ℕ :=
  (faces.map fun (d, m) => (fixedColors colors d) ^ m).prod

/-- Burnside average on all functions from the faces to `k` colors. -/
def upTo (groupTypes : List (ℕ × CycleType)) (k : ℕ) : ℕ :=
  let numerator := ((colorTypes k k).map fun colors =>
    (k.factorial / centralizerSize colors) *
      (groupTypes.map fun (count, faces) => count * fixedColorings faces colors).sum).sum
  numerator / ((groupTypes.map Prod.fst).sum * k.factorial)

/-- Subtract partitions admitting at most `k - 1` blocks from those admitting at most `k`. -/
def exactly (groupTypes : List (ℕ × CycleType)) (k : ℕ) : ℕ :=
  upTo groupTypes k - upTo groupTypes (k - 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rotation_counts :
    (List.range 12).map (fun i => exactly rotations (i + 1)) =
      [1, 55, 1561, 10517, 23425, 22510, 10729, 2782, 416, 41, 3, 1] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_counts :
    (List.range 12).map (fun i => exactly fullSymmetries (i + 1)) =
      [1, 45, 911, 5597, 12207, 11690, 5637, 1508, 246, 29, 3, 1] := by
  decide +kernel

end Dodeca325460

namespace Dodeca325460

/-- The decreasing list of positive cycle lengths with their multiplicities. -/
def partitionProfile (k : ℕ) (μ : Nat.Partition k) : CycleType :=
  ((List.range (k + 1)).reverse.filter (fun d => μ.parts.count d ≠ 0)).map
    (fun d => (d, μ.parts.count d))

private def rawProfile (bound : ℕ) (s : Multiset ℕ) : CycleType :=
  ((List.range (bound + 1)).reverse.filter (fun d => s.count d ≠ 0)).map
    (fun d => (d, s.count d))

private theorem colorTypes_zero (b : ℕ) : colorTypes b 0 = [[]] := by
  cases b <;> rfl

private theorem mem_colorTypes_extend {b w m : ℕ} {c : CycleType} (hc : c ∈ colorTypes b w) :
    (if m = 0 then c else (b+1, m) :: c) ∈ colorTypes (b+1) (w + (b+1)*m) := by
  generalize h : w + (b+1)*m = n
  cases n with
  | zero =>
    have hw : w = 0 := by omega
    have hm : m = 0 := by simpa [hw] using h
    simpa [hw, hm, colorTypes_zero] using hc
  | succ n =>
    rw [colorTypes]
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_range.mpr ?_, List.mem_map.mpr ⟨c, ?_, rfl⟩⟩
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (Nat.zero_lt_succ b)).mpr
      rw [Nat.mul_comm]
      change (b+1)*m ≤ n+1
      omega
    · have := Nat.add_sub_cancel w ((b+1)*m)
      rwa [← h, this]

private theorem rawProfile_succ (bound : ℕ) (s : Multiset ℕ) :
    rawProfile (bound+1) s = if s.count (bound+1) = 0 then rawProfile bound s
      else (bound+1, s.count (bound+1)) :: rawProfile bound s := by
  by_cases h : bound+1 ∈ s
  · simp [rawProfile, List.range_succ, h]
  · simp [rawProfile, List.range_succ, h]

private def profileWeight (b : ℕ) (s : Multiset ℕ) : ℕ :=
  ∑ d ∈ Finset.range (b+1), s.count d * d

private theorem rawProfile_mem (b : ℕ) (s : Multiset ℕ) (hzero : s.count 0 = 0) :
    rawProfile b s ∈ colorTypes b (profileWeight b s) := by
  induction b with
  | zero => simp [rawProfile, profileWeight, colorTypes, Multiset.count_eq_zero.mp hzero]
  | succ b ih =>
    have hweight : profileWeight (b+1) s = profileWeight b s + (b+1) * s.count (b+1) := by
      simp [profileWeight, Finset.sum_range_succ, Nat.mul_comm]
    rw [rawProfile_succ, hweight]
    exact mem_colorTypes_extend ih

private theorem profileWeight_partition {k : ℕ} (μ : Nat.Partition k) :
    profileWeight k μ.parts = k := by
  calc
    profileWeight k μ.parts = ∑ d ∈ μ.parts.toFinset, μ.parts.count d * d := by
      apply (Finset.sum_subset ?_ ?_).symm
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hi)))
      · intro i _ hi
        simp [Multiset.count_eq_zero_of_notMem (by simpa using hi : i ∉ μ.parts)]
    _ = (μ.parts.map id).sum := by simpa using (Finset.sum_multiset_map_count μ.parts id).symm
    _ = k := by simpa using μ.parts_sum

private theorem partitionProfile_mem {k : ℕ} (μ : Nat.Partition k) :
    partitionProfile k μ ∈ colorTypes k k := by
  have h := rawProfile_mem k μ.parts (Multiset.count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl _) (μ.parts_pos h)))
  rwa [profileWeight_partition] at h

/-- Expand multiplicities to the multiset of individual cycle lengths. -/
def expandProfile (c : CycleType) : Multiset ℕ :=
  ↑(c.flatMap fun (d,m) => List.replicate m d)

private theorem expand_rawProfile (bound : ℕ) (s : Multiset ℕ) :
    expandProfile (rawProfile bound s) = ∑ d ∈ Finset.range (bound+1), s.count d • {d} := by
  induction bound with
  | zero =>
    by_cases h : 0 ∈ s <;> simp [rawProfile, expandProfile, h, Multiset.nsmul_singleton, Multiset.coe_replicate]
  | succ b ih =>
    rw [rawProfile_succ, Finset.sum_range_succ, ← ih]
    by_cases h : s.count (b+1) = 0
    · simp [h]
    · simp [h, expandProfile, add_comm, ← Multiset.coe_add, Multiset.nsmul_singleton, Multiset.coe_replicate]

/-- The canonical profile recovers every part of the original number partition. -/
theorem expand_partitionProfile {k : ℕ} (μ : Nat.Partition k) :
    expandProfile (partitionProfile k μ) = μ.parts := by
  change expandProfile (rawProfile k μ.parts) = _
  rw [expand_rawProfile]
  calc
    _ = ∑ d ∈ μ.parts.toFinset, μ.parts.count d • {d} := by
      apply (Finset.sum_subset ?_ ?_).symm
      · intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hi)))
      · intro i _ hi
        simp [Multiset.count_eq_zero_of_notMem (by simpa using hi : i ∉ μ.parts)]
    _ = μ.parts := μ.parts.toFinset_sum_count_nsmul_eq

private theorem partitionProfile_injective (k : ℕ) :
    Function.Injective (partitionProfile k) := by
  intro μ ν he
  apply Nat.Partition.ext
  rw [← expand_partitionProfile μ, ← expand_partitionProfile ν, he]

private def roundTrip (k : ℕ) (c : CycleType) : Bool :=
  let s := expandProfile c
  decide (s.sum = k ∧ rawProfile k (s.filter (· ≠ 0)) = c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem validEnumerations (k : ℕ) (hk : k ≤ 12) :
    (colorTypes k k).Nodup ∧ (colorTypes k k).all (roundTrip k) = true := by
  interval_cases k <;> decide +kernel

/-- Through twelve colors the grouped evaluation enumerates each cycle type exactly once. -/
theorem profiles_eq_colorTypes (k : ℕ) (hk : k ≤ 12) :
    (↑(colorTypes k k) : Multiset CycleType) =
      (Finset.univ : Finset (Nat.Partition k)).val.map (partitionProfile k) := by
  obtain ⟨hn, hr⟩ := validEnumerations k hk
  apply (Multiset.Nodup.ext (by simpa using hn) (Multiset.Nodup.map (partitionProfile_injective k) Finset.univ.nodup)).mpr
  intro c
  simp only [Multiset.mem_coe, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · intro hc
    have hv := List.all_eq_true.mp hr c hc
    simp only [roundTrip, decide_eq_true_eq] at hv
    exact ⟨Nat.Partition.ofSums k (expandProfile c) hv.1, hv.2⟩
  · rintro ⟨μ, rfl⟩
    exact partitionProfile_mem μ

private theorem expandProfile_cons (d m : ℕ) (c : CycleType) :
    expandProfile ((d,m) :: c) = Multiset.replicate m d + expandProfile c := by
  simp [expandProfile, ← Multiset.coe_add, Multiset.coe_replicate]

/-- The compressed product of fixed assignments equals the product over individual face cycles. -/
theorem fixedColorings_eq_expanded (faces colors : CycleType) :
    fixedColorings faces colors = ((expandProfile faces).map (fixedColors colors)).prod := by
  induction faces with
  | nil => rfl
  | cons h c ih =>
    obtain ⟨d,m⟩ := h
    rw [expandProfile_cons, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, ← ih]
    rfl

end Dodeca325460

namespace Dodeca325460

open scoped BigOperators

private def largeParts {k : ℕ} (μ : Nat.Partition k) : Multiset ℕ :=
  μ.parts.filter fun d => 2 ≤ d

private theorem split_parts {k : ℕ} (μ : Nat.Partition k) :
    largeParts μ + Multiset.replicate (μ.parts.count 1) 1 = μ.parts := by
  have e : μ.parts.filter (fun d => ¬2 ≤ d) = μ.parts.filter (· = 1) :=
    Multiset.filter_congr fun d hd => by have := μ.parts_pos hd; omega
  simpa only [largeParts, e, Multiset.filter_eq'] using
    (Multiset.filter_add_not (fun d => 2 ≤ d) μ.parts)

private theorem sum_large {k : ℕ} (μ : Nat.Partition k) :
    (largeParts μ).sum + μ.parts.count 1 = k := by
  simpa [μ.parts_sum] using congrArg Multiset.sum (split_parts μ)

private theorem largeParts_injective (k : ℕ) :
    Function.Injective (largeParts (k := k)) := by
  intro μ ν h
  have hμ := sum_large μ
  have hν := sum_large ν
  rw [h] at hμ
  have hc : μ.parts.count 1 = ν.parts.count 1 := by omega
  apply Nat.Partition.ext
  rw [← split_parts μ, ← split_parts ν, h, hc]

private def profileLengths {k : ℕ} (μ : Nat.Partition k) : List ℕ :=
  (List.range (k + 1)).reverse.filter (fun d => μ.parts.count d ≠ 0)

private theorem profileLengths_nodup {k : ℕ} (μ : Nat.Partition k) :
    (profileLengths μ).Nodup := by
  exact (List.nodup_reverse.mpr List.nodup_range).filter _

private theorem profileLengths_toFinset {k : ℕ} (μ : Nat.Partition k) :
    (profileLengths μ).toFinset = μ.parts.toFinset := by
  ext d
  simp only [profileLengths, List.mem_toFinset, List.mem_filter, List.mem_reverse, List.mem_range,
    decide_eq_true_eq, Multiset.mem_toFinset]
  constructor
  · exact fun h => Multiset.count_pos.mp (Nat.pos_of_ne_zero h.2)
  · intro h
    exact ⟨Nat.lt_succ_of_le (μ.le_of_mem_parts h), (Multiset.count_pos.mpr h).ne'⟩

theorem centralizerSize_partitionProfile (k : ℕ) (μ : Nat.Partition k) :
    centralizerSize (partitionProfile k μ) =
      ∏ d ∈ μ.parts.toFinset, d ^ μ.parts.count d * (μ.parts.count d).factorial := by
  unfold centralizerSize partitionProfile
  rw [List.map_map]
  change ((profileLengths μ).map _).prod = _
  rw [← List.prod_toFinset _ (profileLengths_nodup μ), profileLengths_toFinset]
  rfl

theorem fixedColors_partitionProfile (k : ℕ) (μ : Nat.Partition k) (r : ℕ) :
    fixedColors (partitionProfile k μ) r = (μ.parts.filter (· ∣ r)).sum := by
  unfold fixedColors partitionProfile
  rw [List.map_map]
  change ((profileLengths μ).map _).sum = _
  rw [← List.sum_toFinset _ (profileLengths_nodup μ), profileLengths_toFinset]
  have hsub : (μ.parts.filter (· ∣ r)).toFinset ⊆ μ.parts.toFinset := by
    intro d hd
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hd)).1
  rw [Finset.sum_multiset_count_of_subset _ _ hsub]
  apply Finset.sum_congr rfl
  intro d hd
  change (if d ∣ r then d * μ.parts.count d else 0) = _
  by_cases h : d ∣ r
  · simp [h, mul_comm]
  · simp [h]

private theorem denominator_eq {k : ℕ} (μ : Nat.Partition k) :
    (k - (largeParts μ).sum).factorial * (largeParts μ).prod *
      (∏ d ∈ (largeParts μ).toFinset, ((largeParts μ).count d).factorial) =
      centralizerSize (partitionProfile k μ) := by
  let f := fun d : ℕ => d ^ μ.parts.count d * (μ.parts.count d).factorial
  have hcnt := sum_large μ
  have hfix : k - (largeParts μ).sum = μ.parts.count 1 := by omega
  have hprod : (largeParts μ).prod * (∏ d ∈ (largeParts μ).toFinset,
      ((largeParts μ).count d).factorial) = ∏ d ∈ (largeParts μ).toFinset, f d := by
    rw [Finset.prod_multiset_count, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro d hd
    have hd' : 2 ≤ d := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hd)).2
    simp [f, largeParts, Multiset.count_filter_of_pos hd']
  have herase : (largeParts μ).toFinset = μ.parts.toFinset.erase 1 := by
    ext d
    simp only [largeParts, Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h, hd⟩; exact ⟨by omega, h⟩
    · rintro ⟨hd, h⟩
      have := μ.parts_pos h
      exact ⟨h, by omega⟩
  rw [Nat.mul_assoc, hprod, herase, hfix, centralizerSize_partitionProfile]
  by_cases h : 1 ∈ μ.parts.toFinset
  · simpa [f] using Finset.mul_prod_erase μ.parts.toFinset f h
  · have hz : μ.parts.count 1 = 0 := Multiset.count_eq_zero.mpr (by simpa using h)
    simp [Finset.erase_eq_of_notMem h, hz, f]

/-- The full cycle partition, with the fixed points restored as parts of size one. -/
def partitionOfPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Nat.Partition k :=
  Fintype.card_fin k ▸ σ.partition

theorem partitionOfPerm_parts {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (partitionOfPerm σ).parts = σ.partition.parts := by
  have hcast {i j : ℕ} (h : i = j) (μ : Nat.Partition i) :
      (h ▸ μ : Nat.Partition j).parts = μ.parts := by subst j; rfl
  exact hcast _ _

private theorem largeParts_partitionOfPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    largeParts (partitionOfPerm σ) = σ.cycleType := by
  rw [largeParts, partitionOfPerm_parts, Equiv.Perm.filter_parts_partition_eq_cycleType]

theorem card_partitionOfPerm (k : ℕ) (μ : Nat.Partition k) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => partitionOfPerm σ = μ)).card =
      k.factorial / centralizerSize (partitionProfile k μ) := by
  classical
  have hf : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => partitionOfPerm σ = μ) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ.cycleType = largeParts μ) := by
    apply Finset.filter_congr
    intro σ _
    rw [← largeParts_partitionOfPerm σ, (largeParts_injective k).eq_iff]
  rw [hf, Equiv.Perm.card_of_cycleType, Fintype.card_fin]
  have hs := sum_large μ
  rw [if_pos, denominator_eq]
  exact ⟨by omega, fun d hd => (Multiset.mem_filter.mp hd).2⟩

theorem sum_perm_classes (k : ℕ) (f : Nat.Partition k → ℕ) :
    (∑ σ : Equiv.Perm (Fin k), f (partitionOfPerm σ)) =
      ∑ μ : Nat.Partition k, k.factorial / centralizerSize (partitionProfile k μ) * f μ := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ partitionOfPerm f]
  simp only [Finset.sum_const, nsmul_eq_mul, card_partitionOfPerm, Nat.cast_id]

theorem sum_perm_profiles_of (k : ℕ) (profiles : List CycleType)
    (hp : (profiles : Multiset CycleType) =
      (Finset.univ : Finset (Nat.Partition k)).val.map (partitionProfile k))
    (f : CycleType → ℕ) :
    (∑ σ : Equiv.Perm (Fin k), f (partitionProfile k (partitionOfPerm σ))) =
      (profiles.map fun c => (k.factorial / centralizerSize c) * f c).sum := by
  let w := fun c => (k.factorial / centralizerSize c) * f c
  rw [sum_perm_classes k (fun μ => f (partitionProfile k μ))]
  have h := congrArg (fun s : Multiset CycleType => (s.map w).sum) hp
  simp only [Multiset.map_map, Multiset.map_coe, Multiset.sum_coe] at h
  exact h.symm

/-- The Burnside sum over color permutations expressed using the computed class table. -/
theorem sum_perm_profiles (k : ℕ) (hk : k ≤ 12) (f : CycleType → ℕ) :
    (∑ σ : Equiv.Perm (Fin k), f (partitionProfile k (partitionOfPerm σ))) =
      ((colorTypes k k).map fun c => (k.factorial / centralizerSize c) * f c).sum :=
  sum_perm_profiles_of k (colorTypes k k) (profiles_eq_colorTypes k hk) f

end Dodeca325460

namespace Dodeca325460

variable {β ι : Type*}

private theorem colorOnCycle {n : ℕ} {s : Equiv.Perm β} {f : Fin (n + 1) → β}
    (hf : ∀ j, f (finRotate (n + 1) j) = s (f j)) (i : Fin (n + 1)) :
    (s ^ i.val) (f 0) = f i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < n := by omega
    have step := hf ⟨i, h.trans_le n.le_succ⟩
    rw [finRotate_of_lt h] at step
    change (s ^ (i + 1)) (f 0) = _
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    exact step.symm

/-- A coloring that intertwines a nonempty cycle with a permutation is determined by one color:
the color at the first vertex must return after the length of the cycle. -/
def cycleColorEquiv (d : ℕ) (hd : 0 < d) (s : Equiv.Perm β) :
    {f : Fin d → β // ∀ i, f (finRotate d i) = s (f i)} ≃
      {y : β // (s ^ d) y = y} := by
  cases d
  · exact (Nat.not_lt_zero _ hd).elim
  rename_i n
  refine
    { toFun := fun f => ⟨f.1 0, ?_⟩
      invFun := fun y => ⟨fun i => (s ^ i.val) y.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := colorOnCycle f.property (Fin.last n)
    change (s ^ n) (f.1 0) = f.1 (Fin.last n) at h
    rw [pow_succ', Equiv.Perm.mul_apply, h, ← f.2, finRotate_last]
  · rintro ⟨i, hi⟩
    by_cases h : i < n
    · rw [finRotate_of_lt h]
      simp [pow_succ', Equiv.Perm.mul_apply]
    · have hi' : i = n := by omega
      subst i
      rw [finRotate_last']
      simpa [pow_succ', Equiv.Perm.mul_apply] using y.2.symm
  · intro f
    exact Subtype.ext (funext (colorOnCycle f.2))
  · intro y
    apply Subtype.ext
    simp

/-- Equivariant colorings on a disjoint union of cycles amount to an independent choice of
a fixed color for the appropriate power of the color permutation on every cycle. -/
def cyclesColorEquiv (d : ι → ℕ) (hd : ∀ i, 0 < d i) (s : Equiv.Perm β) :
    {f : (Σ i, Fin (d i)) → β //
      ∀ i j, f ⟨i, finRotate (d i) j⟩ = s (f ⟨i, j⟩)} ≃
    ((i : ι) → {y : β // (s ^ d i) y = y}) where
  toFun f i := cycleColorEquiv (d i) (hd i) s ⟨fun j => f.1 ⟨i, j⟩, f.2 i⟩
  invFun y := ⟨fun ⟨i, j⟩ => ((cycleColorEquiv (d i) (hd i) s).symm (y i)).1 j,
    fun i => ((cycleColorEquiv (d i) (hd i) s).symm (y i)).2⟩
  left_inv f := by
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrArg (fun g : {h : Fin (d i) → β // ∀ k, h (finRotate (d i) k) = s (h k)} =>
      g.1 j)
      ((cycleColorEquiv (d i) (hd i) s).symm_apply_apply ⟨fun j => f.1 ⟨i, j⟩, f.2 i⟩)
  right_inv y := by
    funext i
    exact (cycleColorEquiv (d i) (hd i) s).apply_symm_apply (y i)

theorem card_cyclesColor [Fintype ι] [Fintype β] [DecidableEq β]
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (s : Equiv.Perm β) :
    Nat.card {f : (Σ i, Fin (d i)) → β //
      ∀ i j, f ⟨i, finRotate (d i) j⟩ = s (f ⟨i, j⟩)} =
      ∏ i, Fintype.card {y : β // (s ^ d i) y = y} := by
  classical
  rw [Nat.card_congr (cyclesColorEquiv d hd s), Nat.card_eq_fintype_card, Fintype.card_pi]

/-- A permutation in cycle coordinates, with one explicitly indexed cycle per summand. -/
def cycleShift (d : ι → ℕ) : Equiv.Perm (Σ i, Fin (d i)) :=
  Equiv.sigmaCongrRight (fun i => finRotate (d i))

@[simp] theorem cycleShift_apply (d : ι → ℕ) (i : ι) (j : Fin (d i)) :
    cycleShift d ⟨i, j⟩ = ⟨i, finRotate (d i) j⟩ := rfl

private theorem cycleShift_pow (d : ι → ℕ) (r : ℕ) (i : ι) (j : Fin (d i)) :
    ((cycleShift d) ^ r) ⟨i, j⟩ = ⟨i, ((finRotate (d i)) ^ r) j⟩ := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, cycleShift_apply]

open Fin.NatCast in
theorem rotate_pow_eq_self_iff (m r : ℕ) (j : Fin m) :
    ((finRotate m) ^ r) j = j ↔ m ∣ r := by
  have : NeZero m := j.neZero
  have h (k : ℕ) : ((finRotate m) ^ k) j = j + (k : Fin m) := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Equiv.Perm.mul_apply, ih, add_assoc]
  rw [h]
  simp only [add_eq_left, Fin.natCast_eq_zero]

theorem card_fixed_cycleShift [Fintype ι] (d : ι → ℕ) (r : ℕ) :
    Nat.card {y : Σ i, Fin (d i) // ((cycleShift d) ^ r) y = y} =
    ∑ i, if d i ∣ r then d i else 0 := by
  classical
  let e : {y : Σ i, Fin (d i) // ((cycleShift d) ^ r) y = y} ≃
      (Σ i, {j : Fin (d i) // d i ∣ r}) :=
    { toFun := fun ⟨⟨i, j⟩, hj⟩ => ⟨i, j, (rotate_pow_eq_self_iff _ _ j).mp (by
        simpa only [cycleShift_pow, Sigma.mk.injEq, heq_eq_eq, true_and] using hj)⟩
      invFun := fun ⟨i, j, hj⟩ => ⟨⟨i, j⟩, by
        rw [cycleShift_pow, (rotate_pow_eq_self_iff _ _ j).mpr hj]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : d i ∣ r <;> simp [h]

/-- Transport the cycle-coordinate count to any specified permutation of the faces. -/
def coloringInCoordinates {α : Type*} (d : ι → ℕ) (g : Equiv.Perm α)
    (e : (Σ i, Fin (d i)) ≃ α)
    (he : ∀ i j, e ⟨i, finRotate (d i) j⟩ = g (e ⟨i, j⟩)) (s : Equiv.Perm β) :
    {f : α → β // ∀ x, f (g x) = s (f x)} ≃
      {f : (Σ i, Fin (d i)) → β //
        ∀ i j, f ⟨i, finRotate (d i) j⟩ = s (f ⟨i,j⟩)} where
  toFun f := ⟨f.1 ∘ e, fun i j => by simp only [Function.comp_apply, he, f.2]⟩
  invFun f := ⟨f.1 ∘ e.symm, fun x => by
    obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective x
    simp only [Function.comp_apply, ← he, e.symm_apply_apply, f.2]⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

end Dodeca325460

namespace Dodeca325460

open Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Nontrivial cycles and fixed points form the complete set of cycles of a permutation. -/
abbrev CycleIndex (g : Equiv.Perm α) :=
  (↥g.cycleFactorsFinset) ⊕ (Function.fixedPoints g)

def indexedLength (g : Equiv.Perm α) : CycleIndex g → ℕ :=
  Sum.elim (fun c => c.val.support.card) (fun _ => 1)

theorem indexedLength_pos (g : Equiv.Perm α) (i : CycleIndex g) : 0 < indexedLength g i := by
  cases i with
  | inl c => exact (mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.card_pos
  | inr _ => exact Nat.zero_lt_one

theorem indexedLength_parts (g : Equiv.Perm α) :
    (Finset.univ : Finset (CycleIndex g)).val.map (indexedLength g) = g.partition.parts := by
  rw [Equiv.Perm.parts_partition, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
    Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  change (Finset.univ : Finset g.cycleFactorsFinset).val.map (fun c => c.val.support.card) +
      (Finset.univ : Finset (Function.fixedPoints g)).val.map (fun _ => 1) = _
  rw [Multiset.map_const', Finset.card_val, Finset.card_univ, card_fixedPoints,
    sum_cycleType, Equiv.Perm.cycleType_def]
  congr 1
  rw [← g.cycleFactorsFinset.attach_eq_univ, Finset.attach_val]
  change (g.cycleFactorsFinset.val.attach.map
    ((fun c : Equiv.Perm α => c.support.card) ∘ Subtype.val)) = _
  rw [← Multiset.map_map, Multiset.attach_map_val]
  rfl

private def decodeCycle (g : Equiv.Perm α) (a : Basis g) :
    (Σ i : CycleIndex g, Fin (indexedLength g i)) → α
  | ⟨.inl c, j⟩ => (g ^ j.val) (a c)
  | ⟨.inr x, _⟩ => x.val

private theorem decodeCycle_surjective (g : Equiv.Perm α) (a : Basis g) :
    Function.Surjective (decodeCycle g a) := by
  intro x
  by_cases hx : g x = x
  · exact ⟨⟨.inr ⟨x, hx⟩, ⟨0, Nat.zero_lt_one⟩⟩, rfl⟩
  · have hc : g.cycleOf x ∈ g.cycleFactorsFinset :=
      cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)
    let c : g.cycleFactorsFinset := ⟨g.cycleOf x, hc⟩
    have hm : x ∈ c.val.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff g c.val c.2 x).mp rfl
    have hcycle := isCycleOn_support_of_mem_cycleFactorsFinset c.2
    obtain ⟨k, hk, he⟩ := hcycle.exists_pow_eq (a.mem_support_self c) hm
    exact ⟨⟨.inl c, ⟨k, hk⟩⟩, he⟩

private theorem rotate_val_modEq (m : ℕ) (i : Fin m) :
    (finRotate m i).val ≡ i.val + 1 [MOD m] := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    by_cases h : i = Fin.last n
    · subst i
      simp [Nat.ModEq]
    · exact (coe_finRotate_of_ne_last h) ▸ Nat.ModEq.refl _

private theorem decodeCycle_step (g : Equiv.Perm α) (a : Basis g) (i : CycleIndex g)
    (j : Fin (indexedLength g i)) :
    decodeCycle g a ⟨i, finRotate _ j⟩ = g (decodeCycle g a ⟨i, j⟩) := by
  cases i with
  | inl c =>
    change (g ^ (finRotate c.val.support.card j).val) (a c) = g ((g ^ j.val) (a c))
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    exact ((isCycleOn_support_of_mem_cycleFactorsFinset c.2).pow_apply_eq_pow_apply
      (a.mem_support_self c)).mpr (rotate_val_modEq _ j)
  | inr x => exact x.2.symm

/-- Every finite permutation is a disjoint union of standard rotations, with the cycle lengths
given by its complete Mathlib partition (including its fixed points). -/
theorem exists_cycleCoordinates (g : Equiv.Perm α) :
    ∃ e : (Σ i : CycleIndex g, Fin (indexedLength g i)) ≃ α,
      ∀ i j, e ⟨i, finRotate _ j⟩ = g (e ⟨i, j⟩) := by
  classical
  let a : Basis g := Classical.choice (Basis.nonempty g)
  have hcard : Fintype.card (Σ i : CycleIndex g, Fin (indexedLength g i)) = Fintype.card α := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change ((Finset.univ : Finset (CycleIndex g)).val.map (indexedLength g)).sum = _
    rw [indexedLength_parts, g.partition.parts_sum]
  let e := Equiv.ofBijective (decodeCycle g a)
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨decodeCycle_surjective g a, hcard⟩)
  exact ⟨e, decodeCycle_step g a⟩

end Dodeca325460

namespace Dodeca325460

open Equiv.Perm

/-- Each nontrivial cycle contributes its whole support to the support of a power exactly
when its length does not divide the exponent. -/
theorem card_support_pow_eq_sum_filter {β : Type*} [Fintype β] [DecidableEq β]
    (s : Equiv.Perm β) (r : ℕ) :
    (s ^ r).support.card = (s.cycleType.filter (fun d => ¬ d ∣ r)).sum := by
  induction s using cycle_induction_on with
  | base_one => simp
  | base_cycles s hs =>
    by_cases h : s.support.card ∣ r
    · have hpow := (orderOf_dvd_iff_pow_eq_one).1 (hs.orderOf ▸ h)
      simp [hpow, hs.cycleType, Multiset.filter_singleton, h]
    · have hsup := hs.support_pow_eq_iff.2 (by rwa [hs.orderOf])
      simp [hsup, hs.cycleType, Multiset.filter_singleton, h]
  | induction_disjoint s t h _ hs ht =>
    rw [h.commute.mul_pow, (h.pow_disjoint_pow r r).card_support_mul, hs, ht,
      h.cycleType_mul, Multiset.filter_add, Multiset.sum_add]

/-- The fixed points of a power are exactly the points in cycles of length dividing the
exponent. The full permutation partition counts the singleton cycles as well. -/
theorem card_fixed_pow_eq_sum_filter_parts {β : Type*} [Fintype β] [DecidableEq β]
    (s : Equiv.Perm β) (r : ℕ) :
    Fintype.card {y : β // (s ^ r) y = y} = (s.partition.parts.filter (· ∣ r)).sum := by
  change Fintype.card (Function.fixedPoints (s ^ r)) = _
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType, card_support_pow_eq_sum_filter]
  have hunmoved : (s.partition.parts.filter (fun d => ¬ d ∣ r)).sum =
      (s.cycleType.filter (fun d => ¬ d ∣ r)).sum := by
    have hone : ((Multiset.replicate (Fintype.card β - s.support.card) 1).filter
        (fun d => ¬ d ∣ r)) = 0 := Multiset.filter_eq_nil.2 (by
      intro d hd
      rw [Multiset.eq_of_mem_replicate hd]
      simp)
    rw [parts_partition, Multiset.filter_add, hone, add_zero]
  have hall := congrArg Multiset.sum (Multiset.filter_add_not (fun d => d ∣ r) s.partition.parts)
  rw [Multiset.sum_add, s.partition.parts_sum, hunmoved] at hall
  omega

/-- Each face cycle makes an independent choice from the colors whose period divides its
length. Both face and color cycles of length one are included. -/
theorem card_intertwining_in_coordinates {α β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i) (g : Equiv.Perm α)
    (e : (Σ i, Fin (d i)) ≃ α)
    (he : ∀ i j, e ⟨i, finRotate (d i) j⟩ = g (e ⟨i, j⟩)) (s : Equiv.Perm β) :
    Nat.card {f : α → β // ∀ x, f (g x) = s (f x)} =
      ∏ i, (s.partition.parts.filter (· ∣ d i)).sum := by
  rw [Nat.card_congr (coloringInCoordinates d g e he s), card_cyclesColor d hd s]
  simp only [card_fixed_pow_eq_sum_filter_parts]

/-- The exact number of intertwiners for two arbitrary finite permutations, expressed
solely in terms of their complete cycle partitions. -/
theorem card_intertwining {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (g : Equiv.Perm α) (s : Equiv.Perm β) :
    Nat.card {f : α → β // ∀ x, f (g x) = s (f x)} =
      (g.partition.parts.map (fun m => (s.partition.parts.filter (· ∣ m)).sum)).prod := by
  obtain ⟨e, he⟩ := exists_cycleCoordinates g
  rw [card_intertwining_in_coordinates (indexedLength g) (indexedLength_pos g) g e he s,
    ← indexedLength_parts g,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

end Dodeca325460

namespace Dodeca325460

variable {G : Type*} [Group G]

/-- A symmetry of the faces and a permutation of the color names act on a labeling. -/
abbrev coloringAction (ρ : G →* Equiv.Perm (Fin 12)) (k : ℕ) :
    MulAction (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k) where
  smul q f x := q.2 (f ((ρ q.1).symm x))
  one_smul f := by
    funext x
    change f ((ρ 1).symm x) = f x
    rw [map_one]
    rfl
  mul_smul a b f := by
    funext x
    change (a.2 * b.2) (f ((ρ (a.1 * b.1)).symm x)) = _
    rw [map_mul]
    rfl

/-- Orbits of face labelings under both the face symmetries and color permutations.
A color may be unused, so these encode partitions into at most `k` nonempty blocks. -/
noncomputable def atMost (ρ : G →* Equiv.Perm (Fin 12)) (k : ℕ) : ℕ :=
  letI := coloringAction ρ k
  Nat.card (Quotient (MulAction.orbitRel (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k)))

theorem atMost_burnside [Fintype G] (ρ : G →* Equiv.Perm (Fin 12)) (k : ℕ) :
    Fintype.card G * k.factorial * atMost ρ k =
      ∑ g : G, ∑ s : Equiv.Perm (Fin k),
        Nat.card {f : Fin 12 → Fin k // ∀ x, f (ρ g x) = s (f x)} := by
  classical
  let action := coloringAction ρ k
  let Color := Fin 12 → Fin k
  let H := G × Equiv.Perm (Fin k)
  let Ω := Quotient (MulAction.orbitRel H Color)
  have hfix (g : G) (s : Equiv.Perm (Fin k)) :
      Nat.card {f : Fin 12 → Fin k // ∀ x, f (ρ g x) = s (f x)} =
        Fintype.card (MulAction.fixedBy Color (g, s)) := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    change (∀ x, f (ρ g x) = s (f x)) ↔ (fun x => s (f ((ρ g).symm x))) = f
    constructor
    · intro hf
      funext x
      simpa only [Equiv.apply_symm_apply] using (hf ((ρ g).symm x)).symm
    · intro hf x
      simpa only [Equiv.symm_apply_apply] using (congrFun hf (ρ g x)).symm
  simp_rw [hfix]
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (G × Equiv.Perm (Fin k)) Color
  rw [Fintype.sum_prod_type] at burn
  rw [burn]
  change Fintype.card G * k.factorial * Nat.card Ω = Fintype.card Ω * Fintype.card H
  simp [H, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Nat.mul_comm]

/-- The kernel of a labeling records exactly its partition into nonempty color classes. -/
theorem ker_eq_iff_rename {k : ℕ} (f h : Fin 12 → Fin k) :
    Setoid.ker f = Setoid.ker h ↔ ∃ s : Equiv.Perm (Fin k), ∀ x, s (f x) = h x := by
  constructor
  · intro heq
    let t : Quotient (Setoid.ker f) → Fin k := Quotient.lift h (by
      intro x y hxy
      change Setoid.ker h x y
      rwa [← heq])
    have ht : Function.Injective t := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y hxy
      apply Quotient.sound
      rw [heq]
      exact hxy
    obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (Setoid.kerLift f) t
      (Setoid.kerLift_injective f) ht
    exact ⟨s, fun x => hs (Quotient.mk (Setoid.ker f) x)⟩
  · rintro ⟨s, hs⟩
    apply Setoid.ext
    intro x y
    change (f x = f y) ↔ (h x = h y)
    rw [← hs x, ← hs y, s.injective.eq_iff]

/-- Every partition with at most `k` blocks has a labeling, also when colors are unused. -/
theorem exists_labeling_iff (r : Setoid (Fin 12)) (k : ℕ) :
    (∃ f : Fin 12 → Fin k, Setoid.ker f = r) ↔ Nat.card (Quotient r) ≤ k := by
  classical
  constructor
  · rintro ⟨f, rfl⟩
    simpa using Nat.card_le_card_of_injective (Setoid.kerLift f) (Setoid.kerLift_injective f)
  · intro h
    have he : Nonempty ((Quotient r) ↪ Fin k) := by
      rw [Function.Embedding.nonempty_iff_card_le, ← Nat.card_eq_fintype_card, Fintype.card_fin]
      exact h
    obtain ⟨e⟩ := he
    refine ⟨fun x => e (Quotient.mk r x), ?_⟩
    apply Setoid.ext
    intro x y
    change e (Quotient.mk r x) = e (Quotient.mk r y) ↔ _
    rw [e.injective.eq_iff, Quotient.eq]

/-- Two labelings lie in one orbit exactly when a face symmetry identifies their partitions. -/
theorem labeling_orbit_iff {k : ℕ} (ρ : G →* Equiv.Perm (Fin 12)) (f h : Fin 12 → Fin k) :
    letI := coloringAction ρ k
    MulAction.orbitRel (G × Equiv.Perm (Fin k)) (Fin 12 → Fin k) h f ↔
      ∃ g : G, Setoid.ker (fun x => f ((ρ g).symm x)) = Setoid.ker h := by
  let action := coloringAction ρ k
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, s⟩, heq⟩
    exact ⟨g, (ker_eq_iff_rename _ _).2 ⟨s, fun x => congrFun heq x⟩⟩
  · rintro ⟨g, hker⟩
    obtain ⟨s, hs⟩ := (ker_eq_iff_rename _ _).1 hker
    exact ⟨(g, s), funext hs⟩

end Dodeca325460

namespace Dodeca325460

/-- Express the fixed-coloring character using only the two permutations' cycle lengths. -/
private theorem colorings_on_face {k : ℕ} (g : Equiv.Perm (Fin 12)) (s : Equiv.Perm (Fin k)) :
    Nat.card {f : Fin 12 → Fin k // ∀ x, f (g x) = s (f x)} =
      ((OMA.S_mo_325460.faceCycles g).map
        (fixedColors (partitionProfile k (partitionOfPerm s)))).prod := by
  have h : (fun d => (s.partition.parts.filter (· ∣ d)).sum) =
      fixedColors (partitionProfile k (partitionOfPerm s)) := by
    funext d
    rw [fixedColors_partitionProfile, partitionOfPerm_parts]
  rw [card_intertwining, h]
  rfl

/-- Applying Burnside first to the face cycle index and then to the color conjugacy classes
gives the computable average for every number of colors needed in the tables. -/
theorem atMost_eq_upTo {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) {C : List (ℕ × CycleType)}
    (hidx : OMA.S_mo_325460.hasFaceCycleIndex ρ C) (k : ℕ) (hk : k ≤ 12) :
    atMost ρ k = upTo C k := by
  classical
  have hcard : Fintype.card G = (C.map Prod.fst).sum := by
    simpa using hidx (fun _ => 1)
  let weight (colors : CycleType) :=
    (C.map (fun (count, faces) => count * fixedColorings faces colors)).sum
  have hgroup (s : Equiv.Perm (Fin k)) :
      (∑ g : G, Nat.card {f : Fin 12 → Fin k // ∀ x, f (ρ g x) = s (f x)}) =
        weight (partitionProfile k (partitionOfPerm s)) := by
    simp_rw [colorings_on_face]
    have h := hidx (fun M => (M.map (fixedColors (partitionProfile k (partitionOfPerm s)))).prod)
    change _ = (C.map (fun (count, faces) =>
      count * ((expandProfile faces).map (fixedColors (partitionProfile k (partitionOfPerm s)))).prod)).sum at h
    simpa only [← fixedColorings_eq_expanded] using h
  have numerator :
      Fintype.card G * k.factorial * atMost ρ k =
        ((colorTypes k k).map (fun colors =>
          (k.factorial / centralizerSize colors) * weight colors)).sum := by
    rw [atMost_burnside, Finset.sum_comm]
    simp_rw [hgroup]
    exact sum_perm_profiles k hk weight
  unfold upTo
  change atMost ρ k =
    ((colorTypes k k).map (fun colors =>
      (k.factorial / centralizerSize colors) * weight colors)).sum /
        ((C.map Prod.fst).sum * k.factorial)
  rw [← numerator, ← hcard, Nat.mul_div_cancel_left _
    (Nat.mul_pos Fintype.card_pos (Nat.factorial_pos k))]

theorem partitionCounts_eq_table {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm (Fin 12)) {C : List (ℕ × CycleType)}
    (hidx : OMA.S_mo_325460.hasFaceCycleIndex ρ C) :
    OMA.S_mo_325460.partitionCounts ρ = (List.range 12).map (fun i => exactly C (i + 1)) := by
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  change atMost ρ (i + 1) - atMost ρ i = upTo C (i + 1) - upTo C (i + 1 - 1)
  rw [atMost_eq_upTo ρ hidx _ (by omega), atMost_eq_upTo ρ hidx _ (by omega)]
  rfl

end Dodeca325460

open Dodeca325460

theorem OMA.solution : type_of% @OMA.S_mo_325460.main := by
  intro G _ _ ρ
  constructor
  · intro h
    exact (partitionCounts_eq_table ρ h).trans rotation_counts
  · intro h
    exact (partitionCounts_eq_table ρ h).trans full_counts
