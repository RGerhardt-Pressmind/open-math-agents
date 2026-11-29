import OMAStatements.S_mo_426999

/-!
# Area enumeration for partitions below a rational diagonal

Choosing the first row length gives a disjoint decomposition of the diagrams.
Each row of length `t` contributes `X ^ t`. The same transfer has two finite
implementations: a matrix product and a table of successive prefix sums.

Source: https://mathoverflow.net/questions/426999/
-/

namespace Flaechen426999

open Finset Polynomial OMA.S_mo_426999
open scoped BigOperators Matrix

/-- All length-prescribed vectors of row sizes, including trailing zeroes. -/
def rowWords : List ℕ → ℕ → Finset (List ℕ)
  | [], _ => {[]}
  | b :: bs, cap => (Finset.range (min b cap + 1)).biUnion fun t =>
      (rowWords bs t).image (List.cons t)

theorem fits_cons_iff {b cap t : ℕ} {bs w : List ℕ} :
    Fits (b :: bs) cap (t :: w) ↔ t ≤ min b cap ∧ Fits bs t w := by
  constructor
  · rintro ⟨hf, hm⟩
    exact ⟨le_min (List.forall₂_cons.mp hf).1 ((List.pairwise_cons.mp hm).1 t List.mem_cons_self),
      (List.forall₂_cons.mp hf).2, (List.pairwise_cons.mp hm).2⟩
  · rintro ⟨ht, hf, hm⟩
    have htcap := ht.trans (min_le_right _ _)
    refine ⟨List.forall₂_cons.mpr ⟨ht.trans (min_le_left _ _), hf⟩, List.pairwise_cons.mpr ⟨?_, hm⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact htcap
    · exact ((List.pairwise_cons.mp hm).1 a ha).trans htcap

theorem mem_rowWords {bs w : List ℕ} {cap : ℕ} : w ∈ rowWords bs cap ↔ Fits bs cap w := by
  induction bs generalizing cap w with
  | nil => cases w <;> simp [rowWords, Fits]
  | cons b bs ih =>
    cases w with
    | nil => simp [rowWords, Fits]
    | cons t w =>
      simp [rowWords, fits_cons_iff, Finset.mem_biUnion, ih]

private theorem rowHeads_disjoint (bs : List ℕ) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun t => (rowWords bs t).image (List.cons t)) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hza
  obtain ⟨v, _, h⟩ := Finset.mem_image.mp hzb
  exact hab (List.cons.inj h).1.symm

/-- Each vector contributes one monomial whose exponent is its area. -/
theorem rowPolynomial_eq_sum (bs : List ℕ) (cap : ℕ) :
    rowPolynomial bs cap = ∑ w ∈ rowWords bs cap, (X : Polynomial ℕ) ^ w.sum := by
  induction bs generalizing cap with
  | nil => simp [rowPolynomial, rowWords]
  | cons b bs ih =>
    rw [rowPolynomial, rowWords, Finset.sum_biUnion (rowHeads_disjoint bs _)]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_image (List.cons_injective (a := t)).injOn, ih, Finset.mul_sum]
    simp [pow_add]

/-- Coefficient extraction counts precisely the admissible vectors of the
given area. This includes area zero and an empty list of row bounds. -/
theorem coeff_rowPolynomial (bs : List ℕ) (cap x : ℕ) :
    (rowPolynomial bs cap).coeff x = shapeCount bs cap x := by
  have hs : {w : List ℕ | Fits bs cap w ∧ w.sum = x} =
      (((rowWords bs cap).filter (fun w => w.sum = x) : Finset (List ℕ)) : Set (List ℕ)) := by
    ext w
    simp [mem_rowWords]
  rw [rowPolynomial_eq_sum, shapeCount, hs, Set.ncard_coe_finset, Finset.card_filter]
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, eq_comm]

private noncomputable def partialRow (b : ℕ) (f : ℕ → Polynomial ℕ) (k : ℕ) :
    Polynomial ℕ :=
  ∑ t ∈ range k, if t ≤ b then X ^ t * f t else 0

private theorem partialRow_succ (b : ℕ) (f : ℕ → Polynomial ℕ) (k : ℕ) :
    partialRow b f (k + 1) =
      partialRow b f k + if k ≤ b then X ^ k * f k else 0 := by
  simp [partialRow, sum_range_succ]

private theorem partialRow_eq (b h : ℕ) (f : ℕ → Polynomial ℕ) :
    partialRow b f (h + 1) = ∑ t ∈ range (min b h + 1), X ^ t * f t := by
  have hw : (range (h + 1)).filter (· ≤ b) = range (min b h + 1) := by
    ext i
    simp
    omega
  simp only [partialRow, ← sum_filter, hw]

private theorem rowPrefix_length (b k : ℕ) (mon acc : Polynomial ℕ)
    (vs : List (Polynomial ℕ)) : (rowPrefix b k mon acc vs).length = vs.length := by
  induction vs generalizing k mon acc with
  | nil => rfl
  | cons v vs ih => simp [rowPrefix, ih]

private theorem rowPrefix_get (b : ℕ) (f : ℕ → Polynomial ℕ) (vs : List (Polynomial ℕ))
    (k : ℕ) (hv : ∀ j, j < vs.length → vs.getD j 0 = f (k + j))
    (i : ℕ) (hi : i < vs.length) :
    (rowPrefix b k (X ^ k) (partialRow b f k) vs).getD i 0 = partialRow b f (k + i + 1) := by
  induction vs generalizing k i with
  | nil => simp at hi
  | cons v vs ih =>
    have hv0 : v = f k := by simpa using hv 0 (by simp)
    have hvs (j : ℕ) (hj : j < vs.length) : vs.getD j 0 = f ((k + 1) + j) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hv (j + 1) (by simpa using hj)
    subst v
    cases i with
    | zero => simp [rowPrefix, partialRow_succ]
    | succ i =>
      have h := ih (k + 1) hvs i (by simpa using hi)
      simpa only [rowPrefix, List.getD_cons_succ, ← pow_succ, ← partialRow_succ,
          Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem areaTable_length (bs : List ℕ) (w : ℕ) :
    (areaTable bs w).length = w + 1 := by
  induction bs with
  | nil => simp [areaTable]
  | cons b bs ih => simp [areaTable, rowPrefix_length, ih]

theorem areaTable_get (bs : List ℕ) (width h : ℕ) (hh : h ≤ width) :
    (areaTable bs width).getD h 0 = rowPolynomial bs h := by
  induction bs generalizing h with
  | nil =>
    simp [areaTable, rowPolynomial, show h < width + 1 by omega]
  | cons b bs ih =>
    have hv (j : ℕ) (hj : j < (areaTable bs width).length) :
        (areaTable bs width).getD j 0 = rowPolynomial bs (0 + j) := by
      rw [Nat.zero_add]
      apply ih
      rw [areaTable_length] at hj
      omega
    have hlt : h < (areaTable bs width).length := by rw [areaTable_length]; omega
    have hget := rowPrefix_get b (rowPolynomial bs) (areaTable bs width) 0 hv h hlt
    simpa [areaTable, rowPolynomial, partialRow_eq, show partialRow b (rowPolynomial bs) 0 = 0 by
      simp [partialRow]] using hget

theorem areaPolynomial_eq_rowPolynomial (bs : List ℕ) (cap : ℕ) :
    areaPolynomial bs cap = rowPolynomial bs cap :=
  areaTable_get bs cap cap (le_refl cap)

/-- The transition from height `h` to a row of height `t` and area `t`. -/
noncomputable def transferMatrix (H b : ℕ) :
    Matrix (Fin (H + 1)) (Fin (H + 1)) (Polynomial ℕ) :=
  fun h t => if t.val ≤ h.val ∧ t.val ≤ b then Polynomial.X ^ t.val else 0

theorem transferMatrix_mulVec (H b : ℕ) (v : ℕ → Polynomial ℕ) (h : Fin (H + 1)) :
    (transferMatrix H b *ᵥ fun t => v t.val) h =
      ∑ t ∈ Finset.range (min b h.val + 1), Polynomial.X ^ t * v t := by
  change (∑ t : Fin (H + 1), (if t.val ≤ h.val ∧ t.val ≤ b then Polynomial.X ^ t.val else 0)
    * v t.val) = _
  simp_rw [ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun t => if t ≤ h.val ∧ t ≤ b then Polynomial.X ^ t * v t else 0)]
  have hset : (Finset.range (H + 1)).filter (fun t => t ≤ h.val ∧ t ≤ b) =
      Finset.range (min b h.val + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have hh := h.isLt
    omega
  rw [← Finset.sum_filter, hset]

/-- One finite matrix product gives all initial heights at most `H` at once. -/
theorem matrixProduct_vector (H : ℕ) (bs : List ℕ) :
    (bs.map (transferMatrix H)).prod *ᵥ (fun _ => 1) =
      fun h => rowPolynomial bs h.val := by
  induction bs with
  | nil => simp [rowPolynomial]
  | cons b bs ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih]
    funext h
    exact transferMatrix_mulVec H b (rowPolynomial bs) h

theorem matrixProduct_eq_rowPolynomial (bs : List ℕ) {cap H : ℕ} (hcap : cap ≤ H) :
    ((bs.map (transferMatrix H)).prod *ᵥ fun _ => 1) ⟨cap, by omega⟩ =
      rowPolynomial bs cap :=
  congrFun (matrixProduct_vector H bs) ⟨cap, by omega⟩

/-- The right boundary of the rational diagonal as a direct product of `m` transfers. -/
theorem diagonalMatrixProduct (m n : ℕ) :
    (((diagonalBounds m n).map (transferMatrix n)).prod *ᵥ fun _ => 1) ⟨n, by omega⟩ =
      rowPolynomial (diagonalBounds m n) n :=
  matrixProduct_eq_rowPolynomial _ (le_refl n)

/-- The generating polynomial computed by the prefix-sum table, for arbitrary row bounds. -/
theorem coeff_areaPolynomial (bs : List ℕ) (cap x : ℕ) :
    (areaPolynomial bs cap).coeff x = shapeCount bs cap x := by
  rw [areaPolynomial_eq_rowPolynomial]
  exact coeff_rowPolynomial bs cap x

end Flaechen426999

theorem OMA.solution : type_of% @OMA.S_mo_426999.main := by
  intro m n _ _ _ x
  exact Flaechen426999.coeff_areaPolynomial _ _ _
