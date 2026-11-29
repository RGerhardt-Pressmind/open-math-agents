import OMAStatements.S_mo_184406

namespace Orthogonal184406

open Matrix OMA.S_mo_184406

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a complex orthogonal matrix the real and imaginary column Gram matrices differ by one. -/
theorem real_gram (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1) :
    columnGram (Q.map Complex.re) = 1 + columnGram (Q.map Complex.im) := by
  ext i j
  have h := congrArg (fun A : Sq ι ℂ => (A i j).re) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.re_sum, Complex.mul_re,
    Finset.sum_sub_distrib, Matrix.one_apply] at h
  simp only [columnGram, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply]
  split_ifs at * <;> norm_num at h ⊢ <;> linarith

omit [DecidableEq ι] in
theorem conjugate_re (T : Sq ι ℝ) (Q : Sq ι ℂ) :
    (conjugate T Q).map Complex.re = Tᵀ * Q.map Complex.re * T := by
  ext i j
  simp only [conjugate, Matrix.map_apply, Matrix.mul_apply, Complex.re_sum,
    Complex.re_mul_ofReal, Complex.re_ofReal_mul]

omit [DecidableEq ι] in
theorem conjugate_im (T : Sq ι ℝ) (Q : Sq ι ℂ) :
    (conjugate T Q).map Complex.im = Tᵀ * Q.map Complex.im * T := by
  ext i j
  simp only [conjugate, Matrix.map_apply, Matrix.mul_apply, Complex.im_sum,
    Complex.im_mul_ofReal, Complex.im_ofReal_mul]

theorem gram_conjugate (T A : Sq ι ℝ) (hT : T * Tᵀ = 1) :
    columnGram (Tᵀ * A * T) = Tᵀ * columnGram A * T := by
  simp only [columnGram, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = Tᵀ * Aᵀ * (T * Tᵀ) * A * T := by noncomm_ring
    _ = _ := by rw [hT]; noncomm_ring

/-- Real spectral diagonalization, with both ordinary orthogonality equations. -/
theorem diagonalize {H : Sq ι ℝ} (h : H.IsSymm) :
    ∃ T : Sq ι ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ (Tᵀ * H * T).IsDiag := by
  have he : H.IsHermitian := by simpa only [Matrix.IsHermitian, Matrix.IsSymm,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let U := he.eigenvectorUnitary
  refine ⟨U, ?_, ?_, ?_⟩
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self U
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self U
  · have hd := he.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hd
    exact hd.symm ▸ Matrix.isDiag_diagonal _

theorem both_grams (T : Sq ι ℝ) (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1)
    (hT : Tᵀ * T = 1) (hT' : T * Tᵀ = 1) :
    columnGram ((conjugate T Q).map Complex.re) = 1 + Tᵀ * columnGram (Q.map Complex.im) * T ∧
    columnGram ((conjugate T Q).map Complex.im) = Tᵀ * columnGram (Q.map Complex.im) * T := by
  constructor
  · rw [conjugate_re, gram_conjugate _ _ hT', real_gram _ hQ, mul_add, add_mul, mul_one, hT]
  · rw [conjugate_im, gram_conjugate _ _ hT']

theorem definite (Q : Sq ι ℂ) (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq ι ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ normal (conjugate T Q) := by
  obtain ⟨T, ht, ht', hd⟩ := diagonalize (Matrix.isSymm_transpose_mul_self (Q.map Complex.im))
  have hg := both_grams T Q hQ ht ht'
  exact ⟨T, ht, ht', hg.1 ▸ (Matrix.isDiag_one.add hd), hg.2 ▸ hd⟩

end Orthogonal184406

namespace Orthogonal184406

open Matrix OMA.S_mo_184406

theorem indefinite (p q : ℕ) (Q : Sq (Fin p ⊕ Fin q) ℂ) (hQ : Qᵀ * Q = 1) :
    ∃ T : Sq (Fin p ⊕ Fin q) ℝ, Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧
        Tᵀ * signature p q * T = signature p q ∧ normalBlocks (conjugate T Q) := by
  let H := columnGram (Q.map Complex.im)
  have hs : H.IsSymm := Matrix.isSymm_transpose_mul_self _
  obtain ⟨A, ha, ha', hA⟩ := diagonalize (hs.submatrix (Sum.inl : Fin p → _))
  obtain ⟨B, hb, hb', hB⟩ := diagonalize (hs.submatrix (Sum.inr : Fin q → _))
  let T : Sq (Fin p ⊕ Fin q) ℝ := fromBlocks A 0 0 B
  have ht : Tᵀ * T = 1 := by
    simp [T, fromBlocks_transpose, fromBlocks_multiply, ha, hb, fromBlocks_one]
  have ht' : T * Tᵀ = 1 := by
    simp [T, fromBlocks_transpose, fromBlocks_multiply, ha', hb', fromBlocks_one]
  refine ⟨T, ht, ht', ?_, ?_⟩
  · simp [T, signature, fromBlocks_transpose, fromBlocks_multiply, ha, hb]
  · obtain ⟨hr, hi⟩ := both_grams T Q hQ ht ht'
    have hn₁ : (Tᵀ * H * T).toBlocks₁₁.IsDiag := by
      rw [← fromBlocks_toBlocks H]
      simp only [T, fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, toBlocks_fromBlocks₁₁]
      exact hA
    have hn₂ : (Tᵀ * H * T).toBlocks₂₂.IsDiag := by
      rw [← fromBlocks_toBlocks H]
      simp only [T, fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, toBlocks_fromBlocks₂₂]
      exact hB
    unfold normalBlocks
    change (columnGram ((conjugate T Q).map Complex.re)).toBlocks₁₁.IsDiag ∧
      (columnGram ((conjugate T Q).map Complex.re)).toBlocks₂₂.IsDiag ∧
      (columnGram ((conjugate T Q).map Complex.im)).toBlocks₁₁.IsDiag ∧
      (columnGram ((conjugate T Q).map Complex.im)).toBlocks₂₂.IsDiag
    rw [hr, hi]
    refine ⟨?_, ?_, hn₁, hn₂⟩
    · intro i j hij
      change (1 : Sq (Fin p ⊕ Fin q) ℝ) (.inl i) (.inl j) +
        (Tᵀ * H * T) (.inl i) (.inl j) = 0
      simpa [Matrix.one_apply, hij, Matrix.toBlocks₁₁] using hn₁ hij
    · intro i j hij
      change (1 : Sq (Fin p ⊕ Fin q) ℝ) (.inr i) (.inr j) +
        (Tᵀ * H * T) (.inr i) (.inr j) = 0
      simpa [Matrix.one_apply, hij, Matrix.toBlocks₂₂] using hn₂ hij

end Orthogonal184406

namespace Orthogonal184406
open Matrix OMA.S_mo_184406

/-- A hyperbolic plane rotation followed by a real rotation of two columns. -/
private noncomputable def exampleThree : Sq (Fin 3) ℂ :=
  !![1, 3 * Complex.I / 4, -(3 / 4); -3 * Complex.I / 5, 5 / 4, 9 * Complex.I / 20;
     3 / 5, 0, 4 / 5]

private theorem exampleThree_orthogonal : exampleThreeᵀ * exampleThree = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [exampleThree, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]

private theorem exampleThree_gram :
    columnGram (exampleThree.map Complex.im) 0 2 = -(27 / 100 : ℝ) := by
  norm_num [exampleThree, columnGram, Matrix.mul_apply, Fin.sum_univ_succ, Complex.mul_im,
    Complex.div_im, Complex.normSq_apply]
  change 3 / 5 * (9 * Complex.I / 20).im = 27 / 100
  norm_num [Complex.div_im, Complex.mul_im, Complex.normSq_apply]

/-- The slice omits an explicit orthogonal matrix in every dimension at least three. -/
theorem strict_slice (r : ℕ) :
    ∃ Q : Sq (Fin 3 ⊕ Fin r) ℂ, Qᵀ * Q = 1 ∧ ¬ normal Q := by
  let Q : Sq (Fin 3 ⊕ Fin r) ℂ := fromBlocks exampleThree 0 0 1
  refine ⟨Q, ?_, ?_⟩
  · simp [Q, fromBlocks_transpose, fromBlocks_multiply, exampleThree_orthogonal, fromBlocks_one]
  · intro hn
    have h := hn.2 (i := Sum.inl (0 : Fin 3)) (j := Sum.inl (2 : Fin 3)) (by simp)
    change columnGram (Q.map Complex.im) (.inl 0) (.inl 2) = 0 at h
    have hh : columnGram (Q.map Complex.im) (Sum.inl 0) (Sum.inl 2) =
        columnGram (exampleThree.map Complex.im) 0 2 := by
      simp [Q, columnGram, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hh, exampleThree_gram] at h
    norm_num at h

end Orthogonal184406

namespace Orthogonal184406
open Matrix OMA.S_mo_184406

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The displayed conjugation stays inside the complex orthogonal group. -/
theorem conjugate_orthogonal (T : Sq ι ℝ) (Q : Sq ι ℂ)
    (ht : Tᵀ * T = 1) (ht' : T * Tᵀ = 1) (hq : Qᵀ * Q = 1) :
    (conjugate T Q)ᵀ * conjugate T Q = 1 := by
  let f := Complex.ofRealHom.mapMatrix (m := ι)
  have h1 : (Tᵀ.map Complex.ofReal) * T.map Complex.ofReal = 1 := by
    change f _ * f _ = 1
    simpa only [map_mul, map_one] using congrArg f ht
  have h2 : T.map Complex.ofReal * (Tᵀ.map Complex.ofReal) = 1 := by
    change f _ * f _ = 1
    simpa only [map_mul, map_one] using congrArg f ht'
  unfold conjugate
  simp only [Matrix.transpose_mul, Matrix.transpose_map, transpose_transpose]
  calc
    _ = (Tᵀ.map Complex.ofReal) * Qᵀ *
        (T.map Complex.ofReal * Tᵀ.map Complex.ofReal) * Q * T.map Complex.ofReal := by
          noncomm_ring
    _ = (Tᵀ.map Complex.ofReal) * (Qᵀ * Q) * T.map Complex.ofReal := by rw [h2]; noncomm_ring
    _ = 1 := by simpa only [hq, Matrix.mul_one] using h1

/-- On a fixed conjugacy orbit, all admissible imaginary Gram diagonals have
the same multiset of entries, determined by the original matrix. -/
theorem characteristic_slice (T : Sq ι ℝ) (Q : Sq ι ℂ) (ht' : T * Tᵀ = 1)
    (h : (columnGram ((conjugate T Q).map Complex.im)).IsDiag) :
    (columnGram (Q.map Complex.im)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((columnGram ((conjugate T Q).map Complex.im)) i i)) := by
  let G := columnGram (Q.map Complex.im)
  have hh : (Tᵀ * G * T).charpoly = G.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← mul_assoc, ht', one_mul]
  have htrans : columnGram ((conjugate T Q).map Complex.im) = Tᵀ * G * T := by
    rw [conjugate_im, gram_conjugate _ _ ht']
  rw [← hh, ← htrans, ← h.diagonal_diag, Matrix.charpoly_diagonal]
  simp

end Orthogonal184406

namespace Orthogonal184406
open Matrix OMA.S_mo_184406

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rightHalf_neg {z : ℂ} (h : ¬ rightHalf z) : rightHalf (-z) := by
  simp only [rightHalf, Complex.neg_re, Complex.neg_im] at *
  rcases lt_trichotomy z.re 0 with hlt | heq | hgt
  · exact Or.inl (by linarith)
  · right
    refine ⟨by linarith, ?_⟩
    have := fun (h' : 0 ≤ z.im) => h (Or.inr ⟨heq, h'⟩)
    exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge this))
  · exact (h (.inl hgt)).elim

theorem diagonal_conjugate (e : ι → ℝ) (S : Sq ι ℂ) (i j : ι) :
    conjugate (diagonal e) S i j = (e i : ℂ) * S i j * (e j : ℂ) := by
  simp only [conjugate, Matrix.diagonal_transpose, Matrix.diagonal_map Complex.ofReal_zero,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem choose_signs (a : Option ι) (S : Sq ι ℂ) :
    ∃ e : ι → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ rowOriented a (conjugate (diagonal e) S) := by
  classical
  cases a with
  | none => exact ⟨fun _ => 1, fun _ => .inl rfl, by simp [rowOriented]⟩
  | some b =>
    let e (j : ι) : ℝ := if j = b ∨ rightHalf (S b j) then 1 else -1
    have eb : e b = 1 := by simp [e]
    refine ⟨e, fun j => by by_cases h : j = b ∨ rightHalf (S b j) <;> simp [e, h], ?_⟩
    intro i hi j hij
    have hib : i = b := by simpa [eq_comm] using hi
    subst i
    rw [diagonal_conjugate, eb]
    by_cases h : rightHalf (S b j)
    · simp [e, h]
    · simpa [e, Ne.symm hij, h] using rightHalf_neg h

theorem signed_orthogonal {e : ι → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) :
    diagonal e * diagonal e = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst j
    rcases he i with h | h <;> simp [h]
  · simp [h]

theorem conjugate_comp (A B : Sq ι ℝ) (Q : Sq ι ℂ) :
    conjugate (A * B) Q = conjugate B (conjugate A Q) := by
  have cast_mul (C D : Sq ι ℝ) :
      (C * D).map Complex.ofReal = C.map Complex.ofReal * D.map Complex.ofReal :=
    (Complex.ofRealHom.mapMatrix (m := ι)).map_mul C D
  simp only [conjugate, transpose_mul, cast_mul]
  noncomm_ring

theorem signed_grams {e : ι → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) (S : Sq ι ℂ) :
    columnGram ((conjugate (diagonal e) S).map Complex.re) =
      diagonal e * columnGram (S.map Complex.re) * diagonal e ∧
    columnGram ((conjugate (diagonal e) S).map Complex.im) =
      diagonal e * columnGram (S.map Complex.im) * diagonal e := by
  have ht : diagonal e * (diagonal e)ᵀ = 1 := by
    rw [diagonal_transpose]; exact signed_orthogonal he
  constructor
  · rw [conjugate_re, gram_conjugate _ _ ht, diagonal_transpose]
  · rw [conjugate_im, gram_conjugate _ _ ht, diagonal_transpose]

theorem normal_signs {e : ι → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1)
    {S : Sq ι ℂ} (hs : normal S) : normal (conjugate (diagonal e) S) := by
  obtain ⟨hr, hi⟩ := signed_grams he S
  unfold normal
  rw [hr, hi]
  constructor
  · intro i j hij
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hs.1 hij]
  · intro i j hij
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hs.2 hij]

theorem blocks_signs {ν κ : Type*} [Fintype ν] [Fintype κ] [DecidableEq ν] [DecidableEq κ]
    {e : ν ⊕ κ → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1) {S : Sq (ν ⊕ κ) ℂ}
    (hs : normalBlocks S) : normalBlocks (conjugate (diagonal e) S) := by
  obtain ⟨hr, hi⟩ := signed_grams he S
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
  unfold normalBlocks
  dsimp only
  rw [hr, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro i j hij
    simp only [toBlocks₁₁, toBlocks₂₂, mul_diagonal, diagonal_mul]
  · change _ * (columnGram (S.map Complex.re)).toBlocks₁₁ i j * _ = 0
    simp [h₁ hij]
  · change _ * (columnGram (S.map Complex.re)).toBlocks₂₂ i j * _ = 0
    simp [h₂ hij]
  · change _ * (columnGram (S.map Complex.im)).toBlocks₁₁ i j * _ = 0
    simp [h₃ hij]
  · change _ * (columnGram (S.map Complex.im)).toBlocks₂₂ i j * _ = 0
    simp [h₄ hij]

theorem orthogonal_product (T : Sq ι ℝ) {e : ι → ℝ} (he : ∀ i, e i = 1 ∨ e i = -1)
    (ht : Tᵀ * T = 1) (ht' : T * Tᵀ = 1) :
    (T * diagonal e)ᵀ * (T * diagonal e) = 1 ∧
      (T * diagonal e) * (T * diagonal e)ᵀ = 1 := by
  have hd := signed_orthogonal he
  simp only [transpose_mul, diagonal_transpose]
  constructor
  · calc
      _ = diagonal e * (Tᵀ * T) * diagonal e := by noncomm_ring
      _ = _ := by rw [ht, mul_one, hd]
  · calc
      _ = T * (diagonal e * diagonal e) * Tᵀ := by noncomm_ring
      _ = _ := by rw [hd, mul_one, ht']

end Orthogonal184406

namespace Orthogonal184406
open Matrix OMA.S_mo_184406

private theorem signed_signature (p q : ℕ) {e : Fin p ⊕ Fin q → ℝ}
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    diagonal e * signature p q * diagonal e = signature p q := by
  have hd : (signature p q).IsDiag :=
    Matrix.IsDiag.fromBlocks Matrix.isDiag_one (by simp)
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : i = j
  · subst j
    rcases he i with h | h <;> simp [h]
  · rw [hd h]
    ring

end Orthogonal184406

open Matrix OMA.S_mo_184406 Orthogonal184406 in
theorem OMA.solution : type_of% @OMA.S_mo_184406.main := by
  refine ⟨?_, ?_, strict_slice⟩
  · intro n a Q hQ
    obtain ⟨T, ht, ht', hn⟩ := definite Q hQ
    obtain ⟨e, he, hor⟩ := choose_signs a (conjugate T Q)
    obtain ⟨hf, hf'⟩ := orthogonal_product T he ht ht'
    refine ⟨T * diagonal e, hf, hf', conjugate_orthogonal _ _ hf hf' hQ, ?_, ?_⟩
    · rw [conjugate_comp]
      exact normal_signs he hn
    · rwa [conjugate_comp]
  · intro p q a Q hQ
    obtain ⟨T, ht, ht', hJ, hn⟩ := indefinite p q Q hQ
    obtain ⟨e, he, hor⟩ := choose_signs a (conjugate T Q)
    obtain ⟨hf, hf'⟩ := orthogonal_product T he ht ht'
    refine ⟨T * diagonal e, hf, hf', ?_, conjugate_orthogonal _ _ hf hf' hQ, ?_, ?_⟩
    · calc
        _ = diagonal e * (Tᵀ * signature p q * T) * diagonal e := by
          rw [transpose_mul, diagonal_transpose]
          noncomm_ring
        _ = _ := by rw [hJ]; exact signed_signature p q he
    · rw [conjugate_comp]
      exact blocks_signs he hn
    · rwa [conjugate_comp]
