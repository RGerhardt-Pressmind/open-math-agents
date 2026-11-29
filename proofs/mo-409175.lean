import OMAStatements.S_mo_409175

namespace Polar409175

open Matrix Filter Topology OMA.S_mo_409175
open scoped ComplexOrder

abbrev X₀ : M := diagonal ![5, 1]
abbrev Y₀ : M := !![8, 15; 15, 40]
noncomputable abbrev W₀ : M := !![4 / 5, 3 / 5; -(3 / 5), 4 / 5]
abbrev P₀ : M := !![23, 36; 36, 77]
private abbrev R₀ : M := !![1, 2; 0, 0]

/-- Use a positive diagonal plus a positive multiple of a Gram matrix. -/
private theorem posDecomp {a b : ℂ} {c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (diagonal ![a,b] + c • (R₀ᴴ * R₀)).PosDef := by
  have hd : (diagonal ![a,b] : M).PosDef := Matrix.PosDef.diagonal
    (fun i => by fin_cases i <;> assumption)
  exact hd.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self R₀).smul hc)

theorem posX : X₀.PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem posY : Y₀.PosDef := by
  have h : Y₀ = diagonal ![1/2, 10] + (15/2 : ℝ) • (R₀ᴴ * R₀) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Y₀, R₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Complex.real_smul, map_ofNat]
  rw [h]
  exact posDecomp (by norm_num) (by norm_num) (by norm_num)

theorem posP : P₀.PosDef := by
  have h : P₀ = diagonal ![5, 5] + (18 : ℝ) • (R₀ᴴ * R₀) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P₀, R₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Complex.real_smul, map_ofNat]
  rw [h]
  exact posDecomp (by norm_num) (by norm_num) (by norm_num)

theorem unitW : W₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [W₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply, map_ofNat]

theorem factor : X₀ * Y₀ = W₀ * P₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [X₀, Y₀, P₀, W₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem nonid : W₀ ≠ 1 := by
  intro h
  have h' := congrArg (fun A : M => A 0 1) h
  norm_num [W₀, Matrix.one_apply] at h'

noncomputable abbrev timeScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem timeScale_pos (n : ℕ) : 0 < timeScale n := by unfold timeScale; positivity

theorem timeScale_lim : Tendsto timeScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem comm_smul (t : ℝ) (X Y : M) : matrixComm (t • X) Y = t • matrixComm X Y := by
  simp [matrixComm, smul_sub]

theorem normal_smul (t : ℝ) (A : M) : normalComm (t • A) = (t * t) • normalComm A := by
  simp [normalComm, matrixComm, Matrix.conjTranspose_smul, smul_sub,
    mul_smul]

end Polar409175

namespace Polar409175

open Matrix Filter Topology OMA.S_mo_409175
open scoped ComplexOrder Matrix.Norms.Operator

theorem no_vanishing_log (W : M) (hW : W ≠ 1) (H : ℕ → M)
    (hH : ∀ n, NormedSpace.exp (Complex.I • H n) = W) : ¬ Tendsto H atTop (𝓝 0) := by
  intro ht
  have hi : Tendsto (fun n => Complex.I • H n) atTop (𝓝 0) := by
    simpa using ht.const_smul Complex.I
  have he : Tendsto (fun n => NormedSpace.exp (Complex.I • H n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, NormedSpace.exp_zero] using! NormedSpace.exp_continuous.continuousAt.tendsto.comp hi
  have hw : Tendsto (fun _ : ℕ => W) atTop (𝓝 1) := by simpa only [hH] using he
  exact hW (tendsto_nhds_unique tendsto_const_nhds hw)

def crossTerm (Y A : M) : M := Y * Aᴴ + A * Y - Y * A - Aᴴ * Y

theorem mixed_normal (u t : ℝ) (Y A : M) (hY : Yᴴ = Y) :
    normalComm (u • Y + t • A) =
      (u * t) • crossTerm Y A + (t * t) • normalComm A := by
  simp only [normalComm, matrixComm, crossTerm, conjTranspose_add, conjTranspose_smul, star_trivial,
    hY, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
    ← mul_smul]
  module

end Polar409175

namespace Polar409175

open Matrix OMA.S_mo_409175
open scoped ComplexOrder ComplexConjugate

private noncomputable abbrev z : ℂ := (4 + 3 * Complex.I) / 5
private noncomputable abbrev θ : ℝ := Complex.arg z

private theorem ez : Complex.exp (Complex.I * θ) = z := by
  have h : Complex.normSq z = 1 := by
    norm_num [z, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  rw [Complex.normSq_eq_norm_sq] at h
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  simpa only [hn, Complex.ofReal_one, one_mul, mul_comm] using Complex.norm_mul_exp_arg_mul_I z

private theorem econj : Complex.exp (-(Complex.I * θ)) = conj z := by
  rw [← ez, ← Complex.exp_conj]
  simp

private noncomputable abbrev V : M := !![1, 1; Complex.I, -Complex.I]
private noncomputable abbrev V' : M := !![1/2, -Complex.I/2; 1/2, Complex.I/2]

private noncomputable def basisUnit : Mˣ where
  val := V
  inv := V'
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, V', Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf
    norm_num
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, V', Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> norm_num

/-- This explicit unitary admits a Hermitian generator, so the logarithm claim has witnesses. -/
theorem has_hermitian_generator : ∃ H : M, H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W₀ := by
  let H : M := !![0, -(Complex.I * θ); Complex.I * θ, 0]
  let e : Fin 2 → ℂ := ![Complex.I * θ, -(Complex.I * θ)]
  refine ⟨H, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  · have hrep : Complex.I • H = (basisUnit : M) * diagonal e * (↑basisUnit⁻¹ : M) := by
      change Complex.I • H = V * diagonal e * V'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
        norm_num [H, V, V', e] <;>
        ring_nf
    have he : NormedSpace.exp e = ![z, conj z] := by
      funext i
      fin_cases i <;> simp [e, ← Complex.exp_eq_exp_ℂ, ez, econj]
    rw [hrep, Matrix.exp_units_conj, Matrix.exp_diagonal, he]
    change V * diagonal ![z, conj z] * V' = W₀
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two] <;>
      norm_num [V, V', W₀, z, map_ofNat] <;>
      ring_nf <;> norm_num

end Polar409175

namespace Polar409175

open Matrix OMA.S_mo_409175
open scoped ComplexOrder ComplexConjugate

theorem real_smul_mat (r : ℝ) (A : M) : (r : ℂ) • A = r • A := by
  ext i j
  rfl

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem trace_pos_product {X Y : M} (hX : X.PosDef) (hY : Y.PosDef) : 0 < (X * Y).trace := by
  obtain ⟨B, hBu, hBh, hXB⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hX.isStrictlyPositive
  change Bᴴ = B at hBh
  rw [hXB, ← Matrix.trace_mul_cycle B Y B]
  simpa only [hBh] using
    (hY.conjTranspose_mul_mul_same (B := B) (Matrix.mulVec_injective_iff_isUnit.mpr hBu)).trace_pos

theorem cayley_two (A : M) : A * A = A.trace • A - A.det • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem complex_nonneg_cast {z : ℂ} (h : 0 ≤ z) : (z.re : ℂ) = z :=
  Complex.ext rfl (Complex.le_def.mp h).2

theorem gram_commutator {A : M} (ha : 0 ≤ A.trace) :
    let C := A - Aᴴ
    Cᴴ = -C ∧ C.trace = 0 ∧ Cᴴ * C = C.det • (1 : M) ∧ 0 ≤ C.det := by
  let C := A - Aᴴ
  change Cᴴ = -C ∧ C.trace = 0 ∧ Cᴴ * C = C.det • (1 : M) ∧ 0 ≤ C.det
  have hstar : Cᴴ = -C := by simp [C]
  have htr : C.trace = 0 := by
    simp only [C, Matrix.trace_sub, Matrix.trace_conjTranspose]
    rw [← complex_nonneg_cast ha]
    simp
  have hsq : C * C = -(C.det • (1 : M)) := by simpa only [htr, zero_smul, zero_sub] using cayley_two C
  have hgram : Cᴴ * C = C.det • (1 : M) := by rw [hstar, neg_mul, hsq, neg_neg]
  refine ⟨hstar, htr, hgram, ?_⟩
  have hd : 0 ≤ (Cᴴ * C) 0 0 := (Matrix.posSemidef_conjTranspose_mul_self C).diag_nonneg
  simpa [hgram] using hd

theorem positive_polar_numerator {X Y : M} (hX : X.PosDef) (hY : Y.PosDef) :
    let A := X * Y
    ((A.trace.re • (1 : M) - (A - Aᴴ)) * A).PosDef := by
  let A := X * Y
  have htr : 0 < A.trace := trace_pos_product hX hY
  have hdet : 0 < A.det := by
    exact (Matrix.det_mul X Y).symm ▸ mul_pos hX.det_pos hY.det_pos
  have hmatrix : (A.trace.re • (1 : M) - (A - Aᴴ)) * A =
      A.det • (1 : M) + Aᴴ * A := by
    rw [← real_smul_mat, complex_nonneg_cast htr.le, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.sub_mul, cayley_two A]
    abel
  change ((A.trace.re • (1 : M) - (A - Aᴴ)) * A).PosDef
  rw [hmatrix, ← complex_nonneg_cast hdet.le, real_smul_mat]
  exact (Matrix.PosDef.one.smul (Complex.lt_def.mp hdet).1).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)

end Polar409175

namespace Polar409175

open Matrix OMA.S_mo_409175
open scoped Matrix.Norms.Operator

/-- The real plane generated by a square root of minus the identity. -/
private noncomputable def planeHom (J : M) (hJ : J * J = -(1 : M)) : ℂ →+* M where
  toFun z := z.re • (1 : M) + z.im • J
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp [add_smul]; abel
  map_mul' x y := by
    simp only [Complex.mul_re, Complex.mul_im, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one, hJ, smul_neg]
    module

theorem exp_complex_structure (J : M) (hJ : J * J = -(1 : M)) (a : ℝ) :
    NormedSpace.exp (a • J) = Real.cos a • (1 : M) + Real.sin a • J := by
  let f := planeHom J hJ
  have hf : Continuous f := by
    change Continuous (fun z : ℂ => z.re • (1 : M) + z.im • J)
    fun_prop
  have he := NormedSpace.map_exp f hf ((a : ℂ) * Complex.I)
  change (NormedSpace.exp ((a : ℂ) * Complex.I)).re • (1 : M) +
      (NormedSpace.exp ((a : ℂ) * Complex.I)).im • J =
    NormedSpace.exp (((a : ℂ) * Complex.I).re • (1 : M) + ((a : ℂ) * Complex.I).im • J) at he
  simpa only [← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero,
    zero_smul, zero_add] using he.symm

end Polar409175

namespace Polar409175

open Matrix OMA.S_mo_409175
open scoped ComplexOrder

theorem polar_closed_form {A C : M} {t s : ℝ} (ht : 0 < t)
    (hstar : Cᴴ = -C) (hsq : C * C = -(s * s) • (1 : M))
    (hp : ((t • (1 : M) - C) * A).PosDef) :
    IsPolarFactor ((Real.sqrt (t ^ 2 + s ^ 2))⁻¹ • (t • (1 : M) + C)) A := by
  let r := Real.sqrt (t ^ 2 + s ^ 2)
  let W := r⁻¹ • (t • (1 : M) + C)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = t ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hu : r⁻¹ * (r⁻¹ * (t * t + s * s)) = 1 := by
    rw [← pow_two, ← pow_two, ← hr2]
    field_simp
  have hnum : (t • (1 : M) + C) * (t • (1 : M) - C) = (t * t + s * s) • (1 : M) := by
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hsq]
    module
  have hWstar : Wᴴ = r⁻¹ • (t • (1 : M) - C) := by
    simp [W, Matrix.conjTranspose_smul, hstar, sub_eq_add_neg]
  have hW : W * Wᴴ = 1 := by
    rw [hWstar]
    change (r⁻¹ • (t • (1 : M) + C)) * (r⁻¹ • (t • (1 : M) - C)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, hnum, ← mul_smul, ← mul_smul]
    simp only [mul_assoc, hu, one_smul]
  change W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ ∃ P : M, P.PosDef ∧ A = W * P
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr hW, Wᴴ * A, ?_, ?_⟩
  · rw [hWstar, Matrix.smul_mul]
    exact hp.smul (inv_pos.mpr hr)
  · rw [← Matrix.mul_assoc, hW, one_mul]

theorem trig_polar (t s : ℝ) (ht : 0 < t) :
    Real.cos (Real.arctan (s/t)) = t / Real.sqrt (t^2+s^2) ∧
    Real.sin (Real.arctan (s/t)) = s / Real.sqrt (t^2+s^2) := by
  have hsum : 1 + (s/t)^2 = (t^2+s^2)/t^2 := by field_simp
  have hroot : Real.sqrt (1+(s/t)^2) = Real.sqrt (t^2+s^2) / t := by
    rw [hsum, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  rw [Real.cos_arctan, Real.sin_arctan, hroot]
  constructor <;> field_simp

theorem generator_closed_form {C : M} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hstar : Cᴴ = -C) (hsq : C * C = -(s * s) • (1 : M)) (hz : s = 0 → C = 0) :
    let a := Real.arctan (s / t)
    let W := (Real.sqrt (t^2 + s^2))⁻¹ • (t • (1 : M) + C)
    let H := (-Complex.I) • ((a / s) • C)
    H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧
      H * H = a ^ 2 • (1 : M) ∧ 0 ≤ a ∧ a < Real.pi/2 ∧
      (s = 0 → C = 0 ∧ W = 1 ∧ H = 0) := by
  let a := Real.arctan (s/t)
  let r := Real.sqrt (t^2+s^2)
  let W := r⁻¹ • (t • (1 : M) + C)
  let H := (-Complex.I) • ((a/s) • C)
  change H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧
    H * H = a^2 • (1 : M) ∧ 0 ≤ a ∧ a < Real.pi/2 ∧ (s = 0 → C = 0 ∧ W = 1 ∧ H = 0)
  have ha : 0 ≤ a := Real.arctan_nonneg.mpr (div_nonneg hs ht.le)
  have hangle : a < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hHstar : H.IsHermitian := by
    change Hᴴ = H
    simp [H, Matrix.conjTranspose_smul, hstar, smul_neg, neg_smul]
  have hi : Complex.I • H = (a/s) • C := by
    simp [H, ← mul_smul]
  by_cases hs0 : s = 0
  · have hc := hz hs0
    have hw : W = 1 := by
      simp [W, r, hs0, hc, Real.sqrt_sq ht.le, ← mul_smul, ht.ne']
    have hh : H = 0 := by simp [H, hc]
    refine ⟨hHstar, ?_, ?_, ha, hangle, fun _ => ⟨hc, hw, hh⟩⟩
    · simp [hh, hw]
    · simp [hh, a, hs0]
  · let J := s⁻¹ • C
    have hJ : J * J = -(1 : M) := by
      simp only [J, Matrix.smul_mul, Matrix.mul_smul, hsq, ← mul_smul]
      have he : s⁻¹ * (s⁻¹ * -(s * s)) = -1 := by field_simp
      rw [he, neg_one_smul]
    have hc := (trig_polar t s ht).1
    have hsin := (trig_polar t s ht).2
    change Real.cos a = t/r at hc
    change Real.sin a = s/r at hsin
    refine ⟨hHstar, ?_, ?_, ha, hangle, fun h => (hs0 h).elim⟩
    · rw [hi]
      have he : (a/s) • C = a • J := by rw [show J = s⁻¹ • C from rfl, smul_smul, div_eq_mul_inv]
      rw [he, exp_complex_structure J hJ, hc, hsin]
      simp only [J, W, smul_add, ← mul_smul]
      congr 1 <;> congr 1 <;> field_simp
    · change ((-Complex.I) • ((a/s) • C)) * ((-Complex.I) • ((a/s) • C)) = _
      simp only [Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, hsq]
      match_scalars
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
      field_simp [hsc]
      ring_nf
      simp [Complex.I_sq]

theorem full_formula (X Y : M) (hX : X.PosDef) (hY : Y.PosDef) :
    let A := X * Y
    let C := matrixComm X Y
    let t := A.trace.re
    let s := Real.sqrt C.det.re
    let a := Real.arctan (s / t)
    let W := (Real.sqrt (t^2 + s^2))⁻¹ • (t • (1 : M) + C)
    let H := (-Complex.I) • ((a / s) • C)
    0 < t ∧ 0 ≤ s ∧ IsPolarFactor W A ∧ H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = W ∧
      H * H = a ^ 2 • (1 : M) ∧ 0 ≤ a ∧ a < Real.pi/2 ∧
      (s = 0 → C = 0 ∧ W = 1 ∧ H = 0) := by
  let A := X * Y
  let C := matrixComm X Y
  let t := A.trace.re
  let s := Real.sqrt C.det.re
  have hcomm : C = A - Aᴴ := by simp [C, A, matrixComm, hX.1.eq, hY.1.eq]
  have htrace : 0 < A.trace := trace_pos_product hX hY
  have ht : 0 < t := (Complex.lt_def.mp htrace).1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨hstar, -, hgram, hdet⟩ := gram_commutator htrace.le
  rw [← hcomm] at hstar hgram hdet
  have hss : s*s = C.det.re := by exact Real.mul_self_sqrt (Complex.le_def.mp hdet).1
  have hgram' : Cᴴ * C = (s*s) • (1 : M) := by
    rw [hgram, ← complex_nonneg_cast hdet, real_smul_mat, hss]
  have hsq : C * C = -(s*s) • (1 : M) := by
    have hh := hgram'
    rw [hstar, neg_mul] at hh
    rw [neg_smul, ← hh, neg_neg]
  have hz : s = 0 → C = 0 := by
    intro hs0
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    simp [hgram', hs0]
  have hp : ((t • (1 : M) - C) * A).PosDef := by rw [hcomm]; exact positive_polar_numerator hX hY
  exact ⟨ht, hs, polar_closed_form ht hstar hsq hp, generator_closed_form ht hs hstar hsq hz⟩

end Polar409175

namespace Polar409175.DimensionThree

open Matrix
open scoped ComplexOrder

abbrev M₃ := Matrix (Fin 3) (Fin 3) ℂ

private theorem valTwo {α : Type} (a : α) (f : Fin 2 → α) : vecCons a f (2 : Fin 3) = f 1 := rfl
private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide

private noncomputable abbrev upper (a b c : ℂ) : M₃ := !![1,a,b; 0,1,c; 0,0,1]
private theorem gram_pos (d : Fin 3 → ℂ) (hd : ∀ i, 0 < d i) (a b c : ℂ) :
    ((upper a b c)ᴴ * diagonal d * upper a b c).PosDef := by
  apply (Matrix.PosDef.diagonal hd).conjTranspose_mul_mul_same
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  norm_num [upper, Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private abbrev X₃ : M₃ := diagonal ![33,7,21]
private abbrev Y₃ : M₃ := !![5,9,7; 9,21,9; 7,9,20]
private noncomputable abbrev W₃ : M₃ := !![4/5,3/5,0; -(3/5),4/5,0; 0,0,1]
private noncomputable abbrev P₃ : M₃ := !![471/5,747/5,147; 747/5,1479/5,189; 147,189,420]

private theorem ypos : Y₃.PosDef := by
  let d : Fin 3 → ℂ := ![5,24/5,15/2]
  let T : M₃ := upper (9/5) (7/5) (-(3/4))
  have h : Y₃ = Tᴴ * diagonal d * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
      norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, d, T, upper, Y₃, map_ofNat]
  rw [h]
  exact gram_pos d (fun i => by fin_cases i <;> norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, d]) _ _ _

private theorem ppos : P₃.PosDef := by
  let d : Fin 3 → ℂ := ![471/5,9240/157,315/2]
  let T : M₃ := upper (249/157) (245/157) (-(3/4))
  have h : P₃ = Tᴴ * diagonal d * T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_three] <;>
      norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, d, T, upper, P₃, map_ofNat]
  rw [h]
  exact gram_pos d (fun i => by fin_cases i <;> norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, d]) _ _ _

/-- Already in dimension three no complex multiple of the commutator generates the polar factor. -/
theorem counterexample :
    ∃ X Y W P : M₃, X.PosDef ∧ Y.PosDef ∧ W ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ P.PosDef ∧
      X * Y = W * P ∧ ∀ z : ℂ, NormedSpace.exp (Complex.I • (z • (X * Y - Y * X))) ≠ W := by
  let C := X₃ * Y₃ - Y₃ * X₃
  have hx : X₃.PosDef := Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num [valTwo])
  have hw : W₃ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] <;>
      norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, W₃, Matrix.one_apply, map_ofNat]
  have hf : X₃ * Y₃ = W₃ * P₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, X₃, Y₃, W₃, P₃, Matrix.diagonal_apply] <;> decide
  have hnc : ¬ Commute C W₃ := by
    intro h
    have he := congrArg (fun Z : M₃ => Z 0 2) h.eq
    simp only [C, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three] at he
    norm_num [valTwo, zero_ne_two, one_ne_two, Ne.symm zero_ne_two, Ne.symm one_ne_two, X₃, Y₃, W₃, Matrix.diagonal_apply] at he
  refine ⟨X₃, Y₃, W₃, P₃, hx, ypos, hw, ppos, hf, ?_⟩
  intro z he
  apply hnc
  rw [← he]
  exact (((Commute.refl C).smul_right z).smul_right Complex.I).exp_right

end Polar409175.DimensionThree

namespace Polar409175

open Matrix Filter Topology OMA.S_mo_409175
open scoped ComplexOrder

noncomputable abbrev small (n : ℕ) : M := timeScale n • X₀

noncomputable abbrev large (n : ℕ) : M := ((n : ℝ) + 1) • (1 : M) + small n

theorem small_comm : Tendsto (fun n => matrixComm (small n) Y₀) atTop (𝓝 0) := by
  simp only [small, comm_smul]
  simpa using timeScale_lim.smul (tendsto_const_nhds (x := matrixComm X₀ Y₀))

theorem small_normal : Tendsto (fun n => normalComm (small n * Y₀)) atTop (𝓝 0) := by
  simp only [small, Matrix.smul_mul, normal_smul]
  simpa using (timeScale_lim.mul timeScale_lim).smul
    (tendsto_const_nhds (x := normalComm (X₀ * Y₀)))

theorem large_comm (n : ℕ) : matrixComm (large n) Y₀ = matrixComm (small n) Y₀ := by
  simp only [large, matrixComm, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  abel

private theorem scale_product (n : ℕ) : ((n : ℝ) + 1) * timeScale n = 1 := by
  unfold timeScale
  field_simp

theorem large_normal (n : ℕ) : normalComm (large n * Y₀) =
    crossTerm Y₀ (X₀ * Y₀) + (timeScale n * timeScale n) • normalComm (X₀ * Y₀) := by
  simp only [large, small, Matrix.add_mul, Matrix.smul_mul, one_mul]
  rw [mixed_normal _ _ _ _ posY.isHermitian, scale_product, one_smul]

theorem cross_nonzero : crossTerm Y₀ (X₀ * Y₀) ≠ 0 := by
  intro he
  have h := congrArg (fun U : M => U 0 0) he
  simp only [crossTerm, Matrix.add_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    Matrix.mul_apply, Fin.sum_univ_two] at h
  norm_num [X₀, Y₀, Matrix.diagonal_apply, map_ofNat] at h

theorem large_not_normal : ¬ Tendsto (fun n => normalComm (large n * Y₀)) atTop (𝓝 0) := by
  have hsmall := (timeScale_lim.mul timeScale_lim).smul
    (tendsto_const_nhds (x := normalComm (X₀ * Y₀)))
  have hc : Tendsto (fun n => normalComm (large n * Y₀)) atTop (𝓝 (crossTerm Y₀ (X₀ * Y₀))) := by
    simpa only [large_normal, zero_mul, zero_smul, add_zero] using
      (tendsto_const_nhds (x := crossTerm Y₀ (X₀ * Y₀))).add hsmall
  exact fun h => cross_nonzero (tendsto_nhds_unique hc h)

end Polar409175

open scoped ComplexOrder in
open Matrix Filter Topology OMA.S_mo_409175 Polar409175 in
theorem OMA.solution : type_of% @OMA.S_mo_409175.main := by
  refine ⟨⟨small, fun _ => Y₀, W₀, nonid, ?_, small_comm, small_normal, ?_,
      has_hermitian_generator, no_vanishing_log W₀ nonid⟩,
    ⟨large, fun _ => Y₀, ?_, ?_, large_not_normal⟩, full_formula, DimensionThree.counterexample⟩
  · intro n
    refine ⟨posX.smul (timeScale_pos n), posY, unitW, timeScale n • P₀, posP.smul (timeScale_pos n), ?_⟩
    simp only [small, Matrix.smul_mul, Matrix.mul_smul, factor]
  · exact fun h => nonid (tendsto_nhds_unique tendsto_const_nhds h)
  · intro n
    exact ⟨(Matrix.PosDef.one.smul (show (0 : ℝ) < n + 1 by positivity)).add
      (posX.smul (timeScale_pos n)), posY⟩
  · simpa only [large_comm] using small_comm
