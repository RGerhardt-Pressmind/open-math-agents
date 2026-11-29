import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1

/-! Four-secant multiplicity and the residual quintic singular locus. The parent
packing estimate is due to @weed1231. We use @ubuwaits’s pencil bound. @intellicoins1 developed the univariate
line-restriction and tangent-multiplicity method used in the first leaf. -/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
open scoped Classical Finset Polynomial BigOperators

/-- A marked singularity contributes a second root on the line. A square factor
also reduces the degree required to define the same zero set. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (F : MvPolynomial (Fin 2) ℝ),
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) →
    4 + (S.filter (fun p => p ∈ L ∧
        eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ F.totalDegree ∧
      ∀ G H : MvPolynomial (Fin 2) ℝ, F = G ^ 2 * H → G.totalDegree + 4 ≤ F.totalDegree

/-- Pure quintic singular-locus question. Repeated line components are allowed.
Five-free point sets meet each such component in at most four points. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = 5 →
      (∀ G H : MvPolynomial (Fin 2) ℝ, F = G ^ 2 * H → G.totalDegree ≤ 1) →
      (S.filter fun p => eval (fun i => p i) F = 0 ∧
        eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0).card ≤ K

/-- The higher-degree incidence question with the intersection multiplicity
budget and the loss of degree from every square factor on every surviving line. -/
def H3 : Prop :=
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
  eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
  L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
  ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 6 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, Good S F L ∧ ∃ p ∈ S, p ∈ L ∧ ¬ Regular F p) →
  (∀ L ∈ A, 4 + (S.filter (fun p => p ∈ L ∧
        eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0)).card ≤ F.totalDegree ∧
      ∀ G H : MvPolynomial (Fin 2) ℝ, F = G ^ 2 * H → G.totalDegree + 4 ≤ F.totalDegree) →
  12 * A.card ≤ S.card * (S.card - 1) →
  (A.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1.H2 := by
  classical
  intro localBound singularBound large _ _ Regular tangent Good d ε he
  obtain ⟨K, quintic⟩ := singularBound
  obtain ⟨M, high⟩ := large d ε he
  obtain ⟨k, hk⟩ := exists_nat_ge ((K : ℝ) / ε)
  refine ⟨max M k, ?_⟩
  intro n hn S hSn cap F nonzero five topdeg van A good pairs
  have profile := fun L (hL : L ∈ A) => localBound S L F (good L hL).1.1 van (good L hL).1.2.1
  by_cases six : 6 ≤ F.totalDegree
  · exact high n ((le_max_left _ _).trans hn) S hSn cap F nonzero six topdeg van A good profile pairs
  have eqfive : F.totalDegree = 5 := by omega
  by_cases empty : A = ∅
  · simpa [empty] using (show (0 : ℝ) ≤ ε * (n : ℝ)^2 by positivity)
  obtain ⟨L, hL⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have noSquare (G H : MvPolynomial (Fin 2) ℝ) (h : F = G^2 * H) : G.totalDegree ≤ 1 := by
    have := (profile L hL).2 G H h
    omega
  let P := S.filter fun p => eval (fun i => p i) F = 0 ∧
    eval (fun i => p i) (pderiv 0 F) = 0 ∧ eval (fun i => p i) (pderiv 1 F) = 0
  have small : P.card ≤ K := quintic S cap F nonzero eqfive noSquare
  let pencil (p : ℝ²) := A.filter fun l => p ∈ l
  have cover : A ⊆ P.biUnion pencil := by
    intro l hl
    obtain ⟨p, hp, mem, singular⟩ := (good l hl).2
    change ¬ (_ ≠ 0 ∨ _ ≠ 0) at singular
    push_neg at singular
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,van p hp,singular⟩,
      Finset.mem_filter.mpr ⟨hl,mem⟩⟩
  have fan (p : ℝ²) (hp : p ∈ P) : (pencil p).card ≤ n := by
    have bound := pencil_bound (fun l hl => (good l hl).1.1) (Finset.mem_filter.mp hp).1
    change 3 * (pencil p).card ≤ S.card - 1 at bound
    omega
  have smallA : A.card ≤ K * n := calc
    A.card ≤ (P.biUnion pencil).card := Finset.card_le_card cover
    _ ≤ P.card * n := Finset.card_biUnion_le_card_mul P pencil n fan
    _ ≤ K * n := Nat.mul_le_mul_right _ small
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right M k).trans hn
  have hK := (div_le_iff₀ he).mp (hk.trans hkn)
  have hAn : (A.card : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast smallA
  calc
    (A.card : ℝ) ≤ (K : ℝ) * n := hAn
    _ ≤ ((n : ℝ) * ε) * n := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = ε * (n : ℝ) ^ 2 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1_H2_R1
