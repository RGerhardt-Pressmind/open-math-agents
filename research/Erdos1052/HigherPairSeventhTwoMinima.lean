import B7Refined13
import B6UpperPriority
import B6UpperWire

/-! The two surviving repeated prime minima in the 128th-power branch. -/
namespace OMA.HigherPair.Seven.Pair
open Finset

def after_chains : List ℕ := [2707,3709]

theorem actual : ∀ z b : ℕ,
  ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → b=7 → z∈after_chains := by
  intro z b n S
  dsimp only
  intro zp lo hi good hs mz minz cap geo adm mass div allN small known rank lb ub u ou eu pos oddM md len vals card hb
  have prev := Refined.actual z b n S zp lo hi good hs mz minz cap geo adm mass div allN small known rank lb ub u ou eu pos oddM md len vals card hb
  have exclude := OMA.HigherPair.Upper.no_sparse_min good hs mz lo hi minz card geo adm mass div allN small known
  have table : ∀v∈Refined.after_chains, v∈after_chains ∨ v=2971 ∨ v=4091 ∨ v=4591 ∨ v=5297 ∨ v=5573 ∨ v=5581 ∨ v=6217 ∨ v=8539 ∨ v=8689 ∨ v=9319 ∨ v=9901 := by decide +kernel
  rcases table z prev with keep|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact keep
  · exact (exclude OMA.HigherPair.Upper.sparse2971).elim
  · exact (exclude OMA.HigherPair.Upper.sparse4091).elim
  · exact (exclude OMA.HigherPair.Upper.sparse4591).elim
  · exact (exclude OMA.HigherPair.Upper.sparse5297).elim
  · exact (exclude OMA.HigherPair.Upper.sparse5573).elim
  · exact (exclude OMA.HigherPair.Upper.sparse5581).elim
  · exact (exclude OMA.HigherPair.Upper.sparse6217).elim
  · exact (exclude OMA.HigherPair.Upper.sparse8539).elim
  · exact (exclude OMA.HigherPair.Upper.sparse8689).elim
  · exact (exclude OMA.HigherPair.Upper.sparse9319).elim
  · exact (exclude OMA.HigherPair.Upper.sparse9901).elim

theorem registered_zero : ∀ z b : ℕ, b=7 → z∉after_chains → ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → (4≤b ∧ z≤12662 ∧
      (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r)) ∧
      (∃q∈n.primeFactors, n.factorization q=1 ∧
        (q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=2 → q+1=4*z))) → a≤0 := by
  intro z b hb outside n S
  dsimp only
  intro zp lo hi good hs mz minz cap geo adm mass div allN small known rank lb ub u ou eu pos oddM md len vals card _
  exact (outside (actual z b n S zp lo hi good hs mz minz cap geo adm mass div allN small known rank lb ub u ou eu pos oddM md len vals card hb)).elim


end OMA.HigherPair.Seven.Pair
#print axioms OMA.HigherPair.Seven.Pair.actual
#print axioms OMA.HigherPair.Seven.Pair.registered_zero
