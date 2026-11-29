import RankCut19423
import FermatComponentBudget16381

/-! Further restrictions on the rank-three 19423 case. -/
namespace OMA.Large128.Refined19423
open Finset OMA.Large128
open OMA.Large128.With16381.Uniform (component_order isolated_off oddComponent)

/-- At rank three, the dyadic order of any repeated divisor at level nine
already identifies it as the third repeated prime. -/
theorem only_third {n b e s r z : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (shape : S=insert z core) (hi : 9 ≤ s) (de : 2^s ∣ e)
    (rm : r∈S) (rd : r ∣ b^e+1) : r=z ∧ 2^(s+1) ∣ z-1 := by
  obtain ⟨rp,r2,_⟩ := (hs r).mp rm
  have ord := component_order rp r2 de rd
  have base : 2^10 ∣ r-1 := (pow_dvd_pow 2 (show 10 ≤ s+1 by omega)).trans ord
  rw [shape] at rm
  rcases mem_insert.mp rm with hit|inCore
  · exact ⟨hit,hit ▸ ord⟩
  · simp only [core,mem_insert,mem_singleton] at inCore
    rcases inCore with rfl|rfl
    · exact False.elim ((by decide +kernel : ¬2^10 ∣ firstPrime-1) base)
    · exact False.elim ((by decide +kernel : ¬2^10 ∣ secondPrime-1) base)

/-- This component is isolated when sourced at the third prime itself
or when its exponent is divisible by 2^38. -/
theorem high_clean {n b s z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (shape : S=insert z core) (lo : 25000 ≤ z) (cap : z ≤ 500004191222)
    (bp : b.Prime) (b2 : b≠2) (bn : b ∣ n) (hi : 9 ≤ s) (de : 2^s ∣ n.factorization b)
    (why : b=z ∨ 38 ≤ s) :
    let C := oddComponent n b
    C ∣ n ∧ Squarefree C ∧ (∀r : ℕ,r.Prime → r ∣ C →
      r∉S ∧ n.factorization r=1 ∧ 2^(s+1) ∣ r-1) ∧
    (∀c : ℕ,c.Prime → c ∣ n → b≠c → C.Coprime (c^n.factorization c+1)) := by
  apply isolated_off h hs bp b2 bn (by omega : 1 ≤ s) de
  intro r rm rd
  obtain ⟨hit,ord⟩ := only_third hs shape hi de rm rd
  subst r
  rcases why with same|large
  · subst b
    have epos := bp.factorization_pos_of_dvd h.2.ne' bn
    have divides : z ∣ z^n.factorization z := dvd_pow_self z epos.ne'
    exact bp.not_dvd_one ((Nat.dvd_add_iff_right divides).mpr rd)
  · have lower := Nat.le_of_dvd (show 0<z-1 by omega)
        ((pow_dvd_pow 2 (show 39 ≤ s+1 by omega)).trans ord)
    norm_num at lower
    omega

/-- An actual rank-three configuration admits a unique bounded third prime
at which the two isolation criteria apply, uniformly over all components. -/
theorem actual_three {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (size : ∀z∈S,25000 ≤ z ∧ S.card+3 ≤ z)
    (fd : ∀p∈Mass.fixed,p ∣ n) (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))  ≤  2101/2097)
    (pS : firstPrime∈S) (qS : secondPrime∈S)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r ∣ n → n.factorization r=1 → r<50000 →
      r∈insert 19423 Mass.fixed) (d19423 : 19423 ∣ n) (rank : S.card=3) :
    ∃z∈S, 25000 ≤ z ∧ z ≤ 500004191222 ∧ z∉core ∧ S=insert z core ∧
      ∀b s : ℕ,b.Prime → b≠2 → b ∣ n → 9 ≤ s → 2^s ∣ n.factorization b → (b=z ∨ 38 ≤ s) →
        let C := oddComponent n b
        C ∣ n ∧ Squarefree C ∧ (∀r : ℕ,r.Prime → r ∣ C →
          r∉S ∧ n.factorization r=1 ∧ 2^(s+1) ∣ r-1) ∧
        (∀c : ℕ,c.Prime → c ∣ n → b≠c → C.Coprime (c^n.factorization c+1)) := by
  have mass := (Kernel19423.actual h hs size fd phase adm pS localPrimes d19423).1
  obtain ⟨z,mz,lo,cap,fresh,shape⟩ := exact_three pS qS rank (fun p m => (size p m).1) mass
  exact ⟨z,mz,lo,cap,fresh,shape,fun b s bp b2 bn hi de why =>
    high_clean h hs shape lo cap bp b2 bn hi de why⟩

end OMA.Large128.Refined19423
#print axioms OMA.Large128.Refined19423.only_third
#print axioms OMA.Large128.Refined19423.high_clean
#print axioms OMA.Large128.Refined19423.actual_three
