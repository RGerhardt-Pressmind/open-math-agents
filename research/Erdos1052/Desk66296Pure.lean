import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Thirteen43NoMixedIndex

/-!
# The exact pure remainder of the registered 257-supplier deep task

The mixed alternative in H4 of Left to Solve PR 66296 has empty physical
support. The other alternative, including both prime terminals and their
order bounds, is the whole remaining uniform bound.
-/
namespace OMA.Thirteen43Desk66296
open Finset

private theorem restore {b : ℕ} {W : Finset ℕ}
    (pr : ∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) :
    (∀r∈insert 257 W,Thirteen43Component.Allowed r) ∧ Thirteen43Component.Balance b (insert 257 W) := by
  have fresh : 257∉W := fun mem=>(pr _ mem).2 (by decide)
  constructor
  · intro r mem
    rcases mem_insert.mp mem with rfl|old
    · decide +kernel
    · obtain ⟨pp,off⟩ := pr r old
      simp only [mem_insert,mem_singleton,not_or] at off
      exact ⟨pp,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or]; tauto⟩
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 129*((2^b+1)*2^20*(∏r∈W,(r+1))) := by ring
      _ = _ := by rw [bal];ring

/-- The unchanged pure branch from H4. -/
def Pure : Prop :=
  ∃M:ℕ,∀(b:ℕ)(W:Finset ℕ), 16≤b →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), b%(2*d)≠d) →
    (∀r∈W,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) →
    (∀r∈W,¬11∣r+1 ∧ ¬43∣r+1) →
    (23∈W ∨ 31∈W ∨ 47∈W) →
    (¬11∣2^b+1 ∧ ¬43∣2^b+1) →
    ((2^b+1)*2^20*(∏r∈W,(r+1))=2^(b+1)*(3^7*257)*(∏r∈W,r)) →
    (∃k:ℕ,20≤k ∧ b=2^k ∧ ¬(2^b+1).Prime ∧
        (∃r∈W,∃s∈W,r≠s ∧ r∣2^b+1 ∧ s∣2^b+1 ∧ 4*b∣r-1 ∧ 4*b∣s-1)) →
    b≤M

theorem h4_iff_pure : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H4 ↔ Pure := by
  constructor
  · rintro ⟨M,bound⟩
    exact ⟨M,fun b W low sieve pr off small seed bal pure=>bound b W low sieve pr off small seed bal (.inl pure)⟩
  · rintro ⟨M,bound⟩
    refine ⟨M,?_⟩
    intro b W low sieve pr off small seed bal options
    rcases options with pure|⟨h,p,e,hl,pp,p2,ep,shape,_⟩
    · exact bound b W low sieve pr off small seed bal pure
    · obtain ⟨allowed,restored⟩ := restore pr bal
      have kl : 4≤2^h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤h)
      have qt : 1<p^e := one_lt_pow₀ pp.one_lt ep.ne'
      exact (Thirteen43FermatTail.no_deep_mixed kl qt ((pp.odd_of_ne_two p2).pow) shape allowed restored).elim

end OMA.Thirteen43Desk66296

#print axioms OMA.Thirteen43Desk66296.h4_iff_pure
