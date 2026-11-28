import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1

/-! The registered prime-power residual equation (Erdős 1052, R2.H2.R1.H3.R1.H1)
    suffices for every fixed dyadic-source weight arising from the 257 branch. -/
set_option maxRecDepth 8192
namespace Tree257
open Finset

/-- A positive 257-power is never resonant at the next larger power of two. -/
lemma no_257_resonance {j k : ℕ} (hj : 0 < j) (lt : 257^j < 2^k) :
    ¬ ∃ A : Finset ℕ, A ⊆ (257^j).primeFactors ∧
      2^k * (∏ q ∈ A,q) = 257^j * (∏ q ∈ A,(q+1)) := by
  have pf := Nat.primeFactors_prime_pow hj.ne' (by norm_num : Nat.Prime 257)
  rintro ⟨A,sub,E⟩
  rw [pf] at sub
  by_cases h : 257∈A
  · have eq : A={257} := Subset.antisymm sub (singleton_subset_iff.mpr h)
    rw [eq,prod_singleton,prod_singleton] at E
    have hthree : 3 ∣ 2^k*257 := E ▸ dvd_mul_of_dvd_right (by decide : 3∣257+1) _
    rcases Nat.prime_three.dvd_mul.mp hthree with h|h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬3∣257) h
  · have eq : A=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => h ((mem_singleton.mp (sub hx)) ▸ hx))
    simp only [eq,prod_empty,mul_one] at E
    omega

/-- The older prime-power hypothesis implies the fixed-weight step even without
    the residue restriction on a or the existence of a compatible odd-side solution. -/
theorem fixed_weight_of_prime_power
    (global : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1.H1) (j : ℕ) :
    ∃ A : ℕ, ∀ (a : ℕ) (X : Finset ℕ),
      (∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) →
      (2^a+1)*(∏ p ∈ X, (p+1)) = 2^(a-(257^j).log2)*257^j*(∏ p ∈ X,p) → a≤A := by
  classical
  by_cases zero : j=0
  · subst j
    refine ⟨0, fun a X hp E => ?_⟩
    have oneLog : Nat.log2 1 = 0 := by decide
    simp only [pow_zero,oneLog,Nat.sub_zero,mul_one] at E
    have pos : 0 < ∏ p ∈ X,p := prod_pos (fun p h => (hp p h).1.pos)
    have le : (∏ p ∈ X,p) ≤ ∏ p ∈ X,(p+1) := prod_le_prod' (fun p _ => Nat.le_succ p)
    have strict := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2^a)) pos
    have more := Nat.mul_le_mul_left (2^a+1) le
    exact ((lt_irrefl _) ((strict.trans_le more).trans_eq E)).elim
  let D := 257^j
  let d := D.log2
  let k := d+1
  have hD : 1 < D := one_lt_pow₀ (by decide : 1 < 257) zero
  have oddD : Odd D := (show Odd 257 by decide).pow
  have upper : D < 2^k := Nat.lt_log2_self
  have lower : 2^d < D := by
    have le : 2^d ≤ D := Nat.log2_self_le (by omega)
    by_contra! bad
    have eq := le_antisymm le bad
    rcases d with _|u
    · simp_all
    · have twodvd : 2∣D := by rw [← eq,pow_succ]; exact dvd_mul_left ..
      exact (Nat.not_even_iff_odd.mpr oddD) (even_iff_two_dvd.mpr twodvd)
  have double : 2^k < 2*D := by dsimp only [k];rw [pow_succ];omega
  have hp : Nat.Prime 257 := by norm_num
  have one : D.primeFactors.card = 1 := by simp [D,Nat.primeFactors_prime_pow zero hp]
  have fin := global D k oddD hD upper double one (no_257_resonance (Nat.pos_of_ne_zero zero) upper)
  obtain ⟨B,hB⟩ := fin.bddAbove
  refine ⟨max B (max 5 k),fun a X xs eq => ?_⟩
  by_cases small : a < max 5 k
  · omega
  apply le_trans _ (le_max_left B (max 5 k))
  apply hB
  refine ⟨by omega,X,?_,?_⟩
  · intro p h
    obtain ⟨pr,h2,h257⟩ := xs p h
    exact ⟨pr,h2,fun dv => h257 ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow dv))⟩
  · have diff : a+1-k=a-d := by dsimp [k];omega
    rw [diff]
    simpa only [Nat.add_comm 1] using eq

end Tree257
#print axioms Tree257.fixed_weight_of_prime_power
