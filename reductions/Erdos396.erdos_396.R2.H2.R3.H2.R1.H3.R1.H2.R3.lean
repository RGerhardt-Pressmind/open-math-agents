import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1

/-!
Write the shifted progression term as a prime times its cofactor. Its cofactor
has a prescribed gcd with the modulus. For a cofactor shorter than the prime,
a carry is possible precisely on the upper half of the single digit.
-/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
open Finset

/-- Every possible cofactor has a gcd with the modulus determined by the offset. -/
def H1 : Prop := ∀ M p q u t : ℕ, p.Coprime M → p*q+u=M*t →
  q.gcd M = u.gcd M

/-- For a one-digit cofactor the upper half of that digit is sufficient.
For longer cofactors the carry test is independent of the offset. -/
def H2 : Prop := ∀ p q i : ℕ, 2 ≤ p → 2*i < p →
  ((∃ j : ℕ, 1 ≤ j ∧ p^(j+1) ≤ 2*(p*(q % p^j)+i)) ↔
  p ≤ 2*q ∧ (p ≤ q → ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(q % p^j)))

/-- On the permitted cofactor gcd class exclude primes exceeding twice the cofactor,
and require a further carry only when the cofactor has more than one digit. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2*k+2 ≤ B ∧ ∀ M : ℕ, k+1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card+(k+1)*(T/B+Nat.sqrt (M*T)+1)<T ∧
      ∀ t < T, t ∉ E → ∀ i ≤ k, ∀ q : ℕ, 0 < q →
        q.gcd M = (i+1).gcd M → q ∣ M*(t+1)-1-i →
        let p := (M*(t+1)-1-i)/q
        p.Prime → B < p →
          p ≤ 2*q ∧ (p ≤ q → ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*(q % p^j))

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro gcdClass carry residual k
  obtain ⟨B, hB, hM⟩ := residual k
  refine ⟨B, hB, ?_⟩
  intro M hsize smooth
  obtain ⟨T,E,hET,hcard,hcof⟩ := hM M hsize smooth
  refine ⟨T,E,hET,hcard,?_⟩
  intro t ht hout p hp hpB i hi hd
  obtain ⟨q,hq⟩ := hd
  have hbig : M ≤ M*(t+1) := by
    simpa using Nat.mul_le_mul_left M (show 1 ≤ t+1 by omega)
  have hvalue : p*q+(i+1) = M*(t+1) := by omega
  have hpos : 0 < q := by
    by_contra! hzero
    have : q=0 := by omega
    simp [this] at hvalue
    omega
  have hc : p.Coprime M := hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_gt hpB) (smooth p hp hd))
  have hg := gcdClass M p q (i+1) (t+1) hc hvalue
  have hdiv : q ∣ M*(t+1)-1-i := by rw [hq]; exact dvd_mul_left _ _
  have hquot : (M*(t+1)-1-i)/q = p := by rw [hq, Nat.mul_div_cancel _ hpos]
  have hfrom := hcof t ht hout i hi q hpos hg hdiv
  dsimp only at hfrom
  rw [hquot] at hfrom
  have hpair := hfrom hp hpB
  rw [hq,Nat.mul_div_cancel_left _ hp.pos]
  exact (carry p q i hp.two_le (by omega)).mpr hpair

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3
