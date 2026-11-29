import SeventeenJointDivisorLedger
import SeventeenBinarySupplierFloor

/-! Every nontrivial binary divisor index is witnessed above the numerical floor
in the stronger arithmetic progression determined by that whole divisor. -/
namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

theorem all_binary_orders {n a : ℕ} (X : TwoData n a 5 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (d16 : 16∣n.factorization 29)
    {d : ℕ} (hd : d∈(a/4).divisors) (notOne : 1<d) :
    ∃r : ℕ,r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ r∣2^a+1 ∧
      orderOf (2:ZMod r)=8*d ∧ 48*d∣r-1 ∧ 2013457≤r := by
  have phase2 := X.residue
  have rex : a=4*(a/4) := by omega
  have oddU : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have pow : 2^a=16^(a/4) := by
    conv_lhs => rw [rex,pow_mul]
    rfl
  have full : 16^(a/4)+1=1*(2^a+1) := by rw [pow,one_mul]
  have oddS : ¬2∣2^a+1 := by
    have ev := dvd_pow_self 2 (by omega : a≠0)
    omega
  have ca : a.Coprime (2^a+1) := (fixed_three_gcd X phase d16).1
  have cu : (2^a+1).Coprime (a/4) := ca.symm.of_dvd_right
    (Nat.div_dvd_of_dvd (by omega : 4∣a))
  obtain ⟨r,rm,o⟩ := OMA.Fixed1729Families.order_spectrum (s:=0) (by decide : 4≤16)
    oddU (by simp) full (by decide) (by decide) oddS cu d hd
  simp only [pow_zero,one_mul,Nat.cast_ofNat] at o
  obtain ⟨rp,src,_⟩ := Nat.mem_primeFactors.mp rm
  obtain ⟨f,_,o2,weight,_⟩ := dyadic_class X.residue rp src
  have four : 4∣orderOf (2:ZMod r) := o2 ▸ (by omega)
  have comp := orderOf_pow_of_dvd (by decide : 4≠0) four
  rw [show (2:ZMod r)^4=16 by norm_num,o,o2] at comp
  have fd : f=d := by omega
  rw [fd] at o2 weight
  have sz := Nat.le_of_dvd (by have lt := rp.two_le; omega : 0<r-1) weight
  have big : 32<r := by omega
  have g := supplied X src
  have divides := X.actual g rp (by omega)
  have exp : n.factorization r=1 := by
    have pos := rp.factorization_pos_of_dvd X.perfect.2.ne' divides
    by_contra bad
    exact TwoData.out (by omega : r≠17) (by omega : r≠29)
      ((X.repeated r).mpr ⟨rp,by omega,(rp.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr (by omega)⟩)
  have nodiv : ¬3∣d := by
    intro hit
    have dv : 3∣a/4 := hit.trans (Nat.mem_divisors.mp hd).1
    exact (by decide : (29:ℕ)∉([11,241]:List ℕ)) (index3 X (rex ▸ dvd_mul_of_dvd_right dv 4))
  have cp : Nat.Coprime 3 (16*d) := (show Nat.Coprime 3 16 by decide).mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr nodiv)
  have r3 : ¬3∣r := fun v => (by omega : r≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp v).symm
  have col : r%3≠2 := by
    intro red
    have eq5 := X.colored_q g rp (by omega) (by omega) (by omega) red
    omega
  have con := cp.mul_dvd_of_dvd_of_dvd (show 3∣r-1 by omega) weight
  rw [←Nat.mul_assoc] at con
  exact ⟨r,rp,divides,exp,src,o2,con,binary_prime_floor X phase rp (by omega) src⟩

#print axioms all_binary_orders

end OMA.Fresh0510.FixedCutoff
