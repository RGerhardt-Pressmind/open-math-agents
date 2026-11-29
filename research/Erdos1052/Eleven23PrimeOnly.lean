import Eleven23SiblingIndices
import Eleven37PrimeOnly

/-! The dyadic index in the two balances with 23 is necessarily prime. -/
namespace OMA.Eleven23Indices

private theorem prime_index_normalization {a G b : ℕ} {R : Finset ℕ}
    (s : Scale G b) (h8 : a%16=8) (floor : 262≤a) (bal : Balance a G b R) :
    ∃ u n : ℕ, Odd u ∧ a=8*u ∧ n+b=8*u ∧
      QIndex.part u*(∏p∈R,(p+1)) = 2^n*G*(∏p∈R,p) := by
  have hu : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have index : a = 8*(a/8) := by omega
  have bound : b≤29 := by rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have shift : a-b+b=a := by omega
  have full : 2^a+1 = 257*QIndex.part (a/8) := by
    simpa only [←index, QIndex.part] using (QNormalization.part_exact hu).symm
  have powers : (2:ℕ)^(a+1) = 2^(a-b)*2^(b+1) := by rw [←pow_add]; congr 1; omega
  refine ⟨a/8,a-b,hu,index,shift.trans index,?_⟩
  unfold Balance at bal
  rw [full,powers] at bal
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 257*2^(b+1) by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using bal

theorem prime_quotient {a G b : ℕ} {R : Finset ℕ} (s : Scale G b)
    (h8 : a%16=8) (ha : 262≤a) (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3) (bal : Balance a G b R) :
    (a/8).Prime := by
  obtain ⟨u,n,odd,au,shift,whole⟩ := prime_index_normalization s h8 ha bal
  have pool : Odd G ∧ 1<G := by rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have uses : QIndex.Full (u:=u) R G b := full s odd shift (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) whole
  rw [show a/8=u by omega]
  exact QSquare.OddSteps.prime_index odd (by omega) shift pool.1 pool.2 pr whole uses

abbrev PrimeClassification (a : ℕ) (R : Finset ℕ) : Prop :=
  ∃p : ℕ,p.Prime ∧ 53≤p ∧ a=8*p ∧
    (∀r : ℕ,r.Prime → r∣2^a+1 → r=257 ∨ (r∈R ∧ 32*p∣r-1))

theorem prime_classification {a G b : ℕ} {R : Finset ℕ} (s : Scale G b)
    (h8 : a%16=8) (ha : 262≤a) (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3) (bal : Balance a G b R) : PrimeClassification a R := by
  have necessary := prime_quotient s h8 ha pr bal
  obtain ⟨p,pp,floor,shape,seeds⟩ := classification s h8 ha sieve pr bal
  rcases shape with simple|⟨sq,_,_,_,_,_⟩
  · exact ⟨p,pp,floor,simple,seeds⟩
  · have q : a/8=p^2 := by omega
    rw [q] at necessary
    have same := (Nat.prime_dvd_prime_iff_eq pp necessary).mp (dvd_pow_self p (by decide : 2≠0))
    have smaller : p<p^2 := by simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (by decide : 1<2)
    omega

theorem h2_prime {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (ha : 262≤a)
    (sieve : Eleven37Terminal.H4Sieve a) (pr : ∀r∈R, 31<r ∧ r.Prime)
    (bal : (2^a+1)*2^30*(∏r∈R,(r+1)) =
      2^(a+1)*(3^4*257*37*23*31)*(∏r∈R,r)) : PrimeClassification a R :=
  prime_classification (G:=2136861) (b:=29) (Or.inl ⟨rfl,rfl⟩) h8 ha sieve
    (fun r m => ⟨(pr r m).2,by have := (pr r m).1; omega,by have := (pr r m).1; omega⟩) bal

theorem h3_prime {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (ha : 262≤a)
    (sieve : Eleven37Terminal.H4Sieve a) (pr : ∀r∈R, 47<r ∧ r.Prime)
    (bal : (2^a+1)*2^29*(∏r∈R,(r+1)) =
      2^(a+1)*(3^3*257*37*23*47)*(∏r∈R,r)) : PrimeClassification a R :=
  prime_classification (G:=1079919) (b:=28) (Or.inr ⟨rfl,rfl⟩) h8 ha sieve
    (fun r m => ⟨(pr r m).2,by have := (pr r m).1; omega,by have := (pr r m).1; omega⟩) bal

end OMA.Eleven23Indices

#print axioms OMA.Eleven23Indices.h2_prime
#print axioms OMA.Eleven23Indices.h3_prime
