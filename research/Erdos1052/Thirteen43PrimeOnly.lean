import Eleven37PrimeOnly
import Thirteen43SquareIndex

/-! The square alternative for the 43-supplier phase a = 8 modulo 16 is impossible. -/
namespace OMA.Thirteen43PrimeOnly
open Finset OMA.QIndex

/-- Every nontrivial divisor of the dyadic index takes all seven powers of three. -/
theorem seven_full {u : ℕ} {R : Finset ℕ} (odd : Odd u)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3) (cap : Thirteen43SmallSource.mass R≤27/25) :
    Full (u:=u) R (3^7) 19 := by
  intro d i g S two du sub gd bx
  obtain ⟨j,jle,jg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp gd
  subst g
  obtain ⟨v,ev⟩ := du
  have od := (Nat.odd_mul.mp (ev ▸ odd : Odd (d*v))).1
  have dv : 257∣2^(8*d)+1 := by
    rw [pow_mul]
    exact Thirteen43SmallSource.base_dvd od
  have X : ∀r∈S,r.Prime ∧ r≠2 ∧ r≠3 := fun r m => pr r (sub m)
  have bound := (Thirteen43SmallSource.mass_mono sub).trans cap
  have source : ((2^(8*d)+1)/257)*(∏r∈S,(r+1))=2^i*3^j*(∏r∈S,r) := by
    rw [pow_mul];exact bx
  have seven := Thirteen43SmallSource.takes_seven (by omega : 16≤8*d) jle dv X source bound
  subst j
  exact ⟨rfl,Thirteen43SmallSource.binary_phase (by omega) dv X source bound⟩

theorem normalized {u n : ℕ} {R : Finset ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+19=8*u) (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : part u*(∏r∈R,(r+1))=2^n*3^7*(∏r∈R,r)) (cap : Thirteen43SmallSource.mass R≤27/25) :
    u.Prime :=
  OMA.QSquare.OddSteps.prime_index odd two scale (by decide : Odd (3^7:ℕ))
    (by decide) pr bal (seven_full odd pr cap)

/-- The original four-hypothesis H1 physical source, before removing the supplier 257. -/
theorem h1 {a : ℕ} {U : Finset ℕ} (floor : 16≤a) (res : a%16=8)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    (a/8).Prime := by
  let u := a/8
  have idx : a=8*u := by dsimp [u];omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  obtain ⟨rp,_,eq,cap⟩ := Thirteen43SmallSource.erase_seed (U:=U) odd (idx ▸ floor) pr (idx ▸ bal)
  exact normalized odd (by omega) (by omega) rp eq cap

/-- The exact residual in the accepted H2. The listed primality exclusions imply the shorter support assumption. -/
theorem h2 {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (res : a%16=8)
    (pr : ∀r∈V,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
    (a/8).Prime := by
  let u := a/8
  have idx : a=8*u := by dsimp [u];omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have large : 19≤a := by omega
  have s := OMA.QNormalization.part_exact odd
  have seed : 257*part u=2^a+1 := idx ▸ s
  have split : a+1=(a-19)+20 := by omega
  have eq : part u*(∏r∈V,(r+1))=2^(a-19)*3^7*(∏r∈V,r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257*2^20)
    calc
      257*2^20*(part u*(∏r∈V,(r+1)))=(2^a+1)*2^20*(∏r∈V,(r+1)) := by rw [←seed];ring
      _ = _ := bal
      _ = _ := by rw [split,pow_add];ring
  have w := ThirteenPhase.scalar (fun r m => (pr r m).1.pos) bal
  change (((2^a+1)*2^20:ℕ):ℚ)*Thirteen43SmallSource.mass V=((2^(a+1)*(3^7*257):ℕ):ℚ) at w
  push_cast at w
  rw [pow_succ (2:ℚ) a] at w
  have cap : Thirteen43SmallSource.mass V ≤ 27/25 := by
    by_contra! bad
    have bound := mul_lt_mul_of_pos_left bad (by positivity : 0<((2:ℚ)^a+1)*2^20)
    have pos : 0≤(2:ℚ)^a := by positivity
    nlinarith only [bound,w,pos]
  exact normalized odd (by omega) (by omega) pr eq cap

/-- The new conclusion is incompatible with the former square subcase of H2. -/
theorem no_h2_square {a p : ℕ} {V : Finset ℕ} (floor : 16≤a) (res : a%16=8)
    (pr : ∀r∈V,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
    a≠8*p^2 := by
  intro eq
  have pp := h2 floor res pr bal
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<8)] at pp
  exact Nat.Prime.not_prime_pow (by decide : 2≤2) pp

end OMA.Thirteen43PrimeOnly
#print axioms OMA.Thirteen43PrimeOnly.seven_full
#print axioms OMA.Thirteen43PrimeOnly.h1
#print axioms OMA.Thirteen43PrimeOnly.h2
#print axioms OMA.Thirteen43PrimeOnly.no_h2_square
