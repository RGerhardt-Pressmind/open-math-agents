import Thirteen43OddRootBounds
import OtherBalance43

/-! The ordinary prime divisors of the variable supplier's quotient are
distinct and already spent on that supplier. -/
namespace OMA.SupplierQuotient43
open Finset Thirteen43Other Thirteen43Odd

abbrev share (q : ℕ) := (q+1)/43
def ordinary (q : ℕ) := (((share q).primeFactors).erase 2).erase 3

private theorem share_pos {q : ℕ} (edge : 43 ∣ q+1) : 0 < share q := by
  have exactShare := Nat.mul_div_cancel' edge
  change 0 < (q+1)/43
  omega

/-- Factor-by-factor accounting for the binary seed, quotient and shifts. -/
theorem ledger {a q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (r2 : r≠2) :
    (2^a+1).factorization r+(share q).factorization r+(∑p∈V,(p+1).factorization r) =
      (if 3=r then 8 else 0)+(if q=r then 1 else 0)+(if r∈V then 1 else 0) := by
  have w := factor_balance qp (fun p m => (pr p m).1) eqn r r2
  have nz := (share_pos edge).ne'
  change (((2^a+1)*2^19*(share q)).factorization r)+(∑p∈V,(p+1).factorization r)=_ at w
  simpa only [Nat.factorization_mul (a:=(2^a+1)*2^19) (by positivity) nz,
      Nat.factorization_mul (a:=2^a+1) (b:=(2:ℕ)^19) (Nat.succ_ne_zero _) (pow_ne_zero _ (by decide)),
      Nat.prime_two.factorization_pow,Finsupp.add_apply,Finsupp.single_apply,
      if_neg (Ne.symm r2),add_zero] using w

private theorem share_avoids_q {q : ℕ} (qp : q.Prime) (edge : 43 ∣ q+1) :
    ¬q ∣ share q := by
  intro h
  have whole := h.trans (Nat.div_dvd_of_dvd edge)
  exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr whole)

/-- Every ordinary prime in the quotient occurs once in V. It divides
neither the binary source nor any of the remaining ordinary shifts. -/
theorem allocated {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (r : ℕ) (m : r∈ordinary q) :
    r∈V ∧ (share q).factorization r=1 ∧ ¬r ∣ 2^a+1 ∧ ∀p∈V,¬r ∣ p+1 := by
  obtain ⟨r3,other⟩ := mem_erase.mp m
  obtain ⟨r2,factor⟩ := mem_erase.mp other
  obtain ⟨rp,div,nz⟩ := Nat.mem_primeFactors.mp factor
  have rq : r≠q := fun same => share_avoids_q qp edge (same ▸ div)
  have val := ledger qp edge pr eqn r2
  simp only [if_neg r3.symm,if_neg rq.symm,zero_add] at val
  have paid := rp.factorization_pos_of_dvd nz div
  have active : r∈V := by
    by_contra missing
    rw [if_neg missing] at val
    omega
  rw [if_pos active] at val
  refine ⟨active,by omega,?_,?_⟩
  · intro hit
    have pos : 0 < (2^a+1).factorization r := rp.factorization_pos_of_dvd (n:=2^a+1) (Nat.succ_ne_zero _) hit
    omega
  · intro p pm hit
    have pos : 0 < (p+1).factorization r := rp.factorization_pos_of_dvd (n:=p+1) (Nat.succ_ne_zero _) hit
    have inc := single_le_sum (f:=fun j : ℕ => (j+1).factorization r) (fun _ _ => Nat.zero_le _) pm
    omega

private theorem split_factor (T : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) (off : p∉T → f p=1) :
    (∏r∈T,f r)=f p*(∏r∈T.erase p,f r) := by
  by_cases m : p∈T
  · exact (mul_prod_erase T f m).symm
  · rw [erase_eq_of_notMem m,off m,one_mul]

/-- The exact ordinary cofactor is a product over distinct, unshared
ordinary predecessors, with the full powers of two and three exposed. -/
theorem quotient_product {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    q+1 = 43*2^((share q).factorization 2)*3^((share q).factorization 3)*(∏p∈ordinary q,p) := by
  let f := fun p : ℕ => p^(share q).factorization p
  have off (p : ℕ) (m : p∉(share q).primeFactors) : f p=1 := by
    have zero : (share q).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using m)
    simp [f,zero]
  have part2 := split_factor (share q).primeFactors f 2 (off 2)
  have part3 := split_factor ((share q).primeFactors.erase 2) f 3 (fun absent => off 3
    (fun present => absent (mem_erase.mpr ⟨by decide,present⟩)))
  have plain : (∏p∈ordinary q,f p)=(∏p∈ordinary q,p) :=
    prod_congr rfl (fun p m => by rw [show f p=p^(share q).factorization p from rfl,(allocated qp edge pr eqn p m).2.1,pow_one])
  have all := Nat.prod_primeFactors_pow_factorization (share_pos edge).ne'
  change share q=∏p∈(share q).primeFactors,f p at all
  rw [part2,part3] at all
  change share q=f 2*(f 3*(∏p∈ordinary q,f p)) at all
  rw [plain] at all
  have exactShare : 43 * share q=q+1 := Nat.mul_div_cancel' edge
  calc
    q+1=43*(share q) := exactShare.symm
    _=43*(f 2*(f 3*(∏p∈ordinary q,p))) := by rw [←all]
    _=_ := by dsimp [f];ring

/-- The ternary valuation left over for all V-shifts after removing the
binary seed and the actual quotient is exact. -/
theorem three_budget {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    (2^a+1).factorization 3 + (share q).factorization 3 + (∑v∈V,(v+1).factorization 3) = 8 := by
  have absent : 3∉V := fun m => (pr 3 m).2.1 (by decide)
  simpa only [if_pos rfl,if_true,if_neg (show q≠3 by omega),if_neg absent,add_zero] using
    (ledger qp edge pr eqn (by decide : 3≠2))

end OMA.SupplierQuotient43
#print axioms OMA.SupplierQuotient43.ledger
#print axioms OMA.SupplierQuotient43.allocated
#print axioms OMA.SupplierQuotient43.quotient_product
#print axioms OMA.SupplierQuotient43.three_budget
