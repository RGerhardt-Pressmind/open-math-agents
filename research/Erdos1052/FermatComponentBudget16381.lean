import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-! A common ordinary-prime budget for odd prime-power components of a
unitary-perfect number, specialized to the 16381 branch of the 128 mod 256
reduction in Erdős problem 1052. For the seven possible exceptions for the
second factor of F₇, the table verifies short modular powers.

The main theorems are `family_budget`, `three_family_budget`, and
`q_only_seven` in `OMA.Large128.With16381.Uniform`. -/

section

namespace OMA.Large128Pow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.Large128Pow

namespace OMA.Large128Lucas
open OMA.Large128Pow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.Large128Lucas

end

section

namespace OMA.Large128
open Finset
abbrev Q : ℕ := 5704689200685129054721
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀ p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
abbrev Floor (S : Finset ℕ) := ∀ p∈S, 25000≤p
abbrev valuation (n p : ℕ) := padicValNat 2 (n.factorization p)

theorem divides_component {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (cd : c∣b^n.factorization b+1) : c∣n := by
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have dv : c∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^n.factorization p) bm)
    simpa only [Nat.add_comm] using cd
  exact (cp.dvd_mul.mp dv).resolve_left fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)

private theorem nonsquare {n p : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (pp : p.Prime) (p2 : p≠2) (low : p<25000) : ¬p^2∣n :=
  fun d => (not_le_of_gt low) (floor p ((hs p).mpr ⟨pp,p2,d⟩))

theorem small_exponent {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (low : p<25000) :
    n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  have ns := nonsquare hs floor pp p2 low
  have nb : ¬2≤n.factorization p := fun e => ns ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  omega


namespace With16381
def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381}
end With16381
end OMA.Large128

end

section

/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (qp : q.Prime) (q2 : q≠2)
    (div : q∣1+p^n.factorization p) : q∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  have all : q∣2*n := prod_eq_two_mul h ▸
    div.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  exact (qp.dvd_mul.mp all).resolve_left (fun x => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp x))

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (sp : s.Prime) (sn : s∣n) (distinct : p≠s)
    (cp : c.Prime) (c2 : c≠2)
    (dc : c∣1+p^n.factorization p) (ds : c∣1+s^n.factorization s) : c^2∣n := by
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair distinct,prod_eq_two_mul h] at two
  have sq : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

end OMA.ElevenIndexPairs

end

section

/- The two Fermat divisors leave an explicitly bounded third repeated prime. -/
namespace OMA.Large128.With16381.Uniform
open Finset

abbrev fermatP : ℕ := 59649589127497217
abbrev fermatQ : ℕ := 5704689200685129054721

def core : Finset ℕ := {fermatP,fermatQ}

theorem three_shape {S : Finset ℕ} (pS : fermatP∈S) (qS : fermatQ∈S)
    (card : S.card=3) (low : ∀p∈S,25000≤ p)
    (mass : (100001:ℚ)/100000 < ∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S,25000≤ z ∧ z≤500000 ∧ z∉core ∧ S=insert z core := by
  have size : core.card< S.card := by rw [card]; decide
  obtain ⟨z,zS,fresh⟩ := exists_mem_notMem_of_card_lt_card size
  have source : core⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  have sh : insert z core=S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨zS,source⟩)
    (by rw [card,card_insert_of_notMem fresh]; decide)
  refine ⟨z,zS,low z zS,?_,fresh,sh.symm⟩
  by_contra! large
  have zr : (500001:ℚ)≤ z := by exact_mod_cast large
  have cmp : (1:ℚ)+5/z ≤ 1+5/500001 := add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) zr) _
  have pos : 0 ≤ ∏p∈core,(1+5/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  rw [←sh,prod_insert fresh] at mass
  exact (not_lt_of_ge (show (1+5/500001)*(∏p∈core,(1+5/(p:ℚ))) ≤ 100001/100000 by decide +kernel))
    (mass.trans_le (mul_le_mul_of_nonneg_right cmp pos))

end OMA.Large128.With16381.Uniform

end

section

/- A high dyadic valuation of a complete prime-power component, including
its odd exponent multiplier, isolates its entire odd cofactor. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.ElevenIndexPairs

/-- Every odd prime of b^e+1 has order divisible by the next power of two
whenever 2^s divides e. -/
theorem component_order {b e r s : ℕ} (rp : r.Prime) (r2 : r≠2)
    (de : 2^s∣ e) (divides : r∣ b^e+1) : 2^(s+1)∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,eq⟩ := de
  have neg : ((b^k:ℕ):ZMod r)^(2^s) = -1 := by
    have z : ((b^e+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
    have ee : e=k*2^s := eq.trans (Nat.mul_comm _ _)
    rw [ee,pow_mul] at z
    push_cast at z ⊢
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have ord : orderOf ((b^k:ℕ):ZMod r)=2^(s+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=s) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : ((b^k:ℕ):ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

def oddComponent (n b : ℕ) : ℕ := (b^(n.factorization b)+1)/2

private theorem component_halves {b e : ℕ} (bo : Odd b) (ee : Even e) :
    2*((b^e+1)/2)=b^e+1 ∧ ¬2∣(b^e+1)/2 := by
  obtain ⟨i,bi⟩ := bo
  obtain ⟨k,hk⟩ := ee
  have sq : b^2%4=1 := by
    have h : b^2=4*(i*i+i)+1 := by rw [bi]; ring
    simp [h]
  have eq : e=2*k := by omega
  have rem : b^e%4=1 := by rw [eq,pow_mul,Nat.pow_mod,sq,one_pow]; decide
  omega

/-- When the order condition rules out all repeated odd primes, the odd
cofactor of the entire component occurs squarefreely in n and is coprime
to the full component of every other prime of n. -/
theorem isolated_off {n b s : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (pos : 1≤ s)
    (de : 2^s∣ n.factorization b) (avoid : ∀r∈S,¬r∣ b^n.factorization b+1) :
    let C := oddComponent n b
    C∣ n ∧ Squarefree C ∧
    (∀r : ℕ,r.Prime → r∣ C → r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1) ∧
    (∀c : ℕ,c.Prime → c∣ n → b≠c → C.Coprime (c^n.factorization c+1)) := by
  dsimp only
  have d2 : 2^1∣2^s := pow_dvd_pow 2 pos
  have ee : Even (n.factorization b) := even_iff_two_dvd.mpr (by simpa using d2.trans de)
  obtain ⟨eq,odd⟩ := component_halves (bp.odd_of_ne_two b2) ee
  change 2*oddComponent n b=b^n.factorization b+1 at eq
  change ¬2∣ oddComponent n b at odd
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have whole : b^n.factorization b+1∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,Nat.add_comm]
    exact dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) bm
  have small : oddComponent n b∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (eq ▸ whole)
  have src (r : ℕ) (rd : r∣ oddComponent n b) : r∣ b^n.factorization b+1 := by
    rw [←eq]; exact rd.trans (dvd_mul_left _ _)
  have facts (r : ℕ) (rp : r.Prime) (rd : r∣ oddComponent n b) :
      r≠2 ∧ r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1 := by
    have r2 : r≠2 := fun hit => odd (hit ▸ rd)
    have ord := component_order rp r2 de (src _ rd)
    have outside : r∉S := fun hr => avoid _ hr (src _ rd)
    have one : 0< n.factorization r := rp.factorization_pos_of_dvd h.2.ne' (rd.trans small)
    have no : ¬2≤ n.factorization r := fun z => outside
      ((hs r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization h.2.ne').mpr z⟩)
    exact ⟨r2,outside,by omega,ord⟩
  refine ⟨small,Nat.squarefree_iff_prime_squarefree.mpr ?_,fun r rp rd => (facts r rp rd).2,?_⟩
  · intro r rp sq
    have rd : r∣ oddComponent n b := (dvd_mul_right r r).trans sq
    have pair := facts r rp rd
    exact pair.2.1 ((hs r).mpr ⟨rp,pair.1,by simpa only [pow_two] using sq.trans small⟩)
  · intro c cp cn diff
    apply Nat.coprime_of_dvd
    intro r rp rd rc
    have pair := facts r rp rd
    have sq := collision h bp bn cp cn diff rp pair.1 (by simpa only [Nat.add_comm] using src _ rd)
      (by simpa only [Nat.add_comm] using rc)
    exact pair.2.1 ((hs r).mpr ⟨rp,pair.1,sq⟩)

/-- The order test makes the cofactor disjoint from the repeated support. -/
theorem isolated_component {n b s : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (pos : 1≤ s)
    (de : 2^s∣ n.factorization b) (avoid : ∀r∈S,¬2^(s+1)∣ r-1) :
    let C := oddComponent n b
    C∣ n ∧ Squarefree C ∧
    (∀r : ℕ,r.Prime → r∣ C → r∉S ∧ n.factorization r=1 ∧ 2^(s+1)∣ r-1) ∧
    (∀c : ℕ,c.Prime → c∣ n → b≠c → C.Coprime (c^n.factorization c+1)) :=
  isolated_off h hs bp b2 bn pos de fun r hr rd =>
    avoid r hr (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de rd)

/-- Order above 2^18 is disjoint from each member of a three-prime kernel:
the Fermat factors have v₂(r−1)=9 and the third prime is at most 500000. -/
theorem three_order_avoid {n z s : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (sh : S=insert z core) (zh : z≤500000) (hi : 18≤ s) : ∀r∈S,¬2^(s+1)∣ r-1 := by
  intro r hr dv
  have order : 2^19∣ r-1 := (pow_dvd_pow 2 (by omega : 19≤ s+1)).trans dv
  obtain ⟨rp,_,_⟩ := (hs r).mp hr
  have lb := rp.two_le
  rw [sh,mem_insert] at hr
  rcases hr with rfl|other
  · have cmp := Nat.le_of_dvd (by omega : 0< r-1) order
    norm_num at cmp
    omega
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact (by decide : ¬2^19∣ _-1) order

end OMA.Large128.With16381.Uniform

end

section

/- Exact ordinary prime orders for every divisor of the odd multiplier of
an isolated component, from squarefreeness and the cyclotomic polynomial. -/
namespace OMA.Large128.With16381.Uniform
open Finset Polynomial

/-- At every odd prime which divides both the exponent and the successor, a
second copy divides the successor. -/
theorem odd_square_of_common_exponent {r b e : ℕ} (rp : r.Prime) (r2 : r≠2)
    (re : r∣ e) (rd : r∣ b^e+1) : r^2∣ b^e+1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,eq⟩ := re
  have ek : e=k*r := eq.trans (Nat.mul_comm _ _)
  have short : r∣ b^k+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    rw [ek,pow_mul] at zero
    push_cast at zero
    rw [ZMod.pow_card] at zero
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact zero
  have hx : ¬r∣ b^k := fun dv => rp.not_dvd_one (by simpa using Nat.dvd_sub short dv)
  have val := padicValNat.pow_add_pow (p:=r) (x:=b^k) (y:=1) (rp.odd_of_ne_two r2)
    short hx (rp.odd_of_ne_two r2)
  rw [one_pow,←pow_mul,←ek,padicValNat_self] at val
  have pos := (padicValNat_dvd_iff_le (p:=r) (a:=b^k+1) (by positivity)).mp
    (by simpa using short : r^1∣ b^k+1)
  exact (padicValNat_dvd_iff_le (p:=r) (a:=b^e+1) (by positivity)).mpr (by omega)

/-- Once the odd cofactor is squarefree, its primes cannot divide the exponent. -/
theorem coprime_exponent {b e C : ℕ} (odd : ¬2∣ C) (comp : b^e+1=2*C)
    (sq : Squarefree C) : C.Coprime e := by
  apply Nat.coprime_of_dvd
  intro r rp rc re
  have r2 : r≠2 := fun eq => odd (eq ▸ rc)
  have rd : r∣ b^e+1 := comp ▸ rc.trans (dvd_mul_left _ _)
  have high := odd_square_of_common_exponent rp r2 re rd
  rw [comp] at high
  have cop := ((Nat.prime_two.coprime_iff_not_dvd.mpr fun dv =>
    r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp dv).symm)).symm
  have rc2 := (cop.pow_left 2).dvd_of_dvd_mul_left high
  exact (Nat.squarefree_iff_prime_squarefree.mp sq _ rp) (by simpa only [pow_two] using rc2)

/-- Phi_(2k)(b) divides b^k+1 over the naturals after taking its absolute value. -/
private theorem cyclotomic_plus {b k : ℕ} (hk : 0< k) (hb : 2≤ b) :
    ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs ∣ b^k+1 := by
  have proper : k∈(2*k).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have poly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := map_dvd (evalRingHom (b:ℤ)) poly
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_sub,eval_one] at val
  have twice : (b:ℤ)^(2*k)-1=((b:ℤ)^k-1)*((b:ℤ)^k+1) := by
    rw [Nat.mul_comm,pow_mul]; ring
  rw [twice] at val
  have lb : (1:ℤ)<(b:ℤ)^k := one_lt_pow₀ (by exact_mod_cast (by omega : 1< b)) hk.ne'
  have dvd := (mul_dvd_mul_iff_left (by omega : (b:ℤ)^k-1≠0)).mp val
  have av := Int.natAbs_dvd_natAbs.mpr dvd
  simpa only [←Nat.cast_pow,←Nat.cast_add_one,Int.natAbs_natCast] using av

/-- Every valid subexponent yields its own prime of exact order 2k. -/
theorem exact_order_at_divisor {b e C k : ℕ} (hb : 4≤ b) (hk : 0< k) (div : k∣ e)
    (oddQuotient : Odd (e/k)) (comp : b^e+1=2*C) (odd : ¬2∣ C) (sq : Squarefree C) :
    ∃r : ℕ,r.Prime ∧ r∣ C ∧ orderOf (b:ZMod r)=2*k := by
  let v := ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs
  have gt : 2< v := (show 2≤ b-1 by omega).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*k) (by omega : b≠1))
  have powdiv : b^k+1∣ b^e+1 := by
    have pow1 := oddQuotient.nat_add_dvd_pow_add_pow (b^k) 1
    rwa [one_pow,←pow_mul,Nat.mul_div_cancel' div] at pow1
  have dv : v∣2*C := comp ▸ (cyclotomic_plus hk (by omega : 2≤ b)).trans powdiv
  have shared : ¬v.Coprime C := by
    intro cp
    have lim := Nat.le_of_dvd (by decide : 0<2) (cp.dvd_of_dvd_mul_right dv)
    omega
  obtain ⟨r,rp,rv,rc⟩ := Nat.Prime.not_coprime_iff_dvd.mp shared
  let _ : Fact r.Prime := ⟨rp⟩
  have prime_to := coprime_exponent odd comp sq
  have r2 : r≠2 := fun eq => odd (eq ▸ rc)
  have nr : ¬r∣2*k := by
    intro dv'
    rcases rp.dvd_mul.mp dv' with d2|dk
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d2)
    · exact (Nat.coprime_iff_gcd_eq_one.mp prime_to ▸
        Nat.dvd_gcd rc (dk.trans div) : r∣1) |> rp.not_dvd_one
  let _ : NeZero ((2*k:ℕ):ZMod r) := NeZero.of_not_dvd (ZMod r) nr
  have root : IsRoot (cyclotomic (2*k) (ZMod r)) (b:ZMod r) := by
    have id : (Int.castRingHom (ZMod r)) (b:ℤ)=(b:ZMod r) := by simp
    rw [IsRoot.def,←map_cyclotomic_int (2*k) (ZMod r),eval_map,←id,eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast rv)
  exact ⟨r,rp,rc,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

end OMA.Large128.With16381.Uniform

end

section

/- Each divisor of the odd part of an isolated exponent requires a different
ordinary prime. The ten fixed prime powers use 44 units of the binary valuation. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

def slots (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.erase 2 \ (S∪With16381.fixed)

theorem slots_budget {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (known : ∀p∈With16381.fixed,p∣ n) :
    (slots n S).card+S.card+44≤ padicValNat 2 n+1 := by
  let f := fun p : ℕ => 1+p^n.factorization p
  let F:=With16381.fixed
  let T:=slots n S
  have cert : ∀p∈F,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [F,With16381.fixed,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have incF : F⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(cert p hp).1,known p hp,h.2.ne'⟩
  have incS : S⊆n.primeFactors := by
    intro p hp
    obtain ⟨pp,_,sq⟩ := (hs p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans sq,h.2.ne'⟩
  have incT : T⊆n.primeFactors := (sdiff_subset).trans (erase_subset _ _)
  have fcap : 2^44∣∏p∈F,f p := by
    have equal : ∏p∈F,f p=∏p∈F,(1+p) := by
      refine prod_congr rfl ?_
      intro p hp
      obtain ⟨pp,p2,pl⟩ := cert p hp
      simp only [f,small_exponent h hs floor pp p2 (known p hp) pl,pow_one]
    rw [equal]
    decide +kernel
  have evenCap (A : Finset ℕ) (pt : ∀p∈A,p.Prime ∧ p≠2) : 2^A.card∣∏p∈A,f p := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨pp,nt⟩ := pt p hp
    simpa only [f,Nat.add_comm,←even_iff_two_dvd] using ((pp.odd_of_ne_two nt).pow (n:=n.factorization p)).add_one
  have sCap := evenCap S fun p hp => ⟨((hs p).mp hp).1,((hs p).mp hp).2.1⟩
  have tCap := evenCap T fun p hp => ⟨Nat.prime_of_mem_primeFactors (incT hp),(mem_erase.mp (mem_sdiff.mp hp).1).1⟩
  have sf : Disjoint S F := disjoint_left.mpr fun p hp hf => (not_lt_of_ge (floor p hp)) (cert p hf).2.2
  have tf : Disjoint T (S∪F) := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
  have all := (prod_dvd_prod_of_subset _ _ f (union_subset incT (union_subset incS incF)))
  have combos : 2^(T.card+S.card+44)∣∏p∈T∪(S∪F),f p := by
    rw [prod_union tf,prod_union sf,pow_add,pow_add,mul_assoc]
    exact mul_dvd_mul tCap (mul_dvd_mul sCap fcap)
  have total := combos.trans all
  have ident : (∏p∈n.primeFactors,f p)=2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  rw [ident] at total
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have cap := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide : 2≠0) h.2.ne')).mp total
  rwa [padicValNat.mul (by decide) h.2.ne',padicValNat_self,Nat.add_comm 1] at cap

/-- An exact order for every divisor supplies an injection into the prime
factors of the component. -/
theorem divisor_count {b e C u s : ℕ} (hb : 4≤ b) (oddU : Odd u) (phase : e=2^s*u)
    (comp : b^e+1=2*C) (odd : ¬2∣ C) (sq : Squarefree C) :
    u.divisors.card≤ C.primeFactors.card := by
  classical
  have wz : ∀d∈u.divisors,∃r∈C.primeFactors,orderOf (b:ZMod r)=2*(2^s*d) := by
    intro d hd
    obtain ⟨dv,_⟩ := Nat.mem_divisors.mp hd
    obtain ⟨v,hv⟩ := dv
    have dp := Nat.pos_of_mem_divisors hd
    have vo := (Nat.odd_mul.mp (hv ▸ oddU : Odd (d*v))).2
    have eu : e=(2^s*d)*v := by rw [phase,hv,Nat.mul_assoc]
    have kp : 0<2^s*d := by positivity
    obtain ⟨r,rp,rd,order⟩ := exact_order_at_divisor hb kp (show (2^s*d)∣ e from ⟨v,eu⟩)
      (by simpa only [eu,Nat.mul_div_cancel_left _ kp] using vo) comp odd sq
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rd,sq.ne_zero⟩,order⟩
  let choose (d : ℕ) := if hd : d∈u.divisors then (wz d hd).choose else 0
  have good (d : ℕ) (hd : d∈u.divisors) : choose d∈C.primeFactors ∧
      orderOf (b:ZMod (choose d))=2*(2^s*d) := by
    have eq : choose d=(wz d hd).choose := dif_pos hd
    rw [eq]
    exact (wz d hd).choose_spec
  exact card_le_card_of_injOn choose (fun d hd => (good d hd).1) fun d hd f hf eq => by
    have v1 := (good d hd).2
    have v2 := (good f hf).2
    rw [eq] at v1
    have h := Nat.mul_left_cancel (by decide : 0<2) (v1.symm.trans v2)
    exact Nat.mul_left_cancel (by positivity : 0<2^s) h

end OMA.Large128.With16381.Uniform

end

section

/- All isolated repeated components share the same finite budget of
ordinary prime divisors, with explicit loss from the ten fixed primes. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

def oddIndex (n b : ℕ) := n.factorization b/2^(valuation n b)

theorem index_parts {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime) (bn : b∣ n) :
    Odd (oddIndex n b) ∧ n.factorization b=2^(valuation n b)*oddIndex n b := by
  have pos := bp.factorization_pos_of_dvd h.2.ne' bn
  have nd := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have id := Nat.ordProj_mul_ordCompl_eq_self (n.factorization b) 2
  unfold oddIndex
  simp only [valuation,←Nat.factorization_def _ Nat.prime_two]
  exact ⟨Nat.odd_iff.mpr (by omega),id.symm⟩

/-- No prime of the three-member kernel is 1 modulo 2^17.
The three positive possibilities below 500001 are all composite. -/
theorem three_order_avoid16 {n z s : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (sh : S=insert z core) (zh : z≤500000) (hi : 16≤ s) : ∀r∈S,¬2^(s+1)∣ r-1 := by
  intro r hr dv
  have order : 131072∣ r-1 := (pow_dvd_pow 2 (by omega : 17≤ s+1)).trans dv
  obtain ⟨rp,_,_⟩ := (hs r).mp hr
  have lb := rp.two_le
  rw [sh,mem_insert] at hr
  rcases hr with rfl|other
  · obtain ⟨k,hk⟩ := order
    have test : ∀k : Fin 4,¬Nat.Prime (131072*k.val+1) := by
      intro j; fin_cases j <;> norm_num
    have fam : ¬Nat.Prime (131072*k+1) := test ⟨k,by omega⟩
    exact fam ((show r=131072*k+1 by omega) ▸ rp)
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact (by decide : ¬131072∣ _-1) order

/-- The whole prime set of a high component lies in the unspent ordinary
support. Every divisor of the exponent's odd part needs a different member. -/
theorem isolated_slots_off {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (bS : b∈S) (hi : 2≤ valuation n b)
    (avoid : ∀r∈S,¬r∣ b^n.factorization b+1) :
    let C:=oddComponent n b
    (oddIndex n b).divisors.card≤ C.primeFactors.card ∧ C.primeFactors⊆slots n S ∧
    ∀c : ℕ,c.Prime → c≠2 → c∣ n → b≠c → Disjoint C.primeFactors (oddComponent n c).primeFactors := by
  dsimp only
  obtain ⟨bp,b2,bsq⟩ := (hs b).mp bS
  have bn : b∣ n := (dvd_pow_self b (by decide : 2≠0)).trans bsq
  obtain ⟨odd,eq⟩ := index_parts h bp bn
  have de : 2^valuation n b∣ n.factorization b := ⟨_,eq⟩
  obtain ⟨cn,sq,facts,cop⟩ := isolated_off h hs bp b2 bn (by omega) de avoid
  have eb := (bp.odd_of_ne_two b2).pow (n:=n.factorization b)
  have he := even_iff_two_dvd.mp eb.add_one
  have halves : b^n.factorization b+1=2*oddComponent n b := by unfold oddComponent; omega
  have notwo : ¬2∣ oddComponent n b := by
    intro hit
    have nums := facts 2 Nat.prime_two hit
    have bad : 2∣1 := (show 2∣2^(valuation n b+1) by exact dvd_pow_self 2 (by omega)).trans nums.2.2
    exact (by decide : ¬2∣1) bad
  refine ⟨divisor_count (by have := floor _ bS; omega) odd eq halves notwo sq,?_,?_⟩
  · intro r hr
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨off,_,ord⟩ := facts r rp rd
    have two : r≠2 := fun eq => notwo (eq ▸ rd)
    have dv : 8∣ r-1 := (pow_dvd_pow 2 (by omega : 3≤ valuation n b+1)).trans ord
    have avoidFixed : ∀v∈With16381.fixed,¬8∣ v-1 := by decide +kernel
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨two,Nat.mem_primeFactors.mpr ⟨rp,rd.trans cn,h.2.ne'⟩⟩,
      fun hz => (mem_union.mp hz).elim off fun hf => avoidFixed r hf dv⟩
  · intro c cp c2 cd diff
    have dd := even_iff_two_dvd.mp ((cp.odd_of_ne_two c2).pow (n:=n.factorization c)).add_one
    have coDiv : oddComponent n c∣ c^n.factorization c+1 := by
      unfold oddComponent
      exact Nat.div_dvd_of_dvd dd
    exact (Nat.Coprime.of_dvd_right coDiv (cop c cp cd diff)).disjoint_primeFactors

/-- A sufficient index test for isolation of every root. -/
theorem isolated_slots {n b : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (bS : b∈S) (hi : 2≤ valuation n b)
    (avoid : ∀r∈S,¬2^(valuation n b+1)∣ r-1) :
    let C:=oddComponent n b
    (oddIndex n b).divisors.card≤ C.primeFactors.card ∧ C.primeFactors⊆slots n S ∧
    ∀c : ℕ,c.Prime → c≠2 → c∣ n → b≠c → Disjoint C.primeFactors (oddComponent n c).primeFactors := by
  obtain ⟨bp,b2,sq⟩ := (hs b).mp bS
  have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
  have de : 2^valuation n b∣n.factorization b := ⟨_,(index_parts h bp bn).2⟩
  exact isolated_slots_off h hs floor bS hi fun r hr rd =>
    avoid r hr (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de rd)

end OMA.Large128.With16381.Uniform

end

section

/- An allocation bound for all isolated odd prime-power components. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128

theorem family_budget {n : ℕ} {S B : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (fixed : ∀q∈With16381.fixed,q∣ n) (inc : B⊆S)
    (hi : ∀b∈B,2≤ valuation n b) (avoid : ∀b∈B,∀r∈S,¬r∣ b^n.factorization b+1) :
    (∑b∈B,(oddIndex n b).divisors.card)+S.card+44 ≤ padicValNat 2 n+1 := by
  classical
  let A := fun b => (oddComponent n b).primeFactors
  have facts (b : ℕ) (hb : b∈B) := isolated_slots_off h hs floor (inc hb) (hi b hb) (avoid b hb)
  have disjoint : (B : Set ℕ).PairwiseDisjoint A := by
    intro b hb c hc ne
    obtain ⟨cp,c2,sq⟩ := (hs c).mp (inc hc)
    exact (facts b hb).2.2 c cp c2 ((dvd_pow_self c (by decide : 2≠0)).trans sq) ne
  have subset : B.biUnion A⊆slots n S := by
    intro r hr
    obtain ⟨b,hb,hr⟩ := mem_biUnion.mp hr
    exact (facts b hb).2.1 hr
  have sum := sum_le_sum (s:=B) fun b hb => (facts b hb).1
  have eq := card_biUnion disjoint
  have sub := card_le_card subset
  have cap := slots_budget h hs floor fixed
  change (∑b∈B,(oddIndex n b).divisors.card)≤∑b∈B,(A b).card at sum
  omega

/-- In an exact three-prime kernel the congruences force every exponent
divisible by 65536 into the common bound, without an order assumption. -/
theorem three_family_budget {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (fixed : ∀q∈With16381.fixed,q∣ n)
    (card : S.card=3) (zh : z≤500000) (sh : S=insert z core) :
    let B:=S.filter fun b => 16≤ valuation n b
    (∑b∈B,(oddIndex n b).divisors.card)+46≤ padicValNat 2 n := by
  dsimp only
  let B:=S.filter fun b => 16≤ valuation n b
  have cond (b : ℕ) (hb : b∈B) : ∀r∈S,¬r∣ b^n.factorization b+1 := by
    obtain ⟨mem,hi⟩ := mem_filter.mp hb
    obtain ⟨bp,_,sq⟩ := (hs b).mp mem
    have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
    have de : 2^valuation n b∣ n.factorization b := ⟨_,(index_parts h bp bn).2⟩
    intro r hr hit
    exact three_order_avoid16 hs sh zh hi r hr
      (component_order ((hs r).mp hr).1 ((hs r).mp hr).2.1 de hit)
  have cap := family_budget h hs floor fixed (filter_subset _ S : B⊆S)
    (fun b hb => (by have := (mem_filter.mp hb).2; omega)) cond
  omega

end OMA.Large128.With16381.Uniform

end

section

/- The second known Fermat factor can share its full successor with the
three-prime kernel only at explicit residues of its exponent. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128Pow

structure ResidueRow where
  prime : ℕ
  period : ℕ
  residue : ℕ
deriving DecidableEq

def qResidues : Finset ResidueRow := [⟨65537,16,8⟩, ⟨114689,14,7⟩, ⟨147457,36,18⟩, ⟨163841,40,20⟩, ⟨188417,46,23⟩, ⟨286721,70,35⟩, ⟨319489,78,39⟩, ⟨417793,6,3⟩].toFinset

def qExceptions (x : ℕ) : Finset ℕ :=
  (qResidues.filter fun w => x%w.period=w.residue).image ResidueRow.prime

private def possible : Finset ℕ := {40961,65537,114689,147457,163841,188417,270337,286721,319489,417793}
private def period : ℕ → ℕ
  | 40961 => 5
  | 65537 => 16
  | 114689 => 14
  | 147457 => 36
  | 163841 => 40
  | 188417 => 46
  | 270337 => 33
  | 286721 => 70
  | 319489 => 78
  | 417793 => 6
  | _ => 1

private def qPow (r i : ℕ) : ℕ := modPow r (modPow r Q 13 4096) 7 i

set_option maxRecDepth 4096 in
private theorem possible_of_large {r : ℕ} (rp : r.Prime) (lo : 25000≤ r)
    (hi : r≤500000) (ord : 8192∣ r-1) : r∈possible := by
  obtain ⟨k,hk⟩ := ord
  have equal : r=8192*k+1 := by omega
  have bounds : k<62 := by omega
  have cert : ∀j : Fin 62,4≤ j.val → (8192*j.val+1∈possible ∨
    ∃d∈({3,5,7,11,13,17,19,41,43,53,71,79,97,149,277,353,509}:Finset ℕ),1< d ∧ d<8192*j.val+1 ∧ d∣8192*j.val+1) := by decide +kernel
  obtain inc|⟨d,_,d1,high,dv⟩ := cert ⟨k,bounds⟩ (by change 4≤ k; omega)
  · exact equal ▸ inc
  · change d<8192*k+1 at high
    change d∣8192*k+1 at dv
    have de := (Nat.dvd_prime rp).mp (equal ▸ dv)
    omega

set_option maxRecDepth 4096 in
private theorem table (r : ℕ) (pr : r∈possible) :
    0< period r ∧ period r<128 ∧ qPow r (period r)=1 ∧
    ∀i : Fin (period r),(qPow r i.val+1)%r=0 → r∈qExceptions i.val := by
  simp only [possible,mem_insert,mem_singleton] at pr
  rcases pr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem zmod_power {r i : ℕ} (rp : r.Prime) (bound : i<128) :
    (qPow r i:ZMod r) = (Q:ZMod r)^(4096*i) := by
  have a := modPow_correct r Q 13 4096 rp.pos (by decide)
  have b := modPow_correct r (modPow r Q 13 4096) 7 i rp.pos (by simpa using bound)
  rw [qPow,b,ZMod.natCast_mod,Nat.cast_pow,a,ZMod.natCast_mod,Nat.cast_pow,pow_mul]

private theorem residue_of_divides {r x : ℕ} (rp : r.Prime) (pr : r∈possible)
    (rd : r∣ Q^(4096*x)+1) : r∈qExceptions x := by
  obtain ⟨pos,bound,per,go⟩ := table _ pr
  let g : ZMod r := (Q:ZMod r)^4096
  have periodic : g^(period r)=1 := by
    rw [←pow_mul (Q:ZMod r),←zmod_power rp bound,per,Nat.cast_one]
  have reduce : g^x=g^(x%(period r)) := by
    calc
      g^x=g^(x%(period r)+(period r)*(x/(period r))) := by rw [Nat.mod_add_div]
      _=_ := by rw [pow_add,pow_mul,periodic,one_pow,mul_one]
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr rd
  push_cast at zero
  rw [pow_mul] at zero
  change g^x+1=0 at zero
  rw [reduce] at zero
  have cut : x%period r< period r := Nat.mod_lt _ pos
  have modzero : (qPow r (x%period r)+1)%r=0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,zmod_power rp (cut.trans bound),pow_mul]
    exact zero
  obtain ⟨row,hr,eq⟩ := mem_image.mp (go ⟨_,cut⟩ modzero)
  obtain ⟨hr,slot⟩ := mem_filter.mp hr
  have consistent : ∀w∈qResidues,period w.prime=w.period := by decide +kernel
  refine mem_image.mpr ⟨row,mem_filter.mpr ⟨hr,?_⟩,eq⟩
  have head : period r=row.period := eq ▸ consistent _ hr
  change (x%period r)%row.period=row.residue at slot
  simpa only [head,Nat.mod_mod] using slot

/-- At any exponent divisible by 4096, the only possible repeated divisor
of the full Q component is the third prime z, in the selected residue row. -/
theorem q_residual {n z r : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (sh : S=insert z core) (zh : z≤500000) (mul : 4096∣ n.factorization Q)
    (inside : r∈S) (rd : r∣ Q^n.factorization Q+1) :
    r=z ∧ z∈qExceptions (n.factorization Q/4096) := by
  obtain ⟨rp,nt,_⟩ := (hs r).mp inside
  have ord := component_order (s:=12) rp nt mul rd
  have low := floor r inside
  rw [sh,mem_insert] at inside
  rcases inside with rfl|other
  · have pr := possible_of_large rp low zh ord
    obtain ⟨x,hx⟩ := mul
    rw [hx,Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨rfl,residue_of_divides rp pr (hx ▸ rd)⟩
  · simp only [core,mem_insert,mem_singleton] at other
    rcases other with rfl|rfl <;> exact False.elim ((by decide : ¬8192∣ _-1) ord)

theorem q_disjoint {n z : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (sh : S=insert z core) (zh : z≤500000) (mul : 4096∣ n.factorization Q)
    (miss : z∉qExceptions (n.factorization Q/4096)) : ∀r∈S,¬r∣ Q^n.factorization Q+1 :=
  fun _ hr rd => miss (q_residual hs floor sh zh mul hr rd).2

end OMA.Large128.With16381.Uniform

end

section

/- Only seven possible third repeated primes can interfere with the
second Fermat component; a short successor chain excludes the eighth row. -/
namespace OMA.Large128.With16381.Uniform
open Finset OMA.Large128 OMA.Large128Pow

private theorem residuePrime1123 : Nat.Prime 1123 := by
  apply OMA.Large128Lucas.certify 1123 2 11 [2,3,11,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,3,11,17]:List ℕ),d=2 ∨ d=3 ∨ d=11 ∨ d=17 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact (by norm_num : Nat.Prime 11)
    · exact (by norm_num : Nat.Prime 17)
  · decide +kernel

private theorem residuePrime4493 : Nat.Prime 4493 := by
  apply OMA.Large128Lucas.certify 4493 2 13 [2,2,1123] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,1123]:List ℕ),d=2 ∨ d=1123 := by decide +kernel
    rcases tab q hq with rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact residuePrime1123
  · decide +kernel

private theorem residuePrime3533438977 : Nat.Prime 3533438977 := by
  apply OMA.Large128Lucas.certify 3533438977 5 32 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493]:List ℕ),d=2 ∨ d=3 ∨ d=4493 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact residuePrime4493
  · decide +kernel

private theorem residuePrime1766719489 : Nat.Prime 1766719489 := by
  apply OMA.Large128Lucas.certify 1766719489 11 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have tab : ∀d∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4493]:List ℕ),d=2 ∨ d=3 ∨ d=4493 := by decide +kernel
    rcases tab q hq with rfl|rfl|rfl
    · exact (by norm_num : Nat.Prime 2)
    · exact (by norm_num : Nat.Prime 3)
    · exact residuePrime4493
  · decide +kernel

private theorem simple_next {n b r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (bp : b.Prime) (b2 : b≠2) (bn : b∣ n) (out : b∉S)
    (rp : r.Prime) (r2 : r≠2) (edge : r∣ b+1) : r∣ n := by
  have pos := bp.factorization_pos_of_dvd h.2.ne' bn
  have notwo : ¬2≤ n.factorization b := fun e => out
    ((hs b).mpr ⟨bp,b2,(bp.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩)
  have one : n.factorization b=1 := by omega
  exact divides_component h bp bn rp r2 (by simpa only [one,pow_one] using edge)

theorem q_no_eighth_residue {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (sh : S=insert z core) (zh : z≤500000) (qS : Q∈S)
    (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q) : n.factorization Q/4096%16≠8 := by
  obtain ⟨x,hx⟩ := mul
  rw [hx,Nat.mul_div_cancel_left _ (by decide)]
  intro residue
  have ox : Odd (x/8) := Nat.odd_iff.mpr (by omega)
  have te : n.factorization Q=32768*(x/8) := by omega
  have seed : 3533438977∣ Q^32768+1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have ev := modPow_correct 3533438977 Q 16 32768 (by decide) (by decide)
    rw [←Nat.mod_add_mod,←ev]
    decide +kernel
  have big := ox.nat_add_dvd_pow_add_pow (Q^32768) 1
  rw [one_pow,←pow_mul,←te] at big
  obtain ⟨qp,_,qs⟩ := (hs Q).mp qS
  have qn := (dvd_pow_self Q (by decide : 2≠0)).trans qs
  have top := divides_component h qp qn residuePrime3533438977 (by decide) (seed.trans big)
  have off (r : ℕ) (large : 500000< r) (other : r∉core) : r∉S := by
    rw [sh,mem_insert]
    exact fun hit => hit.elim (fun eq => (not_lt_of_ge zh) (eq ▸ large)) other
  have mid := simple_next h hs residuePrime3533438977 (by decide) top (off _ (by decide) (by decide))
    residuePrime1766719489 (by decide) (by decide)
  exact no53 (simple_next h hs residuePrime1766719489 (by decide) mid (off _ (by decide) (by decide))
    (by decide : Nat.Prime 53) (by decide) (by decide))

def qSeven : Finset ℕ := {114689,147457,163841,188417,286721,319489,417793}

theorem q_only_seven {n z r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (sh : S=insert z core) (zh : z≤500000)
    (qS : Q∈S) (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q)
    (inside : r∈S) (rd : r∣ Q^n.factorization Q+1) :
    r=z ∧ z∈qSeven ∧ z∈qExceptions (n.factorization Q/4096) := by
  obtain ⟨eq,inc⟩ := q_residual hs floor sh zh mul inside rd
  obtain ⟨w,hit,wz⟩ := mem_image.mp inc
  obtain ⟨hw,test⟩ := mem_filter.mp hit
  have check : ∀a∈qResidues,a.prime∈qSeven ∨ (a.period=16 ∧ a.residue=8) := by decide +kernel
  rcases check w hw with yes|⟨pp,yy⟩
  · exact ⟨eq,wz ▸ yes,inc⟩
  · exact False.elim (q_no_eighth_residue h hs sh zh qS no53 mul (by simpa only [pp,yy] using test))

theorem q_seven_slots {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (sh : S=insert z core) (zh : z≤500000)
    (qS : Q∈S) (no53 : ¬53∣ n) (mul : 4096∣ n.factorization Q)
    (qval : 12≤ valuation n Q) (outside : z∉qSeven ∨ z∉qExceptions (n.factorization Q/4096)) :
    (oddIndex n Q).divisors.card ≤ (oddComponent n Q).primeFactors.card ∧
    (oddComponent n Q).primeFactors⊆slots n S := by
  have off (r : ℕ) (hr : r∈S) (rd : r∣ Q^n.factorization Q+1) : False := by
    have v := q_only_seven h hs floor sh zh qS no53 mul hr rd
    exact outside.elim (fun ne => ne v.2.1) (fun ne => ne v.2.2)
  obtain ⟨rank,sub,_⟩ := isolated_slots_off h hs floor qS (by omega) off
  exact ⟨rank,sub⟩

end OMA.Large128.With16381.Uniform

end
