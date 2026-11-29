import RegisteredSupplierResearch19423

/-! # Degrees and exact available exponents of repeated suppliers

The archive RegisteredSupplierResearch19423 supplies the imported module.
For the registered 19423 branch a bound on the degree of one repeated
supplier, uniform over the supplier and the number, replaces the count of
all shared recipients. Its degree cannot exceed the exponent remaining
after removing the binary prime power and all repeated prime powers.
When every residual ordinary prime is supplied, a uniform bound on the
sum of those remaining exponents gives finiteness directly. -/

section

/- Shared recipients versus the largest number supplied by a single repeated prime. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

def recipients (X : Finset ℕ) (u : ℕ) := X.filter fun p => u∣ p+1

theorem from_degrees {X S : Finset ℕ} {d : ℕ} (limit : ∀u∈S,(recipients X u).card≤ d) :
    (shared X S).card≤ S.card*d := by
  have cover : shared X S⊆S.biUnion (recipients X) := by
    intro p pm
    obtain ⟨xm,_,_,_,u,um,dp,_⟩ := mem_shared.mp pm
    exact mem_biUnion.mpr ⟨u,um,mem_filter.mpr ⟨xm,dp⟩⟩
  calc
    _ ≤ (S.biUnion (recipients X)).card := card_le_card cover
    _ ≤ ∑u∈S,(recipients X u).card := card_biUnion_le
    _ ≤ ∑_u∈S,d := sum_le_sum limit
    _ = S.card*d := by simp

theorem degree_from_shared {X S : Finset ℕ} {u : ℕ} (mem : u∈S) :
    (recipients X u).card≤ max 1 (shared X S).card := by
  by_cases small : (recipients X u).card≤1
  · exact small.trans (le_max_left _ _)
  · have cover : recipients X u⊆shared X S := by
      intro p pm
      obtain ⟨pX,pd⟩ := mem_filter.mp pm
      have other : ∃q∈recipients X u,q≠p := by
        by_contra! no
        have only : recipients X u⊆{p} := by
          intro q qm
          exact mem_singleton.mpr (no q qm)
        exact small ((card_le_card only).trans_eq (card_singleton _))
      obtain ⟨q,qm,ne⟩ := other
      obtain ⟨qX,qd⟩ := mem_filter.mp qm
      exact mem_shared.mpr ⟨pX,q,qX,ne,u,mem,pd,qd⟩
    exact (card_le_card cover).trans (le_max_right _ _)

theorem degree_exponent {n u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (mem : u∈S) :
    (recipients (remaining n S) u).card≤ n.factorization u := by
  let R:=recipients (remaining n S) u
  let c (p : ℕ) := 1+p^n.factorization p
  obtain ⟨up,u2,_⟩ := (hs u).mp mem
  have entries {p : ℕ} (pm : p∈R) : p∈n.primeFactors ∧ u∣ c p := by
    obtain ⟨rest,dv⟩ := mem_filter.mp pm
    obtain ⟨hp,_,pn,simple,_⟩ := With19423.extras_data h hs (mem_erase.mp rest).2
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩,by simpa only [c,simple,pow_one,Nat.add_comm] using dv⟩
  have repeated : (∏_p∈R,u)∣∏p∈R,c p := Finset.prod_dvd_prod_of_dvd _ _ fun _ p => (entries p).2
  have full : (∏p∈R,c p)∣∏p∈n.primeFactors,c p := Finset.prod_dvd_prod_of_subset _ _ _ fun _ p => (entries p).1
  have count := repeated.trans full
  rw [Finset.prod_const] at count
  change u^R.card∣∏p∈n.primeFactors,(1+p^n.factorization p) at count
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at count
  have co : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => u2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two up).mp dv).symm)).symm
  exact (up.pow_dvd_iff_le_factorization h.2.ne').mp ((co.pow_left _).dvd_of_dvd_mul_left count)


/-- Only the largest number of recipients of one repeated prime is needed
alongside the ordinary divisibility gaps. -/
theorem family_iff_max (Family : ℕ → Finset ℕ → Prop) (physical : ∀n S,Family n S → Physical n S) :
    (∃A : ℕ,∀n S,Family n S → padicValNat 2 n≤ A) ↔
    (∃g d : ℕ,∀n S,Family n S → breaks n≤ g ∧ ∀u∈S,(recipients (remaining n S) u).card≤ d) := by
  rw [family_iff Family physical]
  constructor
  · rintro ⟨g,k,bounds⟩
    refine ⟨g,max 1 k,?_⟩
    intro n S member
    obtain ⟨left,right⟩ := bounds n S member
    exact ⟨left,fun _ m => (degree_from_shared m).trans (max_le_max_left 1 right)⟩
  · rintro ⟨g,d,bounds⟩
    refine ⟨g,954000000*d,?_⟩
    intro n S member
    obtain ⟨left,rest⟩ := bounds n S member
    have rank := (structural (physical n S member)).2.1
    exact ⟨left,(from_degrees rest).trans (Nat.mul_le_mul_right _ rank)⟩

end OMA.Large128.Shared19423

end

section

/- Exact valuations available to the ordinary suppliers after the binary
and all repeated prime-power contributions have been paid. -/
namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

def binaryCost (n u : ℕ) := (2^padicValNat 2 n+1).factorization u

def repeatedCost (n u : ℕ) (S : Finset ℕ) := ∑z∈S,(z^n.factorization z+1).factorization u

def available (n : ℕ) (S : Finset ℕ) (u : ℕ) :=
  n.factorization u-binaryCost n u-repeatedCost n u S

theorem exact_budget {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S) :
    binaryCost n u+repeatedCost n u S+(∑p∈remaining n S,(p+1).factorization u)=n.factorization u := by
  obtain ⟨h,hs,size,fd,rem,_,_,_,_,_,_,hit⟩ := input
  obtain ⟨up,u2,_⟩ := (hs u).mp um
  have umin := (size u um).1
  let F:=insert 19423 fixed
  let B:=n.primeFactors.erase 2
  let c (p : ℕ) := (p^n.factorization p+1).factorization u
  have two : 2∣ n := dvd_of_one_le_padicValNat (by clear * - rem; omega : 1≤ padicValNat 2 n)
  have twoIn : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,h.2.ne'⟩
  have rep : S⊆B := by
    intro z zm
    obtain ⟨zp,z2,sq⟩ := (hs z).mp zm
    exact mem_erase.mpr ⟨z2,Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans sq,h.2.ne'⟩⟩
  have fixedInfo : ∀p∈F,p.Prime ∧ p≠2 ∧ p≤19423 := by
    intro p pm
    simp only [F,fixed,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have divisors (p : ℕ) (pf : p∈F) : p∣ n := by
    rcases mem_insert.mp pf with rfl|m
    · exact hit
    · exact fd p m
  have out (p : ℕ) (pf : p∈F) : p∉S := fun m => by
    have l := (size p m).1
    have r := (fixedInfo p pf).2.2
    omega
  have ordinary : F⊆B\S := by
    intro p pf
    obtain ⟨pp,p2,_⟩ := fixedInfo p pf
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,divisors p pf,h.2.ne'⟩⟩,out p pf⟩
  have fixed_zero : ∑p∈F,c p=0 := by
    apply sum_eq_zero
    intro p pf
    obtain ⟨pp,p2,pl⟩ := fixedInfo p pf
    have ep := pp.factorization_pos_of_dvd h.2.ne' (divisors p pf)
    have e : n.factorization p=1 := by
      by_contra ne
      exact out p pf ((hs p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
    simp only [c,e,pow_one]
    exact Nat.factorization_eq_zero_of_not_dvd (fun dv => by
      have ub := Nat.le_of_dvd (Nat.succ_pos p) dv
      omega)
  have remEq : (B\S)\F=remaining n S := by
    ext p
    simp only [B,F,remaining,extras,mem_sdiff,mem_insert,mem_erase]
    tauto
  have sT : (∑p∈remaining n S,c p)=∑p∈remaining n S,(p+1).factorization u := by
    apply sum_congr rfl
    intro p pm
    obtain ⟨_,_,_,e,_⟩ := With19423.extras_data h hs (mem_erase.mp pm).2
    simp [c,e]
  have binary : c 2=binaryCost n u := by simp [c,binaryCost,Nat.factorization_def _ Nat.prime_two]
  have all : (∑p∈n.primeFactors,c p)=n.factorization u := by
    have e:=congrArg (fun w : ℕ => w.factorization u) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
    change ((∏p∈n.primeFactors,(1+p^n.factorization p))).factorization u=(2*n).factorization u at e
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity),Nat.factorization_mul (by decide) h.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (fun dv => u2 ((Nat.prime_dvd_prime_iff_eq up Nat.prime_two).mp dv)),zero_add] at e
    simpa only [c,add_comm 1] using e
  have e2 := Finset.add_sum_erase n.primeFactors c twoIn
  have es := sum_sdiff rep (f:=c)
  have ef := sum_sdiff ordinary (f:=c)
  rw [remEq,fixed_zero,add_zero,sT] at ef
  rw [binary,all] at e2
  change binaryCost n u+(∑p∈B,c p)=n.factorization u at e2
  change binaryCost n u+(∑p∈S,c p)+(∑p∈remaining n S,(p+1).factorization u)=n.factorization u
  omega

theorem degree_available {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S) :
    (recipients (remaining n S) u).card≤ available n S u := by
  let X:=remaining n S
  have total := exact_budget input um
  have eq : available n S u=∑p∈X,(p+1).factorization u := by
    unfold available
    change binaryCost n u+repeatedCost n u S+(∑p∈X,(p+1).factorization u)=n.factorization u at total
    omega
  have pr:=((input.2.1 u).mp um).1
  rw [eq]
  calc
    _ = ∑_p∈recipients X u,1 := by simp [X]
    _ ≤ ∑p∈recipients X u,(p+1).factorization u := sum_le_sum fun p pm =>
      pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp pm).2
    _ ≤ ∑p∈X,(p+1).factorization u := sum_le_sum_of_subset (filter_subset _ _)

theorem all_receipts_bound {n : ℕ} {S : Finset ℕ} (input : Physical n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣ p+1) :
    (remaining n S).card≤∑u∈S,available n S u := by
  let X:=remaining n S
  have cover : X⊆S.biUnion (recipients X) := by
    intro p pm
    obtain ⟨u,um,dp⟩ := full p pm
    exact mem_biUnion.mpr ⟨u,um,mem_filter.mpr ⟨pm,dp⟩⟩
  exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun _ m => degree_available input m))

theorem fully_supplied_finite (g : ℕ) : ∃A : ℕ,∀n S,Physical n S →
    (∀p∈remaining n S,∃u∈S,u∣ p+1) → (∑u∈S,available n S u)≤ g → padicValNat 2 n≤ A := by
  obtain ⟨A,close⟩ := transfer g 0
  exact ⟨A,fun n S input all limit => (close n S input).2 (Or.inl ((all_receipts_bound input all).trans limit))⟩

theorem fully_supplied_shared (k : ℕ) : ∃A : ℕ,∀n S,Physical n S →
    (∀p∈remaining n S,∃u∈S,u∣ p+1) → (shared (remaining n S) S).card≤ k → padicValNat 2 n≤ A := by
  obtain ⟨A,close⟩ := transfer (954000000+k) 0
  refine ⟨A,?_⟩
  intro n S input covered limit
  let X:=remaining n S
  have same : touched X S=X := by
    apply Finset.Subset.antisymm (filter_subset _ _)
    intro p pm
    obtain ⟨u,um,dp⟩ := covered p pm
    exact mem_filter.mpr ⟨pm,u,mem_filter.mpr ⟨um,dp⟩⟩
  have bound:=exclusive_bound X S
  rw [same] at bound
  have rank: S.card≤954000000 := (structural input).2.1
  exact (close n S input).2 (Or.inl (bound.trans (Nat.add_le_add rank limit)))


theorem full_needs_double {n : ℕ} {S : Finset ℕ} (input : Physical n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣ p+1) :
    ∃u∈S,binaryCost n u+repeatedCost n u S+2≤ n.factorization u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,dilemma⟩ := structural input
  rcases dilemma with ⟨p,pm,clear⟩|⟨p,shared⟩
  · obtain ⟨u,um,dv⟩ := full p pm
    exact False.elim (clear u um dv)
  · obtain ⟨pm,q,qm,ne,u,um,pd,qd⟩ := mem_shared.mp shared
    let X:=remaining n S
    have size : 1<(recipients X u).card := one_lt_card.mpr
      ⟨q,mem_filter.mpr ⟨qm,qd⟩,p,mem_filter.mpr ⟨pm,pd⟩,ne⟩
    have free := degree_available input um
    change (recipients X u).card≤ n.factorization u-binaryCost n u-repeatedCost n u S at free
    exact ⟨u,um,by omega⟩

end OMA.Large128.Shared19423

end

section

/- Exact contributions of the binary component at the two forced primes. -/
namespace OMA.Large128.Shared19423
open Finset

private theorem seed_lte {a u P Q : ℕ} (up : u.Prime) (u2 : u≠2) (pp : P.Prime) (qp : Q.Prime)
    (different : P≠Q) (seed : (2:ℕ)^128+1=P*Q) (rem : a%256=128) (which : u=P ∨ u=Q) :
    ((2:ℕ)^a+1).factorization u=1+(a/128).factorization u := by
  have qnot : ¬Q∣ P := fun d => different ((Nat.prime_dvd_prime_iff_eq qp pp).mp d).symm
  have pnot : ¬P∣ Q := fun d => different ((Nat.prime_dvd_prime_iff_eq pp qp).mp d)
  let : Fact u.Prime := ⟨up⟩
  have dvd : u∣(2:ℕ)^128+1 := by
    rw [seed]
    rcases which with rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have base : ((2:ℕ)^128+1).factorization u=1 := by
    rw [seed,Nat.factorization_mul pp.ne_zero qp.ne_zero,Finsupp.add_apply]
    rcases which with rfl|rfl
    · rw [pp.factorization_self,Nat.factorization_eq_zero_of_not_dvd pnot,Nat.add_zero]
    · rw [Nat.factorization_eq_zero_of_not_dvd qnot,qp.factorization_self,Nat.zero_add]
  have split : 128*(a/128)=a := by omega
  have odd : Odd (a/128) := ⟨a/256,by omega⟩
  have no : ¬u∣(2:ℕ)^128 := fun d => u2 ((Nat.prime_dvd_prime_iff_eq up Nat.prime_two).mp (up.dvd_of_dvd_pow d))
  have val := padicValNat.pow_add_pow (p:=u) (x:=(2:ℕ)^128) (y:=1) (up.odd_of_ne_two u2) dvd no odd
  rw [one_pow,←pow_mul,split] at val
  simpa only [←Nat.factorization_def _ up,base] using val

theorem fermat_binary {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (which : u=P ∨ u=Q) :
    (2^padicValNat 2 n+1).factorization u=1+(padicValNat 2 n/128).factorization u := by
  obtain ⟨_,hs,_,_,rem,_,_,pS,qS,_,_,_⟩ := input
  have um : u∈S := which.elim (fun eq => eq ▸ pS) (fun eq => eq ▸ qS)
  obtain ⟨up,u2,_⟩ := (hs u).mp um
  exact seed_lte up u2 ((hs P).mp pS).1 ((hs Q).mp qS).1 (by decide) (by decide +kernel) rem which

end OMA.Large128.Shared19423

end

namespace OMA.Large128.Shared19423

theorem fixed_degree {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (which : u=P ∨ u=Q) :
    (recipients (remaining n S) u).card+repeatedCost n u S+1+
      (padicValNat 2 n/128).factorization u≤ n.factorization u := by
  have um : u∈S := which.elim (fun eq => eq ▸ input.2.2.2.2.2.2.2.1)
    (fun eq => eq ▸ input.2.2.2.2.2.2.2.2.1)
  have cap := degree_available input um
  have equation := exact_budget input um
  have binary := fermat_binary input which
  unfold available at cap
  change binaryCost n u=1+(padicValNat 2 n/128).factorization u at binary
  omega

theorem registered_iff_maximum :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H4 ↔
    ∃g d : ℕ,∀n S,registered n S → breaks n≤ g ∧ ∀u∈S,(recipients (remaining n S) u).card≤ d := by
  have physically (n : ℕ) (S : Finset ℕ) (r : registered n S) : Physical n S := by
    obtain ⟨h,hs,size,fd,rem,adm,_,thin,pS,_,_,_,qS,_,_,_,_,_,loc,off,hit⟩ := r
    exact ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩
  exact registered_iff_supplier_counts.trans ((family_iff registered physically).symm.trans
    (family_iff_max registered physically))

end OMA.Large128.Shared19423
