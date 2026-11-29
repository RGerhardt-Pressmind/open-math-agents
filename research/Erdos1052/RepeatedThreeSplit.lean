import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Disjoint binary and ternary prime supports for the repeated-3 balance.
Their exact local prime valuations identify the dyadic phase; the forced
ternary prime 5 omits one 3-budget among every five consecutive integers. -/

namespace OMA.OddPool
open Finset

private theorem split_source {R : Finset ℕ} {D F T : ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=T*(∏p∈R,p)) :
    ∃X⊆R,∃A B : ℕ,A*B=T ∧
      D*(∏p∈X,(p+1))=A*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=B*(∏p∈R\X,p) := by
  induction R using Finset.induction_on_max generalizing D F with
  | empty =>
    exact ⟨∅,Subset.rfl,D,F,by simpa using eq,by simp,by simp⟩
  | insert p S lt ih =>
    have ps : p∉S := fun h => (lt_irrefl p) (lt p h)
    have prime := (pr p (mem_insert_self ..)).1
    have pOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (pr p (mem_insert_self ..)).2)
    have ordinary (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 := pr q (mem_insert_of_mem m)
    simp only [prod_insert ps] at eq
    have noRest : ¬p∣∏q∈S,(q+1) := by
      intro bad
      obtain ⟨q,m,dv⟩ := prime.prime.exists_mem_finset_dvd bad
      have qOdd := Nat.odd_iff.mp ((ordinary q m).1.odd_of_ne_two (ordinary q m).2)
      have smaller := lt q m
      have lower := Nat.le_of_dvd (Nat.succ_pos q) dv
      omega
    have noSelf : ¬p∣p+1 := fun d => prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp d))
    have hit : p∣D*F*((p+1)*∏q∈S,(q+1)) := eq ▸ (dvd_mul_right p _).mul_left _
    have side := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right
      (fun other => (prime.dvd_mul.mp other).elim noSelf noRest))
    have remove {A B : ℕ} (bal : (p*A)*B*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q)) :
        (A*(p+1))*B*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bal
    rcases side with ⟨d,rfl⟩|⟨f,rfl⟩
    · obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary (remove eq)
      have px : p∉X := fun h => ps (sub h)
      have comp : insert p S \ insert p X=S\X := by
        ext t
        simp only [mem_sdiff,mem_insert]
        by_cases same : t=p
        · subst t; simp [ps]
        · simp [same]
      refine ⟨insert p X,insert_subset_insert p sub,A,B,total,?_,by simpa only [comp] using right⟩
      simp only [prod_insert px]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) left
    · have flip : (p*f)*D*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using eq
      have rest : D*(f*(p+1))*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using remove flip
      obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary rest
      have px : p∉X := fun h => ps (sub h)
      have pc : p∉S\X := fun h => ps (mem_sdiff.mp h).1
      refine ⟨X,sub.trans (subset_insert _ _),A,B,total,left,?_⟩
      rw [insert_sdiff_of_notMem _ px]
      simp only [prod_insert pc]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) right

/-- The four terminal factors include the exact complementary binary exponents and odd multipliers. -/
theorem allocate {R : Finset ℕ} {D F I G : ℕ} (oddG : Odd G)
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=2^I*G*(∏p∈R,p)) :
    ∃ X⊆R,∃ i k g h : ℕ,i+k=I ∧ g*h=G ∧ 0<g ∧ 0<h ∧ Odd g ∧ Odd h ∧
      D*(∏p∈X,(p+1))=2^i*g*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=2^k*h*(∏p∈R\X,p) := by
  obtain ⟨X,sub,A,B,total,left,right⟩ := split_source pr eq
  have dvd : A∣2^I*G := total ▸ dvd_mul_right A B
  obtain ⟨a,g,da,dg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨h,gh⟩ := dg
  have oddBoth := Nat.odd_mul.mp (show Odd (g*h) from gh ▸ oddG)
  have gpos : 0<g := by obtain ⟨l,hl⟩ := oddBoth.1; omega
  have hpos : 0<h := by obtain ⟨l,hl⟩ := oddBoth.2; omega
  have ik : i+(I-i)=I := by omega
  have other : B=2^(I-i)*h := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*g)
    rw [total,gh]
    conv_lhs => rw [← ik,pow_add]
    ring
  exact ⟨X,sub,i,I-i,g,h,ik,gh.symm,gpos,hpos,oddBoth.1,oddBoth.2,left,by simpa only [other] using right⟩

end OMA.OddPool

namespace OMA.RepeatedThreeSources

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev Ordinary (p : ℕ) := p.Prime ∧ p≠2 ∧ p≠3

abbrev Successor (p q : ℕ) : Prop := Ordinary q ∧ q ∣ p+1

structure Component (D i j : ℕ) (S : Finset ℕ) : Prop where
  prime : ∀ p∈S, Ordinary p
  balance : D * (∏p∈S,(p+1)) = 2^i*3^j * (∏p∈S,p)

namespace Component

variable {D i j : ℕ} {S : Finset ℕ}

/-- Every ordinary prime has exactly one occurrence in the source or in
the factors p+1 of its own component. The two exceptional columns give
the complete binary and ternary budgets of that same component. -/
theorem valuation (C : Component D i j S) (q : ℕ) :
    D.factorization q + (∑p∈S,(p+1).factorization q) =
      (if 2=q then i else 0) + (if 3=q then j else 0) + (if q∈S then 1 else 0) := by
  have dn : (∏p∈S,p) ≠ 0 := (prod_pos fun p hp => (C.prime p hp).1.pos).ne'
  have nm : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have pos : 0 < 2^i*3^j*(∏p∈S,p) := by positivity
  rw [←C.balance] at pos
  have D0 : D≠0 := (Nat.pos_of_mul_pos_right pos).ne'
  have eq := congrArg Nat.factorization C.balance
  rw [Nat.factorization_mul D0 nm, Nat.factorization_mul (a:=2^i*3^j) (by positivity) dn,
    Nat.factorization_mul (a:=2^i) (by positivity) (by positivity),
    Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_prod (g:=fun p:ℕ => p) (fun p hp => (C.prime p hp).1.ne_zero),
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow] at eq
  have values := congrArg (fun f : ℕ →₀ ℕ => f q) eq
  have count : (∑p∈S,p.factorization q) = if q∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization q) = ∑p∈S,(if p=q then 1 else 0) := by
           apply sum_congr rfl
           intro p hp
           rw [(C.prime p hp).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,count] using values

theorem root (C : Component D i j S) {q : ℕ} (oq : Ordinary q) (dv : q ∣ D) : q∈S := by
  by_contra no
  have eq := C.valuation q
  simp [Ne.symm oq.2.1, Ne.symm oq.2.2, no] at eq
  have D0 : D≠0 := by
    intro z
    have pos : 0 < 2^i*3^j*(∏p∈S,p) :=
      Nat.mul_pos (by positivity) (prod_pos fun p hp => (C.prime p hp).1.pos)
    rw [←C.balance,z,zero_mul] at pos
    omega
  exact (oq.1.factorization_pos_of_dvd D0 dv).ne' eq.1

theorem child (C : Component D i j S) {p q : ℕ} (pm : p∈S) (oq : Ordinary q)
    (dv : q ∣ p+1) : q∈S := by
  by_contra no
  have eq := C.valuation q
  simp only [if_neg (Ne.symm oq.2.1),if_neg (Ne.symm oq.2.2),if_neg no,zero_add] at eq
  have positive : 0 < (p+1).factorization q := oq.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have le := single_le_sum (f:=fun t : ℕ => (t+1).factorization q) (fun _ _ => Nat.zero_le _) pm
  have zero : (∑ t∈S,(t+1).factorization q) = 0 := (Nat.add_eq_zero_iff.mp eq).2
  exact (Nat.not_lt_of_ge (le.trans zero.le)) positive

/-- Every finite successor chain remains inside the component of its root. -/
theorem descendant (C : Component D i j S) {p q : ℕ} (pm : p∈S)
    (path : Relation.ReflTransGen Successor p q) : q∈S := by
  induction path with
  | refl => exact pm
  | tail _ step ih => exact C.child ih step.1 step.2

theorem three_budget (C : Component D i j S) (n3 : ¬3 ∣ D) :
    j = ∑ p ∈ S, (p+1).factorization 3 := by
  have outside : 3 ∉ S := fun m => (C.prime 3 m).2.2 rfl
  simpa [Nat.factorization_eq_zero_of_not_dvd n3,outside] using (C.valuation 3).symm

theorem supplier_count (C : Component D i j S) (n3 : ¬3∣D) :
    (S.filter (fun p => p%3=2)).card ≤ j := by
  rw [C.three_budget n3,card_eq_sum_ones]
  apply (Finset.sum_le_sum (g:=fun p : ℕ => (p+1).factorization 3) ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro p hp
  exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
    (by have := (mem_filter.mp hp).2; omega)

/-- The complete numerator consumes precisely the ordinary primes of this support. -/
theorem numerator_iff (C : Component D i j S) {q : ℕ} (oq : Ordinary q) :
    q ∣ D*(∏p∈S,(p+1)) ↔ q∈S := by
  have n2 : ¬q∣2^i := fun dv => oq.2.1 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_two).mp
    (oq.1.dvd_of_dvd_pow dv))
  have n3 : ¬q∣3^j := fun dv => oq.2.2 ((Nat.prime_dvd_prime_iff_eq oq.1 Nat.prime_three).mp
    (oq.1.dvd_of_dvd_pow dv))
  rw [C.balance,oq.1.dvd_mul,oq.1.dvd_mul]
  simp only [n2,n3,false_or]
  constructor
  · intro dv
    obtain ⟨p,hp,qp⟩ := (Prime.dvd_finsetProd_iff oq.1.prime _).mp dv
    have eq := (Nat.prime_dvd_prime_iff_eq oq.1 (C.prime p hp).1).mp qp
    exact eq ▸ hp
  · exact fun hp => dvd_prod_of_mem (fun p : ℕ => p) hp

/-- Every ordinary p contributes at least one factor 2 through p+1. -/
theorem card_le_two (C : Component D i j S) : S.card ≤ i := by
  have no : 2 ∉ S := fun hp => (C.prime 2 hp).2.1 rfl
  have v := C.valuation 2
  simp [no] at v
  rw [card_eq_sum_ones]
  apply (Finset.sum_le_sum (g:=fun p : ℕ => (p+1).factorization 2) ?_).trans
    (show (∑ p∈S,(p+1).factorization 2) ≤ i by omega)
  intro p hp
  have residue := Nat.odd_iff.mp ((C.prime p hp).1.odd_of_ne_two (C.prime p hp).2.1)
  exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)

private theorem cost (C : Component D i j S) : D ≤ 2^i*3^j := by
  have prd : (∏p∈S,p) ≤ ∏p∈S,(p+1) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
  apply Nat.le_of_mul_le_mul_right _ (prod_pos fun p hp => (C.prime p hp).1.pos)
  exact (Nat.mul_le_mul_left D prd).trans_eq C.balance

private theorem five_cost (C : Component D i j S) (five : 5∈S) : 6*D ≤ 5*(2^i*3^j) := by
  have single : 6*(∏p∈S,p) ≤ 5*(∏p∈S,(p+1)) := by
    have rem : (∏p∈S.erase 5,p) ≤ ∏p∈S.erase 5,(p+1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_succ p)
    rw [←mul_prod_erase S (fun p => p) five, ←mul_prod_erase S (fun p => p+1) five]
    simpa only [show 5+1=6 by decide,←mul_assoc,show 6*5=30 by decide,show 5*6=30 by decide]
      using Nat.mul_le_mul_left 30 rem
  apply Nat.le_of_mul_le_mul_right _ (prod_pos fun p hp => (C.prime p hp).1.pos)
  calc 6*D*(∏p∈S,p) = D*(6*(∏p∈S,p)) := by ring
       _ ≤ D*(5*(∏p∈S,(p+1))) := Nat.mul_le_mul_left D single
       _ = 5*(D*(∏p∈S,(p+1))) := by ring
       _ = 5*(2^i*3^j)*(∏p∈S,p) := by rw [C.balance]; ring

end Component

structure Split (a e : ℕ) (R : Finset ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  i : ℕ
  h : ℕ
  j : ℕ
  k : ℕ
  disjoint : Disjoint X Y
  cover : X ∪ Y = R
  two : i+h=a
  three : j+k=e
  binary : Component (2^a+1) i j X
  ternary : Component ((3^e+1)/2) h k Y
  phase : h = Nat.log 2 (3^j)
  lower : 2^h < 3^j
  upper : 3^(j+1) < 5*2^h
  binary_positive : 0<j
  ternary_positive : 0<k
  binary_budget : j = ∑p∈X,(p+1).factorization 3
  ternary_budget : k = ∑p∈Y,(p+1).factorization 3
  five : 5∈Y
  binary_root : ∃ p∈X, p∣2^a+1 ∧ p%3=2 ∧ p≠5

private theorem half_eq (e : ℕ) : 2*((3^e+1)/2) = 3^e+1 := by
  obtain ⟨v,eq⟩ := (by decide : Odd 3).pow (n:=e)
  omega

private theorem five_divides_half {e : ℕ} (pe : e%4=2) : 5∣(3^e+1)/2 := by
  have d : 5 ∣ 1+3^e :=
    (show 5 ∣ 1+3^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) pe)
  rw [add_comm,←half_eq e] at d
  exact ((by decide : Nat.Prime 5).dvd_mul.mp d).resolve_left (by decide)

/-- Split the original equality itself, keeping both prime sets and both
exact source equations. The ternary factor 5 improves the upper dyadic
phase bound from 2 to 5/3. -/
theorem of_balance {a e : ℕ} {R : Finset ℕ} (pa : Even a) (pe : e%4=2)
    (pr : ∀ p∈R, Ordinary p)
    (bal : (2^a+1)*((3^e+1)/2)*(∏p∈R,(p+1)) = 2^a*3^e*(∏p∈R,p)) :
    Nonempty (Split a e R) := by
  obtain ⟨X,sub,i,h,g,l,ih,gl,_,_,_,_,left,right⟩ := OMA.OddPool.allocate
    ((by decide : Odd 3).pow) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) bal
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (gl ▸ dvd_mul_right g l)
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (gl ▸ dvd_mul_left l (3^j))
  have jk : j+k=e := pow_right_injective₀ (by decide : 0<3) (by decide : (3:ℕ)≠1)
    (by change 3^(j+k)=3^e; rwa [pow_add])
  let Y := R\X
  have B : Component (2^a+1) i j X := ⟨fun p hp => pr p (sub hp),left⟩
  have T : Component ((3^e+1)/2) h k Y := ⟨fun p hp => pr p (mem_sdiff.mp hp).1,right⟩
  have dis : Disjoint X Y := Finset.disjoint_sdiff
  have five : 5∈Y := T.root (by decide) (five_divides_half pe)
  have lo : 2^h < 3^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    rw [←pow_add,ih]
    exact (Nat.lt_succ_self _).trans_le B.cost
  have hi : 3^(j+1) < 5*2^h := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^k)
    have bound := T.five_cost five
    have half : 2*((3^e+1)/2) = 3^j*3^k+1 := by rw [←pow_add,jk]; exact half_eq e
    rw [pow_succ]
    nlinarith only [bound,half]
  have jpos : 0<j := by
    by_contra! z
    have eq : j=0 := by omega
    rw [eq,pow_zero] at lo
    have pos := pow_pos (by decide : 0<2) h
    omega
  have rem2 : (2^a+1)%3=2 := by
    obtain ⟨t,eq⟩ := pa
    rw [show a=2*t by omega,pow_mul]
    have sign : 2^2 ≡ 1 [MOD 3] := by decide
    have fg := (sign.pow t).add_right 1
    simpa only [Nat.ModEq,one_pow,show (1+1)%3=2 by decide] using fg
  have binbud := B.three_budget (by omega)
  have tpos : 0<e := by omega
  have n3 := dvd_pow_self 3 tpos.ne'
  have half := half_eq e
  have ternbud := T.three_budget (by omega)
  have kpos : 0<k := by
    have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) five
    have one : 0 < (5+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd
      (by decide) (by decide)
    omega
  have hpos : 0<h := by
    by_contra! z
    have eq : h=0 := by omega
    rw [eq,pow_zero,mul_one] at hi
    have p : 3^2 ≤ 3^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have oddD : Odd (2^a+1) := Nat.odd_iff.mpr (by
    have dvd := dvd_pow_self 2 (by omega : a≠0)
    omega)
  obtain ⟨p,pp,dv,modp⟩ := exists_prime_mod3 _ rem2
  have op : Ordinary p := ⟨pp,fun eq => by
    subst p
    have := Nat.odd_iff.mp oddD
    omega,by omega⟩
  have pm := B.root op dv
  refine ⟨⟨X,Y,i,h,j,k,dis,?_,ih,jk,B,T,?_,lo,hi,jpos,kpos,binbud,ternbud,five,
    ⟨p,pm,dv,modp,fun eq => Finset.disjoint_left.mp dis pm (eq ▸ five)⟩⟩⟩
  · exact Finset.union_sdiff_of_subset sub
  · apply (Nat.log_eq_of_pow_le_of_lt_pow lo.le _).symm
    rw [pow_succ] at hi ⊢
    omega

/-- Direct specialization to the original unitary-perfect number; the residual
set consists of exactly its prime factors other than 2 and 3. -/
theorem actual {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (pa : Even (padicValNat 2 n)) (pe : n.factorization 3 % 4 = 2) :
    Nonempty (Split (padicValNat 2 n) (n.factorization 3) ((n.primeFactors.erase 2).erase 3)) := by
  have dvd := (dvd_pow_self 3 two_ne_zero).trans ((hS 3).mpr rfl).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd,hn.2.ne'⟩
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r = 1 := by
    intro r hm r2 r3
    have rp := Nat.prime_of_mem_primeFactors hm
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    by_contra ne
    exact r3 ((hS r).mp ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  obtain ⟨pr,eq⟩ := kernel_balance_one hn mem (by decide) simple
  simp only [Finset.mem_singleton,Finset.filter_ne'] at pr eq
  rw [Nat.factorization_def n Nat.prime_two,add_comm 1 (3^_),←half_eq _,pow_succ] at eq
  apply of_balance pa pe (fun r hr => ⟨(pr r hr).1,(pr r hr).2,Finset.ne_of_mem_erase hr⟩)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using eq

/-- Every odd prime divisor of either original, unnormalized seed is in its
own component. The budgets already exclude 3 from the two seeds. -/
theorem Split.seed_membership {a e : ℕ} {R : Finset ℕ} (b : Split a e R) {q : ℕ}
    (prime : q.Prime) (odd : q≠2) :
    (q ∣ 2^a+1 → q∈b.X) ∧ (q ∣ 3^e+1 → q∈b.Y) := by
  constructor
  · intro dv
    apply b.binary.root ⟨prime,odd,?_⟩ dv
    rintro rfl
    have no : 3∉b.X := fun hm => (b.binary.prime 3 hm).2.2 rfl
    have v : (2^a+1).factorization 3 + b.j = 0 + b.j := by
      simpa [no,←b.binary_budget] using b.binary.valuation 3
    exact (Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^a+1≠0) dv).ne'
      (Nat.add_right_cancel v)
  · intro dv
    have epos : 0<e := by have := b.three; have := b.binary_positive; omega
    have nd : q≠3 := by
      rintro rfl
      have := dvd_pow_self 3 epos.ne'
      omega
    rw [←half_eq e] at dv
    exact b.ternary.root ⟨prime,odd,nd⟩ (prime.dvd_mul.mp dv |>.resolve_left
      (fun d => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d)))

/-- The two original seeds have no common ordinary descendant at any finite depth. -/
theorem Split.disjoint_paths {a e : ℕ} {R : Finset ℕ} (b : Split a e R) {p r q : ℕ}
    (pp : p.Prime) (p2 : p≠2) (pd : p ∣ 2^a+1)
    (rp : r.Prime) (r2 : r≠2) (rd : r ∣ 3^e+1)
    (left : Relation.ReflTransGen Successor p q) (right : Relation.ReflTransGen Successor r q) :
    False := Finset.disjoint_left.mp b.disjoint
      (b.binary.descendant ((b.seed_membership pp p2).1 pd) left)
      (b.ternary.descendant ((b.seed_membership rp r2).2 rd) right)

/-- No ordinary prime can divide both full source numerators. -/
theorem Split.separate {a e : ℕ} {R : Finset ℕ} (b : Split a e R) {q : ℕ}
    (oq : Ordinary q) (x : q ∣ (2^a+1)*(∏p∈b.X,(p+1))) :
    ¬q ∣ ((3^e+1)/2)*(∏p∈b.Y,(p+1)) := fun y =>
  Finset.disjoint_left.mp b.disjoint ((b.binary.numerator_iff oq).mp x) ((b.ternary.numerator_iff oq).mp y)

/-- Peel the forced ternary root 5 from its own support, spending exactly
one unit of each budget. In particular k=1 leaves a purely dyadic balance. -/
theorem Split.peel_five {a e : ℕ} {R : Finset ℕ} (b : Split a e R) (pe : e%4=2) :
    Component ((3^e+1)/10) (b.h-1) (b.k-1) (b.Y.erase 5) := by
  have jmin : 3 ≤ 3^b.j := (by decide : 3=3^1) ▸
    Nat.pow_le_pow_right (by decide) b.binary_positive
  have hpos : 0<b.h := b.phase ▸ Nat.log_pos (by decide) (by omega)
  have kpos := b.ternary_positive
  have peel : (3^e+1)/2 = 5*((3^e+1)/10) := by
    simpa only [Nat.div_div_eq_div_mul] using (Nat.mul_div_cancel' (five_divides_half pe)).symm
  have two : 2^b.h = 2*2^(b.h-1) := by rw [←pow_succ',Nat.sub_add_cancel hpos]
  have three : 3^b.k = 3*3^(b.k-1) := by rw [←pow_succ',Nat.sub_add_cancel kpos]
  have eq := b.ternary.balance
  rw [←mul_prod_erase b.Y (fun p : ℕ => p+1) b.five,
    ←mul_prod_erase b.Y (fun p : ℕ => p) b.five,peel,two,three] at eq
  refine ⟨fun p hp => b.ternary.prime p (mem_of_mem_erase hp),?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<30)
  linear_combination eq

end OMA.RepeatedThreeSources

namespace OMA.RepeatedThreeSources

abbrev AdmissibleBudget (j : ℕ) : Prop := ∃ h : ℕ, 2^h < 3^j ∧ 3^(j+1) < 5*2^h

private theorem blocked {j H : ℕ} (small : 3^j < 2^(H+1))
    (large : 5*2^H ≤ 3^(j+1)) : ¬AdmissibleBudget j := by
  rintro ⟨h,lo,hi⟩
  have le : h < H+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans small)
  have cap := Nat.pow_le_pow_right (by decide : 0<2) (show h≤H by omega)
  omega

theorem gap (J : ℕ) : ∃ t≤4, ¬AdmissibleBudget (J+t) := by
  by_cases admissible : AdmissibleBudget J
  · obtain ⟨h,lo,hi⟩ := admissible
    rw [pow_succ] at hi
    by_cases first : 27*3^J < 32*2^h
    · exact ⟨3,by decide,blocked (H:=h+4) (by norm_num [pow_add]; omega)
        (by norm_num [pow_add]; omega)⟩
    by_cases second : 3*3^J < 4*2^h
    · exact ⟨1,by decide,blocked (H:=h+1) (by norm_num [pow_add]; omega)
        (by norm_num [pow_add]; omega)⟩
    by_cases third : 81*3^J < 128*2^h
    · exact ⟨4,by decide,blocked (H:=h+6) (by norm_num [pow_add]; omega)
        (by norm_num [pow_add]; omega)⟩
    exact ⟨2,by decide,blocked (H:=h+3) (by norm_num [pow_add]; omega)
      (by norm_num [pow_add]; omega)⟩
  · exact ⟨0,by decide,by simpa only [Nat.add_zero] using admissible⟩

theorem every_five (J : ℕ) :
    ∃ j, J≤j ∧ j≤J+4 ∧ ∀ {a e : ℕ} {R : Finset ℕ} (b : Split a e R), b.j≠j := by
  obtain ⟨t,le,no⟩ := gap J
  refine ⟨J+t,by omega,by omega,?_⟩
  intro a e R b eq
  exact no (eq ▸ ⟨b.h,b.lower,b.upper⟩ : AdmissibleBudget (J+t))

/-- The phase inequality by itself always admits at least one of two
consecutive integers, so the arithmetic gap does not bound the budget. -/
theorem admissible_in_two (J : ℕ) : AdmissibleBudget J ∨ AdmissibleBudget (J+1) := by
  by_cases zero : J=0
  · subst J
    exact Or.inr ⟨1,by decide,by decide⟩
  have size : 1 < 3^J := by
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤J)
    omega
  let h := Nat.log 2 (3^J-1)
  have lo : 2^h < 3^J := by
    have lower := Nat.pow_log_le_self 2 (by omega : 3^J-1≠0)
    change 2^h ≤ 3^J-1 at lower
    omega
  have up := Nat.lt_pow_succ_log_self (by decide : 1<2) (3^J-1)
  change 3^J-1 < 2^(h+1) at up
  rw [pow_succ] at up
  by_cases good : 3^(J+1) < 5*2^h
  · exact Or.inl ⟨h,lo,good⟩
  · rw [pow_succ] at good
    exact Or.inr ⟨h+2,by norm_num [pow_add]; omega,by norm_num [pow_add]; omega⟩

theorem four_admissible :
    AdmissibleBudget 6 ∧ AdmissibleBudget 7 ∧ AdmissibleBudget 8 ∧ AdmissibleBudget 9 :=
  ⟨⟨9,by decide,by decide⟩,⟨11,by decide,by decide⟩,⟨12,by decide,by decide⟩,
    ⟨14,by decide,by decide⟩⟩

end OMA.RepeatedThreeSources

#print axioms OMA.RepeatedThreeSources.actual
#print axioms OMA.RepeatedThreeSources.Split.disjoint_paths
#print axioms OMA.RepeatedThreeSources.Split.peel_five
#print axioms OMA.RepeatedThreeSources.every_five
#print axioms OMA.RepeatedThreeSources.admissible_in_two
