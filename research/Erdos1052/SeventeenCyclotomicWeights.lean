import SeventeenBinaryOrderWeights

/-! Count the distinct prime factors of every cyclotomic component in each source.
A composite component contributes an extra unit whenever the source is squarefree. -/
namespace OMA.Fresh0510.CyclotomicWeights

open Finset Polynomial
open OMA.Fresh0510.FixedCutoff

set_option maxRecDepth 4096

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

noncomputable def component (C b k : ℕ) : ℕ :=
  C.gcd (((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs)

noncomputable def composite_indices (C b scale u : ℕ) : Finset ℕ :=
  u.divisors.filter fun d => ¬(component C b (scale*d)).Prime

private theorem data {b e C h k : ℕ} (hb : 4≤b) (hk : 0<k)
    (div : k∣e) (oddQuotient : Odd (e/k)) (comp : b^e+1=h*C)
    (small : h≤2) (ph : 0<h) (odd : ¬2∣C) (cop : C.Coprime e) :
    1<component C b k ∧
      ∀r∈(component C b k).primeFactors,r∈C.primeFactors ∧ orderOf ((b:ℕ):ZMod r)=2*k := by
  let z := ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs
  have ca : C≠0 := by rintro rfl; simp at comp
  have gt : 2<z := (show 2≤b-1 by omega).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*k) (by omega : b≠1))
  have base : b^k+1∣b^e+1 := by
    have power := oddQuotient.nat_add_dvd_pow_add_pow (b^k) 1
    rwa [one_pow,←pow_mul,Nat.mul_div_cancel' div] at power
  have zd : z∣h*C := comp ▸ (cyclotomic_plus hk (by omega : 2≤b)).trans base
  have positive : 0<C.gcd z := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero ca)
  have notOne : C.gcd z≠1 := by
    intro low
    have g : C.Coprime z := low
    have bound := Nat.le_of_dvd ph (g.symm.dvd_of_dvd_mul_right zd)
    omega
  refine ⟨by change 1<C.gcd z; omega,?_⟩
  intro r rm
  obtain ⟨rp,rf,_⟩ := Nat.mem_primeFactors.mp rm
  have rc := rf.trans (Nat.gcd_dvd_left C z)
  have rv := rf.trans (Nat.gcd_dvd_right C z)
  let : Fact r.Prime := ⟨rp⟩
  have exclude : ¬r∣2*k := by
    intro hit
    rcases rp.dvd_mul.mp hit with two|factor
    · exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp two) ▸ rc)
    · exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rc (factor.trans div))
  let : NeZero ((2*k:ℕ):ZMod r) := ⟨fun h0 => exclude ((ZMod.natCast_eq_zero_iff _ _).mp h0)⟩
  have root : IsRoot (cyclotomic (2*k) (ZMod r)) (b:ZMod r) := by
    have id : (Int.castRingHom (ZMod r)) (b:ℤ)=(b:ZMod r) := by simp
    rw [IsRoot.def,←map_cyclotomic_int (2*k) (ZMod r),eval_map,←id,eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast rv)
  exact ⟨Nat.mem_primeFactors.mpr ⟨rp,rc,ca⟩,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

private theorem squarefree_count {m : ℕ} (sq : Squarefree m) (hm : 1 < m) :
    1+(if ¬m.Prime then 1 else 0) ≤ m.primeFactors.card := by
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have pm : p∈m.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩
  have non := Finset.card_pos.mpr ⟨p,pm⟩
  by_cases good : m.Prime
  · simp only [good,not_true_eq_false,if_false,add_zero]
    omega
  simp only [good,not_false_eq_true,if_true]
  by_contra bad
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (by omega : m.primeFactors.card=1)
  have qm : q∈m.primeFactors := hq ▸ Finset.mem_singleton_self q
  have qp := (Nat.mem_primeFactors.mp qm).1
  have eq := Nat.prod_primeFactors_of_squarefree sq
  rw [hq,Finset.prod_singleton] at eq
  exact good (eq ▸ qp)

/-- Every composite component requires at least two primes of its own order. -/
theorem component_count {b e C h u s : ℕ} (hb : 4≤b) (oddU : Odd u) (phase : e=2^s*u)
    (comp : b^e+1=h*C) (small : h≤2) (ph : 0<h) (odd : ¬2∣C) (cop : C.Coprime e)
    (sq : Squarefree C) :
    u.divisors.card+(composite_indices C b (2^s) u).card≤C.primeFactors.card := by
  classical
  have point (d : ℕ) (hd : d∈u.divisors) :
      1+(if ¬(component C b (2^s*d)).Prime then 1 else 0)≤
        (C.primeFactors.filter (fun r => orderOf ((b:ℕ):ZMod r)=(2*2^s)*d)).card := by
    obtain ⟨v,hv⟩ := (Nat.mem_divisors.mp hd).1
    have vo := (Nat.odd_mul.mp (hv ▸ oddU : Odd (d*v))).2
    have eu : e=(2^s*d)*v := by rw [phase,hv,Nat.mul_assoc]
    have dp := Nat.pos_of_mem_divisors hd
    have kp : 0<2^s*d := by positivity
    obtain ⟨more,pr⟩ := data hb kp ⟨v,eu⟩ (by simpa only [eu,Nat.mul_div_cancel_left _ kp] using vo)
      comp small ph odd cop
    have sf := sq.squarefree_of_dvd (Nat.gcd_dvd_left C (((cyclotomic (2*(2^s*d)) ℤ).eval (b:ℤ)).natAbs))
    refine (squarefree_count sf more).trans (Finset.card_le_card ?_)
    intro r rm
    obtain ⟨mem,order⟩ := pr r rm
    exact Finset.mem_filter.mpr ⟨mem,by simpa only [Nat.mul_assoc] using order⟩
  have summed := Finset.sum_le_sum point
  have cap := order_count_le C b (2*2^s) (by positivity) u.divisors
  unfold order_count at cap
  have h := summed.trans cap
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,Finset.sum_boole,Nat.cast_id,composite_indices] using h

private theorem half_coprime {x t C : ℕ} (g : t.gcd (x^t+1)=2)
    (fac : x^t+1=2*C) (odd : ¬2∣C) : C.Coprime t := by
  apply Nat.coprime_of_dvd
  intro r rp rc rt
  have d : r∣x^t+1 := fac ▸ rc.trans (dvd_mul_left _ _)
  have small : r∣2 := g ▸ Nat.dvd_gcd rt d
  exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp small) ▸ rc)

theorem three_composite_counts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    let u:=a/4
    let v:=b/2
    let w:=e/2^s
    u.divisors.card+v.divisors.card+w.divisors.card+
      (composite_indices (2^a+1) 16 1 u).card+
      (composite_indices ((17^b+1)/2) 17 2 v).card+
      (composite_indices ((29^e+1)/2) 29 (2^s) w).card+4≤a := by
  dsimp only
  let a:=padicValNat 2 n
  let b:=n.factorization 17
  let e:=n.factorization 29
  let s:=padicValNat 2 e
  let u:=a/4
  let v:=b/2
  let w:=e/2^s
  let D:=2^a+1
  let E:=(17^b+1)/2
  let F:=(29^e+1)/2
  let N:=D*(E*F)
  change a%8=4 at ha
  have member17 : 17∈({17,29}:Finset ℕ) := by decide
  have b4 : b%4=2 := OMA.Fixed1729.phase17 hn hs member17 phase
  have a4 : a=4*u := by dsimp [u];omega
  have b2 : b=2*v := by dsimp [v];omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have ov : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
  have epos : 0<e := lt_of_lt_of_le (by decide : 0<2)
    (((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 29).mp (by decide)).2.2)
  have ow : Odd w := by
    have v := Nat.not_dvd_ordCompl Nat.prime_two epos.ne'
    change ¬2∣e/2^e.factorization 2 at v
    rw [Nat.factorization_def _ Nat.prime_two] at v
    exact Nat.odd_iff.mpr (by change e/2^(padicValNat 2 e)%2=1;omega)
  have es : e=2^s*w := by
    have t := Nat.ordProj_mul_ordCompl_eq_self e 2
    change 2^e.factorization 2*(e/2^e.factorization 2)=e at t
    rw [Nat.factorization_def _ Nat.prime_two] at t
    exact t.symm
  have mE : (17^b+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have mF : (29^e+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have sE : 17^b+1=2*E := by dsimp [E];omega
  have sF : 29^e+1=2*F := by dsimp [F];omega
  have oE : ¬2∣E := by dsimp [E];omega
  have oF : ¬2∣F := by dsimp [F];omega
  have oD : ¬2∣D := by
    have k := dvd_pow_self 2 (by omega : a≠0)
    change ¬2∣2^a+1;omega
  obtain ⟨gA,gB,gC⟩ := OMA.Fresh0510.fixed_from_original hn hs e3 ha phase div29 uniq no5
  have cu : D.Coprime u := by
    apply Nat.coprime_of_dvd
    intro r rp rd ru
    have ua : u∣a := ⟨4,a4.trans (Nat.mul_comm _ _)⟩
    exact rp.not_dvd_one (gA ▸ Nat.dvd_gcd (ru.trans ua) rd)
  have sq := OMA.Fresh0510.squarefree_from_original hn hs e3 ha phase div29 uniq no5
  change Squarefree N ∧ N∣n at sq
  have dx : 16^u+1=1*D := by rw [one_mul,show D=2^a+1 by rfl,a4,pow_mul]; rfl
  have dSq := (squarefree_mul_iff.mp sq.1).2.1
  have eSq := (squarefree_mul_iff.mp (squarefree_mul_iff.mp sq.1).2.2).2.1
  have fSq := (squarefree_mul_iff.mp (squarefree_mul_iff.mp sq.1).2.2).2.2
  have db := component_count (by decide : 4≤16) ou (show u=2^0*u by simp) dx
    (by decide) (by decide) oD cu dSq
  have eb := component_count (by decide : 4≤17) ov (show b=2^1*v by simpa only [pow_one] using b2)
    sE (by decide) (by decide) oE (half_coprime gB sE oE) eSq
  have fb := component_count (by decide : 4≤29) ow es sF (by decide) (by decide)
    oF (half_coprime gC sF oF) fSq
  simp only [pow_zero] at db
  simp only [pow_one] at eb
  have cap := three_source_capacity hn hs e3 ha phase div29 uniq no5
  change D.primeFactors.card+E.primeFactors.card+F.primeFactors.card+4≤a at cap
  change u.divisors.card+v.divisors.card+w.divisors.card+
    (composite_indices D 16 1 u).card+(composite_indices E 17 2 v).card+
    (composite_indices F 29 (2^s) w).card+4≤a
  omega

#print axioms three_composite_counts

#print axioms component_count

end OMA.Fresh0510.CyclotomicWeights
