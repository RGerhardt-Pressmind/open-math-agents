import CheckedOtherH1

/-! A short forced chain in a pure component puts a new congruence on
all small terminal primes, independently of the size of the coindex. -/
namespace OMA.Thirteen43Layer
open Finset

private theorem bounded_prime {X n : ℕ} (large : 1<n) (small : n<X^2)
    (all : ∀r:ℕ,r.Prime → r∣n → X<r) : n.Prime := by
  by_contra no
  have lo := all _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have hi := Nat.minFac_sq_le_self (by omega) no
  have up := Nat.pow_lt_pow_left lo (by decide : 2≠0)
  omega

/-- A vertex at most X² and congruent to one modulo 2048 necessarily
has residue one modulo 11. Otherwise its required halving chain contains 11. -/
theorem small_vertex_eleven {S : Finset ℕ} {X r : ℕ} (low : 11≤X) (floor : ∀s∈S,X<s)
    (prime : ∀s∈S,s.Prime) (child : ∀s∈S,∀c,c.Prime → c≠2 → c∣s+1 → c∈S)
    (rm : r∈S) (small : r≤X^2) (bits : 2048∣r-1) : r%11=1 := by
  obtain ⟨k,shape⟩ := bits
  have rb := floor r rm
  have value : r=1+2048*k := by omega
  have kn : 0<k := by omega
  let Z (i:ℕ) := 1+2^i*k
  have zid : Z 11=r := by change 1+2048*k=r;omega
  have give (i : ℕ) (lo : 1≤ i) (hi : i<11) (pm : Z (i+1)∈S) : Z i∈S := by
    have up : Z i<Z 11 := by
      dsimp only [Z]
      have less := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2) hi) kn
      omega
    have odd : ¬2∣Z i := by
      have d := (dvd_pow_self 2 (by omega : i≠0)).mul_right k
      dsimp only [Z];omega
    have previous : Z (i+1)+1=2*Z i := by dsimp only [Z];rw [pow_succ];ring
    have gets (v : ℕ) (vp : v.Prime) (d : v∣Z i) : v∈S :=
      child _ pm v vp (fun eq=>odd (eq ▸ d)) (previous ▸ dvd_mul_of_dvd_right d _)
    have more : 1<Z i := by dsimp only [Z];have := Nat.mul_pos (pow_pos (by decide : 0<2) i) kn;omega
    have right : Z i<X^2 := up.trans_le (zid ▸ small)
    exact gets _ (bounded_prime more right (fun v vp vd=>floor v (gets v vp vd))) (dvd_refl _)
  have all (i:ℕ) (lo : 1≤ i) (hi : i≤11) : Z i∈S :=
    Nat.decreasingInduction' (P:=fun i=>Z i∈S) (fun j ju ij mem=>give j (lo.trans ij) ju mem) hi (zid ▸ rm)
  by_contra bad
  have k0 : k%11≠0 := by
    intro kv
    apply bad
    rw [value,Nat.add_mod,Nat.mul_mod,kv]
  have table : ∀x:Fin 11,x.val≠0 → ∃i∈(Icc 1 10:Finset ℕ),(1+2^i*x.val)%11=0 := by decide +kernel
  obtain ⟨i,ir,hit⟩ := table ⟨k%11,Nat.mod_lt _ (by decide)⟩ k0
  obtain ⟨il,iu⟩ := mem_Icc.mp ir
  change (1+2^i*(k%11))%11=0 at hit
  have zv : Z i ≡ 1+2^i*(k%11) [MOD 11] := ((Nat.mod_modEq k 11).symm.mul_left _).add_left _
  have dvd : 11∣Z i := Nat.dvd_of_mod_eq_zero (zv.trans (show 1+2^i*(k%11)≡0 [MOD 11] from hit))
  have mem := all i il (by omega)
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (prime _ mem)).mp dvd
  have bigger := floor _ mem
  omega

private theorem pure_support {S : Finset ℕ} {D I r : ℕ} (prime : ∀s∈S,s.Prime)
    (bal : D*(∏s∈S,(s+1))=2^I*(∏s∈S,s)) (rp : r.Prime) (r2 : r≠2)
    (dvd : r∣D*(∏s∈S,(s+1))) : r∈S := by
  rw [bal] at dvd
  rcases rp.dvd_mul.mp dvd with one|more
  · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow one))).elim
  · obtain ⟨s,sm,div⟩ := rp.prime.exists_mem_finset_dvd more
    exact ((Nat.prime_dvd_prime_iff_eq rp (prime s sm)).mp div).symm ▸ sm

private theorem all_one (n : ℕ) : 0<n → (∀r:ℕ,r.Prime → r∣n → r ≡ 1 [MOD 11]) → n ≡ 1 [MOD 11] := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact fun _ _=>Nat.ModEq.rfl
  | prime_mul p a pp ih =>
    intro nz all
    have pm := all p pp (dvd_mul_right _ _)
    have am := ih (Nat.pos_of_mul_pos_left nz) (fun r rp d=>all r rp (dvd_mul_of_dvd_right d _))
    simpa only [mul_one] using pm.mul am

private theorem quotient_mod_eleven {h K t D : ℕ} (Kdef : K=2^h) (tp : 0<t)
    (split : (2^K+1)*D=2^(K*t)+1) (diff : t%5≠1) : ¬D ≡ 1 [MOD 11] := by
  intro done
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have rhs : (D:ZMod 11)=1 := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr done
  have s : ((2:ZMod 11)^K+1)*D=(2:ZMod 11)^(K*t)+1 := by
    have eq := congrArg (fun z:ℕ=>(z:ZMod 11)) split
    push_cast at eq
    exact eq
  rw [rhs,mul_one,pow_mul] at s
  have xp := add_right_cancel s
  have zz : ((2:ZMod 11)^K)^(t-1)=1 := by
    have pos : (2:ZMod 11)^K≠0 := pow_ne_zero _ (by decide)
    have ex : t=t-1+1 := by omega
    rw [ex,pow_succ] at xp
    apply mul_right_cancel₀ pos
    simpa only [one_mul] using xp.symm
  have ord : orderOf (2:ZMod 11)=10 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
    intro r rp d
    have high := Nat.le_of_dvd (by decide : 0<10) d
    interval_cases r <;> norm_num at * <;> decide
  rw [←pow_mul] at zz
  have ten := orderOf_dvd_of_pow_eq_one zz
  rw [ord] at ten
  have five := (by decide : 5∣10).trans ten
  have den : ¬5∣K := fun d=>(by decide : ¬5∣2) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow (Kdef ▸ d))
  have dt := ((show Nat.Prime 5 by decide).dvd_mul.mp five).resolve_left den
  omega

/-- When the odd coindex is not one modulo 5, its pure complementary
source has an actual ordinary prime above the square of the binary power. -/
theorem large_ordinary_source {h K t a : ℕ} {U : Finset ℕ} (hlow : 9≤h) (Kdef : K=2^h)
    (shape : a=K*t) (tp : 1<t) (ot : Odd t) (diff : t%5≠1)
    (pr : ∀s∈U,Thirteen43Component.Allowed s) (bal : Thirteen43Component.Balance a U) :
    ∃r∈U,r.Prime ∧ r∣(2^a+1)/(2^K+1) ∧ (2^K)^2<r ∧ r%11≠1 := by
  classical
  let X := 2^K
  have kl : 512≤K := Kdef ▸ Nat.pow_le_pow_right (by decide : 0<2) hlow
  have xp : 65536≤X := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 16≤K)
  have more : K<a := shape ▸ (by simpa using Nat.mul_lt_mul_of_pos_left tp (by omega : 0<K))
  have divided : X+1∣2^a+1 := by rw [shape,pow_mul];simpa only [X,one_pow] using ot.nat_add_dvd_pow_add_pow X 1
  obtain ⟨D,sp⟩ := divided
  have dval : D=(2^a+1)/(X+1) := by rw [sp];exact (Nat.mul_div_cancel_left _ (Nat.succ_pos _)).symm
  have nz : 0<D := by
    by_contra! fail
    have dz : D=0 := Nat.le_zero.mp fail
    rw [dz,mul_zero] at sp
    exact Nat.succ_ne_zero _ sp
  have modD := quotient_mod_eleven Kdef (by omega : 0<t) (shape ▸ sp.symm) diff
  obtain ⟨B,_,_,_,_,_,tail⟩ := Thirteen43Component.actual (by omega : 14≤K) more sp.symm pr bal
  let S := Thirteen43Component.augmented U\B
  have prime : ∀s∈S,s.Prime := fun s m=>(Thirteen43Component.valid_universe pr s (mem_sdiff.mp m).1).1
  have pure : D*(∏s∈S,(s+1))=2^(a-K)*(∏s∈S,s) := tail
  have metric := ThirteenPhase.scalar (fun s m=>(prime s m).pos) pure
  push_cast at metric
  have xq : 0<(X:ℚ) := by exact_mod_cast (by omega : 0<X)
  have sq : (2:ℚ)^a+1=((X:ℚ)+1)*D := by exact_mod_cast sp
  have ep : (2:ℚ)^(a-K)*(X:ℚ)=2^a := by
    have cast : (X:ℚ)=(2:ℚ)^K := by norm_cast
    rw [cast,←pow_add,show a-K+K=a by omega]
  have upper : Thirteen43SmallSource.mass S<1+1/(X:ℚ) := by
    have eq : ((2:ℚ)^a+1)*Thirteen43SmallSource.mass S=(2:ℚ)^(a-K)*((X:ℚ)+1) := by
      rw [sq,mul_assoc]
      change ((X:ℚ)+1)*((D:ℚ)*(∏s∈S,(1+1/(s:ℚ))))=_
      rw [metric,mul_comm]
    apply (mul_lt_mul_iff_right₀ (show (0:ℚ)<2^a+1 by positivity)).mp
    rw [eq,←ep]
    field_simp
    nlinarith
  have floor (s : ℕ) (m : s∈S) : X<s := by
    by_contra! le
    have bound := (Thirteen43SmallSource.mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [Thirteen43SmallSource.mass,prod_singleton] at bound
    have pos : (0:ℚ)<s := by exact_mod_cast (prime s m).pos
    have inv := one_div_le_one_div_of_le pos (show (s:ℚ)≤X by exact_mod_cast le)
    linarith
  have child (s : ℕ) (sm : s∈S) (c : ℕ) (cp : c.Prime) (c2 : c≠2) (cd : c∣s+1) : c∈S :=
    pure_support prime pure cp c2 (dvd_mul_of_dvd_right (cd.trans (dvd_prod_of_mem (fun z:ℕ=>z+1) sm)) _)
  obtain ⟨r,rp,rd,cls⟩ : ∃r:ℕ,r.Prime ∧ r∣D ∧ ¬r ≡ 1 [MOD 11] := by
    by_contra! no
    exact modD (all_one D nz no)
  have full : r∣2^a+1 := rd.trans (sp ▸ dvd_mul_left _ _)
  have r2 : r≠2 := by rintro rfl;have := dvd_pow_self 2 (by omega : a≠0);omega
  have m := pure_support prime pure rp r2 (rd.mul_right _)
  have period := Thirteen43Sinks773.deep_endpoint_period (by omega : 3≤h) (Kdef ▸ (show K∣a from ⟨t,shape⟩)) rp r2 full
  have bits : 2048∣r-1 := (pow_dvd_pow 2 (by omega : 11≤h+2)).trans period
  have next : X^2<r := lt_of_not_ge (fun small=>cls (small_vertex_eleven (by omega : 11≤X) floor prime child m small bits))
  have large := floor r m
  have ordinary := (mem_sdiff.mp m).1
  simp only [Thirteen43Component.augmented,mem_insert] at ordinary
  exact ⟨r,ordinary.resolve_left (by omega) |>.resolve_left (by omega),rp,dval ▸ rd,next,cls⟩

private theorem first_prime_order {h p r : ℕ} (pp : p.Prime) (rp : r.Prime) (r2 : r≠2)
    (seed : r∣2^(2^h*p)+1) (large : (2^(2^h))^2<r) : orderOf (2:ZMod r)=2*(2^h*p) := by
  let _ : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro z
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast z)))
  have z : (2:ZMod r)^(2^h*p)+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr seed
  have neg : (2:ZMod r)^(2^h*p)= -1 := by linear_combination z
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := pp.pos;positivity)
  · rw [Nat.mul_comm 2,pow_mul,neg];norm_num
  · intro c cp cd
    have opts : c=2 ∨ c=p := by
      rcases cp.dvd_mul.mp cd with left|right
      · exact .inl ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp left)
      · rcases cp.dvd_mul.mp right with left|right
        · exact .inl ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp (cp.dvd_of_dvd_pow left))
        · exact .inr ((Nat.prime_dvd_prime_iff_eq cp pp).mp right)
    rcases opts with rfl|rfl
    · rw [Nat.mul_div_cancel_left _ (by decide : 0<2),neg]
      intro bad
      exact two (by linear_combination -bad)
    · rw [←mul_assoc,Nat.mul_div_cancel _ pp.pos,Nat.mul_comm 2,pow_mul]
      intro bad
      have smallNat : (2^(2^h))^2 ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by exact_mod_cast bad)
      have equal := Nat.ModEq.eq_of_lt_of_lt smallNat large (by have := rp.two_le;omega)
      have first : 1<2^(2^h) := Nat.one_lt_pow (pow_pos (by decide) h).ne' (by decide)
      have above := Nat.one_lt_pow (by decide : 2≠0) first
      omega

/-- Every prime coindex divisor outside one modulo five has an actual
primitive source in V above 2^(2K). The assertion also holds if q itself
does not divide the initial binary source. -/
theorem variable_prime_layer {a h t p q : ℕ} {V : Finset ℕ} (low : 9≤h) (shape : a=2^h*t)
    (ot : Odd t) (pp : p.Prime) (pt : p∣t) (diff : p%5≠1) (qp : q.Prime) (size : 1031≤q)
    (edge : 43∣q+1) (pr : ∀s∈V,Thirteen43Other.allowed q s) (eqn : Thirteen43Other.balance a q V) :
    ∃r∈V,r.Prime ∧ r∣(2^(2^h*p)+1)/(2^(2^h)+1) ∧ (2^(2^h))^2<r ∧
      r%11≠1 ∧ orderOf (2:ZMod r)=2*(2^h*p) := by
  let K := 2^h
  have kl : 512≤K := Nat.pow_le_pow_right (by decide : 0<2) low
  obtain ⟨b,tval⟩ := pt
  obtain ⟨op,ob⟩ := Nat.odd_mul.mp (tval ▸ ot)
  have av : a=(K*p)*b := by rw [shape,tval,mul_assoc]
  have layer : ∃W⊆V,Thirteen43Other.balance (K*p) q W := by
    by_cases b1 : b=1
    · have same : a=K*p := by simpa only [b1,mul_one] using av
      exact ⟨V,Subset.rfl,same ▸ eqn⟩
    · have bp : 1<b := by have := ob.pos;omega
      have lower : K*p<a := av ▸ (by simpa using Nat.mul_lt_mul_of_pos_left bp (Nat.mul_pos (by omega : 0<K) pp.pos))
      have enough := Nat.le_mul_of_pos_right K pp.pos
      exact (Thirteen43Other.inherited_odd_index qp size edge pr eqn (by omega) lower av ob).1
  obtain ⟨W,sub,wb⟩ := layer
  have wk := fun s m=>pr s (sub m)
  obtain ⟨ok,old⟩ := Thirteen43Other.restored qp size edge wk wb
  obtain ⟨r,rm,rp,rd,rl,cls⟩ := large_ordinary_source low (show K=2^h from rfl) rfl pp.one_lt op diff ok old
  have small : K<K*p := by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt (by omega : 0<K)
  have dvd : 2^K+1∣2^(K*p)+1 := by rw [pow_mul];simpa using op.nat_add_dvd_pow_add_pow (2^K) 1
  let D := (2^(K*p)+1)/(2^K+1)
  have cut : (2^K+1)*D=2^(K*p)+1 := Nat.mul_div_cancel' dvd
  have qoff := (Thirteen43Other.inherited_source qp size edge wk wb (by omega) small cut).2.1
  have ne : r≠q := fun eq=>qoff (eq ▸ rd)
  have rw0 := (mem_insert.mp rm).resolve_left ne
  have r2 := (ok _ rm).2.1
  have fromD : D∣2^(K*p)+1 := ⟨2^K+1,by rw [Nat.mul_comm D];exact cut.symm⟩
  have full : r∣2^(K*p)+1 := rd.trans fromD
  exact ⟨r,sub rw0,rp,rd,rl,cls,first_prime_order pp rp r2 full rl⟩

end OMA.Thirteen43Layer
#print axioms OMA.Thirteen43Layer.large_ordinary_source
#print axioms OMA.Thirteen43Layer.variable_prime_layer
