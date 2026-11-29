import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! The upper part of child H3 of #81219 has no solutions. The rational support bound,
the Fermat-divisor sieve, and all finite modular facts are proved in the kernel. The exceptional
quadratic-companion branch was identified by JacksonAHannan. Known numeric factors of F₁₁
and F₁₈ were taken from the factorization by Brent et al. and the Fermat Search factor tables.
The proof verifies each divisor directly and needs no primality assumption about them. -/


/- Congruence certificates for the red prime divisors of selected Fermat components. -/
namespace OMA.QuadraticUpper
open Finset

/-- For four levels take a known red divisor coprime to the only small red candidate. -/
def part (k : ℕ) : ℕ :=
  if k=9 then 7455602825647884208337395736200454918783366342657
  else if k=11 then 3560841906445833920513
  else if k=12 then 26017793
  else if k=18 then 81274690703860512587777
  else Nat.fermatNumber k

private theorem red_fermat {j : ℕ} (h : 0<j) : Nat.fermatNumber j%3=2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have one : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
  have pre := one.pow (2^i)
  simp only [one_pow,←pow_mul,←pow_succ'] at pre
  change (2^(2^(i+1))+1)%3=2
  change 2^(2^(i+1))%3=1%3 at pre
  omega

/-- Every selected number is red and divides the corresponding Fermat number. -/
theorem part_spec {k : ℕ} (pos : 0<k) : part k∣Nat.fermatNumber k ∧ part k%3=2 := by
  by_cases k9:k=9
  · subst k;decide +kernel
  by_cases k11:k=11
  · subst k;decide +kernel
  by_cases k12:k=12
  · subst k;decide +kernel
  by_cases k18:k=18
  · subst k;decide +kernel
  simpa only [part,if_neg k9,if_neg k11,if_neg k12,if_neg k18,dvd_refl,true_and] using red_fermat pos

private def inspected (k j : ℕ) : Bool := (List.range 64).all fun i =>
  let q:=(64*j+i)*2^(k+2)+1
  decide (q%3=2 → part k%q≠0)
private def passed (k : ℕ) : Bool :=
  (List.range (15784658/2^(k+2)/64+1)).all fun j => inspected k j

set_option maxRecDepth 4096 in
private theorem finite_scan : ∀k∈Icc 7 18, passed k=true := by decide +kernel

private theorem high_block : ∀j∈range 8, let q:=j*2097152+1
    q%3=2 → ∃ d∈({5,11}:Finset ℕ), 1<d ∧ d<q ∧ d∣q := by decide +kernel

/-- All red prime divisors of the selected part lie outside the support window. -/
theorem no_red_part {q k : ℕ} (qp : q.Prime) (red : q%3=2)
    (qhi : q≤15784658) (k7 : 7≤k) (qd : q∣part k) : False := by
  obtain ⟨i,iq⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) qp (qd.trans (part_spec (by omega)).1)
  by_cases le : k≤18
  · have val := finite_scan k (mem_Icc.mpr ⟨k7,le⟩)
    have iz : i ≤ 15784658/2^(k+2) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have jz : i/64 < 15784658/2^(k+2)/64+1 := by omega
    have block := List.all_eq_true.mp val (i/64) (List.mem_range.mpr jz)
    have tab := of_decide_eq_true (List.all_eq_true.mp block (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    have e : (64*(i/64)+i%64)*2^(k+2)+1=q := by rw [Nat.div_add_mod,←iq]
    rw [e] at tab
    exact tab red (Nat.mod_eq_zero_of_dvd qd)
  · have powd : 2^21∣2^(k+2) := pow_dvd_pow 2 (by omega)
    have dq : 2097152∣q-1 := powd.trans (by rw [iq,Nat.add_sub_cancel];exact dvd_mul_left _ _)
    obtain ⟨j,ej⟩ := dq
    have j8 : j<8 := by omega
    have same : j*2097152+1=q := by omega
    have tab := high_block j (mem_range.mpr j8)
    dsimp only at tab
    rw [same] at tab
    obtain ⟨d,_,gt,lt,dv⟩ := tab red
    exact ((Nat.dvd_prime qp).mp dv).elim gt.ne' lt.ne

end OMA.QuadraticUpper

/- The registered hypotheses have no solution in the upper interval for the minimum. -/
namespace OMA.QuadraticUpper
open Finset

private abbrev witnesses : Finset ℕ := {2,3,5,7,11,13,17,23,31,43,47,61,67,73,83,101,113,149,163,173,229,313,881,1049,17509}

set_option maxRecDepth 4096 in
private theorem primes_window : ∀ k∈range 178, let z:=225043+k; let P:=(z^2+1)/2
    ∃ d∈witnesses, 1<d ∧ ((d<z ∧ d∣z) ∨ (d<P ∧ d∣P)) := by decide +kernel

private theorem minimum {z P : ℕ} (zl : 225043≤z) (zp : z.Prime) (pp : P.Prime)
    (companion : P=(z^2+1)/2) : 225221≤z := by
  by_contra! small
  have j := primes_window (z-225043) (mem_range.mpr (by omega))
  dsimp only at j
  rw [Nat.add_sub_of_le zl,←companion] at j
  obtain ⟨d,_,gt,⟨lt,dv⟩|⟨lt,dv⟩⟩ := j
  · rcases (Nat.dvd_prime zp).mp dv with e|e <;> omega
  · rcases (Nat.dvd_prime pp).mp dv with e|e <;> omega

private abbrev wt (p : ℕ) : ℚ := 1+5/(p:ℚ)
private theorem wt_nonneg (p : ℕ) : 0≤wt p := by dsimp [wt]; positivity
private theorem wt_anti {p q : ℕ} (pp : 0<p) (le : p≤q) : wt q≤wt p :=
  add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast pp) (by exact_mod_cast le))

private theorem partner_bound {p z q : ℕ} {S : Finset ℕ} (zl : 225221≤z) (ps : p∈S) (qs : q∈S)
    (off : p≠q) (companion : p=(z^2+1)/2) (cap : S.card≤20) (floor : ∀r∈S,z≤r)
    (mass : 2501/2500<(∏r∈S,(1+5/(r:ℚ)))) : q≤15784658 := by
  by_contra! high
  let T := ({p,q}:Finset ℕ)
  have sub : T⊆S := insert_subset_iff.mpr ⟨ps,singleton_subset_iff.mpr qs⟩
  have tc : T.card=2 := by dsimp only [T]; rw [card_insert_of_notMem (notMem_singleton.mpr off),card_singleton]
  have rest : (S\T).card≤18 := by rw [card_sdiff_of_subset sub,tc]; omega
  have upper : (∏r∈S\T,wt r)≤(wt 225221)^18 := calc
    _ ≤ ∏_r∈S\T,wt 225221 := prod_le_prod (fun a _ => wt_nonneg a)
        (fun r rm => wt_anti (by decide) (zl.trans (floor r (mem_sdiff.mp rm).1)))
    _ = (wt 225221)^(S\T).card := prod_const ..
    _ ≤ _ := pow_le_pow_right₀ (by norm_num [wt]) rest
  have pmin : (225221^2+1)/2≤p := by rw [companion]; gcongr
  have inside : (∏r∈T,wt r)≤wt ((225221^2+1)/2)*wt 15784659 := by
    dsimp only [T]; rw [prod_insert (notMem_singleton.mpr off),prod_singleton]
    exact mul_le_mul (wt_anti (by decide) pmin) (wt_anti (by decide) (by omega)) (wt_nonneg _) (wt_nonneg _)
  apply not_le_of_gt mass
  change (∏r∈S,wt r)≤2501/2500
  calc
    _ = (∏r∈S\T,wt r)*(∏r∈T,wt r) := by rw [←prod_union sdiff_disjoint,sdiff_union_of_subset sub]
    _ ≤ _ := mul_le_mul upper inside (prod_nonneg fun r _ => wt_nonneg r) (by positivity)
    _ ≤ 2501/2500 := by decide +kernel
private theorem prime_two_mod_three (n : ℕ) (rem : n%3=2) :
    ∃r:ℕ, r.Prime ∧ r∣n ∧ r%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    by_cases good : p%3=2
    · exact ⟨p,pp,pd,good⟩
    obtain ⟨k,hk⟩ := pd
    have kp : 0<k := by
      by_contra! zero
      have e : k=0 := by omega
      simp [e] at hk
      omega
    have lt : k<n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kp
    have kr : k%3=2 := by
      rw [hk,Nat.mul_mod] at rem
      rcases (show p%3=0 ∨ p%3=1 by omega) with m|m
      · simp [m] at rem
      · simp only [m,one_mul,Nat.mod_mod] at rem
        exact rem
    obtain ⟨r,rp,rk,mod⟩ := ih k lt kr
    exact ⟨r,rp,rk.trans ⟨p,by rw [hk,mul_comm]⟩,mod⟩

private theorem physical {n z q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime)
    (zn : z∣n) (qp : q.Prime) (q2 : q≠2) (dv : q∣z^(n.factorization z)+1) : q∣n := by
  have all := dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) (Nat.mem_primeFactors.mpr ⟨zp,zn,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,add_comm 1] at all
  exact (qp.dvd_mul.mp (dv.trans all)).resolve_left (fun e => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp e))

private theorem simple_mod_three {n z q : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ p∈S,z≤p) (zl : 5<z)
    (five : 5∣n) (qp : q.Prime) (qn : q∣n) (qlo : 5<q) (simple : n.factorization q=1) : q%3=1 := by
  have fp : Nat.Prime 5 := by decide
  have tp : Nat.Prime 3 := by decide
  have e5 : n.factorization 5=1 := by
    have pos := fp.factorization_pos_of_dvd good.2.ne' five
    have tw : ¬2≤n.factorization 5 := fun le => (not_le_of_gt zl) (floor 5 ((kernel 5).mpr
       ⟨fp,by decide,(fp.pow_dvd_iff_le_factorization good.2.ne').mpr le⟩))
    omega
  have no : ¬3∣q+1 := by
    intro div
    have sub : ({q,5}:Finset ℕ)⊆n.primeFactors := insert_subset_iff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,good.2.ne'⟩,singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨fp,five,good.2.ne'⟩)⟩
    have both := prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) sub
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul good,prod_insert (notMem_singleton.mpr (by omega : q≠5)),
      prod_singleton,simple,e5,pow_one,pow_one,add_comm 1 q] at both
    have square : 3^2∣2*n := by simpa using (Nat.mul_dvd_mul div (by decide : 3∣1+5)).trans both
    have paid : 3^2∣n := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left square
    have := floor 3 ((kernel 3).mpr ⟨tp,by decide,paid⟩)
    omega
  have nd : ¬3∣q := fun e => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq tp qp).mp e)
  omega


/-- Every such binary source has an actual repeated red prime above 15784658. -/
theorem forced_large {n z : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀p∈S,z≤p) (zl : 5<z)
    (five : 5∣n) (a0 : padicValNat 2 n≠0) (ha : 128∣padicValNat 2 n) :
    ∃q∈S, q.Prime ∧ q%3=2 ∧ 15784658<q ∧ q∣2^(padicValNat 2 n)+1 := by
  let a := padicValNat 2 n
  let k := padicValNat 2 a
  let v := a.divMaxPow 2
  have k7 : 7≤k := by
    have x := (Nat.prime_two.pow_dvd_iff_le_factorization a0).mp (by exact ha : 2^7∣a)
    simpa only [Nat.factorization_def _ Nat.prime_two] using x
  have rv : Odd v := Nat.not_even_iff_odd.mp (fun e => Nat.not_dvd_divMaxPow (by decide : 1<2) a0 e.two_dvd)
  have eq : a=2^k*v := (Nat.pow_padicValNat_mul_divMaxPow 2 a).symm
  have full : Nat.fermatNumber k∣2^a+1 := by
    change 2^(2^k)+1∣2^a+1
    rw [eq,pow_mul]
    simpa only [one_pow] using rv.nat_add_dvd_pow_add_pow (2^(2^k)) 1
  obtain ⟨d,red⟩ := part_spec (k:=k) (by omega)
  obtain ⟨q,qp,qd,qr⟩ := prime_two_mod_three (part k) red
  have qb := qd.trans (d.trans full)
  obtain ⟨i,iq⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) qp (qd.trans d)
  have large : 5<q := by
    have one : 0 < i := by
      by_contra! h
      have ze : i = 0 := by omega
      rw [ze,zero_mul,zero_add] at iq
      exact qp.ne_one iq
    have pw : 2^9≤2^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have l := Nat.mul_le_mul_right (2^(k+2)) one
    omega
  have exp2 : n.factorization 2=a := Nat.factorization_def _ Nat.prime_two
  have twoN := (Nat.prime_two.dvd_iff_one_le_factorization good.2.ne').mpr (by rw [exp2]; exact Nat.one_le_iff_ne_zero.mpr a0)
  have qn := physical good Nat.prime_two twoN qp (by omega) (by rwa [exp2])
  have qs : q∈S := by
    by_contra no
    have pos := qp.factorization_pos_of_dvd good.2.ne' qn
    have too : ¬2≤n.factorization q := fun h => no ((kernel q).mpr
          ⟨qp,by omega,(qp.pow_dvd_iff_le_factorization good.2.ne').mpr h⟩)
    have mod3 := simple_mod_three good kernel floor (by omega) five qp qn large (by omega)
    omega
  refine ⟨q,qs,qp,qr,?_,qb⟩
  by_contra! small
  exact no_red_part qp qr small k7 qd

/-- The upper interval contradicts the odd support and the rational mass, independently of `u`. -/
theorem exclude {n z P : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zp : z.Prime) (high : 225043≤z)
    (floor : ∀p∈S,z≤p) (cap : S.card≤20) (mass : 2501/2500<(∏p∈S,(1+5/(p:ℚ))))
    (five : 5∣n) (companion : P=(z^2+1)/2) (pp : P.Prime) (pS : P∈S)
    (a0 : padicValNat 2 n≠0) (ha : 128∣padicValNat 2 n) (noP : ¬P∣2^(padicValNat 2 n)+1) : False := by
  obtain ⟨q,qs,_,_,large,qb⟩ := forced_large good kernel floor (by omega) five a0 ha
  have different : P≠q := fun e => noP (e ▸ qb)
  have zl := minimum high zp pp companion
  exact (not_le_of_gt large) (partner_bound zl pS qs different companion cap floor mass)

end OMA.QuadraticUpper

/- Exclusion of the complete upper part of the minimum range on the original H3 assumptions. -/
namespace OMA.QuadraticUpper
open Finset

/-- Every solution to the H3 hypotheses has minimum at most 225042. -/
theorem raw_minimum : ∀ (z n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → z<225043 := by
  intro z n S
  dsimp only
  intro zp lo hi good kernel zS floor cap lower upper mass ha allN small seeds u hu expo prime pn pS three valuation supply noBinary
  by_contra! larger
  have a0 : padicValNat 2 n≠0 := by
    intro zero
    obtain ⟨r,rs,rv,_⟩ := (allN S Subset.rfl (fun p ps => ⟨((kernel p).mp ps).1,lower p ps⟩) upper).1
    rw [zero,pow_zero] at rv
    exact ((kernel r).mp rs).2.1 ((Nat.prime_dvd_prime_iff_eq ((kernel r).mp rs).1 Nat.prime_two).mp rv)
  exact exclude good kernel zp larger floor cap mass (seeds 5 (by decide)) rfl prime pS a0 ha noBinary

/-- The actual existential bound of H3 on the entire upper interval. -/
theorem upper_original : ∀ z : ℕ, 225043≤z → ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → a≤A := by
  intro z high
  refine ⟨0,?_⟩
  intro n S
  dsimp only
  intro zp lo hi good kernel zS floor cap lower upper mass ha allN small seeds u hu expo prime pn pS three valuation supply noBinary
  exact False.elim ((not_lt_of_ge high) (raw_minimum z n S zp lo hi good kernel zS floor cap lower upper mass ha allN small seeds
    u hu expo prime pn pS three valuation supply noBinary))

end OMA.QuadraticUpper
#print axioms OMA.QuadraticUpper.forced_large
#print axioms OMA.QuadraticUpper.raw_minimum
#print axioms OMA.QuadraticUpper.upper_original
