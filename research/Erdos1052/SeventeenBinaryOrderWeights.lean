import SeventeenJointDivisorLedger
import SeventeenBinarySupplierFloor

/-! The whole binary divisor index determines a congruence and source-prime floor.
At index 353 a composite cofactor forces a second simple prime. All three sources
can be counted with the full multiplicity of the primes realizing each order. -/


/- Every nontrivial binary divisor index is witnessed above the numerical floor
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


end OMA.Fresh0510.FixedCutoff


/- The unfactored primitive cofactor at index 353 is composite. Squarefreeness
therefore gives two distinct ordinary primes of the same exact order. -/
namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private abbrev C353 : ℕ := 6666608568382191771766529129261148552693686656707787335786292002007549599517808976708778616448508700365859546573643123981344658461630610300729616307248833218902395203157642575868188060384810453025687998520019203092295063244647064615336351514881481185095413396867600586134231489811650228676880008807890945340457895806076666219769959777037713088242632248517046450873519877009034094796948357284224908832823074806599744681472241

private theorem not_prime_353 : ¬C353.Prime := by
  intro hp
  have e := Nat.ModEq.pow_totient (by decide +kernel : Nat.Coprime 3 C353)
  rw [Nat.totient_prime hp] at e
  change 3^(C353-1)%C353=1%C353 at e
  have congr : Certs.Pratt.modPow C353 3 1412 (C353-1)=1 := by
    rw [Certs.Pratt.modPow_correct _ _ _ _ (by decide +kernel) (by decide +kernel)]
    simpa only [Nat.mod_eq_of_lt (by decide +kernel : 1<C353)] using e
  exact (by decide +kernel : Certs.Pratt.modPow C353 3 1412 (C353-1)≠1) congr

private theorem orders_353 {r : ℕ} (rm : r∈C353.primeFactors) :
    orderOf (2:ZMod r)=8*353 := by
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have l : r∣2^1412+1 := rd.trans (by decide +kernel : C353∣2^1412+1)
  obtain ⟨d,dv,ord,_,one⟩ := dyadic_class (by decide : 1412%8=4) rp l
  change d∣353 at dv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 353)).mp dv with e|e
  · exact False.elim ((by decide +kernel : ¬17∣C353) (one e ▸ rd))
  · rwa [e] at ord

private theorem two_primes_353 (sq : Squarefree C353) :
    ∃r∈C353.primeFactors,∃s∈C353.primeFactors,r≠s := by
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by decide +kernel : C353≠1)
  have rm : r∈C353.primeFactors := Nat.mem_primeFactors.mpr ⟨rp,rd,by decide +kernel⟩
  refine ⟨r,rm,?_⟩
  by_contra! all
  have eq := Finset.eq_singleton_iff_unique_mem.mpr ⟨rm,fun x hx => (all x hx).symm⟩
  have val := Nat.prod_primeFactors_of_squarefree sq
  rw [eq,Finset.prod_singleton] at val
  exact not_prime_353 (val ▸ rp)

/-- The order 2824 occurs twice in the support whenever 353 divides the odd index. -/
theorem binary_count_at_353 {n a : ℕ} (X : TwoData n a 5 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (d16 : 16∣n.factorization 29)
    (idx : 353∣a/4) : (a/4).divisors.card+1≤(2^a+1).primeFactors.card := by
  classical
  have res := X.residue
  have rex : a=4*(a/4) := by omega
  have da : 353∣a := rex ▸ dvd_mul_of_dvd_right idx 4
  have cd : C353∣2^a+1 := (by decide +kernel : C353∣2^(4*353)+1).trans
    (bin_lift X.residue da (by decide))
  have all : (2^a+1)∣odd_sources n a := dvd_mul_right _ _
  have sq := (fixed_sources X phase d16).1.squarefree_of_dvd (cd.trans all)
  obtain ⟨r,rm,s,sm,rs⟩ := two_primes_353 sq
  have sub := Nat.primeFactors_mono cd (by positivity : 2^a+1≠0)
  have rr := orders_353 rm
  have ss := orders_353 sm
  have hit : ∀d∈(a/4).divisors,∃t∈(2^a+1).primeFactors.erase r,
      orderOf ((2:ℕ):ZMod t)=2*(2^2*d) := by
    intro d hd
    have dp := Nat.pos_of_mem_divisors hd
    by_cases same : d=353
    · exact ⟨s,Finset.mem_erase.mpr ⟨rs.symm,sub sm⟩,by norm_num [same,ss]⟩
    have available : ∃t∈(2^a+1).primeFactors,orderOf (2:ZMod t)=8*d := by
      by_cases one : d=1
      · obtain ⟨k,dv,o,_,_⟩ := dyadic_class (by decide : 4%8=4) (by decide : Nat.Prime 17) (by decide)
        have k1 : k=1 := Nat.dvd_one.mp dv
        have seed : 17∣2^a+1 := (by decide : (17:ℕ)∣2^(4*1)+1).trans
          (bin_lift X.residue (one_dvd a) (by decide))
        exact ⟨17,Nat.mem_primeFactors.mpr ⟨by decide,seed,by positivity⟩,by simpa only [k1,one] using o⟩
      obtain ⟨t,tp,_,_,source,order,_,_⟩ := all_binary_orders X phase d16 hd (by omega)
      exact ⟨t,Nat.mem_primeFactors.mpr ⟨tp,source,by positivity⟩,order⟩
    obtain ⟨t,tm,ord⟩ := available
    have neq : t≠r := by rintro rfl; omega
    exact ⟨t,Finset.mem_erase.mpr ⟨neq,tm⟩,by simpa only [Nat.cast_ofNat,show (2:ℕ)^2=4 by decide,←Nat.mul_assoc] using ord⟩
  have card := OMA.Fixed1729Families.size_of_orders hit
  have grow := Finset.card_erase_add_one (sub rm)
  omega

/-- Two simple prime divisors of n lie in the same progression and both realize order 2824. -/
theorem binary_pair_at_353 {n a : ℕ} (X : TwoData n a 5 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (d16 : 16∣n.factorization 29)
    (idx : 353∣a/4) :
    ∃r s : ℕ,r≠s ∧ ∀t∈({r,s}:Finset ℕ),t.Prime ∧ t∣n ∧ n.factorization t=1 ∧
      t∣2^a+1 ∧ orderOf (2:ZMod t)=2824 ∧ 16944∣t-1 ∧ 2013457≤t := by
  have res := X.residue
  have da : 353∣a := (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right idx 4
  have cd : C353∣2^a+1 := (by decide +kernel : C353∣2^(4*353)+1).trans
    (bin_lift X.residue da (by decide))
  have all : (2^a+1)∣odd_sources n a := dvd_mul_right _ _
  obtain ⟨r,rm,s,sm,rs⟩ := two_primes_353 ((fixed_sources X phase d16).1.squarefree_of_dvd (cd.trans all))
  refine ⟨r,s,rs,?_⟩
  intro t tm
  have inside : t∈C353.primeFactors := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at tm
    rcases tm with rfl|rfl
    · exact rm
    · exact sm
  obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp inside
  have src := td.trans cd
  have order := orders_353 inside
  obtain ⟨k,_,o,wt,_⟩ := dyadic_class X.residue tp src
  have kl : k=353 := by omega
  rw [kl] at wt
  have low := Nat.le_of_dvd (by have h := tp.two_le; omega : 0<t-1) wt
  have signal := supplied X src
  have actual := X.actual signal tp (by omega)
  have ep : n.factorization t=1 := by
    have pos := tp.factorization_pos_of_dvd X.perfect.2.ne' actual
    by_contra bad
    exact TwoData.out (by omega : t≠17) (by omega : t≠29)
      ((X.repeated t).mpr ⟨tp,by omega,(tp.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr (by omega)⟩)
  have t3 : ¬3∣t := fun v => (by omega : t≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three tp).mp v).symm
  have red : t%3≠2 := by
    intro bad
    have h := X.colored_q signal tp (by omega) (by omega) (by omega) bad
    omega
  have div := (show Nat.Coprime 3 (16*353) by decide).mul_dvd_of_dvd_of_dvd
    (show 3∣t-1 by omega) wt
  exact ⟨tp,actual,ep,src,order,div,binary_prime_floor X phase tp (by omega) src⟩


end OMA.Fresh0510.FixedCutoff


/- Every surplus prime in the binary source adds one to the three-source bound. -/
namespace OMA.Fresh0510.FixedCutoff

open Finset OMA.Fixed1729Families

private theorem half_coprime {x t C : ℕ} (g : t.gcd (x^t+1)=2)
    (fac : x^t+1=2*C) (odd : ¬2∣C) : C.Coprime t := by
  apply Nat.coprime_of_dvd
  intro r rp rc rt
  have d : r∣x^t+1 := fac ▸ rc.trans (dvd_mul_left _ _)
  have small : r∣2 := g ▸ Nat.dvd_gcd rt d
  exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp small) ▸ rc)

theorem three_index_bonus {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) (bonus : ℕ)
    (extra : ((padicValNat 2 n)/4).divisors.card+bonus≤(2^(padicValNat 2 n)+1).primeFactors.card) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    (a/4).divisors.card+(b/2).divisors.card+(e/2^s).divisors.card+5+bonus≤a := by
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
  have dp : 17∣D := by
    change 17∣2^a+1
    rw [a4,pow_mul]
    change 17∣16^u+1
    simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow 16 1
  have little := sq.1.squarefree_of_dvd (mul_dvd_mul dp (dvd_refl (E*F)))
  have little_count := OMA.Fixed1729Families.component_count (a:=4) (u:=1) (D:=17) (by decide)
    b2 es (by decide) ov ow (by decide) sE sF (by decide) oE oF (by decide)
    (half_coprime gB sE oE) (half_coprime gC sF oF) little
  have bounded := Nat.coprime_of_squarefree_mul sq.1
  have simple := Nat.coprime_of_squarefree_mul little
  have E0 : E≠0 := by rintro h; rw [h] at sE; simp at sE
  have F0 : F≠0 := by rintro h; rw [h] at sF; simp at sF
  have EF0 := Nat.mul_ne_zero E0 F0
  have small17 : (17:ℕ).primeFactors.card=1 := by simp [(show Nat.Prime 17 by decide).primeFactors]
  have one_div : (1:ℕ).divisors.card=1 := by decide
  rw [Nat.primeFactors_mul (by decide : (17:ℕ)≠0) EF0,
    Finset.card_union_of_disjoint simple.disjoint_primeFactors,small17,one_div] at little_count
  have lower : u.divisors.card+v.divisors.card+w.divisors.card+1+bonus≤N.primeFactors.card := by
    change u.divisors.card+bonus≤D.primeFactors.card at extra
    rw [show N=D*(E*F) by rfl,Nat.primeFactors_mul (by positivity : D≠0) EF0,
      Finset.card_union_of_disjoint bounded.disjoint_primeFactors]
    omega
  have no2 : 2∉ N.primeFactors := by
    intro m
    rcases Nat.prime_two.dvd_mul.mp (Nat.dvd_of_mem_primeFactors m) with d|ef
    · exact oD d
    · exact (Nat.prime_two.dvd_mul.mp ef).elim oE oF
  have ae : Even a := even_iff_two_dvd.mpr (by omega)
  have be : Even b := even_iff_two_dvd.mpr (by omega)
  have ee : Even e := even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div29)
  have no3 : 3∉N.primeFactors := outside_sources Nat.prime_three (by decide) ae be ee rfl sE sF
  have no7 : 7∉N.primeFactors := outside_sources (by decide : Nat.Prime 7) (by decide) ae be ee rfl sE sF
  have m3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e3];decide
  have m7 := OMA.Fixed1729.seven hn hs (by decide) member17 phase (by decide : 5%9=5) uniq ha e3
  have e7 := OMA.Fixed1729.simple hn hs rfl m7 (by decide) (by decide) (by decide)
  have upper := ledger_capacity hn (Nat.primeFactors_mono sq.2 hn.2.ne') no2 no3 no7 m3 m7 e3 e7
  change u.divisors.card+v.divisors.card+w.divisors.card+5+bonus≤a
  change u.divisors.card+v.divisors.card+w.divisors.card+1+bonus≤N.primeFactors.card at lower
  change N.primeFactors.card+4≤a at upper
  omega


theorem three_index_at_353 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) (idx : 353∣(padicValNat 2 n)/4) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    (a/4).divisors.card+(b/2).divisors.card+(e/2^s).divisors.card+6≤a := by
  have X : OMA.Fresh0510.Binary.TwoData n (padicValNat 2 n) 5 29 :=
    ⟨hn,rfl,ha,hs,e3,by decide,uniq,fun _ => no5⟩
  have lower := binary_count_at_353 X phase ((by decide : 16∣1024).trans div29) idx
  exact three_index_bonus hn hs e3 ha phase div29 uniq no5 1 lower


end OMA.Fresh0510.FixedCutoff


/- Orders of the three sources can each contribute several different prime
witnesses at the same divisor index. Every such witness uses the common capacity. -/
namespace OMA.Fresh0510.FixedCutoff

open Finset OMA.Fixed1729Families

noncomputable def order_count (C b step : ℕ) (T : Finset ℕ) : ℕ :=
  ∑d∈T,(C.primeFactors.filter fun r => orderOf ((b:ℕ):ZMod r)=step*d).card

theorem order_count_le (C b step : ℕ) (pos : 0<step) (T : Finset ℕ) :
    order_count C b step T≤C.primeFactors.card := by
  classical
  have eq := Finset.sum_card_fiberwise_eq_card_filter C.primeFactors (T.image (fun i => step*i))
    (fun r => orderOf ((b:ℕ):ZMod r))
  rw [Finset.sum_image (fun x _ y _ e => Nat.eq_of_mul_eq_mul_left pos e)] at eq
  exact eq.trans_le (Finset.card_filter_le _ _)

theorem three_source_capacity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    (2^a+1).primeFactors.card+((17^b+1)/2).primeFactors.card+((29^e+1)/2).primeFactors.card+4≤a := by
  let a:=padicValNat 2 n
  let b:=n.factorization 17
  let e:=n.factorization 29
  let D:=2^a+1
  let E:=(17^b+1)/2
  let F:=(29^e+1)/2
  let N:=D*(E*F)
  change a%8=4 at ha
  have member17 : 17∈({17,29}:Finset ℕ) := by decide
  have b4 : b%4=2 := OMA.Fixed1729.phase17 hn hs member17 phase
  have mb := ((by decide : Nat.ModEq 4 17 1).pow b)
  have me := ((by decide : Nat.ModEq 4 29 1).pow e)
  change 17^b%4=1^b%4 at mb
  change 29^e%4=1^e%4 at me
  rw [one_pow] at mb me
  have sE : 17^b+1=2*E := by dsimp [E];omega
  have sF : 29^e+1=2*F := by dsimp [F];omega
  have oE : ¬2∣E := by dsimp [E];omega
  have oF : ¬2∣F := by dsimp [F];omega
  have oD : ¬2∣D := by
    have k := dvd_pow_self 2 (by omega : a≠0)
    change ¬2∣2^a+1;omega
  have sq := OMA.Fresh0510.squarefree_from_original hn hs e3 ha phase div29 uniq no5
  change Squarefree N ∧ N∣n at sq
  have no2 : 2∉ N.primeFactors := by
    intro m
    rcases Nat.prime_two.dvd_mul.mp (Nat.dvd_of_mem_primeFactors m) with d|ef
    · exact oD d
    · exact (Nat.prime_two.dvd_mul.mp ef).elim oE oF
  have ae : Even a := even_iff_two_dvd.mpr (by omega)
  have be : Even b := even_iff_two_dvd.mpr (by omega)
  have ee : Even e := even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div29)
  have no3 : 3∉N.primeFactors := outside_sources Nat.prime_three (by decide) ae be ee rfl sE sF
  have no7 : 7∉N.primeFactors := outside_sources (by decide : Nat.Prime 7) (by decide) ae be ee rfl sE sF
  have m3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e3];decide
  have m7 := OMA.Fixed1729.seven hn hs (by decide) member17 phase (by decide : 5%9=5) uniq ha e3
  have e7 := OMA.Fixed1729.simple hn hs rfl m7 (by decide) (by decide) (by decide)
  have upper := ledger_capacity hn (Nat.primeFactors_mono sq.2 hn.2.ne') no2 no3 no7 m3 m7 e3 e7
  change N.primeFactors.card+4≤a at upper
  have E0 : E≠0 := by rintro h; rw [h] at sE; simp at sE
  have F0 : F≠0 := by rintro h; rw [h] at sF; simp at sF
  have cD := Nat.coprime_of_squarefree_mul sq.1
  have cE := Nat.coprime_of_squarefree_mul ((squarefree_mul_iff.mp sq.1).2.2)
  change D.primeFactors.card+E.primeFactors.card+F.primeFactors.card+4≤a
  rw [show N=D*(E*F) by rfl,Nat.primeFactors_mul (by positivity : D≠0) (Nat.mul_ne_zero E0 F0),
    Finset.card_union_of_disjoint cD.disjoint_primeFactors,Nat.primeFactors_mul E0 F0,
    Finset.card_union_of_disjoint cE.disjoint_primeFactors] at upper
  omega

theorem three_order_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    order_count (2^a+1) 2 8 (a/4).divisors+
      order_count ((17^b+1)/2) 17 4 (b/2).divisors+
      order_count ((29^e+1)/2) 29 (2*2^s) (e/2^s).divisors+4≤a := by
  dsimp only
  have full := three_source_capacity hn hs e3 ha phase div29 uniq no5
  dsimp only at full
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (order_count_le _ _ _ (by decide) _)
    (order_count_le _ _ _ (by decide) _)) (order_count_le _ _ _ (by positivity) _)) 4).trans full


end OMA.Fresh0510.FixedCutoff

#print axioms OMA.Fresh0510.FixedCutoff.all_binary_orders
#print axioms OMA.Fresh0510.FixedCutoff.binary_pair_at_353
#print axioms OMA.Fresh0510.FixedCutoff.three_index_at_353
#print axioms OMA.Fresh0510.FixedCutoff.three_index_bonus
#print axioms OMA.Fresh0510.FixedCutoff.three_order_count
