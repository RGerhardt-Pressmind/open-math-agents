import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-! The support in #48327.H2 is the closure of the ordinary prime
divisors of the seed under taking ordinary prime divisors of successors. -/
namespace OMA.Thirteen31Closure
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)

abbrev Exceptional : Finset ℕ := {3,11,31}
abbrev Ordinary (c : ℕ) := c.Prime ∧ c≠2 ∧ c∉Exceptional
abbrev Balance (a : ℕ) (U : Finset ℕ) :=
  (2^a+1)*2^22*(∏p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏p∈U,p)
abbrev Support (U : Finset ℕ) := ∀p∈U, Ordinary p
abbrev Input (U : Finset ℕ) := ∀p∈U,
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)

theorem support_of_input {U : Finset ℕ} (pr : Input U) : Support U := by
  intro p hp
  obtain ⟨prime,n2,n11,n31,_,ban⟩ := pr p hp
  refine ⟨prime,n2,?_⟩
  simp only [Exceptional,mem_insert,mem_singleton,not_or]
  exact ⟨fun v => ban (mem_insert.mpr (Or.inl v)),n11,n31⟩

private theorem exceptional_factors (c : ℕ) (hc : c.Prime) (dvd : c∣3^8*11*31) : c∈Exceptional := by
  rcases (Nat.Prime.dvd_mul hc).mp dvd with d|d
  · rcases (Nat.Prime.dvd_mul hc).mp d with d|d
    · have v := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow d)
      exact v ▸ (by decide)
    · have v := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp d
      exact v ▸ (by decide)
  · have v := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 31)).mp d
    exact v ▸ (by decide)

theorem children_and_seed {a : ℕ} {U : Finset ℕ} (pr : Support U) (eq : Balance a U) :
    (∀ c, Ordinary c → ∀p∈U,c∣p+1 → c∈U) ∧ (∀ c, Ordinary c → c∣2^a+1 → c∈U) := by
  have fs := facts (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) exceptional_factors eq
  exact ⟨fun c hc => fs.1 c hc.1 hc.2.1 hc.2.2,fun c hc => fs.2.1 c hc.1 hc.2.1 hc.2.2⟩

theorem parent_or_seed {a c : ℕ} {U : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (mem : c∈U) : c∣2^a+1 ∨ ∃p∈U,c<p ∧ c∣p+1 := by
  have hc := pr c mem
  have total := (Finset.dvd_prod_of_mem (fun q:ℕ => q) mem).mul_left (2^(a+1)*(3^8*11*31))
  rw [←eq] at total
  rcases (Nat.Prime.dvd_mul hc.1).mp total with d|d
  · rcases (Nat.Prime.dvd_mul hc.1).mp d with seed|even
    · exact Or.inl seed
    · exact (hc.2.1 ((Nat.prime_dvd_prime_iff_eq hc.1 Nat.prime_two).mp
        (hc.1.dvd_of_dvd_pow even))).elim
  · obtain ⟨p,hp,edge⟩ := (Prime.dvd_finsetProd_iff hc.1.prime _).mp d
    have bound := two_mul_le hc.1 hc.2.1 (pr p hp).1 (pr p hp).2.1 edge
    have small := hc.1.two_le
    exact Or.inr ⟨p,hp,by omega,edge⟩

private theorem from_larger {U : Finset ℕ} {C : ℕ→Prop}
    (step : ∀p∈U,(∀q∈U,p<q → C q) → C p) : ∀p∈U,C p := by
  classical
  intro p hp
  by_contra bad
  let D := U.filter fun x => ¬C x
  have ne : D.Nonempty := ⟨p,mem_filter.mpr ⟨hp,bad⟩⟩
  let m := D.max' ne
  obtain ⟨mu,nm⟩ := mem_filter.mp (show m∈D from D.max'_mem ne)
  apply nm (step m mu ?_)
  intro q hq lt
  by_contra opp
  have ins : q∈D := mem_filter.mpr ⟨hq,opp⟩
  exact (not_le_of_gt lt) (D.le_max' q ins)

/-- Induction along the finite tree of larger parents, starting from the seed. -/
theorem support_induction {a : ℕ} {U : Finset ℕ} {C : ℕ→Prop} (pr : Support U) (eq : Balance a U)
    (root : ∀ c, Ordinary c → c∣2^a+1 → C c)
    (child : ∀p∈U,C p → ∀c, Ordinary c → c∣p+1 → C c) : ∀c∈U,C c := by
  apply from_larger
  intro c hc larger
  rcases parent_or_seed pr eq hc with h|⟨p,hp,lt,dv⟩
  · exact root c (pr c hc) h
  · exact child p hp (larger p hp lt) c (pr c hc) dv

/-- The successor steps descend strictly when the sources are ordinary primes. -/
inductive Reachable (a : ℕ) : ℕ→Prop
  | seed {c} (ordinary : Ordinary c) (dvd : c∣2^a+1) : Reachable a c
  | child {p c} (prior : Reachable a p) (ordinary : Ordinary c) (dvd : c∣p+1) : Reachable a c

theorem mem_iff_reachable {a c : ℕ} {U : Finset ℕ} (pr : Support U) (eq : Balance a U) :
    c∈U ↔ Reachable a c := by
  refine ⟨support_induction pr eq (fun _ => Reachable.seed) (fun _ _ prior _ => Reachable.child prior) c,?_⟩
  intro h
  induction h with
  | seed hc dv => exact (children_and_seed pr eq).2 _ hc dv
  | child _ hc dv ih => exact (children_and_seed pr eq).1 _ hc _ ih dv

theorem support_unique {a : ℕ} {U V : Finset ℕ} (pU : Support U) (eU : Balance a U)
    (pV : Support V) (eV : Balance a V) : U=V := by
  ext c
  exact (mem_iff_reachable pU eU).trans (mem_iff_reachable pV eV).symm

/-- An upper certificate only needs the seed factors and closure under successors. -/
theorem subset_of_closed {a : ℕ} {U R : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (root : ∀c, Ordinary c → c∣2^a+1 → c∈R)
    (child : ∀p∈R, ∀c, Ordinary c → c∣p+1 → c∈R) : U⊆R :=
  support_induction pr eq root (fun p _ hp => child p hp)

/-- A lower certificate labels every proposed member with a seed or a larger parent. -/
theorem forced_subset {a : ℕ} {U R : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (rows : ∀c∈R, Ordinary c ∧ (c∣2^a+1 ∨ ∃p∈R,c<p ∧ c∣p+1)) : R⊆U := by
  apply from_larger
  intro c hc larger
  obtain ⟨ordinary,seed|⟨p,hp,lt,dv⟩⟩ := rows c hc
  · exact (children_and_seed pr eq).2 c ordinary seed
  · exact (children_and_seed pr eq).1 c ordinary p (larger p hp lt) dv

theorem eq_of_closed_and_forced {a : ℕ} {U R : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (root : ∀c, Ordinary c → c∣2^a+1 → c∈R)
    (child : ∀p∈R, ∀c, Ordinary c → c∣p+1 → c∈R)
    (rows : ∀c∈R, Ordinary c ∧ (c∣2^a+1 ∨ ∃p∈R,c<p ∧ c∣p+1)) : U=R :=
  Finset.Subset.antisymm (subset_of_closed pr eq root child) (forced_subset pr eq rows)

/-- Each support prime is bounded by an ordinary prime divisor of the seed. -/
theorem bounded_by_seed {a c : ℕ} {U : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (mem : c∈U) : ∃r,Ordinary r ∧ r∣2^a+1 ∧ c≤r := by
  apply support_induction (C:=fun p => ∃r,Ordinary r ∧ r∣2^a+1 ∧ p≤r) pr eq _ _ c mem
  · exact fun r ro dv => ⟨r,ro,dv,le_rfl⟩
  · rintro p hp ⟨r,ro,seed,le⟩ q qo edge
    have b := two_mul_le qo.1 qo.2.1 (pr p hp).1 (pr p hp).2.1 edge
    have := qo.1.two_le
    exact ⟨r,ro,seed,by omega⟩

/-- Each support prime comes from the seed itself or from one unique parent. -/
theorem unique_source {a c : ℕ} {U : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (mem : c∈U) : (c∣2^a+1 ∧ ∀p∈U,¬c∣p+1) ∨
    (¬c∣2^a+1 ∧ ∃! p, p∈U ∧ c∣p+1) := by
  have hc := pr c mem
  have fs := facts (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) exceptional_factors eq
  by_cases seed : c∣2^a+1
  · exact Or.inl ⟨seed,fs.2.2.2.1 c hc.1 hc.2.1 hc.2.2 seed⟩
  · obtain ⟨p,hp,_,edge⟩ := (parent_or_seed pr eq mem).resolve_left seed
    exact Or.inr ⟨seed,p,⟨hp,edge⟩,fun q hq => fs.2.2.1 c hc.1 hc.2.1 hc.2.2 q hq.1 p hp hq.2 edge⟩

theorem unique_for_input {a : ℕ} {U V : Finset ℕ} (pU : Input U) (eU : Balance a U)
    (pV : Input V) (eV : Balance a V) : U=V :=
  support_unique (support_of_input pU) eU (support_of_input pV) eV



/-- The fixed exceptional primes are omitted even when they occur in the input. -/
def ordinaryFactors (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun c => c ≠ 2 ∧ c ∉ Exceptional

theorem mem_ordinaryFactors {n c : ℕ} (nz : n≠0) : c∈ordinaryFactors n ↔ Ordinary c ∧ c∣n := by
  simp only [ordinaryFactors,mem_filter,Nat.mem_primeFactors,nz,ne_eq,not_false_eq_true,and_true]
  tauto

/-- All hypotheses are finite tests. A member of R is justified by a seed factor
or by a smaller-prime edge coming from a specified larger member of R. -/
theorem eq_of_factor_tables {a : ℕ} {U R : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (seed : ordinaryFactors (2^a+1)⊆R)
    (closed : ∀p∈R,ordinaryFactors (p+1)⊆R)
    (forced : ∀c∈R,c∈ordinaryFactors (2^a+1) ∨ ∃p∈R,c<p ∧ c∈ordinaryFactors (p+1)) : U=R := by
  apply eq_of_closed_and_forced pr eq
  · exact fun c ordinary dv => seed ((mem_ordinaryFactors (Nat.succ_ne_zero _)).mpr ⟨ordinary,dv⟩)
  · exact fun p hp c ordinary dv => closed p hp ((mem_ordinaryFactors (Nat.succ_ne_zero _)).mpr ⟨ordinary,dv⟩)
  · intro c hc
    rcases forced c hc with h|⟨p,hp,lt,edge⟩
    · obtain ⟨ordinary,dv⟩ := (mem_ordinaryFactors (Nat.succ_ne_zero _)).mp h
      exact ⟨ordinary,Or.inl dv⟩
    · obtain ⟨ordinary,dv⟩ := (mem_ordinaryFactors (Nat.succ_ne_zero _)).mp edge
      exact ⟨ordinary,Or.inr ⟨p,hp,lt,dv⟩⟩

/-- A divisibility certificate avoids independently factoring the seed or
successors in the kernel. Each prime in R itself has to be certified. -/
def baseProduct (R : Finset ℕ) := 2*(3*11*31)*(∏r∈R,r)

private theorem prime_of_base {R : Finset ℕ} (prime : ∀r∈R,r.Prime) {n c k : ℕ}
    (cert : n∣(baseProduct R)^k) (co : Ordinary c) (dv : c∣n) : c∈R := by
  have h := co.1.dvd_of_dvd_pow (dv.trans cert)
  rcases (Nat.Prime.dvd_mul co.1).mp h with fixed|rest
  · rcases (Nat.Prime.dvd_mul co.1).mp fixed with two|which
    · exact (co.2.1 ((Nat.prime_dvd_prime_iff_eq co.1 Nat.prime_two).mp two)).elim
    · rcases (Nat.Prime.dvd_mul co.1).mp which with left|right
      · rcases (Nat.Prime.dvd_mul co.1).mp left with three|eleven
        · have v := (Nat.prime_dvd_prime_iff_eq co.1 Nat.prime_three).mp three
          exact (co.2.2 (v ▸ (by decide))).elim
        · have v := (Nat.prime_dvd_prime_iff_eq co.1 (by decide : Nat.Prime 11)).mp eleven
          exact (co.2.2 (v ▸ (by decide))).elim
      · have v := (Nat.prime_dvd_prime_iff_eq co.1 (by decide : Nat.Prime 31)).mp right
        exact (co.2.2 (v ▸ (by decide))).elim
  · obtain ⟨r,hr,factor⟩ := (Prime.dvd_finsetProd_iff co.1.prime _).mp rest
    exact (Nat.prime_dvd_prime_iff_eq co.1 (prime r hr)).mp factor ▸ hr

/-- A single power of the total prime product can certify the entire upper bound.
No ordinary prime is lost by allowing arbitrary multiplicities in those powers. -/
theorem subset_of_product_certificate {a k : ℕ} {U R : Finset ℕ} (pr : Support U) (eq : Balance a U)
    (prime : ∀r∈R,r.Prime) (seed : (2^a+1)∣(baseProduct R)^k)
    (successors : ∀p∈R,(p+1)∣(baseProduct R)^k) : U⊆R :=
  subset_of_closed pr eq (fun _ ordinary dv => prime_of_base prime seed ordinary dv)
    (fun p hp _ ordinary dv => prime_of_base prime (successors p hp) ordinary dv)

/-- Exact arithmetic rejection after obtaining upper and lower certificates. -/
theorem no_support_of_product_certificate {a k : ℕ} {U R : Finset ℕ} (pr : Support U)
    (prime : ∀r∈R,r.Prime) (seed : (2^a+1)∣(baseProduct R)^k)
    (successors : ∀p∈R,(p+1)∣(baseProduct R)^k)
    (forced : ∀c∈R, Ordinary c ∧ (c∣2^a+1 ∨ ∃p∈R,c<p ∧ c∣p+1))
    (failure : ¬ Balance a R) : ¬ Balance a U := by
  intro eq
  have same := Finset.Subset.antisymm (subset_of_product_certificate pr eq prime seed successors)
    (forced_subset pr eq forced)
  exact failure (same ▸ eq)



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

abbrev OddSupport (U : Finset ℕ) := ∀p∈U,p.Prime ∧ p≠2
abbrev Represents (n d : ℕ) (U : Finset ℕ) := n*(∏p∈U,p)=d*(∏p∈U,(p+1))

theorem h2_represents {a : ℕ} {U : Finset ℕ} (eq : Balance a U) :
    Represents (2^(a+1)*(3^8*11*31)) ((2^a+1)*2^22) U := eq.symm

/-- Every prime factor of the reduced denominator belongs to the support. -/
theorem denominator_forces {n d c : ℕ} {U : Finset ℕ} (pr : OddSupport U)
    (eq : Represents n d U) (cop : n.Coprime d) (pc : c.Prime) (dv : c∣d) : c∈U := by
  have total : c∣n*(∏p∈U,p) := by rw [eq];exact dv.mul_right _
  rcases (Nat.Prime.dvd_mul pc).mp total with num|den
  · exact (Nat.not_coprime_of_dvd_of_dvd pc.one_lt num dv cop).elim
  · obtain ⟨p,hp,factor⟩ := (Prime.dvd_finsetProd_iff pc.prime _).mp den
    exact (Nat.prime_dvd_prime_iff_eq pc (pr p hp).1).mp factor ▸ hp

/-- The largest source prime cannot divide any factor q+1 with q in the support. -/
theorem largest_dvd_denominator {n d : ℕ} {U : Finset ℕ} (pr : OddSupport U)
    (eq : Represents n d U) (ne : U.Nonempty) : U.max' ne∣d := by
  let c := U.max' ne
  have hc : c∈U := U.max'_mem ne
  have prime := (pr c hc).1
  have total := (dvd_prod_of_mem (fun p:ℕ => p) hc).mul_left n
  rw [eq] at total
  rcases (Nat.Prime.dvd_mul prime).mp total with good|den
  · exact good
  · obtain ⟨p,hp,edge⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp den
    have bound := two_mul_le prime (pr c hc).2 (pr p hp).1 (pr p hp).2 edge
    have le : p≤c := U.le_max' p hp
    have := prime.two_le
    omega

/-- In a reduced ratio this prime is exactly the largest denominator prime. -/
theorem largest_eq_denominator {n d : ℕ} {U : Finset ℕ} (pr : OddSupport U)
    (eq : Represents n d U) (dn : d≠0) (cop : n.Coprime d) (ne : U.Nonempty) :
    ∃hd : d.primeFactors.Nonempty, U.max' ne=d.primeFactors.max' hd := by
  have prime := (pr _ (U.max'_mem ne)).1
  have mem := Nat.mem_primeFactors.mpr ⟨prime,largest_dvd_denominator pr eq ne,dn⟩
  let hd : d.primeFactors.Nonempty := ⟨_,mem⟩
  refine ⟨hd,le_antisymm (d.primeFactors.le_max' _ mem) ?_⟩
  have ⟨p,edge,_⟩ := Nat.mem_primeFactors.mp (d.primeFactors.max'_mem hd)
  exact U.le_max' _ (denominator_forces pr eq cop p edge)

/-- Removing a recovered prime updates the ratio by multiplication with p/(p+1). -/
theorem peel {n d p : ℕ} {U : Finset ℕ} (eq : Represents n d U) (hp : p∈U) :
    Represents (n*p) (d*(p+1)) (U.erase p) := by
  have l := mul_prod_erase U (fun q:ℕ => q) hp
  have r := mul_prod_erase U (fun q:ℕ => q+1) hp
  change n*(∏q∈U,q)=d*(∏q∈U,(q+1)) at eq
  change n*p*(∏q∈U.erase p,q)=d*(p+1)*(∏q∈U.erase p,(q+1))
  rwa [mul_assoc,mul_assoc d,l,r]

theorem empty_of_denominator_one {n : ℕ} {U : Finset ℕ} (pr : OddSupport U)
    (eq : Represents n 1 U) : U=∅ := by
  by_contra h
  let ne := nonempty_iff_ne_empty.mpr h
  have c := largest_dvd_denominator pr eq ne
  have p := (pr _ (U.max'_mem ne)).1
  exact p.ne_one (Nat.dvd_one.mp c)


end OMA.Thirteen31Closure
#print axioms OMA.Thirteen31Closure.unique_for_input
#print axioms OMA.Thirteen31Closure.mem_iff_reachable
#print axioms OMA.Thirteen31Closure.unique_source
#print axioms OMA.Thirteen31Closure.eq_of_closed_and_forced
#print axioms OMA.Thirteen31Closure.bounded_by_seed
#print axioms OMA.Thirteen31Closure.eq_of_factor_tables
#print axioms OMA.Thirteen31Closure.no_support_of_product_certificate
#print axioms OMA.Thirteen31Closure.largest_eq_denominator
#print axioms OMA.Thirteen31Closure.peel
#print axioms OMA.Thirteen31Closure.empty_of_denominator_one
