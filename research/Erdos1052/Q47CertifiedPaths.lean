import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Ternary saturation and forbidden terminal primes in the three balances following 47. -/
namespace OMA.Q47TerminalParity
open Finset

def seed (p : ℕ) := (2^(8*p)+1)/257

/-- Data shared by the three residual equations after removing 127. -/
structure Source (p z D v : ℕ) (S : Finset ℕ) : Prop where
  prime : p.Prime
  large : 53 ≤ p
  row : D ∈ ({8608629087,2152976517,8631514233}:Finset ℕ)
  order : ∀r : ℕ, r.Prime → r ∣ seed p → r=257 ∨ 32*p ∣ r-1
  ordinary : ∀r∈S, 127<r ∧ r.Prime
  balance : seed p*2^z*(∏r∈S,(r+1)) = 2^(8*p+1)*D*(∏r∈S,r)
  budget : ∑r∈S,(r+1).factorization 3 = v

theorem seed_mod_three {p : ℕ} (odd : Odd p) : seed p % 3 = 1 := by
  obtain ⟨u, rfl⟩ := odd
  have index : 8*(2*u+1)=16*u+8 := by omega
  have a : 2^16 ≡ 1 [MOD 771] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 771 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  unfold seed
  rw [index]
  omega

private theorem scalar_small {r D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ))
    (rp : r.Prime) (dv : r∣D) : r≤127 := by
  have h : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),∀x∈d.primeFactors,x≤127 := by
    decide +kernel
  have pos : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),d≠0 := by decide
  exact h D row r ((Nat.mem_primeFactors_of_ne_zero (pos D row)).mpr ⟨rp,dv⟩)

theorem seed_dvd_support {p z D v S} (src : Source p z D v S) : seed p ∣ ∏r∈S,r := by
  have dv : seed p ∣ 2^(8*p+1)*D*(∏r∈S,r) := by
    rw [←src.balance]
    exact (dvd_mul_right (seed p) _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  apply Nat.coprime_of_dvd
  intro t tp td ds
  have small : t ≤ 127 := by
    rcases tp.dvd_mul.mp ds with a|b
    · exact (Nat.le_of_dvd (by decide) (tp.dvd_of_dvd_pow a)).trans (by decide)
    · exact scalar_small src.row tp b
  rcases src.order t tp td with eq|step
  · omega
  · have bound := Nat.le_of_dvd (show 0<t-1 by have := tp.two_le; omega) step
    have := src.large
    omega

theorem seed_squarefree {p z D v S} (src : Source p z D v S) : Squarefree (seed p) := by
  have h : Squarefree (∏r∈S,r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro r rm t tm ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (src.ordinary r rm).2 (src.ordinary t tm).2).mpr ne)
    · exact fun r rm => (src.ordinary r rm).2.prime.squarefree
  exact h.squarefree_of_dvd (seed_dvd_support src)

theorem prime_in_support {p z D v S t} (src : Source p z D v S)
    (tp : t.Prime) (dt : t∣seed p) : t∈S := by
  obtain ⟨r,rm,dr⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp (dt.trans (seed_dvd_support src))
  exact (Nat.prime_dvd_prime_iff_eq tp (src.ordinary r rm).2).mp dr ▸ rm

/-- If a single shift exhausts the ternary budget, it cannot be a seed prime.
The squarefree seed is 1 mod 3, so its factors cannot include only one 2 mod 3. -/
theorem no_exhausted_seed {p z D v S t} (src : Source p z D v S)
    (tp : t.Prime) (dt : t∣seed p) (ht : 3∣t+1) (exhaust : v≤(t+1).factorization 3) : False := by
  let f := fun r : ℕ => (r+1).factorization 3
  have tm := prime_in_support src tp dt
  have total := Finset.add_sum_erase S f tm
  have all : ∑r∈S,f r=v := src.budget
  have used : v≤f t := exhaust
  have zero : ∑r∈S.erase t,f r=0 := by omega
  have sq := seed_squarefree src
  have members : t∈(seed p).primeFactors := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mpr ⟨tp,dt⟩
  have others : ∀r∈(seed p).primeFactors.erase t,r ≡ 1 [MOD 3] := by
    intro r rm
    obtain ⟨ne,rf⟩ := Finset.mem_erase.mp rm
    obtain ⟨rp,rd⟩ := (Nat.mem_primeFactors_of_ne_zero sq.ne_zero).mp rf
    have rs := prime_in_support src rp rd
    have bound := Finset.single_le_sum (f:=f) (fun x (_ : x∈S.erase t) => Nat.zero_le (f x))
      (Finset.mem_erase.mpr ⟨ne,rs⟩)
    have cost : f r = 0 := by omega
    have n0 : ¬3∣r := fun h => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h
      have := (src.ordinary r rs).1
      omega
    have n2 : ¬3∣r+1 := fun h => by
      have hpos := Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) h
      change (r+1).factorization 3=0 at cost
      omega
    change r%3=1
    omega
  have otherProd := Nat.ModEq.prod_one others
  have full := (Nat.ModEq.refl t).mul otherProd
  rw [mul_one,Finset.mul_prod_erase _ (fun n : ℕ => n) members,Nat.prod_primeFactors_of_squarefree sq] at full
  have odd := src.prime.odd_of_ne_two (by have := src.large; omega)
  have residue := seed_mod_three odd
  change seed p %3 = t%3 at full
  omega

private theorem child {p z D v S t r} (src : Source p z D v S) (rm : r∈S)
    (tp : t.Prime) (dt : t∣r+1) : t=2 ∨ t∣D ∨ t∈S := by
  have dv : t∣seed p*2^z*(∏r∈S,(r+1)) := (dt.trans (dvd_prod_of_mem (fun x=>x+1) rm)).mul_left _
  rw [src.balance] at dv
  rcases tp.dvd_mul.mp dv with sc|pr
  · rcases tp.dvd_mul.mp sc with dy|dd
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow dy))
    · exact Or.inr (Or.inl dd)
  · obtain ⟨u,um,dr⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp pr
    exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq tp (src.ordinary u um).2).mp dr ▸ um))

theorem prime_children {p z D v S r t} (src : Source p z D v S) (rm : r∈S)
    (tp : t.Prime) (tiny : t≤127) (dt : t∣r+1) :
    t∈({2,3,31,37,47,61,71,73,127}:Finset ℕ) := by
  rcases child src rm tp dt with eq|dv|tm
  · subst t; decide
  · have h : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),∀x∈d.primeFactors,
        x∈({2,3,31,37,47,61,71,73,127}:Finset ℕ) := by decide +kernel
    have pos : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),d≠0 := by decide
    exact h D src.row t ((Nat.mem_primeFactors_of_ne_zero (pos D src.row)).mpr ⟨tp,dv⟩)
  · have := (src.ordinary t tm).1
    omega

private theorem prime_test {r N : ℕ} (lb : 2 ≤ r) (bound : Nat.sqrt r < N)
    (sieve : ∀j:Fin N,2 ≤ j.val → j.val ≤ Nat.sqrt r → ¬j.val ∣ r) : r.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨lb,fun j pos small => sieve ⟨j,small.trans_lt bound⟩ pos small⟩

private theorem prime1149857 : Nat.Prime 1149857 :=
  prime_test (N:=1073) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime1293857 : Nat.Prime 1293857 :=
  prime_test (N:=1138) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime71881 : Nat.Prime 71881 :=
  prime_test (N:=269) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem no_1149857 {p z D v S} (src : Source p z D v S) : ¬1149857 ∣ seed p := by
  intro seeddiv
  have m := prime_in_support src prime1149857 seeddiv
  have top := child src m (by decide : Nat.Prime 503) (by decide : 503∣1149857+1)
  have sm : 503∈S := by
    rcases top with h|h|h
    · omega
    · have := scalar_small src.row (by decide : Nat.Prime 503) h; omega
    · exact h
  have bad := prime_children src sm (by decide : Nat.Prime 7) (by decide) (by decide : 7∣503+1)
  exact (by decide : (7:ℕ)∉({2,3,31,37,47,61,71,73,127}:Finset ℕ)) bad

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem no_1293857 {p z D v S} (src : Source p z D v S)
    (profile : v=2 ∨ D=2152976517) : ¬1293857 ∣ seed p := by
  intro dv
  have prime : Nat.Prime 1293857 := prime1293857
  rcases profile with eq|eq
  · apply no_exhausted_seed src prime dv (by decide)
    rw [eq]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 1293857+1≠0)).mp
      (by decide : 3^2∣1293857+1)
  · have tm := prime_in_support src prime dv
    have force {r t : ℕ} (rm : r∈S) (tp : t.Prime) (off : ¬t∣2152976517)
        (big : t≠2) (dt : t∣r+1) : t∈S := by
      rcases child src rm tp dt with h|h|h
      · exact (big h).elim
      · exact (off (eq ▸ h)).elim
      · exact h
    have m := force tm prime71881 (by decide) (by decide) (by decide)
    have n := force m (by decide : Nat.Prime 283) (by decide) (by decide) (by decide)
    have k := force n (by decide : Nat.Prime 71) (by decide) (by decide) (by decide)
    have := (src.ordinary 71 k).1
    omega

/-- Forward shifts in the ordinary forest, including the initial vertex 127. -/
abbrev Reaches (S : Finset ℕ) := Relation.ReflTransGen (fun r t : ℕ => t∈S ∧ r∣t+1)

private theorem next_of_nonseed {p z D v S r} (src : Source p z D v S) (rm : r∈S)
    (ns : ¬r∣seed p) : ∃t∈S,r∣t+1 := by
  have rp := (src.ordinary r rm).2
  have rhs : r ∣ 2^(8*p+1)*D*(∏t∈S,t) := (dvd_prod_of_mem (fun t : ℕ=>t) rm).mul_left _
  rw [←src.balance] at rhs
  rcases rp.dvd_mul.mp rhs with left|shifts
  · rcases rp.dvd_mul.mp left with seeddiv|power
    · exact (ns seeddiv).elim
    · have small := Nat.le_of_dvd (by decide : 0<2) (rp.dvd_of_dvd_pow power)
      have := (src.ordinary r rm).1
      omega
  · exact (Prime.dvd_finsetProd_iff rp.prime _).mp shifts

/-- Every actual shift path extends to a prime divisor of the seed. -/
theorem reaches_seed {p z D v S start r} (src : Source p z D v S)
    (rm : r∈S) (path : Reaches S start r) : ∃t∈S, Reaches S start t ∧ t∣seed p := by
  classical
  let A := S.filter (fun t => Reaches S start t)
  have am : r∈A := Finset.mem_filter.mpr ⟨rm,path⟩
  have nonempty : A.Nonempty := ⟨r,am⟩
  let t := A.max' nonempty
  have tm : t∈A := Finset.max'_mem _ _
  obtain ⟨ts,tr⟩ := Finset.mem_filter.mp tm
  refine ⟨t,ts,tr,?_⟩
  by_contra ns
  obtain ⟨u,us,edge⟩ := next_of_nonseed src ts ns
  have ext : Reaches S start u := Relation.ReflTransGen.tail tr ⟨us,edge⟩
  have um : u∈A := Finset.mem_filter.mpr ⟨us,ext⟩
  have le : u≤t := Finset.le_max' _ _ um
  obtain ⟨tlo,tp⟩ := src.ordinary t ts
  obtain ⟨ulo,up⟩ := src.ordinary u us
  have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le tp (by omega) up (by omega) edge
  omega

theorem seed_exact {p : ℕ} (odd : Odd p) : 257 * seed p = 2^(8*p)+1 := by
  unfold seed
  apply Nat.mul_div_cancel'
  obtain ⟨u,rfl⟩ := odd
  have a : 2^16 ≡ 1 [MOD 257] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 257 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  rw [show 8*(2*u+1)=16*u+8 by omega]
  omega

/-- The exact arithmetic interface needed from a bounded path certificate. -/
def terminalTable (limit : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (p t : ℕ),
    (∀u∈S,127<u ∧ u.Prime) →
    (∀u∈S,∀c : ℕ,c.Prime → c≤127 → c∣u+1 →
      c∈({2,3,31,37,47,61,71,73,127}:Finset ℕ)) →
    Reaches S 127 t → t∈S → t≤limit → p.Prime → 53≤p → 32*p∣t-1 →
    t∣2^(8*p)+1 → (t=1149857 ∧ p=35933) ∨ (t=1293857 ∧ p=40433)

theorem all_reachable_seeds_large {p z D v S limit} (src : Source p z D v S)
    (profile : v=2 ∨ D=2152976517) (off : 257∉S) (table : terminalTable limit)
    {r} (rm : r∈S) (path : Reaches S 127 r) (dv : r∣seed p) : limit<r := by
  by_contra hs
  have rp := (src.ordinary r rm).2
  have step : 32*p∣r-1 := (src.order r rp dv).resolve_left (fun h => off (h ▸ rm))
  have odd := src.prime.odd_of_ne_two (by have := src.large; omega)
  have full : r∣2^(8*p)+1 := (seed_exact odd) ▸ dv.mul_left 257
  rcases table S p r src.ordinary (fun u um c cp cl cd => prime_children src um cp cl cd)
      path rm (by omega) src.prime src.large step full with ⟨eq,_⟩|⟨eq,_⟩
  · exact no_1149857 src (eq ▸ dv)
  · exact no_1293857 src profile (eq ▸ dv)

theorem exists_reachable_large_seed {p z D v S limit} (src : Source p z D v S)
    (profile : v=2 ∨ D=2152976517) (off : 257∉S) (table : terminalTable limit)
    (supplier : ∃q∈S,127∣q+1) : ∃r∈S,Reaches S 127 r ∧ r∣seed p ∧ limit<r := by
  obtain ⟨q,qm,qd⟩ := supplier
  have start : Reaches S 127 q := Relation.ReflTransGen.single ⟨qm,qd⟩
  obtain ⟨r,rm,path,dv⟩ := reaches_seed src qm start
  exact ⟨r,rm,path,dv,all_reachable_seeds_large src profile off table rm path dv⟩

end OMA.Q47TerminalParity

#print axioms OMA.Q47TerminalParity.no_exhausted_seed
#print axioms OMA.Q47TerminalParity.no_1149857
#print axioms OMA.Q47TerminalParity.no_1293857

#print axioms OMA.Q47TerminalParity.exists_reachable_large_seed
