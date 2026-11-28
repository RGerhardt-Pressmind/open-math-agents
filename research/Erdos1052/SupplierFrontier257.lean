import SupplierBranches257

/-!
# Simple 257 donors and the root cut for Erdős 1052

For the residual 257 family, assume that the dyadic exponent a is at least 256,
a is 8 modulo 16, the repeated exponent e is even, and 5 divides n.
For each simple p outside {3,5,19}, v₂(p+1)+v₂₅₇(p+1) is odd. The number of
simple p with odd v₂₅₇(p+1) is odd. Each such donor has 1028 ∣ p+1, divides
neither starting factor, and has a strictly larger simple supplier. In the
dyadic allocation of exponent j the count of odd donors is odd exactly when
j is even. In the other allocation the count is odd exactly when j is odd.

No simple prime at most 131072 divides either starting factor. Only 4111,
16447 and 19531 can donate to 257 below this cutoff, each with multiplicity
one. The charge of any subset in that range equals the number of these three
primes it contains. The dyadic source block must itself have a donor above
131072. Above that cutoff its total 257-valuation is at least 40, at least 183
when 607 is present and at least 388 when both 607 and 3967 are present.
The main physical statements are `ActualReturns257.physical` and
`ActualReturns257.dyadic_pool_donor`.

The local and pool parity, uniform cut, three-donor count and their combination
with the two-source partition are by RGerhardt-Pressmind and Codex. The
balance, closure and unique supplier are from the imported project reduction.
The six-prime prefix, residual support table and cover are by @physbuzz
(c733c467 and 1b30b0ad). The order pruning and strict-supplier argument use
@fluxxnexus #200921 and @jaredwilder #210306–210307. The exact one-copy seed
is @lewiszou's PR #41778, with the LTE proof of @ChristFollower873461
(#200693). The 1024 valuation sieve is @ayutaz's #200051; here its witnesses
are checked against the existing support table. The source equations and
the bound j ≥ 44 are imported from `SupplierBranches257`.
-/


set_option maxRecDepth 8192
namespace ShiftParity257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem signed_factorization {m : ℕ} (hm : 0 < m)
    (allowed : ∀ q, q.Prime → q ∣ m → q ≠ 2 → q ≠ 257 → q % 3 = 1) :
    (m : ZMod 3) = (-1) ^ (m.factorization 2 + m.factorization 257) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m = 1
    · simp [one]
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime one
    have hd : q ∣ m := Nat.minFac_dvd m
    let b := m / q
    have hbm : b * q = m := Nat.div_mul_cancel hd
    have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hm hd) hq.pos
    have hind := ih b (Nat.div_lt_self hm hq.one_lt) hb (fun r hr rd =>
      allowed r hr (rd.trans ⟨q,hbm.symm⟩))
    have hqfac : (q : ZMod 3) = (-1) ^ (q.factorization 2 + q.factorization 257) := by
      rw [hq.factorization]
      by_cases h2 : q = 2
      · rw [h2]; norm_num [Finsupp.single_apply]; decide
      by_cases h257 : q = 257
      · rw [h257]; norm_num [Finsupp.single_apply]; decide
      have hqm := allowed q hq hd h2 h257
      rw [← ZMod.natCast_mod q 3, hqm]
      simp [h2, h257]
    conv_lhs => rw [← hbm, Nat.cast_mul, hind, hqfac]
    rw [← pow_add]
    apply congrArg (fun t : ℕ => (-1 : ZMod 3)^t)
    have h2 := congrArg (fun m : ℕ => m.factorization 2) hbm
    have h257 := congrArg (fun m : ℕ => m.factorization 257) hbm
    change (b*q).factorization 2 = m.factorization 2 at h2
    change (b*q).factorization 257 = m.factorization 257 at h257
    rw [Nat.factorization_mul hb.ne' hq.ne_zero, Finsupp.add_apply] at h2 h257
    omega

theorem shift_parity {P : Finset ℕ} {a e p : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (five : 5 ∈ P) (nineteen : 19 ∈ P)
    (hp : p ∈ P) (p3 : p ≠ 3) (p5 : p ≠ 5) (p19 : p ≠ 19) :
    Odd ((p+1).factorization 2 + (p+1).factorization 257) := by
  obtain ⟨cl,_,un,_,_,_,_,_⟩ :=
    facts pr (prime_dvd_prime_pow (z:=257) (e:=e) (by decide)) bal
  have un3 := un 3 (by decide) (by decide) (by decide)
  have un5 := un 5 (by decide) (by decide) (by decide)
  have one {q : ℕ} (mem : q ∈ P) (q3 : q ≠ 3) (q5 : q ≠ 5) : q%3=1 := by
    have qa := (pr q mem).1
    have h0 : ¬3 ∣ q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq (by decide) qa).mp d).symm
    have h2 : ¬3 ∣ q+1 := fun d => q5 (un3 q mem 5 five d (by decide))
    omega
  have hsign := signed_factorization (m:=p+1) (by omega) (by
    intro q prime dvd q2 q257
    have mem := cl q prime q2 (by simpa using q257) p hp dvd
    apply one mem
    · rintro rfl
      exact p5 (un3 p hp 5 five dvd (by decide))
    · rintro rfl
      exact p19 (un5 p hp 19 nineteen dvd (by decide)))
  have pp : (p+1)%3=2 := by have := one hp p3 p5; omega
  rw [← ZMod.natCast_mod (p+1) 3, pp] at hsign
  apply (neg_one_pow_eq_neg_one_iff_odd (R:=ZMod 3) (by decide)).mp
  exact hsign.symm.trans (by decide)

theorem charge_balance {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (seed : (2^a+1).factorization 257 = 1) (ep : 0 < e) :
    1 + ∑ q ∈ P, (q+1).factorization 257 = e := by
  have pp : Nat.Prime 257 := by decide
  have x := congrArg (fun t : ℕ => t.factorization 257) bal
  have z0 : (1 + 257 ^ e).factorization 257 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have d := dvd_pow_self 257 ep.ne'
    intro h
    omega
  have small : ∀ q ∈ P, q.factorization 257 = 0 := by
    intro q hq
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      (pr q hq).2 ((Nat.prime_dvd_prime_iff_eq pp (pr q hq).1).mp d).symm)
  have zeroSum : ∑ x ∈ P, x.factorization 257 = 0 := Finset.sum_eq_zero small
  have prodpos : ∏ q ∈ P, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (pr q h).1.ne_zero
  have shpos : ∏ q ∈ P, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  change ((2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1))).factorization 257 =
    (2^(a+1)*257^e*(∏ q ∈ P,q)).factorization 257 at x
  rw [Nat.factorization_mul (by positivity) shpos,
    Nat.factorization_mul (by positivity : 2^a+1 ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity) prodpos,
    Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity),
    Nat.factorization_prod (fun q (_ : q ∈ P) => by omega : ∀ q ∈ P, q+1≠0),
    Nat.factorization_prod (fun q hq => (pr q hq).1.ne_zero),
    pp.factorization_pow, Nat.prime_two.factorization_pow] at x
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,seed,z0,zeroSum,
    sum_const_zero,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (by decide : (257:ℕ)≠2),
    add_zero,zero_add] using x

theorem odd_return_count {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (seed : (2^a+1).factorization 257 = 1) (ep : 0 < e) (he : Even e) :
    Odd (P.filter (fun q => Odd ((q+1).factorization 257))).card := by
  rw [← Finset.odd_sum_iff_odd_card_odd]
  have bal' := charge_balance pr bal seed ep
  rw [Nat.odd_iff, Nat.even_iff] at *
  omega

/-- The ordinary square-order lemma from Mathlib, also used in team notes
#200921 and #210306, suffices here for an arbitrary even exponent. -/
private theorem root_mod_four {b u q : ℕ} (pr : q.Prime) (odd : q ≠ 2)
    (he : Even u) (hd : q ∣ b^u+1) : q%4=1 := by
  obtain ⟨k,hk⟩ := he
  have heq : (b^k)^(2^1) = b^u := by rw [← pow_mul,hk]; congr 1; omega
  obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=1) pr odd (heq ▸ hd)
  omega

private theorem four_conflict {p : ℕ} (one : p%4=1) (four : 4 ∣ p+1) : False := by omega

/-- The odd-return donors cannot be roots of either seed and incur a
fourfold dyadic factor in their own successor. -/
theorem odd_return_nonroot {P : Finset ℕ} {a e p : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (five : 5 ∈ P) (nineteen : 19 ∈ P)
    (ha : Even a) (he : Even e) (hp : p ∈ P) (hj : Odd ((p+1).factorization 257)) :
    Even ((p+1).factorization 2) ∧ 1028 ∣ p+1 ∧ ¬p ∣ 2^a+1 ∧ ¬p ∣ 257^e+1 := by
  have hd : 257 ∣ p+1 := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hj
    norm_num at hj
  have hpar := shift_parity pr bal five nineteen hp (by omega) (by omega) (by omega)
  have he2 : Even ((p+1).factorization 2) := by
    rw [Nat.even_iff]; rw [Nat.odd_iff] at hpar hj; omega
  have hp2 := (pr p hp).1.odd_of_ne_two (pr p hp).2
  have hd2 : 2 ∣ p+1 := by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at hp2; omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) hd2
  have h2 : 2 ≤ (p+1).factorization 2 := by have := Nat.even_iff.mp he2; omega
  have hd4 : 4 ∣ p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2
  have h1028 : 1028 ∣ p+1 := (by decide : Nat.Coprime 4 257).mul_dvd_of_dvd_of_dvd hd4 hd
  refine ⟨he2,h1028,?_,?_⟩
  · exact fun hs => four_conflict (root_mod_four (b:=2) (pr p hp).1 (pr p hp).2 ha hs) hd4
  · exact fun hs => four_conflict (root_mod_four (b:=257) (pr p hp).1 (pr p hp).2 he hs) hd4

/-- Every nonroot has a larger linear supplier. Same elementary balance
argument as @jaredwilder's team note #210307. -/
theorem larger_supplier {P : Finset ℕ} {a e p : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (hp : p ∈ P) (h2 : ¬p ∣ 2^a+1) (h257 : ¬p ∣ 257^e+1) :
    ∃ q ∈ P, p < q ∧ p ∣ q+1 := by
  have pp := (pr p hp).1
  have hd : p ∣ (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) := by
    rw [bal]
    exact (Finset.dvd_prod_of_mem id hp).trans (Nat.dvd_mul_left _ _)
  rcases pp.dvd_mul.mp hd with l | r
  · rcases pp.dvd_mul.mp l with l | r
    · exact False.elim (h2 l)
    · exact False.elim (h257 (by simpa only [add_comm] using r))
  obtain ⟨q,hq,hdq⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff _).mp r
  have le := Nat.le_of_dvd (by omega : 0<q+1) hdq
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (pr p hp).2)
  have qo := Nat.odd_iff.mp ((pr q hq).1.odd_of_ne_two (pr q hq).2)
  have ne : p ≠ q := by
    rintro rfl
    have hd1 : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hdq
    exact pp.not_dvd_one hd1
  exact ⟨q,hq,by omega,hdq⟩

theorem exists_nonroot_return {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 257)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (five : 5 ∈ P) (nineteen : 19 ∈ P) (seed : (2^a+1).factorization 257 = 1)
    (ep : 0 < e) (ha : Even a) (he : Even e) :
    ∃ p ∈ P, Odd ((p+1).factorization 257) ∧ Even ((p+1).factorization 2) ∧
      1028 ∣ p+1 ∧ ¬p ∣ 2^a+1 ∧ ¬p ∣ 257^e+1 ∧ ∃ q ∈ P, p < q ∧ p ∣ q+1 := by
  have pr2 q hq := And.intro (pr q hq).1 (pr q hq).2.1
  have pr257 q hq := And.intro (pr q hq).1 (pr q hq).2.2
  have count := odd_return_count pr257 bal seed ep he
  have hn : (P.filter (fun q => Odd ((q+1).factorization 257))).Nonempty := by
    apply Finset.card_pos.mp
    rw [Nat.odd_iff] at count
    omega
  obtain ⟨p,mem⟩ := hn
  obtain ⟨hp,hj⟩ := Finset.mem_filter.mp mem
  obtain ⟨even,div4,h2,h257⟩ := odd_return_nonroot pr2 bal five nineteen ha he hp hj
  exact ⟨p,hp,hj,even,div4,h2,h257,larger_supplier pr2 bal hp h2 h257⟩

end ShiftParity257

namespace ColourCharges257
open Finset

theorem pool_charge {S : Finset ℕ} {Z i j : ℕ} (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 257)
    (zp : Z ≠ 0) (balance : Z*(∏ q ∈ S, (q+1)) = 2^i*257^j*(∏ q ∈ S,q)) :
    Z.factorization 257 + ∑ q ∈ S, (q+1).factorization 257 = j := by
  have p257 : Nat.Prime 257 := by norm_num
  have prodpos : ∏ q ∈ S, q ≠ 0 := prod_ne_zero_iff.mpr fun q h => (pr q h).1.ne_zero
  have shpos : ∏ q ∈ S, (q+1) ≠ 0 := prod_ne_zero_iff.mpr fun q _ => by omega
  have zero : ∑ q ∈ S, q.factorization 257 = 0 := by
    apply sum_eq_zero
    intro q hq
    exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
      (pr q hq).2 ((Nat.prime_dvd_prime_iff_eq p257 (pr q hq).1).mp d).symm)
  have h := congrArg (fun t : ℕ => t.factorization 257) balance
  change (Z*(∏ q ∈ S, (q+1))).factorization 257 = (2^i*257^j*(∏ q ∈ S,q)).factorization 257 at h
  rw [Nat.factorization_mul zp shpos,Nat.factorization_mul (by positivity) prodpos,
    Nat.factorization_mul (by positivity : (2:ℕ)^i≠0) (by positivity),
    Nat.factorization_prod (fun q (_ : q ∈ S) => by omega : ∀ q ∈ S, q+1≠0),
    Nat.factorization_prod (fun q hq => (pr q hq).1.ne_zero), p257.factorization_pow,
    Nat.prime_two.factorization_pow] at h
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,zero,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (257:ℕ)≠2),add_zero,zero_add] using h

theorem colour_parities {X Y : Finset ℕ} {a e i j u v : ℕ}
    (px : ∀ q ∈ X, q.Prime ∧ q ≠ 257) (py : ∀ q ∈ Y, q.Prime ∧ q ≠ 257)
    (bx : (2^a+1)*(∏ q ∈ X, (q+1)) = 2^i*257^j*(∏ q ∈ X,q))
    (by' : (257^e+1)*(∏ q ∈ Y, (q+1)) = 2^u*257^v*(∏ q ∈ Y,q))
    (total : j+v=e) (pos : 0<e) (even : Even e) (seed : (2^a+1).factorization 257=1) :
    (Odd (X.filter (fun q => Odd ((q+1).factorization 257))).card ↔ Even j) ∧
    (Odd (Y.filter (fun q => Odd ((q+1).factorization 257))).card ↔ Odd j) := by
  have h := pool_charge px (by positivity) bx
  have k := pool_charge py (by positivity) by'
  have core : (257^e+1).factorization 257=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have d := dvd_pow_self 257 pos.ne'
    omega
  rw [seed] at h
  rw [core,zero_add] at k
  constructor
  · rw [← Finset.odd_sum_iff_odd_card_odd, Nat.odd_iff, Nat.even_iff]
    omega
  · rw [← Finset.odd_sum_iff_odd_card_odd, Nat.odd_iff, Nat.odd_iff]
    have := Nat.even_iff.mp even
    omega

theorem companion_to_4111 {S : Finset ℕ} (hs : 4111 ∈ S)
    (even : Even (S.filter (fun q => Odd ((q+1).factorization 257))).card) :
    ∃ q ∈ S, q ≠ 4111 ∧ Odd ((q+1).factorization 257) := by
  by_contra! nh
  have eqn : S.filter (fun q => Odd ((q+1).factorization 257)) = {4111} := by
    ext q
    simp only [mem_filter,mem_singleton]
    constructor
    · intro h
      by_contra nq
      exact nh q h.1 nq h.2
    · rintro rfl
      exact ⟨hs,by decide +kernel⟩
  rw [eqn,card_singleton] at even
  norm_num at even

end ColourCharges257

namespace RootCut257
open UnitaryLeaves
set_option maxRecDepth 8192

private theorem root_shape {b u k p : ℕ} (pr : p.Prime) (p2 : p ≠ 2)
    (div : 2^k ∣ u) (root : p ∣ b^u+1) : ∃ t, p=t*2^(k+1)+1 := by
  obtain ⟨d,rfl⟩ := div
  apply Nat.pow_pow_add_primeFactors_one_lt (a:=b^d) pr p2
  rwa [← pow_mul,Nat.mul_comm d]

private theorem neg_root {b u p : ℕ} (div : p ∣ b^u+1) :
    (b : ZMod p)^u = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (b^u+1) p).mpr div

private theorem dyadic_cut {a p w : ℕ} (pp : 2 < p) (ha : a%16=8)
    (cert : (2 : ZMod p)^(16*w) = -1) : ¬p ∣ 2^a+1 := by
  intro root
  let : Fact (2<p) := ⟨pp⟩
  let t:=a/16
  have form : a=8*(2*t+1) := by dsimp [t]; omega
  have eqn : ((2 : ZMod p)^a)^(2*w) = ((2 : ZMod p)^(16*w))^(2*t+1) := by
    rw [← pow_mul, ← pow_mul,form]
    congr 1; ring
  have hroot : (2 : ZMod p)^a = -1 := by exact_mod_cast (neg_root root)
  have odd : Odd (2*t+1) := ⟨t,rfl⟩
  rw [hroot,cert,(even_two_mul w).neg_one_pow,odd.neg_one_pow] at eqn
  exact ZMod.neg_one_ne_one eqn.symm

private theorem core_cut {e p t : ℕ} (pp : 2 < p) (he : 1024 ∣ e) (odd : Odd t)
    (cert : (257 : ZMod p)^(1024*t)=1) : ¬p ∣ 257^e+1 := by
  intro root
  let : Fact (2<p) := ⟨pp⟩
  obtain ⟨k,rfl⟩ := he
  have eqn : ((257 : ZMod p)^(1024*k))^t = ((257 : ZMod p)^(1024*t))^k := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hroot : (257 : ZMod p)^(1024*k) = -1 := by exact_mod_cast (neg_root root)
  rw [hroot,cert,odd.neg_one_pow,one_pow] at eqn
  exact ZMod.neg_one_ne_one eqn

theorem no_small_root {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) {a e p : ℕ}
    (ha : a%16=8) (he : 1024 ∣ e) (hp : p ∈ P) (hsmall : p ≤ 131072) :
    ¬p ∣ 2^a+1 ∧ ¬p ∣ 257^e+1 := by
  have shortlist : ∀ q ∈ covered, q%16=1 → q=37633 ∨ q=61441 := by decide +kernel
  have cov := finite_cover C sub p hp hsmall
  have pr := C.prime p hp
  constructor
  · intro h
    obtain ⟨t,ht⟩ := root_shape (k:=3) pr.1 pr.2.1 (by norm_num; omega) h
    rcases shortlist p cov (by norm_num at ht; omega) with rfl | rfl
    · exact dyadic_cut (p:=37633) (w:=294) (by decide) ha (by decide +kernel) h
    · exact dyadic_cut (p:=61441) (w:=160) (by decide) ha (by decide +kernel) h
  · intro h
    obtain ⟨t,ht⟩ := root_shape (k:=10) pr.1 pr.2.1 he h
    norm_num at ht
    rcases shortlist p cov (by omega) with rfl | rfl
    · omega
    · exact core_cut (p:=61441) (t:=15) (by decide) he (by decide) (by decide +kernel) h

theorem small_larger_supplier {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) {a e p : ℕ}
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (ha : a%16=8) (he : 1024 ∣ e) (hp : p ∈ P) (hsmall : p ≤ 131072) :
    ∃ q ∈ P, p < q ∧ p ∣ q+1 := by
  obtain ⟨x,y⟩ := no_small_root C sub ha he hp hsmall
  exact ShiftParity257.larger_supplier (fun q hq => ⟨(C.prime q hq).1,(C.prime q hq).2.1⟩)
    bal hp x y

end RootCut257

namespace SmallDonors257
open Finset UnitaryLeaves
set_option maxRecDepth 8192

theorem small_local_charge {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) {p : ℕ}
    (hp : p ∈ P) (small : p ≤ 131072) :
    (p+1).factorization 257 = if p ∈ ({4111,16447,19531} : Finset ℕ) then 1 else 0 := by
  have cov := finite_cover C sub p hp small
  have tab : ∀ q ∈ covered, 257 ∣ q+1 → q=4111 ∨ q=16447 ∨ q=19531 := by decide +kernel
  by_cases h : 257 ∣ p+1
  · rcases tab p cov h with rfl | rfl | rfl <;> decide +kernel
  · rw [Nat.factorization_eq_zero_of_not_dvd h, if_neg]
    intro hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> exact h (by decide)

theorem small_sum {P S : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) (sP : S ⊆ P)
    (small : ∀ q ∈ S, q ≤ 131072) :
    (∑ q ∈ S, (q+1).factorization 257) =
      (S ∩ ({4111,16447,19531} : Finset ℕ)).card := by
  calc
    _ = ∑ q ∈ S, (if q ∈ ({4111,16447,19531} : Finset ℕ) then 1 else 0) :=
      sum_congr rfl (fun p hp => small_local_charge C sub (sP hp) (small p hp))
    _ = _ := by
      rw [← sum_filter]
      have eqn : S.filter (fun q => q ∈ ({4111,16447,19531} : Finset ℕ)) =
          S ∩ ({4111,16447,19531} : Finset ℕ) := by ext q; simp
      rw [eqn]; simp

theorem small_sum_le_three {P S : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) (sP : S ⊆ P)
    (small : ∀ q ∈ S, q ≤ 131072) : (∑ q ∈ S, (q+1).factorization 257) ≤ 3 := by
  rw [small_sum C sub sP small]
  calc
    _ ≤ ({4111,16447,19531} : Finset ℕ).card := card_le_card inter_subset_right
    _ = 3 := by decide

theorem excluded_in_607 {P : Finset ℕ} (C : Kernel P) (s607 : 607 ∈ P) : 19531 ∉ P := by
  intro hm
  have eq := C.unique 19 (by decide) (by decide) (by decide) 607 s607 19531 hm (by decide) (by decide)
  omega

theorem large_donor {P S : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) (sP : S ⊆ P)
    (charge : 3 < ∑ q ∈ S, (q+1).factorization 257) : ∃ q ∈ S, 131072 < q ∧ 257 ∣ q+1 := by
  by_contra! neg
  let T := S.filter fun q => q ≤ 131072
  have eqn : ∑ q ∈ T, (q+1).factorization 257 = ∑ q ∈ S, (q+1).factorization 257 := by
    apply sum_subset (filter_subset _ _)
    intro q hq out
    have large : 131072 < q := by simpa [T,hq] using out
    exact Nat.factorization_eq_zero_of_not_dvd (neg q hq large)
  have le := small_sum_le_three C sub (fun q hq => sP (mem_filter.mp hq).1 : T ⊆ P)
    (fun q hq => (mem_filter.mp hq).2)
  omega

end SmallDonors257

namespace PhysicalInputs257
open Finset UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul exists_prime_mod3)
set_option maxRecDepth 8192

theorem seed_one {P : Finset ℕ} (C : Kernel P) {a e : ℕ}
    (balance : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (ha : a%16=8) (five : 5 ∈ P) : (2^a+1).factorization 257 = 1 := by
  have p257 : Nat.Prime 257 := by decide
  have pr q (h : q∈P) := And.intro (C.prime q h).1 (C.prime q h).2.1
  obtain ⟨_,root,_,_,_,_,_,_⟩ := facts pr (prime_dvd_prime_pow (z:=257) (e:=e) p257) balance
  have anot : ¬257 ∣ a := by
    rintro ⟨k,hk⟩
    have km : k%16=8 := by
      simpa only [hk,Nat.mul_mod 257 k 16,show 257%16=1 by decide,one_mul,Nat.mod_mod] using ha
    have hform : a=4112*(k/16)+2056 := by have := Nat.mod_add_div k 16; omega
    have class_ : a%(2*2056)=2056 := by rw [hform]; omega
    have sd : 1+2^2056 ∣ 2^a+1 := by
      simpa only [add_comm (2^a) 1] using one_add_pow_dvd_of_odd_mul (z:=2) class_
    let d : ℕ := (1+2^2056)/257^2
    have data : d%3=2 ∧ ¬2 ∣ d ∧ ¬5 ∣ d ∧ ¬257 ∣ d ∧ d ∣ 1+2^2056 := by decide +kernel
    obtain ⟨q,qpr,qd,qmod⟩ := exists_prime_mod3 d data.1
    have n2 : q≠2 := fun eqn => data.2.1 (eqn ▸ qd)
    have nz : q≠257 := fun eqn => data.2.2.2.1 (eqn ▸ qd)
    have qm := root q qpr n2 (by simpa using nz) (qd.trans (data.2.2.2.2.trans sd))
    have q5 := C.unique 3 (by decide) (by decide) (by decide) q qm 5 five (by omega) (by decide)
    exact data.2.2.1 (q5 ▸ qd)
  let : Fact (Nat.Prime 257) := ⟨p257⟩
  let u := a/8
  have au : a=8*u := by dsimp [u]; omega
  have uodd : Odd u := by rw [Nat.odd_iff]; dsimp [u]; omega
  have un : ¬257 ∣ u := fun d => anot (au ▸ d.mul_left 8)
  have h := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1) (by decide) (by decide) (by decide) uodd
  have hv : padicValNat 257 (256+1) = 1 := by norm_num [padicValNat.self]
  rw [Nat.factorization_def _ p257,au,pow_mul]
  simpa only [one_pow,show (2:ℕ)^8 = 256 by decide,hv,padicValNat.eq_zero_of_not_dvd un,add_zero] using h

private theorem double_step {k e : ℕ} (pos : 0<k) (dv : k ∣ e) (miss : e%(2*k)≠k) : 2*k ∣ e := by
  obtain ⟨t,rfl⟩ := dv
  rcases Nat.even_or_odd t with ⟨w,hw⟩ | ⟨w,hw⟩
  · exact ⟨w,by rw [hw]; ring⟩
  · exfalso
    apply miss
    calc
      k*t%(2*k) = ((2*k)*w+k)%(2*k) := by rw [hw]; congr 1; ring
      _ = k%(2*k) := by simp
      _ = k := Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 1000000 in
theorem exponent_1024 {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) {a e : ℕ}
    (balance : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (even : Even e) : 1024 ∣ e := by
  have pr q (h : q∈P) := And.intro (C.prime q h).1 (C.prime q h).2.1
  obtain ⟨_,_,_,_,_,_,root,_⟩ := facts pr (prime_dvd_prime_pow (z:=257) (e:=e) (by decide)) balance
  have excl (p v : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p≠257) (small : p≤131072)
      (out : p ∉ covered) (dvd : p ∣ 1+257^v) : e%(2*v)≠v := by
    intro heq
    have mem := root p pp p2 (by simpa using pz) (dvd.trans (one_add_pow_dvd_of_odd_mul heq))
    exact out (finite_cover C sub p mem small)
  have h2 := excl 1321 2 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := excl 17 4 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h8 := excl 193 8 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h16 := excl 97 16 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h32 := excl 65537 32 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h64 := excl 769 64 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h128 := excl 7681 128 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h256 := excl 25601 256 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h512 := excl 40961 512 (by norm_num1) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have d2 := even_iff_two_dvd.mp even
  have d4 : 4 ∣ e := double_step (k:=2) (by decide) d2 h2
  have d8 : 8 ∣ e := double_step (k:=4) (by decide) d4 h4
  have d16 : 16 ∣ e := double_step (k:=8) (by decide) d8 h8
  have d32 : 32 ∣ e := double_step (k:=16) (by decide) d16 h16
  have d64 : 64 ∣ e := double_step (k:=32) (by decide) d32 h32
  have d128 : 128 ∣ e := double_step (k:=64) (by decide) d64 h64
  have d256 : 256 ∣ e := double_step (k:=128) (by decide) d128 h128
  have d512 : 512 ∣ e := double_step (k:=256) (by decide) d256 h256
  have d1024 : 1024 ∣ e := double_step (k:=512) (by decide) d512 h512
  exact d1024

end PhysicalInputs257

namespace ActualReturns257
open Finset UnitaryLeaves
set_option maxRecDepth 8192

private theorem even_of_class {a : ℕ} (h : a%16=8) : Even a := by rw [Nat.even_iff]; omega

/-- A necessary nonroot 257 donor and the finite cut on every small simple prime,
under the physical 257-family hypotheses. -/
theorem physical {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (large : 256 ≤ padicValNat 2 n) (class8 : padicValNat 2 n % 16 = 8)
    (even : Even (n.factorization 257)) (five : 5 ∣ n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := simple257 n
    Odd (P.filter (fun q => Odd ((q+1).factorization 257))).card ∧
    (∃ p ∈ P, Odd ((p+1).factorization 257) ∧ Even ((p+1).factorization 2) ∧
      1028 ∣ p+1 ∧ ¬p ∣ 2^a+1 ∧ ¬p ∣ 257^e+1 ∧ ∃ q ∈ P, p < q ∧ p ∣ q+1) ∧
    (∀ p ∈ P, p ≤ 131072 → ¬p ∣ 2^a+1 ∧ ¬p ∣ 257^e+1 ∧ ∃ q ∈ P, p < q ∧ p ∣ q+1) := by
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := simple257 n
  have ef := exponent_floor perfect rep even
  have C : Kernel P := actual perfect rep large ef
  have sub : seed ⊆ P := forced_prefix_five perfect rep large even five
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated perfect.2.ne' rep
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perfect.2.ne'⟩
  obtain ⟨_,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q) at bal
  have f := sub (show 5 ∈ seed by decide)
  have v := sub (show 19 ∈ seed by decide)
  have so := PhysicalInputs257.seed_one C bal class8 f
  have div := PhysicalInputs257.exponent_1024 C sub bal even
  have ep : 0<e := lt_of_lt_of_le (by decide : 0<32) ef
  have ae : Even a := even_of_class class8
  have p257 q (h : q∈P) := And.intro (C.prime q h).1 (C.prime q h).2.2
  refine ⟨ShiftParity257.odd_return_count p257 bal so ep even,
    ShiftParity257.exists_nonroot_return C.prime bal f v so ep ae even,?_⟩
  intro p hp small
  obtain ⟨no2,no257⟩ := RootCut257.no_small_root C sub class8 div hp small
  exact ⟨no2,no257,RootCut257.small_larger_supplier C sub bal class8 div hp small⟩

end ActualReturns257

namespace ActualReturns257
open Finset UnitaryLeaves
set_option maxRecDepth 8192

/-- Any sufficiently charged dyadic pool must contain a donor larger than
the complete finite support table. -/
theorem large_in_pool {P X : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) (xP : X ⊆ P)
    {a i j : ℕ} (balance : (2^a+1)*(∏ q ∈ X, (q+1))=2^i*257^j*(∏ q ∈ X,q))
    (seed_one : (2^a+1).factorization 257=1) (lower : 4<j) :
    ∃ q ∈ X, 131072<q ∧ 257 ∣ q+1 := by
  have px q (h : q∈X) := And.intro (C.prime q (xP h)).1 (C.prime q (xP h)).2.2
  have h := ColourCharges257.pool_charge px (by positivity) balance
  rw [seed_one] at h
  exact SmallDonors257.large_donor C sub xP (by omega)

/-- Partitioning a pool's charge leaves exactly its small-donor count and the
contribution from primes above the support-table cutoff. -/
theorem tail_charge {P X : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) (xP : X ⊆ P)
    {a i j : ℕ} (balance : (2^a+1)*(∏ q ∈ X, (q+1))=2^i*257^j*(∏ q ∈ X,q))
    (seed_one : (2^a+1).factorization 257=1) :
    let tail := ∑ q ∈ X.filter (fun q => 131072<q), (q+1).factorization 257
    j ≤ 4+tail ∧ (607 ∈ P → j ≤ 3+tail) := by
  let L := X.filter fun q => q ≤ 131072
  let T := X.filter fun q => 131072 < q
  let f := fun q : ℕ => (q+1).factorization 257
  have lx : L ⊆ X := filter_subset _ _
  have sm (q : ℕ) (hq : q∈L) : q≤131072 := (mem_filter.mp hq).2
  have small := SmallDonors257.small_sum C sub (lx.trans xP) sm
  have cap := SmallDonors257.small_sum_le_three C sub (lx.trans xP) sm
  have px q (h : q∈X) := And.intro (C.prime q (xP h)).1 (C.prime q (xP h)).2.2
  have charge := ColourCharges257.pool_charge px (by positivity) balance
  rw [seed_one] at charge
  have split : (∑ q ∈ L, f q) + (∑ q ∈ T, f q) = ∑ q ∈ X, f q := by
    simpa only [L,T,not_le] using Finset.sum_filter_add_sum_filter_not X (fun q => q ≤ 131072) f
  change j ≤ 4 + (∑ q ∈ T, f q) ∧ _
  change (∑ q ∈ L, f q) ≤ 3 at cap
  change 1 + (∑ q ∈ X, f q) = j at charge
  constructor
  · omega
  · intro p607
    have out := SmallDonors257.excluded_in_607 C p607
    have incl : L ∩ ({4111,16447,19531} : Finset ℕ) ⊆ ({4111,16447} : Finset ℕ) := by
      intro q hq
      obtain ⟨ql,qr⟩ := mem_inter.mp hq
      simp only [mem_insert,mem_singleton] at qr ⊢
      rcases qr with a|b|c
      · exact Or.inl a
      · exact Or.inr b
      · exact False.elim (out (c ▸ xP (lx ql)))
    have k := card_le_card incl
    rw [show ({4111,16447} : Finset ℕ).card=2 by decide, ← small] at k
    change (∑ q ∈ L, f q) ≤ 2 at k
    change j ≤ 3 + (∑ q ∈ T, f q)
    omega

private theorem tail_bounds {j t : ℕ} (lower : 44≤j) (cap : j≤4+t) : 40≤t := by omega
private theorem tail607_bounds {j t : ℕ} (lower : 186≤j) (cap : j≤3+t) : 183≤t := by omega
private theorem tail3967_bounds {j t : ℕ} (lower : 391≤j) (cap : j≤3+t) : 388≤t := by omega

/-- The large donor occurs in the dyadic source block of the physical
partition, whose two clearing equations are included in the conclusion. -/
theorem dyadic_pool_donor {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (large : 256 ≤ padicValNat 2 n) (class8 : padicValNat 2 n % 16=8)
    (even : Even (n.factorization 257)) (five : 5 ∣ n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := simple257 n
    ∃ X ⊆ P, ∃ j, 44 ≤ j ∧ j ≤ e ∧
      (2^a+1)*(∏ q ∈ X, (q+1))=2^(a-(257^j).log2)*257^j*(∏ q ∈ X,q) ∧
      (257^e+1)*(∏ q ∈ P \ X, (q+1))=2^((257^j).log2+1)*257^(e-j)*(∏ q ∈ P \ X,q) ∧
      (∃ q ∈ X, 131072<q ∧ 257 ∣ q+1) ∧
      let tail := ∑ q ∈ X.filter (fun q => 131072<q), (q+1).factorization 257
      40≤tail ∧ (607∈P → 183≤tail ∧ (3967∈P → 388≤tail)) := by
  let P := simple257 n
  obtain ⟨X,j,xP,j44,je,_,bx,by',b607,_⟩ := Tree257.source_profile perfect rep large even five
  have sub : seed ⊆ P := forced_prefix_five perfect rep large even five
  have C : Kernel P := actual perfect rep large (exponent_floor perfect rep even)
  obtain ⟨hz,hs⟩ := simple_of_unique_repeated perfect.2.ne' rep
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perfect.2.ne'⟩
  obtain ⟨_,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  have val := PhysicalInputs257.seed_one C bal class8 (sub (show 5 ∈ seed by decide))
  obtain ⟨cap,better⟩ := tail_charge C sub xP bx val
  refine ⟨X,xP,j,j44,je,bx,by',large_in_pool C sub xP bx val ((by decide : 4<44).trans_le j44),
    tail_bounds j44 cap,?_⟩
  intro p607
  obtain ⟨lb,_,more⟩ := b607 p607
  exact ⟨tail607_bounds lb (better p607),fun p3967 => tail3967_bounds (more p3967) (better p607)⟩

end ActualReturns257

#print axioms ShiftParity257.shift_parity
#print axioms ColourCharges257.colour_parities
#print axioms SmallDonors257.small_sum
#print axioms ActualReturns257.physical
#print axioms ActualReturns257.dyadic_pool_donor

/- The 607 split below uses the same public 131072 cover of @physbuzz and @jaredwilder’s refined terminal estimates. Each surviving prime pair is proved exclusive. -/
namespace Tree257Second
open Finset UnitaryLeaves

private theorem cut_fixed {P G I X H F : Finset ℕ} (C : Kernel P)
    (gp : ∀ c ∈ G, c.Prime ∧ c≠2 ∧ c≠257) (sI : I ⊆ P) (iG : I ⊆ G) (sX : ∀ x ∈ X, x ∉ P)
    (small : ∀ q ∈ P, q ∉ G → 131072 ≤ q)
    (modulo : ∀ q ∈ P, q ∉ G → q%3=1 ∧ q%5≠4 ∧ q%7≠6)
    (L : ℕ → ℕ) (Lp : ∀ c ∈ G, 2 ≤ L c)
    (anchor : ∀ q ∈ P, q ∉ G → ∀ c ∈ G, c ∣ q+1 → L c ≤ q) (sF : F ⊆ G)
    (hc : ∀ p ∈ G, p∉H → p∈X ∨ ∃ c ∈ G, ∃ r ∈ I, p≠r ∧ c∣p+1 ∧ c∣r+1)
    (fc : ∀ c ∈ H, c∉F → ∃ r ∈ I, c ∣ r+1)
    (check : (1+(1:ℚ)/2^256)^2 * (wt H *
        ((∏ c ∈ F, ((L c:ℚ)+1)/(L c-1)) *
        ((∏ q ∈ EventTail.candidates.filter (fun q => 131072≤q), ((q:ℚ)+1)/(q-1)) *
        ((2*2^40:ℚ)/(2*2^40-49))))) < 2) : False := by
  have toH (q : ℕ) (hq : q∈P) (hg : q∈G) : q∈H := by
    by_contra hn
    rcases hc q hg hn with hX | ⟨c,hc',r,hr,ne,d1,d2⟩
    · exact sX q hX hq
    · obtain ⟨pr,ne2,ne257⟩ := gp c hc'
      exact ne (C.unique c pr ne2 ne257 q hq r (sI hr) d1 d2)
  have free (q : ℕ) (hq : q∈P) (hn : q∉G) (c : ℕ) (hp : c∈P) (hg : c∈G) (hd : c∣q+1) : c∈F := by
    by_contra hf
    obtain ⟨r,hr,rd⟩ := fc c (toH c hp hg) hf
    obtain ⟨pr,h2,hz⟩ := gp c hg
    have eq := C.unique c pr h2 hz q hq r (sI hr) hd rd
    exact hn (eq ▸ iG hr)
  have ht := EventTail.frontier_refined P G F 131072 L
    (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩) C.closure C.unique small free (by decide)
    (fun c h => Lp c (sF h)) (fun q h hn c hc => anchor q h hn c (sF hc))
    (fun q h hn => (modulo q h hn).1) (fun q h hn => (modulo q h hn).2.1)
    (fun q h hn => (modulo q h hn).2.2) (fun q h => (C.prime q h).2.2)
  have inside : P.filter (fun q => q∈G) ⊆ H := by
    intro q h
    exact toH q (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  have hh := mul_le_mul (wt_mono inside) ht
    (Finset.prod_nonneg (fun _ _ => by positivity)) (Finset.prod_nonneg (fun _ _ => by positivity))
  have heq := Finset.prod_filter_mul_prod_filter_not P (fun q => q∈G) (fun q => 1+1/(q:ℚ))
  change wt (P.filter (fun q => q∈G)) * _ = wt P at heq
  rw [heq] at hh
  exact (not_lt_of_ge (C.lower.trans (mul_le_mul_of_nonneg_left hh (by positivity)))) check

private lemma anchor_witnesses {P G B R : Finset ℕ} (C : Kernel P) (hB : B ⊆ P) (BG : B ⊆ G)
    (small : ∀ q ∈ P, q ∉ G → 131072 ≤ q)
    (bad : ∀ r ∈ R, r.Prime ∧ r≠2 ∧ r≠257 ∧ r<131072 ∧ (r∉G ∨ ∃ p ∈ B, r ∣ p+1))
    {q c l b : ℕ} (hq : q∈P) (hn : q∉G) (hd : c∣q+1)
    (m : q%3=1 ∧ q%5≠4 ∧ q%7≠6) (hl : l<c*b)
    (cert : ∀ i : Fin (b/32+1), ∀ j : Fin 32, let k:=32*i.val+j.val
      let x:=c*k-1
      131072≤x → x<l → x%3=1 → x%5≠4 → x%7≠6 →
        UnitaryLeaves.composites x=true ∨ ∃ r ∈ R, r ∣ k) : l≤q := by
  by_contra! ht
  obtain ⟨k,hk⟩ := hd
  have hkb : k<b := by
    by_contra! hn'
    have := Nat.mul_le_mul_left c hn'
    omega
  have hi : k/32<b/32+1 := by omega
  have hs := cert ⟨k/32,hi⟩ ⟨k%32,Nat.mod_lt _ (by decide)⟩
  dsimp only at hs
  rw [show 32*(k/32)+k%32=k by omega, show c*k-1=q by omega] at hs
  rcases hs (small q hq hn) ht m.1 m.2.1 m.2.2 with hc | ⟨r,hr,hrd⟩
  · exact UnitaryLeaves.false_of_composite (C.prime q hq).1 hc
  obtain ⟨pr,h2,hz,lo,habs | ⟨p,hp,hdp⟩⟩ := bad r hr
  · have rp := C.closure r pr h2 hz q hq (show r ∣ q+1 by rw [hk];exact hrd.mul_left c)
    have := small r rp habs
    omega
  · have eq := C.unique r pr h2 hz q hq p (hB hp)
      (show r ∣ q+1 by rw [hk];exact hrd.mul_left c) hdp
    exact hn (eq ▸ BG hp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem second_3967 {P : Finset ℕ} (C : Kernel P) (hseed : seed ⊆ P)
    (h607 : 607 ∈ P) (h3967 : 3967 ∈ P) (n4111 : 4111 ∉ P) :
    (7933 ∈ P ∨ 8191 ∈ P) ∧ ¬(7933 ∈ P ∧ 8191 ∈ P) := by
  classical
  let B := insert 3967 (insert 607 seed)
  have hB : B ⊆ P := Finset.insert_subset h3967 (Finset.insert_subset h607 hseed)
  constructor
  swap
  · rintro ⟨hx,hy⟩
    exact incompatible C (Finset.insert_subset hx (Finset.insert_subset hy hB)) (by decide +kernel)
  by_contra no
  have n7933 : 7933 ∉ P := fun h => no (Or.inl h)
  have n8191 : 8191 ∉ P := fun h => no (Or.inr h)
  let G : Finset ℕ := {3,5,7,19,31,223,607,3967,16447,19423,126943,131071}
  let O : Finset ℕ := {16447,19423,126943,131071}
  let L : ℕ → ℕ := fun c => if c=3967 then 257854 else if c=16447 then 1069054 else if c=19423 then 155383 else if c=126943 then 1015543 else if c=131071 then 4194271 else 131072
  have hcover := finite_cover C hseed
  have absent (r : ℕ) (hh : 2 ≤ wt (insert r B)) : r ∉ P :=
    fun hr => incompatible C (Finset.insert_subset hr hB) hh
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P) (q : ℕ)
      (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have owned (c r q : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hr : r∈B)
      (hd1 : c ∣ r+1) (hd2 : c ∣ q+1) (hne : q≠r) : q ∉ P :=
    fun hq => hne (C.unique c hc ht hm q hq r (hB hr) hd2 hd1)
  have n991 := absent 991 (by decide +kernel)
  have n1213 := absent 1213 (by decide +kernel)
  have n1783 := absent 1783 (by decide +kernel)
  have n7927 := non 991 (by norm_num) (by decide) (by decide) n991 7927 (by decide)
  have n8221 := non 4111 (by norm_num) (by decide) (by decide) n4111 8221 (by decide)
  have n16381 := non 8191 (by norm_num) (by decide) (by decide) n8191 16381 (by decide)
  have n19531 := owned 19 607 19531 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n32887 := non 4111 (by norm_num) (by decide) (by decide) n4111 32887 (by decide)
  have n37633 := owned 31 3967 37633 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n37657 := non 991 (by norm_num) (by decide) (by decide) n991 37657 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 := non 991 (by norm_num) (by decide) (by decide) n991 61441 (by decide)
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n63487 := owned 31 3967 63487 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n75391 := owned 19 607 75391 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n991 hq
    · exact n1213 hq
    · exact n1783 hq
    · exact hout (by decide)
    · exact n4111 hq
    · exact n7927 hq
    · exact n7933 hq
    · exact n8191 hq
    · exact n8221 hq
    · exact n16381 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n19531 hq
    · exact n32887 hq
    · exact n37633 hq
    · exact n37657 hq
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact n63487 hq
    · exact n75391 hq
    · exact hout (by decide)
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  let witnesses : Finset ℕ := {13,31}
  have hbad : ∀ r ∈ witnesses, r.Prime ∧ r≠2 ∧ r≠257 ∧ r<131072 ∧ (r∉G ∨ ∃ p ∈ B, r ∣ p+1) := by decide +kernel
  have hBG : B ⊆ G := by decide
  have ha (q : ℕ) (hq : q∈P) (hn : q∉G) (c : ℕ) (hc : c∈G) (hd : c∣q+1) : L c ≤ q := by
    have hf := hsmall q hq hn
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
  have hgpr : ∀ c ∈ G, c.Prime ∧ c≠2 ∧ c≠257 := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hlp : ∀ c ∈ G, 2 ≤ L c := by decide
  by_cases flag19423 : 19423 ∈ P
  · exact cut_fixed (I:=(insert 19423 B)) (X:=(∅:Finset ℕ)) (H:=({3,5,7,19,31,223,607,3967,16447,19423,126943,131071}:Finset ℕ)) (F:=({223,3967,16447,19423,126943,131071}:Finset ℕ))
      C hgpr (Finset.insert_subset flag19423 hB) (by decide) (by simp) hsmall hmod L hlp ha
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact cut_fixed (I:=B) (X:=({19423}:Finset ℕ)) (H:=({3,5,7,19,31,223,607,3967,16447,126943,131071}:Finset ℕ)) (F:=({223,607,3967,16447,126943,131071}:Finset ℕ))
      C hgpr hB (by decide) (by simpa using flag19423) hsmall hmod L hlp ha
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem second_4111 {P : Finset ℕ} (C : Kernel P) (hseed : seed ⊆ P)
    (h607 : 607 ∈ P) (h4111 : 4111 ∈ P) (n3967 : 3967 ∉ P) :
    (8221 ∈ P ∨ 8191 ∈ P) ∧ ¬(8221 ∈ P ∧ 8191 ∈ P) := by
  classical
  let B := insert 4111 (insert 607 seed)
  have hB : B ⊆ P := Finset.insert_subset h4111 (Finset.insert_subset h607 hseed)
  constructor
  swap
  · rintro ⟨hx,hy⟩
    exact incompatible C (Finset.insert_subset hx (Finset.insert_subset hy hB)) (by decide +kernel)
  by_contra no
  have n8221 : 8221 ∉ P := fun h => no (Or.inl h)
  have n8191 : 8191 ∉ P := fun h => no (Or.inr h)
  let G : Finset ℕ := {3,5,7,19,31,223,607,4111,16447,19423,32887,37633,63487,131071}
  let O : Finset ℕ := {16447,19423,32887,37633,63487,131071}
  let L : ℕ → ℕ := fun c => if c=223 then 334499 else if c=4111 then 267214 else if c=16447 then 1019713 else if c=19423 then 155383 else if c=32887 then 2137654 else if c=37633 then 2446144 else if c=63487 then 2031583 else if c=131071 then 4194271 else 131072
  have hcover := finite_cover C hseed
  have absent (r : ℕ) (hh : 2 ≤ wt (insert r B)) : r ∉ P :=
    fun hr => incompatible C (Finset.insert_subset hr hB) hh
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P) (q : ℕ)
      (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have owned (c r q : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hr : r∈B)
      (hd1 : c ∣ r+1) (hd2 : c ∣ q+1) (hne : q≠r) : q ∉ P :=
    fun hq => hne (C.unique c hc ht hm q hq r (hB hr) hd2 hd1)
  have n991 := absent 991 (by decide +kernel)
  have n1213 := absent 1213 (by decide +kernel)
  have n1783 := absent 1783 (by decide +kernel)
  have n7927 := non 991 (by norm_num) (by decide) (by decide) n991 7927 (by decide)
  have n7933 := non 3967 (by norm_num) (by decide) (by decide) n3967 7933 (by decide)
  have n16381 := non 8191 (by norm_num) (by decide) (by decide) n8191 16381 (by decide)
  have n19531 := owned 19 607 19531 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n37657 := non 991 (by norm_num) (by decide) (by decide) n991 37657 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 := non 991 (by norm_num) (by decide) (by decide) n991 61441 (by decide)
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n75391 := owned 19 607 75391 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n126943 := non 3967 (by norm_num) (by decide) (by decide) n3967 126943 (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n991 hq
    · exact n1213 hq
    · exact n1783 hq
    · exact n3967 hq
    · exact hout (by decide)
    · exact n7927 hq
    · exact n7933 hq
    · exact n8191 hq
    · exact n8221 hq
    · exact n16381 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n19531 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n37657 hq
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact hout (by decide)
    · exact n75391 hq
    · exact n126943 hq
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  let witnesses : Finset ℕ := {11,13,17,19,23,37,41,43,53,103,151,157,163,179,191,197,251,269,307,311,313,337,347,349,359,373,379,433,457,487,499,613,643,709}
  have hbad : ∀ r ∈ witnesses, r.Prime ∧ r≠2 ∧ r≠257 ∧ r<131072 ∧ (r∉G ∨ ∃ p ∈ B, r ∣ p+1) := by decide +kernel
  have hBG : B ⊆ G := by decide
  have ha (q : ℕ) (hq : q∈P) (hn : q∉G) (c : ℕ) (hc : c∈G) (hd : c∣q+1) : L c ≤ q := by
    have hf := hsmall q hq hn
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact hf
    · exact anchor_witnesses (b:=1500) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact hf
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
    · exact anchor_witnesses (b:=65) C hB hBG hsmall hbad hq hn hd (hmod q hq hn) (by decide) (by decide +kernel)
  have hgpr : ∀ c ∈ G, c.Prime ∧ c≠2 ∧ c≠257 := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hlp : ∀ c ∈ G, 2 ≤ L c := by decide
  by_cases flag19423 : 19423 ∈ P
  · by_cases flag32887 : 32887 ∈ P
    · by_cases flag63487 : 63487 ∈ P
      · exact cut_fixed (I:=(insert 63487 (insert 32887 (insert 19423 B)))) (X:=(∅:Finset ℕ)) (H:=({3,5,7,19,31,223,607,4111,16447,19423,32887,63487,131071}:Finset ℕ)) (F:=({223,16447,19423,32887,63487,131071}:Finset ℕ))
          C hgpr (Finset.insert_subset flag63487 (Finset.insert_subset flag32887 (Finset.insert_subset flag19423 hB))) (by decide) (by simp) hsmall hmod L hlp ha
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      · exact cut_fixed (I:=(insert 32887 (insert 19423 B))) (X:=({63487}:Finset ℕ)) (H:=({3,5,7,19,31,223,607,4111,16447,19423,32887,131071}:Finset ℕ)) (F:=({31,223,16447,19423,32887,131071}:Finset ℕ))
          C hgpr (Finset.insert_subset flag32887 (Finset.insert_subset flag19423 hB)) (by decide) (by simpa using flag63487) hsmall hmod L hlp ha
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact cut_fixed (I:=(insert 19423 B)) (X:=({32887}:Finset ℕ)) (H:=({3,5,7,19,31,223,607,4111,16447,19423,63487,131071}:Finset ℕ)) (F:=({31,223,4111,16447,19423,63487,131071}:Finset ℕ))
        C hgpr (Finset.insert_subset flag19423 hB) (by decide) (by simpa using flag32887) hsmall hmod L hlp ha
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · by_cases flag32887 : 32887 ∈ P
    · exact cut_fixed (I:=(insert 32887 B)) (X:=({19423}:Finset ℕ)) (H:=({3,5,7,19,31,223,607,4111,16447,32887,37633,63487,131071}:Finset ℕ)) (F:=({31,223,607,16447,32887,37633,63487,131071}:Finset ℕ))
        C hgpr (Finset.insert_subset flag32887 hB) (by decide) (by simpa using flag19423) hsmall hmod L hlp ha
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact cut_fixed (I:=B) (X:=({19423,32887}:Finset ℕ)) (H:=({3,5,7,19,31,223,607,4111,16447,37633,63487,131071}:Finset ℕ)) (F:=({31,223,607,4111,16447,37633,63487,131071}:Finset ℕ))
        C hgpr hB (by decide) (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption) hsmall hmod L hlp ha
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Tree257Second


namespace Tree257Branch607
open Finset UnitaryLeaves

theorem four_families {P : Finset ℕ} (C : Kernel P) (hs : seed ⊆ P) (h607 : 607∈P) :
    (3967∈P ∧ 4111∉P ∧ ((7933∈P ∧ 8191∉P) ∨ (8191∈P ∧ 7933∉P))) ∨
    (4111∈P ∧ 3967∉P ∧ ((8221∈P ∧ 8191∉P) ∨ (8191∈P ∧ 8221∉P))) := by
  obtain ⟨first,hi⟩ := split_607 C hs h607
  rcases first with h3967 | h4111
  · have no : 4111∉P := fun h => hi ⟨h3967,h⟩
    obtain ⟨second,ne⟩ := Tree257Second.second_3967 C hs h607 h3967 no
    refine Or.inl ⟨h3967,no,?_⟩
    exact second.elim (fun h => Or.inl ⟨h,fun k => ne ⟨h,k⟩⟩)
      (fun h => Or.inr ⟨h,fun k => ne ⟨k,h⟩⟩)
  · have no : 3967∉P := fun h => hi ⟨h,h4111⟩
    obtain ⟨second,ne⟩ := Tree257Second.second_4111 C hs h607 h4111 no
    refine Or.inr ⟨h4111,no,?_⟩
    exact second.elim (fun h => Or.inl ⟨h,fun k => ne ⟨h,k⟩⟩)
      (fun h => Or.inr ⟨h,fun k => ne ⟨k,h⟩⟩)

theorem actual_four_families {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : Even (n.factorization 257))
    (hs : seed ⊆ simple257 n) (h607 : 607 ∣ n) :
    (3967∣n ∧ ¬4111∣n ∧ ((7933∣n ∧ ¬8191∣n) ∨ (8191∣n ∧ ¬7933∣n))) ∨
    (4111∣n ∧ ¬3967∣n ∧ ((8221∣n ∧ ¬8191∣n) ∨ (8191∣n ∧ ¬8221∣n))) := by
  have div_iff (p : ℕ) (hp : p.Prime) (h2 : p≠2) (h257 : p≠257) : p∈simple257 n ↔ p ∣ n := by
    constructor
    · intro h
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
        Nat.mem_primeFactors.mpr ⟨hp,h,perf.2.ne'⟩⟩,by simpa using h257⟩
  have h := four_families (actual perf rep ha (exponent_floor perf rep he)) hs
    ((div_iff 607 (by norm_num) (by decide) (by decide)).mpr h607)
  simpa only [div_iff 3967 (by norm_num) (by decide) (by decide),
    div_iff 4111 (by norm_num) (by decide) (by decide),
    div_iff 7933 (by norm_num) (by decide) (by decide),
    div_iff 8191 (by norm_num) (by decide) (by decide),
    div_iff 8221 (by norm_num) (by decide) (by decide)] using h

end Tree257Branch607
#print axioms Tree257Branch607.actual_four_families
