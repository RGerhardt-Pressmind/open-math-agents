import ElevenNormalizedExponent

/-!
# Cyclotomic orders and successor constraints in the 3¹¹ balance

The normalized exponent bound from `ElevenNormalizedExponent` forces every prime
factor of `2^a+1` other than 257 to be at least 11489. Thus each smaller prime in
the residual support has a unique successor supplying it. The intervening results
also count the order classes indexed by the divisors of `a/8`, and give the five
possible 3-adic classes of a supplier of 23 in the branch containing 5, 19 and 23.

The count and successor statements refine the normalized balance of @npnelson
in https://github.com/lefttosolve2/open-math-agents/pull/41536 and can be used
in the upper-bound search described by @kaleidoKurt in project note #217788.
-/

namespace Seed257

/-- Fermat descends a common prime divisor from the index to the smaller power.
Mathlib's additive lifting-the-exponent theorem then gives a repeated factor. -/
theorem coprime_index_of_squarefree {a : ℕ} (ha : 0 < a) (hs : Squarefree (2^a+1)) :
    a.Coprime (2^a+1) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hps
  have p2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hps)
  have odd := hp.odd_of_ne_two p2
  obtain ⟨u, hu⟩ := hpa
  have idx : a = u*p := hu.trans (Nat.mul_comm p u)
  have : Fact p.Prime := ⟨hp⟩
  have descend : p ∣ 2^u+1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hps
    rw [idx, pow_mul] at hz
    push_cast at hz
    rw [ZMod.pow_card] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hz
  have no : ¬p ∣ 2^u := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp descend)
  have lift := Nat.emultiplicity_pow_add_pow hp odd descend no odd
  rw [one_pow, ← pow_mul, ← idx] at lift
  have h1 : 1 ≤ emultiplicity p (2^u+1) := by
    simpa using (le_emultiplicity_of_pow_dvd (k := 1) (by simpa using descend))
  have h2 : 1 ≤ emultiplicity p p := by
    simpa using (le_emultiplicity_of_pow_dvd (a := p) (b := p) (k := 1) (by simp))
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  rw [← sq]
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [lift]
  exact add_le_add h1 h2

open Polynomial

/-- A prime dividing the indicated integral cyclotomic value divides the seed
and has precisely the indicated order. -/
theorem order_of_cyclotomic_factor {a d p : ℕ} (ha : a%16 = 8)
    (hs : Squarefree (2^a+1)) (hd : d ∣ a/8) (hp : p.Prime)
    (hf : p ∣ ((cyclotomic (16*d) ℤ).eval 2).natAbs) :
    p ∣ 2^a+1 ∧ orderOf (2 : ZMod p) = 16*d ∧ 16*d ∣ p-1 := by
  have apos : 0 < a := by omega
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := hd
  have idx : a = (8*d)*u := by
    rw [Nat.mul_assoc, ← hu]
    omega
  have uodd : Odd u := by
    apply (Nat.odd_mul.mp (show Odd (d*u) by rw [← hu, Nat.odd_iff]; omega)).2
  have basepos : 0 < 8*d := by positivity
  have half : 8*d ∈ (16*d).properDivisors := by
    apply Nat.mem_properDivisors.mpr
    exact ⟨⟨2, by omega⟩, by omega⟩
  have pair := Polynomial.eval_dvd (x := (2:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ half)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at pair
  have diff : (2:ℤ)^(16*d)-1 = (2^(8*d)-1)*(2^(8*d)+1) := by
    rw [show 16*d = (8*d)*2 by omega, pow_mul]
    ring
  rw [diff] at pair
  have nz : (2:ℤ)^(8*d)-1 ≠ 0 := by
    have := one_lt_pow₀ (by decide : (1:ℤ)<2) basepos.ne'
    omega
  have factor := (mul_dvd_mul_iff_left nz).mp pair
  have hpz : (p:ℤ) ∣ (cyclotomic (16*d) ℤ).eval 2 :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hf)
  have hsmall : p ∣ 2^(8*d)+1 := by exact_mod_cast hpz.trans factor
  have hseed : p ∣ 2^a+1 := by
    rw [idx, pow_mul]
    exact hsmall.trans (by simpa only [one_pow] using uodd.nat_add_dvd_pow_add_pow (2^(8*d)) 1)
  have p2 : ¬p ∣ 2 := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hseed)
  have pa : ¬p ∣ a :=
    (hp.coprime_iff_not_dvd.mp ((coprime_index_of_squarefree apos hs).symm.coprime_dvd_left hseed))
  have pidx : ¬p ∣ 16*d := by
    intro h
    have dbl : 16*d ∣ 2*a := ⟨u,by rw [idx]; ring⟩
    exact (hp.dvd_mul.mp (h.trans dbl)).elim p2 pa
  have : NeZero ((16*d : ℕ) : ZMod p) := NeZero.of_not_dvd (ZMod p) pidx
  have root : IsRoot (cyclotomic (16*d) (ZMod p)) (2 : ZMod p) := by
    rw [IsRoot.def, ← map_cyclotomic_int, eval_map]
    have map2 : (2 : ZMod p) = (Int.castRingHom (ZMod p)) (2:ℤ) := by norm_num
    rw [map2, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpz
  have ord := (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm
  refine ⟨hseed,ord,?_⟩
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one (by
    simpa using (mt ((ZMod.natCast_eq_zero_iff 2 p).mp) p2))

/-- Every divisor of the odd index produces a prime in its own order class. -/
theorem exists_seed_prime_of_order {a d : ℕ} (ha : a%16 = 8)
    (hs : Squarefree (2^a+1)) (hd : d ∣ a/8) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^a+1 ∧ orderOf (2 : ZMod p) = 16*d ∧ 16*d ∣ p-1 := by
  have pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have gt := Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := 16*d) (q := 2)
    (by omega) (by decide)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat] at gt
  obtain ⟨p,hp,hf⟩ := Nat.exists_prime_and_dvd gt.ne'
  exact ⟨p,hp,order_of_cyclotomic_factor ha hs hd hp hf⟩

/-- Distinct divisors give distinct prime factors because their orders differ. -/
theorem divisor_count_le_seed_prime_count {a : ℕ} (ha : a%16 = 8)
    (hs : Squarefree (2^a+1)) :
    (a/8).divisors.card ≤ (2^a+1).primeFactors.card := by
  classical
  have pick (d : (a/8).divisors) :
      ∃ p : (2^a+1).primeFactors, orderOf (2 : ZMod p.val) = 16*d.val := by
    obtain ⟨p,hp,hseed,ord,_⟩ :=
      exists_seed_prime_of_order ha hs (Nat.mem_divisors.mp d.property).1
    exact ⟨⟨p,Nat.mem_primeFactors.mpr ⟨hp,hseed,by positivity⟩⟩,ord⟩
  choose f ord using pick
  apply Finset.card_le_card_of_injective (f := f)
  intro x y h
  apply Subtype.ext
  have hx := ord x
  rw [h,ord y] at hx
  omega

end Seed257

namespace Seed257

/-- Every prime factor of the seed has order sixteen times a divisor of the odd
part of the index. The supplementary law for two doubles the congruence. -/
theorem class_of_seed_prime {a q : ℕ} (ha : a%16=8) (hq : q.Prime) (hs : q∣2^a+1) :
    ∃ d, d ∣ a/8 ∧ orderOf (2 : ZMod q) = 16*d ∧ 32*d ∣ q-1 ∧
      (d=1 → q=257) := by
  have apos : 0 < a := by omega
  have nd : ¬q ∣ 2 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hs)
  have : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have nondiv : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    have he := (orderOf_dvd_iff_pow_eq_one.mp h).symm.trans neg
    apply nz
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) he
         _ = 0 := by ring
  have dbl : orderOf (2:ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 a, pow_mul, neg]
    norm_num
  obtain ⟨k,hk⟩ := dbl
  have kpos : 0 < k := by
    by_contra! z
    have zk : k=0 := by omega
    simp [zk] at hk
    omega
  have kodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    have ke : k = 2*(k/2) := by omega
    apply nondiv
    refine ⟨k/2,?_⟩
    have heq : 2*a = 2*(orderOf (2:ZMod q)*(k/2)) := by
      calc 2*a = orderOf (2:ZMod q)*k := hk
           _ = orderOf (2:ZMod q)*(2*(k/2)) := congrArg (_*·) ke
           _ = _ := by ring
    omega
  have cop : k.Coprime 16 := by
    exact kodd.coprime_two_right.pow_right 4
  have decomp : 2*a = 16*(a/8) := by omega
  have kd : k ∣ a/8 := cop.dvd_of_dvd_mul_left (by
    rw [← decomp,hk]
    exact dvd_mul_left _ _)
  obtain ⟨d,dt⟩ := kd
  have ddiv : d ∣ a/8 := ⟨k,dt.trans (Nat.mul_comm _ _)⟩
  have ord : orderOf (2:ZMod q) = 16*d := by
    apply Nat.eq_of_mul_eq_mul_right kpos
    calc orderOf (2:ZMod q)*k = 2*a := hk.symm
         _ = 16*(a/8) := decomp
         _ = (16*d)*k := by rw [dt]; ring
  have gdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at gdvd
  have qpos := hq.pos
  have mod16 : q%16=1 := by
    have dvd16 : 16 ∣ q-1 := (dvd_mul_right _ _).trans gdvd
    omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (fun e => nd (e ▸ dvd_rfl))).mpr
    (Or.inl (by omega : q%8=1))
  have bnz : b ≠ 0 := by rintro rfl; simp at hb; exact nz hb
  have bf := ZMod.pow_card_sub_one_eq_one bnz
  have half : 2*((q-1)/2) = q-1 := by omega
  have hdbl : orderOf (2:ZMod q) ∣ (q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb, ← sq, ← pow_mul, half]
    exact bf
  rw [ord] at hdbl
  refine ⟨d,ddiv,ord,?_,?_⟩
  · obtain ⟨w,hw⟩ := hdbl
    exact ⟨w,by calc q-1 = 2*((q-1)/2) := half.symm
                     _ = 32*d*w := by rw [hw]; ring⟩
  · rintro rfl
    simp only [mul_one] at ord
    have hred := pow_mod_orderOf (2:ZMod q) a
    rw [ord,ha,neg] at hred
    have h257 : q ∣ 257 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc ((257 : ℕ):ZMod q) = 2^8+1 := by norm_num
           _ = -1+1 := congrArg (·+1) hred
           _ = 0 := by ring
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp h257).resolve_left hq.ne_one

/-- A lower bound for the prime divisors of the odd index transfers to every
seed prime except the Fermat prime 257. -/
theorem root_floor {a q : ℕ} (ha : a%16=8)
    (hr : ∀ p, p.Prime → p ∣ a/8 → 137 ≤ p) (hq : q.Prime) (hs : q∣2^a+1) :
    q=257 ∨ (4385 ≤ q ∧ q%32=1 ∧
      ∃ d, d ∣ a/8 ∧ 137 ≤ d ∧ orderOf (2 : ZMod q)=16*d ∧ 32*d ∣ q-1) := by
  obtain ⟨d,hd,ord,cong,one⟩ := class_of_seed_prime ha hq hs
  by_cases h : d=1
  · exact Or.inl (one h)
  have dz : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have dmin := Nat.minFac_prime h
  have dbound := (hr _ dmin ((Nat.minFac_dvd d).trans hd)).trans (Nat.minFac_le dz)
  have qpos := hq.two_le
  have qbound := Nat.le_of_dvd (show 0<q-1 by omega) cong
  have qq : 32 ∣ q-1 := (dvd_mul_right _ _).trans cong
  exact Or.inr ⟨by omega,by omega,d,hd,dbound,ord,cong⟩

end Seed257

/- Further lower bound for a nonexceptional prime of the dyadic seed. -/
namespace ElevenIndex
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

/-- A short final sieve for a possible order 16d rules out all seeds below 11489
apart from the compulsory prime 257. -/
theorem seed_prime_cut {a q : ℕ} {R : Finset ℕ} (g : Graph R a) (residue : a%16=8)
    (rough : ∀ p : ℕ, p.Prime → p∣a/8 → 137≤p) (prime : q.Prime) (seed : q∣2^a+1) :
    q=257 ∨ 11489≤q := by
  rcases Seed257.root_floor residue rough prime seed with eq|⟨_,_,d,hd,large,ord,cong⟩
  · exact Or.inl eq
  right
  by_contra! small
  let p := d.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣d := Nat.minFac_dvd _
  have pa : p∣a/8 := pd.trans hd
  have lower := rough p pp pa
  have pq : 32*p∣q-1 := (Nat.mul_dvd_mul_left 32 pd).trans cong
  obtain ⟨m,hm⟩ := pq
  have qpos := prime.two_le
  have dz : 0<d := by omega
  have dl := Nat.le_of_dvd (show 0<q-1 by omega) cong
  have pl := Nat.le_of_dvd dz pd
  have pm : p<359 := by omega
  have mm : m<3 := by
    by_contra! hm3
    have weight := Nat.mul_le_mul (Nat.mul_le_mul_left 32 lower) hm3
    omega
  have eq : q = 32*p*m+1 := by omega
  let W : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]
  let composite := fun n : ℕ => W.any (fun r => decide (1<r ∧ r<n ∧ r∣n))
  have safe {n : ℕ} (hn : n.Prime) : composite n = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨r,_,hw⟩ := List.any_eq_true.mp hh
    obtain ⟨h1,hlt,hd⟩ := of_decide_eq_true hw
    rcases (Nat.dvd_prime hn).mp hd with h|h <;> omega
  have candidates : ((List.range 222).all (fun i => ([1,2]:List ℕ).all (fun y =>
      let x := 137+i
      let z := 32*x*y+1
      decide (11489≤z ∨ x=163 ∨ x=191 ∨ x=233 ∨ x=239 ∨
        (x=269 ∧ y=1) ∨ (x=293 ∧ y=1)) || composite x || composite z))) = true := by decide +kernel
  have posm : m≠0 := by rintro rfl; simp at hm; omega
  have members : m ∈ ([1,2]:List ℕ) := by simp; omega
  have row := List.all_eq_true.mp candidates (p-137) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row m members
  dsimp only at cell
  rw [show 137+(p-137)=p by omega, ←eq, safe pp, safe prime] at cell
  simp only [Bool.or_false] at cell
  have cand := (of_decide_eq_true cell).resolve_left (by omega)
  change p=163 ∨ p=191 ∨ p=233 ∨ p=239 ∨ (p=269 ∧ m=1) ∨ (p=293 ∧ m=1) at cand
  rcases cand with h|h|h|h|⟨h,one⟩|⟨h,one⟩
  · exact finite_sieve g residue 163 (by decide) (h ▸ pa)
  · exact finite_sieve g residue 191 (by decide) (h ▸ pa)
  · exact finite_sieve g residue 233 (by decide) (h ▸ pa)
  · exact finite_sieve g residue 239 (by decide) (h ▸ pa)
  · rw [h,one] at eq
    norm_num at eq
    have dv : d=269 := by omega
    subst q
    rw [dv] at ord
    have power : (2 : ZMod 8609)^(8*269)=1 := by decide +kernel
    simpa only [ord, Nat.reduceMul, Nat.reduceDvd] using orderOf_dvd_of_pow_eq_one power
  · rw [h,one] at eq
    norm_num at eq
    have dv : d=293 := by omega
    subst q
    rw [dv] at ord
    have power : (2 : ZMod 9377)^(8*293)=1 := by decide +kernel
    simpa only [ord, Nat.reduceMul, Nat.reduceDvd] using orderOf_dvd_of_pow_eq_one power

end ElevenIndex

/- First possible sizes of the prime that supplies 23 in the normalized 3^11 branch. -/

namespace ElevenSupplier
open Finset

theorem classes {q : ℕ} (hp : q.Prime) (h23 : 23 ∣ q+1)
    (h5 : ¬5 ∣ q+1) (h7 : ¬7 ∣ q+1) :
    let j := (q+1).factorization 3
    (j=0 → q=367 ∨ 1471≤q) ∧ (j=1 → q=137 ∨ 1103≤q) ∧
    (j=2 → q=827 ∨ 5381≤q) ∧ (j=3 → q=4967 ∨ 36017≤q) ∧
    (j=4 → q=7451 ∨ 48437≤q) := by
  let W := ([2,3,5,7,11,13,17,19,29,31,41,43,89]:List ℕ)
  have hard (j x y : ℕ) (small : y < (23*3^j)*65)
      (table : ∀ i : Fin 65, let t := (23*3^j)*i.val-1
        t<y → t≠x → ¬3∣i.val → ¬5∣t+1 → ¬7∣t+1 →
        W.any (fun r => decide (1<r ∧ r<t ∧ r∣t))=true)
      (he : (q+1).factorization 3=j) : q=x ∨ y≤q := by
    by_contra h
    have qx : q≠x := fun z => h (Or.inl z)
    have qy : q<y := by omega
    have nz : q+1≠0 := by omega
    have d3 := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=j) nz).mpr he.ge
    have cop : Nat.Coprime 23 (3^j) := (show Nat.Coprime 23 3 by decide).pow_right j
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd h23 d3
    have bound : k<65 := by
      by_contra! n
      have := Nat.mul_le_mul_left (23*3^j) n
      omega
    have no3 : ¬3∣k := by
      rintro ⟨t,ht⟩
      have d : 3^(j+1)∣q+1 := ⟨23*t,by rw [hk,ht,pow_succ];ring⟩
      have := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp d
      omega
    have hb := table ⟨k,bound⟩
    dsimp only at hb
    rw [show (23*3^j)*k-1=q by omega] at hb
    obtain ⟨r,_,hw⟩ := List.any_eq_true.mp (hb qy qx no3 h5 h7)
    obtain ⟨h1,hlt,hd⟩ := of_decide_eq_true hw
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  exact ⟨hard 0 367 1471 (by decide) (by decide +kernel),
    hard 1 137 1103 (by decide) (by decide +kernel),
    hard 2 827 5381 (by decide) (by decide +kernel),
    hard 3 4967 36017 (by decide) (by decide +kernel),
    hard 4 7451 48437 (by decide) (by decide +kernel)⟩

theorem source_exists {a : ℕ} {R : Finset ℕ} (ha : Even a)
    (hr : ∀ p ∈ R, p.Prime ∧ p≠2 ∧ p≠7) (h19 : 19∈R) (h23 : 23∈R) (hfive : 5∈R)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p))
    (budget : (∑ p∈R,(p+1).factorization 3)≤6) :
    ∃ q ∈ R, 23∣q+1 ∧ (∀ t∈R, 23∣t+1 → t=q) ∧ (q+1).factorization 3≤4 ∧
      ¬5∣q+1 ∧ ¬7∣q+1 := by
  have prime23 : Nat.Prime 23 := by norm_num
  have noSeed : ¬23∣2^a+1 := by
    intro d
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      prime23 (by decide) ha (show 23∣1+2^a by rwa [add_comm])
    omega
  have d : 23 ∣ (∏ p∈R,p) := Finset.dvd_prod_of_mem (fun q => q) h23
  have dd := d.mul_left (2^(a+1)*(3^6*257))
  rw [←bal] at dd
  have dd' : 23 ∣ ∏ p∈R,(p+1) := (prime23.dvd_mul.mp dd).resolve_left (fun z =>
    (prime23.dvd_mul.mp z).elim noSeed (by decide : ¬23∣2^18))
  obtain ⟨q,hq,ds⟩ := (Prime.dvd_finsetProd_iff prime23.prime _).mp dd'
  have hk : ∀ c : ℕ, c.Prime → c ∣ 3^6*257 → c∈({3,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with z|z
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow z)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp z]
  obtain ⟨next,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p h => ⟨(hr p h).1,(hr p h).2.1⟩) hk bal
  have nq5 : q≠5 := by rintro rfl; norm_num at ds
  have nq23 : q≠23 := by rintro rfl; norm_num at ds
  have small : (q+1).factorization 3≤4 := by
    have sub : insert q ({5,23}:Finset ℕ) ⊆ R := Finset.insert_subset hq (by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption)
    have w := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3) sub
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [Finset.sum_insert (by simp [nq5,nq23]),Finset.sum_insert (by decide),Finset.sum_singleton] at w
    have h5 : 1≤(5+1:ℕ).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    have h23 : 1≤(23+1:ℕ).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    omega
  refine ⟨q,hq,ds,(fun t ht hd => unique 23 prime23 (by decide) (by decide) t ht q hq hd ds),small,?_,?_⟩
  · intro hd
    have eq := unique 5 (by norm_num) (by decide) (by decide) q hq 19 h19 hd (by decide)
    rw [eq] at ds; norm_num at ds
  · intro hd
    have mem := next 7 (by norm_num) (by decide) (by decide) q hq hd
    exact (hr 7 mem).2.2 rfl

end ElevenSupplier

/- First possible sizes of the prime that supplies 23 in the normalized 3^11 branch. -/

namespace ElevenSupplier
open Finset

theorem critical_supply {a r : ℕ} {R : Finset ℕ} (ha : Even a)
    (hr : ∀ p ∈ R, p.Prime ∧ p≠2 ∧ p≠7) (h19 : 19∈R) (hmem : r∈R) (key : r=19 ∨ r=23 ∨ r=31) (hfive : 5∈R)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p))
    (budget : (∑ p∈R,(p+1).factorization 3)≤6) :
    ∃ q ∈ R, r∣q+1 ∧ (∀ t∈R, r∣t+1 → t=q) ∧ (q+1).factorization 3≤5 ∧
      (23∈R → (q+1).factorization 3≤4) ∧
      ¬5∣q+1 ∧ ¬7∣q+1 := by
  have prime23 : r.Prime := by rcases key with hh|hh|hh <;> subst r <;> norm_num
  have info : r≠2 ∧ r∉({3,257}:Finset ℕ) ∧ r%4=3 ∧ ¬r∣6 ∧ ¬r∣24 ∧ ¬r∣20 ∧ ¬r∣2^18 := by
    rcases key with hh|hh|hh <;> subst r <;> decide
  have noSeed : ¬r∣2^a+1 := by
    intro d
    have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      prime23 info.1 ha (show r∣1+2^a by rwa [add_comm])
    omega
  have d : r ∣ (∏ p∈R,p) := Finset.dvd_prod_of_mem (fun q => q) hmem
  have dd := d.mul_left (2^(a+1)*(3^6*257))
  rw [←bal] at dd
  have dd' : r ∣ ∏ p∈R,(p+1) := (prime23.dvd_mul.mp dd).resolve_left (fun z =>
    (prime23.dvd_mul.mp z).elim noSeed info.2.2.2.2.2.2)
  obtain ⟨q,hq,ds⟩ := (Prime.dvd_finsetProd_iff prime23.prime _).mp dd'
  have hk : ∀ c : ℕ, c.Prime → c ∣ 3^6*257 → c∈({3,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with z|z
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow z)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp z]
  obtain ⟨next,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p h => ⟨(hr p h).1,(hr p h).2.1⟩) hk bal
  have nq5 : q≠5 := by rintro rfl; exact info.2.2.2.1 ds
  have nq23 : q≠23 := by rintro rfl; exact info.2.2.2.2.1 ds
  have first : (q+1).factorization 3≤5 := by
    have sub : insert q ({5}:Finset ℕ) ⊆ R := Finset.insert_subset hq (Finset.singleton_subset_iff.mpr hfive)
    have w := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3) sub
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [Finset.sum_insert (by simpa using nq5),Finset.sum_singleton] at w
    have h5 : 1≤(5+1:ℕ).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    omega
  have small (h23 : 23∈R) : (q+1).factorization 3≤4 := by
    have sub : insert q ({5,23}:Finset ℕ) ⊆ R := Finset.insert_subset hq (by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption)
    have w := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3) sub
      (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [Finset.sum_insert (by simp [nq5,nq23]),Finset.sum_insert (by decide),Finset.sum_singleton] at w
    have h5 : 1≤(5+1:ℕ).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    have h23 : 1≤(23+1:ℕ).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
    omega
  refine ⟨q,hq,ds,(fun t ht hd => unique r prime23 info.1 info.2.1 t ht q hq hd ds),first,small,?_,?_⟩
  · intro hd
    have eq := unique 5 (by norm_num) (by decide) (by decide) q hq 19 h19 hd (by decide)
    rw [eq] at ds; exact info.2.2.2.2.2.1 ds
  · intro hd
    have mem := next 7 (by norm_num) (by decide) (by decide) q hq hd
    exact (hr 7 mem).2.2 rfl


end ElevenSupplier

namespace ElevenIndex
open Finset

/-- Every residual prime below 11489 is supplied by exactly one successor. Equivalently
any such prime in a partially explored support still needs a supplier if it has none. -/
theorem normalized_seeds_and_suppliers {a : ℕ} {R : Finset ℕ} (ha : 8≤a)
    (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p∉excluded)
    (no : ∀ p∈R, ¬257∣p+1)
    (bal : (2^a+1)*2^18*(∏ p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏ p∈R,p)) :
    (∀ q : ℕ, q.Prime → q∣2^a+1 → q=257 ∨ 11489≤q) ∧
    (∀ c∈R, c<11489 → ∃! s : ℕ, s∈R ∧ c∣s+1) := by
  obtain ⟨mod,_,_,sum3,_,rough,_⟩ := normalized_exponent ha pr no bal
  have g := graph_of_balance pr bal sum3.le
  have seeds := fun q => @seed_prime_cut a q R g mod rough
  refine ⟨seeds,?_⟩
  have k : ∀ c : ℕ, c.Prime → c∣3^6*257 → c∈excluded := by
    intro c hc hh
    rcases hc.dvd_mul.mp hh with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
      decide
    · rw [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
      decide
  obtain ⟨_,_,unique,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩) k bal
  intro c hc small
  obtain ⟨prime,odd,notExcluded⟩ := pr c hc
  have notSeed : ¬ c∣2^a+1 := fun h => (seeds c prime h).elim
    (fun eq => notExcluded (eq ▸ (by decide : 257∈excluded))) (by omega)
  have notTwo : ¬ c∣2^18 := fun hd => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow hd))
  have hd : c ∣ ∏ p∈R,p := Finset.dvd_prod_of_mem (fun p => p) hc
  have hl := hd.mul_left (2^(a+1)*(3^6*257))
  rw [←bal] at hl
  have prod := (prime.dvd_mul.mp hl).resolve_left (fun h => (prime.dvd_mul.mp h).elim notSeed notTwo)
  obtain ⟨s,hs,div⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp prod
  exact ⟨s,⟨hs,div⟩,fun t ht => unique c prime odd notExcluded t ht.1 s hs ht.2 div⟩

end ElevenIndex

#print axioms Seed257.divisor_count_le_seed_prime_count

#print axioms ElevenSupplier.classes

#print axioms ElevenSupplier.critical_supply

#print axioms ElevenIndex.normalized_seeds_and_suppliers
