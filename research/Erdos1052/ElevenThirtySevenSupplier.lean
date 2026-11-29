import Mathlib

/-! Normalize the 37-present hypothesis of kaleidoKurt's PR #43647.
The underlying 37-present equation is the H2 child of https://github.com/lefttosolve2/open-math-agents/pull/43647 .
The successor 38 uses the entire available 19, and 37 must itself be supplied
by a successor. The finite multiplier checks below refine that first step. -/
namespace Eleven37
open Finset

theorem no_seed_of_period {p a k : ℕ} (h8 : 8∣a) (odd : Odd k)
    (cycle : ((2:ZMod p)^8)^k = 1) (nz : (2:ZMod p) ≠ 0) : ¬p∣2^a+1 := by
  rintro hd
  obtain ⟨m,rfl⟩ := h8
  have casted := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at casted
  rw [pow_mul] at casted
  have minus := eq_neg_of_add_eq_zero_left casted
  have one : (((2:ZMod p)^8)^m)^k = 1 := by rw [pow_right_comm,cycle,one_pow]
  rw [minus,odd.neg_one_pow] at one
  apply nz
  calc (2:ZMod p) = 1+1 := by norm_num
       _ = -1+1 := congrArg (·+1) one.symm
       _ = 0 := by ring

theorem no_seed_37 {a : ℕ} (ha : a%16=8) : ¬37∣2^a+1 :=
  no_seed_of_period (by omega) (by decide : Odd 9) (by decide) (by decide)

theorem no_seed_73 {a : ℕ} (ha : a%16=8) : ¬73∣2^a+1 :=
  no_seed_of_period (by omega) (by decide : Odd 9) (by decide) (by decide)

theorem erase_37 {T : Finset ℕ} {a : ℕ} (hm : 37∈T)
    (E : (2^a+1)*2^21*(∏ p∈T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p∈T,p)) :
    (2^a+1)*2^22*(∏ p∈T.erase 37,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈T.erase 37,p) := by
  rw [← Finset.mul_prod_erase T (fun p : ℕ => p+1) hm,
      ← Finset.mul_prod_erase T (fun p : ℕ => p) hm] at E
  nlinarith only [E]

theorem no_other_nineteen {T : Finset ℕ} (hm : 37∈T) (h : ∃! p, p∈T ∧ 19∣p+1) :
    ∀ p∈T.erase 37, ¬19∣p+1 := by
  intro p hp hd
  exact (mem_erase.mp hp).1 (h.unique ⟨mem_of_mem_erase hp,hd⟩ ⟨hm,by decide⟩)

theorem unique_external_supplier {S : Finset ℕ} {c F D : ℕ} (pc : c.Prime)
    (pr : ∀ p∈S, p.Prime) (off : c∉S) (source : ¬c∣F) (constant : ¬c∣D)
    (E : F*(∏ p∈S,(p+1)) = c*D*(∏ p∈S,p)) :
    ∃! q, q∈S ∧ c∣q+1 := by
  have denom : ¬c∣∏ p∈S,p := by
    intro h
    obtain ⟨p,hp,hd⟩ := pc.prime.exists_mem_finset_dvd h
    exact off (((Nat.prime_dvd_prime_iff_eq pc (pr p hp)).mp hd).symm ▸ hp)
  have eq : F*(∏ p∈S,(p+1)) = c*(D*(∏ p∈S,p)) := by rw [E]; ring
  have once : c∣F*(∏ p∈S,(p+1)) := eq ▸ dvd_mul_right _ _
  have two : ¬c*c∣F*(∏ p∈S,(p+1)) := by
    rw [eq]
    exact fun h => (pc.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left pc.pos h)).elim constant denom
  obtain ⟨p,hp,ep⟩ := pc.prime.exists_mem_finset_dvd ((pc.dvd_mul.mp once).resolve_left source)
  refine ⟨p,⟨hp,ep⟩,?_⟩
  rintro q ⟨hq,eq'⟩
  by_contra ne
  have sub : ({q,p} : Finset ℕ) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hq,Finset.singleton_subset_iff.mpr hp⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair ne] at both
  exact two (((mul_dvd_mul eq' ep).trans both).mul_left _)

theorem supplier_37 {S : Finset ℕ} {a : ℕ} (ha : a%16=8)
    (pr : ∀ p∈S,p.Prime) (off : 37∉S)
    (E : (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈S,p)) :
    ∃! q, q∈S ∧ 37∣q+1 := by
  have pc : Nat.Prime 37 := by decide
  apply unique_external_supplier (F:=(2^a+1)*2^22) (D:=2^(a+1)*(3^5*257)) pc pr off
  · exact fun h => (pc.dvd_mul.mp h).elim (no_seed_37 ha) (by decide : ¬37∣2^22)
  · exact fun h => (pc.dvd_mul.mp h).elim
      (fun e => (by decide : ¬37∣2) (pc.dvd_of_dvd_pow e)) (by decide)
  · rw [E]; ring

theorem no_shift_of_absence {S : Finset ℕ} {a r : ℕ} (pr : ∀ p∈S,p.Prime)
    (E : (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈S,p))
    (pp : r.Prime) (n2 : ¬r∣2) (nC : ¬r∣3^5*257*37) (off : r∉S) :
    ∀ p∈S, ¬r∣p+1 := by
  intro p hp hd
  have holds := (hd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hp)).mul_left ((2^a+1)*2^22)
  rw [E] at holds
  rcases pp.dvd_mul.mp holds with scale|prod
  · exact (pp.dvd_mul.mp scale).elim (fun d => n2 (pp.dvd_of_dvd_pow d)) nC
  · obtain ⟨t,ht,d⟩ := pp.prime.exists_mem_finset_dvd prod
    exact off (((Nat.prime_dvd_prime_iff_eq pp (pr t ht)).mp d).symm ▸ ht)

theorem member_has_supplier {S : Finset ℕ} {a q : ℕ} (mem : q∈S)
    (E : (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈S,p))
    (pq : q.Prime) (n2 : ¬q∣2) (seed : ¬q∣2^a+1) :
    ∃ t∈S, q∣t+1 := by
  have holds := (Finset.dvd_prod_of_mem (fun t : ℕ => t) mem).mul_left (2^(a+1)*(3^5*257*37))
  rw [← E] at holds
  exact pq.prime.exists_mem_finset_dvd ((pq.dvd_mul.mp holds).resolve_left
    (fun h => (pq.dvd_mul.mp h).elim seed (fun d => n2 (pq.dvd_of_dvd_pow d))))

theorem first_supplier_choices {p : ℕ} (pp : p.Prime) (edge : 37∣p+1)
    (no5 : ¬5∣p+1) (no7 : ¬7∣p+1) (no11 : ¬11∣p+1) :
    p=73 ∨ p=443 ∨ p=887 ∨ 1997≤p := by
  by_cases large : 1997≤p
  · exact Or.inr (Or.inr (Or.inr large))
  obtain ⟨k,hk⟩ := edge
  have small : k<54 := by omega
  have eq : p=37*k-1 := by omega
  have cert : ∀ t : Fin 54, let n := 37*t.val-1
      n.Prime → ¬5∣n+1 → ¬7∣n+1 → ¬11∣n+1 → n=73 ∨ n=443 ∨ n=887 := by decide +kernel
  have yes := cert ⟨k,small⟩
  change (37*k-1).Prime → _ at yes
  rw [← eq] at yes
  rcases yes pp no5 no7 no11 with h|h|h <;> omega

set_option maxRecDepth 8192 in
theorem second_supplier_floor {p : ℕ} (pp : p.Prime) (edge : 73∣p+1)
    (no5 : ¬5∣p+1) (no7 : ¬7∣p+1) (no11 : ¬11∣p+1) : 5693≤p := by
  by_contra! small
  obtain ⟨k,hk⟩ := edge
  have sm : k<78 := by omega
  have eq : p=73*k-1 := by omega
  have cert : ∀ t : Fin 78, let n := 73*t.val-1
      n.Prime → ¬5∣n+1 → ¬7∣n+1 → ¬11∣n+1 → False := by decide +kernel
  have no := cert ⟨k,sm⟩
  change (73*k-1).Prime → _ at no
  rw [← eq] at no
  exact no pp no5 no7 no11

/-- The complete normalization from the actual 37-present residual hypotheses. -/
theorem normalized {a : ℕ} {T : Finset ℕ} (ha : a%16=8)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^21*(∏ p∈T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p∈T,p))
    (unused : ∀ p∈T, ¬5∣p+1 ∧ ¬257∣p+1)
    (h19 : ∃! p, p∈T ∧ 19∣p+1) (budget : (∑ p∈T,(p+1).factorization 3)=5)
    (h37 : 37∈T) :
    let S := T.erase 37
    ((2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈S,p)) ∧
    (∀ p∈S, ¬5∣p+1 ∧ ¬7∣p+1 ∧ ¬11∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) ∧
    ((∑ p∈S,(p+1).factorization 3)=5) ∧ (∃! p, p∈S ∧ 37∣p+1) ∧
    (∀ p∈S, 37∣p+1 → p=73 ∨ p=443 ∨ p=887 ∨ 1997≤p) ∧
    (73∈S → ∃ p∈S, 73∣p+1 ∧ 5693≤p) := by
  let S := T.erase 37
  have E := erase_37 h37 bal
  have hr (p : ℕ) (hp : p∈S) := prime p (Finset.mem_of_mem_erase hp)
  have pr (p : ℕ) (hp : p∈S) := (hr p hp).1
  have avoid {r : ℕ} (mem : r ∈ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) : r∉S :=
    fun h => (hr r h).2.2 mem
  have n7 := no_shift_of_absence pr E (by decide : Nat.Prime 7) (by decide) (by decide) (avoid (by decide))
  have n11 := no_shift_of_absence pr E (by decide : Nat.Prime 11) (by decide) (by decide) (avoid (by decide))
  have un (p : ℕ) (hp : p∈S) := unused p (Finset.mem_of_mem_erase hp)
  have n19 := no_other_nineteen h37 h19
  have count := Finset.sum_erase_add T (fun p : ℕ => (p+1).factorization 3) h37
  have zero : ((37:ℕ)+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [zero,add_zero,budget] at count
  refine ⟨E,fun p hp => ⟨(un p hp).1,n7 p hp,n11 p hp,n19 p hp,(un p hp).2⟩,count,
    supplier_37 ha pr (by simp) E,?_,?_⟩
  · intro p hp edge
    exact first_supplier_choices (pr p hp) edge (un p hp).1 (n7 p hp) (n11 p hp)
  · intro h73
    obtain ⟨p,hp,donor⟩ := member_has_supplier h73 E (by decide) (by decide) (no_seed_73 ha)
    exact ⟨p,hp,donor,second_supplier_floor (pr p hp) donor (un p hp).1 (n7 p hp) (n11 p hp)⟩

end Eleven37

namespace Eleven37
open Finset

/-- Every prime factor of the seed has order sixteen times a divisor of the odd
part of the index. The supplementary law for two doubles the congruence. -/
theorem seed_order_class {a q : ℕ} (ha : a%16=8) (hq : q.Prime) (hs : q∣2^a+1) :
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

theorem no_seed_of_even_antiperiod {p a k : ℕ} (ha : a%16=8) (even : Even k)
    (cycle : ((2:ZMod p)^8)^k = -1) (nz : (2:ZMod p) ≠ 0) : ¬p∣2^a+1 := by
  intro hd
  have idx : a=8*(a/8) := by omega
  have odd : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have casted := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at casted
  have minus := eq_neg_of_add_eq_zero_left casted
  conv_lhs at minus => rw [idx,pow_mul]
  have cross := pow_right_comm ((2:ZMod p)^8) (a/8) k
  rw [minus,even.neg_one_pow,cycle,odd.neg_one_pow] at cross
  apply nz
  calc (2:ZMod p) = 1+1 := by norm_num
       _ = -1+1 := congrArg (·+1) cross
       _ = 0 := by ring

theorem supplier_progression {q : ℕ} (edge : 37∣q+1) (h32 : q%32=1) :
    ∃ t : ℕ, q=961+1184*t := by
  obtain ⟨k,hk⟩ := edge
  have kmod : k%32=26 := by
    have tab : ∀ t : Fin 32, (37*t.val)%32=2 → t.val=26 := by decide
    apply tab ⟨k%32,by omega⟩
    change (37*(k%32))%32=2
    rw [Nat.mul_mod_mod,← hk]
    omega
  exact ⟨k/32,by omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- A first successor divisible by 37 can terminate at the dyadic source
only at 99,233 or higher. The 83 possible residue classes are tested on
their multiplier, and the seven surviving primes are excluded by powers. -/
theorem direct_supplier_floor {q a : ℕ} (ha : a%16=8) (prime : q.Prime)
    (edge : 37∣q+1) (seed : q∣2^a+1) (no5 : ¬5∣q+1)
    (no7 : ¬7∣q+1) (no11 : ¬11∣q+1) : 99233≤q := by
  by_contra! small
  obtain ⟨d,_,_,order,_⟩ := seed_order_class ha prime seed
  have pos := prime.pos
  have d32 : 32∣q-1 := (dvd_mul_right _ _).trans order
  have mod32 : q%32=1 := by omega
  obtain ⟨t,eq⟩ := supplier_progression edge mod32
  have ksmall : t<83 := by omega
  let divisors : List ℕ := [31, 3, 0, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 13, 97, 3, 0, 0, 3, 41, 5, 3, 11, 29, 3, 5, 13, 3, 47, 191, 3, 53, 7, 3, 109, 5, 3, 0, 0, 3, 5, 173, 3, 17, 11, 3, 7, 0, 3, 0, 5, 3, 13, 7, 3, 5, 0, 3, 23, 89, 3, 31, 0, 3, 67, 5, 3, 7, 0, 3, 5, 0, 3, 101, 7, 3, 181, 11, 3, 163, 5, 3]
  have table : ∀ b : Fin 83, let r := 961+1184*b.val; let g := divisors[b.val]!
      r∈({4513,10433,11617,45953,60161,75553,82657} : Finset ℕ) ∨
      5∣r+1 ∨ 7∣r+1 ∨ 11∣r+1 ∨ (2≤g ∧ g<r ∧ g∣r) := by
    dsimp only [divisors]
    decide +kernel
  have test := table ⟨t,ksmall⟩
  change (961+1184*t)∈_ ∨ _ at test
  rw [← eq] at test
  have cases : q∈({4513,10433,11617,45953,60161,75553,82657} : Finset ℕ) := by
    rcases test with yes|h5|h7|h11|⟨hlo,hhi,hdiv⟩
    · exact yes
    · exact False.elim (no5 h5)
    · exact False.elim (no7 h7)
    · exact False.elim (no11 h11)
    · rcases (Nat.dvd_prime prime).mp hdiv with h|h <;> omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at cases
  have h8 : 8∣a := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_seed_of_period h8 (by decide : Odd 47) (by decide +kernel) (by decide) seed
  · exact no_seed_of_period h8 (by decide : Odd 163) (by decide +kernel) (by decide) seed
  · exact no_seed_of_period h8 (by decide : Odd 363) (by decide +kernel) (by decide) seed
  · exact no_seed_of_even_antiperiod ha (by decide : Even 1436) (by decide +kernel) (by decide) seed
  · exact no_seed_of_even_antiperiod ha (by decide : Even 1880) (by decide +kernel) (by decide) seed
  · exact no_seed_of_period h8 (by decide : Odd 2361) (by decide +kernel) (by decide) seed
  · exact no_seed_of_period h8 (by decide : Odd 861) (by decide +kernel) (by decide) seed

/-- The first numerical candidate 99,233 would force 149, whose successor
150 is forbidden. The next possible congruence class starts at 100,417. -/
theorem direct_normalized_floor {S : Finset ℕ} {a q : ℕ} (ha : a%16=8)
    (pr : ∀ p∈S,p.Prime)
    (E : (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*(3^5*257*37)*(∏ p∈S,p))
    (no5 : ∀ p∈S, ¬5∣p+1) (no7 : ¬7∣q+1) (no11 : ¬11∣q+1)
    (hq : q∈S) (edge : 37∣q+1) (seed : q∣2^a+1) : 100417≤q := by
  have lo := direct_supplier_floor ha (pr q hq) edge seed (no5 q hq) no7 no11
  have absent : 149∉S := fun h => no5 149 h (by decide)
  have ns := no_shift_of_absence pr E (by decide : Nat.Prime 149) (by decide) (by decide) absent
  have bad : q≠99233 := by rintro rfl; exact ns 99233 hq (by decide)
  obtain ⟨d,_,_,order,_⟩ := seed_order_class ha (pr q hq) seed
  have d32 : 32∣q-1 := (dvd_mul_right _ _).trans order
  obtain ⟨t,eq⟩ := supplier_progression edge (by omega)
  omega

end Eleven37

#print axioms Eleven37.normalized
#print axioms Eleven37.direct_normalized_floor
