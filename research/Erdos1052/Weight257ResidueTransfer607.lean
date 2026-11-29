import Mathlib

/-! # Transfer of source residues in the 607 branch of Erdős 1052

The source-order lemmas `odd_source_residue` and `seed_order_class` below are
the earlier OMA.Weight257Constraints proofs in CompleteConstraints.lean.
The residue transfer, fixed-child classification, simultaneous ordinary edges,
one-prime obstruction and strengthened dyadic cost are proved below.
This file needs only the pinned project Mathlib.
-/

namespace OMA.Weight257Constraints
theorem odd_source_residue {q e : ℕ} (prime : q.Prime) (odd : q≠2) (ep : 0<e)
    (index : 1024∣e) (mem : q∣257^e+1) : 2048∣q-1 := by
  let : Fact q.Prime := ⟨prime⟩
  have nd : ¬q∣257 := fun d => prime.not_dvd_one
    ((Nat.dvd_add_right (d.trans (dvd_pow_self 257 ep.ne'))).mp mem)
  have nz : (257:ZMod q)≠0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 257 q).mp) nd)
  have n2 : ¬q∣2 := fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have two : (2:ZMod q)≠0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) n2)
  have neg : (257:ZMod q)^e = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr mem
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  let o := orderOf (257:ZMod q)
  have nondiv : ¬o∣e := by
    intro dv
    have bad := (orderOf_dvd_iff_pow_eq_one.mp dv).symm.trans neg
    apply two
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) bad
         _ = 0 := by ring
  have dv : o∣2*e := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 e,pow_mul,neg]; norm_num
  obtain ⟨k,hk⟩ := dv
  have ok : Odd k := by
    rw [Nat.odd_iff]; by_contra h
    have ev : k=2*(k/2) := by omega
    have twice : 2*e=2*(o*(k/2)) := calc
      2*e = o*k := hk
      _ = o*(2*(k/2)) := congrArg (o*·) ev
      _ = _ := by ring
    exact nondiv ⟨k/2,by omega⟩
  have cop : Nat.Coprime 2048 k := (ok.coprime_two_right.pow_right 11).symm
  have big : 2048∣o*k := by
    rw [←hk]
    obtain ⟨b,hb⟩ := index
    exact ⟨b,by omega⟩
  exact (cop.dvd_of_dvd_mul_right big).trans (ZMod.orderOf_dvd_card_sub_one nz)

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



end OMA.Weight257Constraints


namespace OMA.Weight257.SeedTransfer607
open Finset

/-- An element outside a power kernel has a prime factor outside that same kernel. -/
theorem prime_of_power_residue {n k : ℕ} (pos : n≠0) (outside : ¬n^k≡1 [MOD 257]) :
    ∃q, q.Prime ∧ q∣n ∧ ¬q^k≡1 [MOD 257] := by
  by_contra! no
  apply outside
  have closed (t : ℕ) : t≠0 → t∣n → t^k≡1 [MOD 257] := by
    induction t using Nat.recOnMul with
    | zero => simp
    | one => intro _ _; rw [one_pow]
    | prime p hp => exact fun _ dv => by simpa using no p hp dv
    | mul a b left right =>
      intro nz dv
      have h := (left (left_ne_zero_of_mul nz) ((dvd_mul_right a b).trans dv)).mul
        (right (right_ne_zero_of_mul nz) ((dvd_mul_left b a).trans dv))
      simpa only [mul_pow,one_mul] using h
  exact closed n pos dvd_rfl

theorem companion_cofactor {e : ℕ} (ep : 0<e) : ∃ C : ℕ,
    257^e+1=2*C ∧ ¬2∣C ∧ C≡129 [MOD 257] := by
  have mod4 : 257^e ≡ 1 [MOD 4] := by simpa using (show 257≡1 [MOD 4] by decide).pow e
  have fac := dvd_pow_self 257 ep.ne'
  have z := Nat.mod_eq_zero_of_dvd fac
  change 257^e%4=1 at mod4
  refine ⟨(257^e+1)/2,by omega,by omega,?_⟩
  change ((257^e+1)/2)%257=129
  omega

theorem binary_cofactor {a : ℕ} (ar : a%16=8) : ∃ C : ℕ, 2^a+1=257*C ∧ C≡a/8 [MOD 257] := by
  have oddForm (k : ℕ) : ∃ C : ℕ, 256^(2*k+1)+1=257*C ∧ C≡2*k+1 [MOD 257] := by
    induction k with
    | zero => exact ⟨1,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨c,eq,rem⟩ := ih
      have step : 256^(2*(k+1)+1)=256^(2*k+1)*65536 := by
        rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
        rfl
      have cpos : 0<c := by omega
      refine ⟨65536*c-255,by omega,?_⟩
      change (65536*c-255)%257=(2*(k+1)+1)%257
      change c%257=(2*k+1)%257 at rem
      omega
  obtain ⟨C,eq,rem⟩ := oddForm (a/16)
  have form : a=8*(2*(a/16)+1) := by omega
  refine ⟨C,?_,?_⟩
  · calc 2^a+1=2^(8*(2*(a/16)+1))+1 := by nth_rw 1 [form]
         _ = 257*C := by simpa only [pow_mul,show (2:ℕ)^8=256 by decide] using eq
  · simpa only [show a/8=2*(a/16)+1 by omega] using rem

theorem non257shift {q k : ℕ} (ev : Even k) (outside : ¬q^k≡1 [MOD 257]) : ¬257∣q+1 := by
  intro h
  apply outside
  have z := Nat.mod_eq_zero_of_dvd h
  have eq : q≡256 [MOD 257] := by change q%257=256; omega
  obtain ⟨m,hm⟩ := ev
  rw [show k=2*m by omega,pow_mul]
  have sq := eq.pow 2
  have one : q^2≡1 [MOD 257] := sq.trans (by decide)
  simpa using one.pow m

end OMA.Weight257.SeedTransfer607


namespace OMA.Weight257.SeedTransfer607
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option exponentiation.threshold 8000

theorem fixed_divisors {c : ℕ} (hit : c∣4196191) :
    c∈([1,31,223,607,6913,18817,135361,4196191] : List ℕ) := by
  change c∣31*(223*607) at hit
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hit
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hu with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 223)).mp hx with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 607)).mp hy with rfl|rfl <;> decide

theorem seed_mem {q N i k s c : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime) (cf : c∣4196191)
    (bal : N*2^s*(∏p∈P,(p+1))=2^i*257^k*c*(∏p∈P,p))
    (qp : q.Prime) (div : q∣N) (q2 : q≠2) (qz : q≠257) (qf : ¬q∣4196191) : q∈P := by
  have h := (div.mul_right (2^s)).mul_right (∏p∈P,(p+1))
  rw [bal] at h
  rcases qp.dvd_mul.mp h with hc|hp
  · rcases qp.dvd_mul.mp hc with hp|hc
    · rcases qp.dvd_mul.mp hp with h|h
      · exact (q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))).elim
      · exact (qz ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp (qp.dvd_of_dvd_pow h))).elim
    · exact (qf (hc.trans cf)).elim
  · obtain ⟨p,hp,hit⟩ := qp.prime.exists_mem_finset_dvd hp
    exact ((Nat.prime_dvd_prime_iff_eq qp (pr p hp)).mp hit) ▸ hp

theorem child_or_fixed {q N i k s c : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime) (cf : c∣4196191)
    (bal : N*2^s*(∏p∈P,(p+1))=2^i*257^k*c*(∏p∈P,p))
    (qm : q∈P) (q4 : q%4=1) (shift : ¬257∣q+1) :
    (∃r∈P, r<q ∧ r∣q+1) ∨ (q+1)/2∣4196191 := by
  let h := (q+1)/2
  have qpos := (pr q qm).two_le
  have split : q+1=2*h := by dsimp [h]; omega
  have hq : h∣q+1 := by rw [split]; exact dvd_mul_left _ _
  have no2 : ¬2∣h := by dsimp [h]; omega
  have hz : ¬257∣h := fun hit => shift (hit.trans hq)
  have all : h∣2^i*257^k*c*(∏p∈P,p) := by
    rw [←bal]
    exact (hq.trans (dvd_prod_of_mem (fun p => p+1) qm)).mul_left _
  by_cases child : ∃r∈P,r∣h
  · obtain ⟨r,rm,rh⟩ := child
    have hp : 0<h := by omega
    have bound := Nat.le_of_dvd hp rh
    exact Or.inl ⟨r,rm,by omega,rh.trans hq⟩
  · have cop : h.Coprime (∏p∈P,p) :=
      Nat.coprime_prod_right_iff.mpr fun p pm => ((pr p pm).coprime_iff_not_dvd.mpr (fun hit => child ⟨p,pm,hit⟩)).symm
    have prim := cop.dvd_of_dvd_mul_right all
    have pure : h.Coprime (2^i*257^k) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr no2).symm.pow_right i).mul_right
        (((show Nat.Prime 257 by decide).coprime_iff_not_dvd.mpr hz).symm.pow_right k)
    exact Or.inr ((pure.dvd_of_dvd_mul_left prim).trans cf)

theorem no37633 {a : ℕ} (ar : a%16=8) : ¬37633∣2^a+1 := by
  intro dv
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at eq
  have neg : (2:ZMod 37633)^a = -1 := eq_neg_of_add_eq_zero_left eq
  have h : (2:ZMod 37633)^(a*(4*147))=1 := by rw [pow_mul,neg]; decide +kernel
  have form : a*(4*147)=(32*147)*(2*(a/16)+1) := by omega
  have seed : (2:ZMod 37633)^(32*147) = -1 := by decide +kernel
  rw [form,pow_mul,seed,pow_succ,pow_mul,show (-1:ZMod 37633)^2=1 by norm_num,one_pow,one_mul] at h
  exact (by decide : (-1:ZMod 37633)≠1) h

theorem not_fixed_companion {q : ℕ} (qp : q.Prime) (qr : 2048∣q-1) : ¬(q+1)/2∣4196191 := by
  intro h
  have list := fixed_divisors h
  have pos := qp.two_le
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list
  rcases list with h|h|h|h|h|h|h|h <;> omega

theorem not_fixed_binary {q a : ℕ} (qp : q.Prime) (qr : 32∣q-1)
    (ar : a%16=8) (seed : q∣2^a+1) : ¬(q+1)/2∣4196191 := by
  intro h
  have list := fixed_divisors h
  have pos := qp.two_le
  simp only [List.mem_cons,List.not_mem_nil,or_false] at list
  have opts : q=13825 ∨ q=37633 ∨ q=270721 := by
    rcases list with h|h|h|h|h|h|h|h <;> omega
  rcases opts with rfl|rfl|rfl
  · have dv : 5∣(13825:ℕ) := by decide
    rcases (Nat.dvd_prime qp).mp dv with h|h <;> omega
  · exact no37633 ar seed
  · have dv : 11∣(270721:ℕ) := by decide
    rcases (Nat.dvd_prime qp).mp dv with h|h <;> omega

end OMA.Weight257.SeedTransfer607


namespace OMA.Weight257.SeedTransfer607
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem small_fixed {q : ℕ} (qp : q.Prime) (qr : 32∣q-1) : ¬q∣4196191 := by
  intro hit
  change q∣31*(223*607) at hit
  rcases qp.dvd_mul.mp hit with h|h
  · have := (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h
    omega
  · rcases qp.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h
      omega

theorem order_transfer {q : ℕ} (qp : q.Prime) (qz : q≠257) (bad : ¬q^8≡1 [MOD 257]) :
    16∣orderOf (q:ZMod 257) := by
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have nz : (q:ZMod 257)≠0 := by
    intro eq
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp eq
    exact qz ((Nat.prime_dvd_prime_iff_eq (by decide) qp).mp dvd).symm
  have full := ZMod.orderOf_dvd_card_sub_one nz
  change orderOf (q:ZMod 257)∣2^8 at full
  obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp full
  by_cases le : i≤3
  · have dv : orderOf (q:ZMod 257)∣8 := eq ▸ pow_dvd_pow 2 le
    apply (bad _).elim
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using orderOf_dvd_iff_pow_eq_one.mp dv)
  · rw [eq]
    exact pow_dvd_pow 2 (show 4 ≤ i by omega)

theorem companion_edge {e i k s c : ℕ} {P : Finset ℕ}
    (ep : 0<e) (idx : 1024∣e) (pr : ∀p∈P,p.Prime) (cf : c∣4196191)
    (bal : (257^e+1)*2^s*(∏p∈P,(p+1))=2^i*257^k*c*(∏p∈P,p)) :
    ∃q∈P, q∣257^e+1 ∧ 2048∣q-1 ∧ 16∣orderOf (q:ZMod 257) ∧ ¬257∣q+1 ∧ ∃r∈P,r<q ∧ r∣q+1 := by
  obtain ⟨C,split,odd,rem⟩ := companion_cofactor ep
  have pos : C≠0 := by omega
  have bad : ¬ C^8≡1 [MOD 257] := fun h => (by decide : ¬(129:ℕ)^8≡1 [MOD 257]) ((rem.pow 8).symm.trans h)
  obtain ⟨q,qp,hit,out⟩ := prime_of_power_residue pos bad
  have seed : q∣257^e+1 := split ▸ hit.mul_left 2
  have q2 : q≠2 := fun eq => odd (eq ▸ hit)
  have qz : q≠257 := by
    rintro rfl
    exact (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp seed)
  have qr := OMA.Weight257Constraints.odd_source_residue qp q2 ep idx seed
  have mem := seed_mem pr cf bal qp seed q2 qz (small_fixed qp ((by decide : 32∣2048).trans qr))
  have shift := non257shift (by decide : Even 8) out
  have posq := qp.two_le
  have h := child_or_fixed pr cf bal mem (by omega) shift
  exact ⟨q,mem,seed,qr,order_transfer qp qz out,shift,h.resolve_right (not_fixed_companion qp qr)⟩

theorem valuation_one {a i j s c : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,607≤p ∧ p.Prime) (cf : c∣4196191)
    (ledger : j=1+∑r∈P,(r+1).factorization 257)
    (bal : (2^a+1)*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p)) :
    (2^a+1).factorization 257=1 := by
  have zprime : Nat.Prime 257 := by decide
  have ztwo : ∀i : ℕ,(2^i).factorization 257=0 := fun i =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (by decide : ¬257∣2) (zprime.dvd_of_dvd_pow h))
  have cpos : c≠0 := by intro eq; simp [eq] at cf
  have zc := Nat.factorization_eq_zero_of_not_dvd (n:=c) (p:=257)
    (fun h => (by decide : ¬257∣4196191) (h.trans cf))
  have nz (p : ℕ) (hp : p∈P) := (pr p hp).2.ne_zero
  have zz (p : ℕ) (hp : p∈P) : p.factorization 257=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := (Nat.prime_dvd_prime_iff_eq zprime (pr p hp).2).mp h
    have := (pr p hp).1
    omega
  have fac := congrArg (fun t : ℕ => t.factorization 257) bal
  change ((2^a+1)*2^s*(∏p∈P,(p+1))).factorization 257=(2^i*257^j*c*(∏p∈P,p)).factorization 257 at fac
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr (fun x _ => Nat.succ_ne_zero x)),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) cpos,Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,ztwo,ztwo,zc,Nat.factorization_pow_self zprime,Nat.factorization_prod_apply nz,sum_eq_zero zz] at fac
  · simp only [Nat.succ_eq_add_one,Nat.add_zero,Nat.zero_add] at fac
    rw [ledger] at fac
    exact Nat.add_right_cancel fac
  · intro p _; exact Nat.succ_ne_zero p

theorem dyadic_edge {a i j s c k : ℕ} {P : Finset ℕ}
    (ar : a%16=8) (pr : ∀p∈P,607≤p ∧ p.Prime) (cf : c∣4196191)
    (ledger : j=1+∑r∈P,(r+1).factorization 257)
    (bal : (2^a+1)*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p))
    (even : Even k) (bad : ¬(a/8)^k≡1 [MOD 257]) :
    ∃q∈P, q∣2^a+1 ∧ 32∣q-1 ∧ ¬q^k≡1 [MOD 257] ∧ ¬257∣q+1 ∧ ∃r∈P,r<q ∧ r∣q+1 := by
  obtain ⟨C,split,rem⟩ := binary_cofactor ar
  have pos : C≠0 := by rintro rfl; simp at split
  have outC : ¬C^k≡1 [MOD 257] := fun h => bad ((rem.pow k).symm.trans h)
  obtain ⟨q,qp,dv,out⟩ := prime_of_power_residue pos outC
  have seed : q∣2^a+1 := split ▸ dv.mul_left 257
  have q2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp seed)
  have qz : q≠257 := by
    rintro rfl
    have square : 257^2∣2^a+1 := by rw [split,pow_two]; exact Nat.mul_dvd_mul_left _ dv
    have high := ((show Nat.Prime 257 by decide).pow_dvd_iff_le_factorization (n:=2^a+1) (by positivity)).mp square
    have val := valuation_one pr cf ledger bal
    omega
  obtain ⟨d,_,_,qd,_⟩ := OMA.Weight257Constraints.seed_order_class ar qp seed
  have qr : 32∣q-1 := (dvd_mul_right 32 d).trans qd
  have mem := seed_mem (fun p pm => (pr p pm).2) cf bal qp seed q2 qz (small_fixed qp qr)
  have shift := non257shift even out
  have posq := qp.two_le
  have child := child_or_fixed (fun p pm => (pr p pm).2) cf bal mem (by omega) shift
  exact ⟨q,mem,seed,qr,out,shift,child.resolve_right (not_fixed_binary qp qr ar seed)⟩

end OMA.Weight257.SeedTransfer607
#print axioms OMA.Weight257.SeedTransfer607.companion_edge
#print axioms OMA.Weight257.SeedTransfer607.dyadic_edge


namespace OMA.Weight257.SeedTransfer607
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem square_roots (n : ℕ) (h : n^2≡1 [MOD 257]) : n%257=1 ∨ n%257=256 := by
  let t : Fin 257 := ⟨n%257,Nat.mod_lt _ (by decide)⟩
  have rem : n≡(t:ℕ) [MOD 257] := by simp [t,Nat.ModEq]
  have finite : ∀x : Fin 257, (x.val^2)%257=1 → x.val=1 ∨ x.val=256 := by decide +kernel
  exact finite t ((rem.pow 2).symm.trans h)

/-- Every companion has a 257-free shift at a terminal of residue order at least 16.
Unless the dyadic coindex is ±1 modulo 257, both disjoint ordinary forests contain
a 257-free terminal shift with a strictly smaller ordinary child. -/
theorem paired_edges {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (ar : a%16=8) (ep : 0<e) (index : 1024∣e)
    (dis : Disjoint U V) (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (ledger : j=1+∑r∈U,(r+1).factorization 257)
    (wm : w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)} : Finset (ℕ×ℕ)))
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (companion : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    ∃y∈V,∃v∈V,v<y ∧ v∣y+1 ∧ y∣257^e+1 ∧ 2048∣y-1 ∧ 16∣orderOf (y:ZMod 257) ∧ ¬257∣y+1 ∧
      ((a/8)%257=1 ∨ (a/8)%257=256 ∨
       ∃x∈U,∃u∈U,u<x ∧ u∣x+1 ∧ x∣2^a+1 ∧ 32∣x-1 ∧ ¬257∣x+1 ∧
        x≠y ∧ x≠v ∧ u≠y ∧ u≠v) := by
  have coeff : w.2∣4196191 ∧ 4196191/w.2∣4196191 := by
    have h : ∀s∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)} : Finset (ℕ×ℕ)),
        s.2∣4196191 ∧ 4196191/s.2∣4196191 := by decide +kernel
    exact h w wm
  have up (p : ℕ) (pm : p∈U) := pr p (mem_union_left V pm)
  have vp (p : ℕ) (pm : p∈V) := pr p (mem_union_right U pm)
  obtain ⟨y,hy,seed,res,ord,shift,v,hv,small,edge⟩ := companion_edge ep index (fun p hp => (vp p hp).2.1) coeff.2 companion
  refine ⟨y,hy,v,hv,small,edge,seed,res,ord,shift,?_⟩
  by_cases sq : (a/8)^2≡1 [MOD 257]
  · exact (square_roots (a/8) sq).imp_right Or.inl
  right; right
  obtain ⟨x,hx,binseed,res,_,xs,u,hu,lt,supply⟩ := dyadic_edge ar
    (fun p hp => ⟨(up p hp).1,(up p hp).2.1⟩) coeff.1 ledger binary (by decide : Even 2) sq
  have separate {p q : ℕ} (hp : p∈U) (hq : q∈V) : p≠q := fun eq => disjoint_left.mp dis hp (eq ▸ hq)
  exact ⟨x,hx,u,hu,lt,supply,binseed,res,xs,separate hx hy,separate hx hv,separate hu hy,separate hu hv⟩

end OMA.Weight257.SeedTransfer607
#print axioms OMA.Weight257.SeedTransfer607.paired_edges


namespace OMA.Weight257.SeedTransfer607
open Finset
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

theorem dyadic_cost {a i j s c : ℕ} {P : Finset ℕ} (apos : 0<a)
    (pr : ∀p∈P,607≤p ∧ p.Prime) (cf : c∣4196191)
    (bal : (2^a+1)*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p)) :
    i=s+(∑p∈P,(p+1).factorization 2) ∧ s+P.card ≤ i := by
  have cpos : c≠0 := by intro eq; simp [eq] at cf
  have zc := Nat.factorization_eq_zero_of_not_dvd (n:=c) (p:=2)
    (fun h => (by decide : ¬2∣4196191) (h.trans cf))
  have zn := Nat.factorization_eq_zero_of_not_dvd (n:=2^a+1) (p:=2)
    (fun h => (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp h))
  have zz := Nat.factorization_eq_zero_of_not_dvd (n:=257^j) (p:=2)
    (fun h => (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow h))
  have nz (p : ℕ) (hp : p∈P) := (pr p hp).2.ne_zero
  have nt (p : ℕ) (hp : p∈P) : p≠2 := by have := (pr p hp).1; omega
  have zp (p : ℕ) (hp : p∈P) : p.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => nt p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp).2).mp h).symm)
  have fac := congrArg (fun t : ℕ => t.factorization 2) bal
  change ((2^a+1)*2^s*(∏p∈P,(p+1))).factorization 2=(2^i*257^j*c*(∏p∈P,p)).factorization 2 at fac
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply plus,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) cpos,Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,zn,zz,zc,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_prod_apply nz,sum_eq_zero zp] at fac
  simp only [Nat.zero_add,Nat.add_zero] at fac
  have le : (∑p∈P,1)≤∑p∈P,(p+1).factorization 2 := by
    apply sum_le_sum
    intro p hp
    obtain ⟨m,hm⟩ := (pr p hp).2.odd_of_ne_two (nt p hp)
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  simpa using And.intro fac.symm (by simpa [←fac] using Nat.add_le_add_left le s)

private theorem cofactor_dvd {a i j s c : ℕ} {P : Finset ℕ} (ha : a%16=8)
    (pr : ∀p∈P,607≤p ∧ p.Prime) (cf : c∣4196191)
    (ledger : j=1+∑r∈P,(r+1).factorization 257)
    (bal : (2^a+1)*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p)) {C : ℕ} (split : 2^a+1=257*C) :
    C∣∏p∈P,p := by
  have div : C∣2^a+1 := split ▸ dvd_mul_left _ _
  have cp := Nat.coprime_of_dvd (m:=C) (n:=c) (fun p pp hit =>
    let ord := OMA.Weight257Constraints.seed_order_class ha pp (hit.trans div)
    fun bad => by
      obtain ⟨d,_,_,qd,_⟩ := ord
      exact small_fixed pp ((dvd_mul_right 32 d).trans qd) (bad.trans cf))
  have c2 : ¬2∣C := fun h => (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp (h.trans div))
  have cz : ¬257∣C := by
    intro h
    have square : 257^2∣2^a+1 := by rw [split,pow_two]; exact Nat.mul_dvd_mul_left _ h
    have high := ((show Nat.Prime 257 by decide).pow_dvd_iff_le_factorization (n:=2^a+1) (by positivity)).mp square
    have val := valuation_one pr cf ledger bal
    omega
  have cop := (((Nat.prime_two.coprime_iff_not_dvd.mpr c2).symm.pow_right i).mul_right
    (((show Nat.Prime 257 by decide).coprime_iff_not_dvd.mpr cz).symm.pow_right j)).mul_right cp
  have divides := (div.mul_right (2^s)).mul_right (∏p∈P,(p+1))
  rw [bal] at divides
  exact cop.dvd_of_dvd_mul_left divides

private theorem impossible_shift {a j c : ℕ} (ha : 9≤a) (ar : a%16=8) (cf : c∣4196191)
    (eq : 2^a+258=2*257^j*c) : False := by
  have bin : 512∣2^a := pow_dvd_pow 2 ha
  have mod0 := Nat.mod_eq_zero_of_dvd bin
  have z : 257^j≡1 [MOD 256] := by simpa using (show 257≡1 [MOD 256] by decide).pow j
  change 257^j%256=1 at z
  have even : c%256=129 := by
    have co : 2*257^j*c=(2*(257^j*c)) := by ring
    have rem : (257^j*c)%256 = c%256 := by simp [Nat.mul_mod,z]
    omega
  have vals := fixed_divisors cf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vals
  have hc : c=18817 := by rcases vals with h|h|h|h|h|h|h|h <;> omega
  subst c
  have two : 2^a≡1 [MOD 15] := by
    obtain ⟨t,ht⟩ : 4∣a := by omega
    rw [ht,pow_mul]
    simpa using (show (2:ℕ)^4≡1 [MOD 15] by decide).pow t
  have zp : 257^j≡257^(j%4) [MOD 15] := by
    calc 257^j = 257^(j%4+4*(j/4)) := by rw [Nat.mod_add_div]
         _ ≡ 257^(j%4) [MOD 15] := by
           rw [pow_add,pow_mul]
           simpa using (Nat.ModEq.refl (257^(j%4))).mul ((show (257:ℕ)^4≡1 [MOD 15] by decide).pow (j/4))
  have mismatch : ¬4≡2*257^(j%4)*18817 [MOD 15] := by
    have b := Nat.mod_lt j (by decide : 0<4)
    interval_cases h : j%4 <;> decide
  apply mismatch
  calc 4 ≡ 1+258 [MOD 15] := by decide
       _ ≡ 2^a+258 [MOD 15] := two.symm.add_right _
       _ = 2*257^j*18817 := eq
       _ ≡ 2*257^(j%4)*18817 [MOD 15] := (zp.mul_left _).mul_right _

theorem two_dyadic_primes {a i j s c : ℕ} {P : Finset ℕ} (ha : 9≤a) (ar : a%16=8)
    (pr : ∀p∈P,607≤p ∧ p.Prime) (cf : c∣4196191)
    (ledger : j=1+∑r∈P,(r+1).factorization 257)
    (bal : (2^a+1)*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p)) :
    2≤P.card := by
  obtain ⟨C,split,_⟩ := binary_cofactor ar
  have lb := Nat.pow_le_pow_right (by decide : 0<2) ha
  have cgt : 1<C := by norm_num at lb; omega
  have dv := cofactor_dvd ar pr cf ledger bal split
  by_contra! bad
  by_cases zero : P.card=0
  · rw [card_eq_zero.mp zero] at dv
    simp at dv
    omega
  obtain ⟨q,rfl⟩ := card_eq_one.mp (by omega : P.card=1)
  simp only [prod_singleton] at dv
  have qp := (pr q (mem_singleton_self _)).2
  have same := ((Nat.dvd_prime qp).mp dv).resolve_left (by omega)
  subst C
  have seed : q∣2^a+1 := split ▸ dvd_mul_left _ _
  obtain ⟨d,_,_,qr,_⟩ := OMA.Weight257Constraints.seed_order_class ar qp seed
  have modq := (dvd_mul_right 32 d).trans qr
  have qpos := qp.two_le
  have cost := (dyadic_cost (by omega) pr cf bal).1
  simp only [sum_singleton] at cost
  have twice : 2∣q+1 := by omega
  have qv := Nat.prime_two.factorization_pos_of_dvd (n:=q+1) (by omega) twice
  have lt : ¬2≤(q+1).factorization 2 := by
    intro val
    have four := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=q+1) (by omega)).mpr val
    change 4∣q+1 at four
    omega
  have ieq : i=s+1 := by omega
  simp only [prod_singleton,split,ieq,pow_succ] at bal
  have cancel : (2^s*q)*(257*(q+1))=(2^s*q)*(2*257^j*c) := by linear_combination bal
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) qp.pos) cancel
  apply impossible_shift (j:=j) ha ar cf
  omega

end OMA.Weight257.SeedTransfer607
#print axioms OMA.Weight257.SeedTransfer607.two_dyadic_primes


namespace OMA.Weight257.SeedTransfer607
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem powers_three (n : ℕ) : 2^n%3=if n%2=0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

private theorem plain_residues (P : Finset ℕ) (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1) :
    (∏p∈P,p)≡1 [MOD 3] ∧ (∏p∈P,(p+1))≡2^P.card [MOD 3] := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p P off ih =>
    have hp := pr p (mem_insert_self _ _)
    have no3 : ¬3∣p := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp.2.1).mp h
      omega
    have residue : p≡1 [MOD 3] := by change p%3=1; omega
    obtain ⟨prev,plus⟩ := ih (fun q h => pr q (mem_insert_of_mem h))
    rw [prod_insert off,prod_insert off,card_insert_of_notMem off,pow_succ']
    exact ⟨by simpa using residue.mul prev,(residue.add_right 1).mul plus⟩

private theorem fixed_three {c : ℕ} (cf : c∣4196191) : c≡1 [MOD 3] := by
  have opts := fixed_divisors cf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem parity_balance {N i j s c : ℕ} {P : Finset ℕ} (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (cf : c∣4196191) (rem : N≡2 [MOD 3])
    (bal : N*2^s*(∏p∈P,(p+1))=2^i*257^j*c*(∏p∈P,p)) :
    (1+s+P.card)%2=(i+j)%2 := by
  obtain ⟨u,v⟩ := plain_residues P pr
  have left := (rem.mul (Nat.ModEq.refl (2^s))).mul v
  have right := (((Nat.ModEq.refl (2^i)).mul ((show 257≡2 [MOD 3] by decide).pow j)).mul (fixed_three cf)).mul u
  rw [bal] at left
  have red : 2^(1+s+P.card)≡2^(i+j) [MOD 3] := by
    simpa only [pow_add,pow_one,mul_one] using left.symm.trans right
  change 2^(1+s+P.card)%3=2^(i+j)%3 at red
  rw [powers_three,powers_three] at red
  split_ifs at red <;> omega

/-- Two ordinary primes on each side. An even assigned index consumes one more
unit of dyadic cost than the cardinality of the dyadic source. -/
theorem phase_and_sizes {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (ar : a%16=8) (ha : 9≤a) (da : (257^j:ℕ).log2≤a) (ep : 0<e) (index : 1024∣e) (je : j≤e)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (ledger : j=1+∑r∈U,(r+1).factorization 257)
    (wm : w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)} : Finset (ℕ×ℕ)))
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (companion : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    2≤U.card ∧ 2≤V.card ∧ U.card%2=V.card%2 ∧
      (257^j:ℕ).log2+w.1+U.card+((j+1)%2)≤a ∧
      (257^j:ℕ).log2+w.1+2+((j+1)%2)≤a := by
  have row : w.2∣4196191 ∧ 4196191/w.2∣4196191 ∧ w.1≤23 := by
    have h : ∀s∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)} : Finset (ℕ×ℕ)),
        s.2∣4196191 ∧ 4196191/s.2∣4196191 ∧ s.1≤23 := by decide +kernel
    exact h w wm
  have up (p : ℕ) (h : p∈U) := pr p (mem_union_left V h)
  have vp (p : ℕ) (h : p∈V) := pr p (mem_union_right U h)
  have twoU := two_dyadic_primes ha ar (fun p h => ⟨(up p h).1,(up p h).2.1⟩) row.1 ledger binary
  obtain ⟨q,hq,_,_,_,_,r,hr,lt,_⟩ := companion_edge ep index (fun p h => (vp p h).2.1) row.2.1 companion
  have twoV : 2≤V.card := one_lt_card.mpr ⟨r,hr,q,hq,lt.ne⟩
  have cr := (dyadic_cost (by omega) (fun p h => ⟨(up p h).1,(up p h).2.1⟩) row.1 binary).2
  have ures : 2^a+1≡2 [MOD 3] := by
    have pow : 2^a%3=1 := by rw [powers_three,if_pos (by omega)]
    change (2^a+1)%3=2
    omega
  have vres : 257^e+1≡2 [MOD 3] := by
    have z : 257^e≡2^e [MOD 3] := (show 257≡2 [MOD 3] by decide).pow e
    have pow : 2^e%3=1 := by rw [powers_three,if_pos (by omega)]
    change 257^e%3=2^e%3 at z
    change (257^e+1)%3=2
    omega
  have pu := parity_balance (fun p h => ⟨(up p h).1,(up p h).2.1,(up p h).2.2.1⟩) row.1 ures binary
  have pv := parity_balance (fun p h => ⟨(vp p h).1,(vp p h).2.1,(vp p h).2.2.1⟩) row.2.1 vres companion
  have wh := row.2.2
  exact ⟨twoU,twoV,by omega,by omega,by omega⟩

end OMA.Weight257.SeedTransfer607
#print axioms OMA.Weight257.SeedTransfer607.phase_and_sizes

