import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

/-! Dyadic and odd-coindex obstructions in the ordinary 607 companion. -/
namespace OMA.Weight257High607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

def records : Finset (ℕ×ℕ) :=
  {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}

abbrev Companion (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1)) =
      2^((257^j).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)

abbrev Admissible (V : Finset ℕ) := ∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1

theorem lift_prime {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191)
    (dv : p∣(257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))) : p∈V := by
  have gr : 4196191/w.2∣4196191 := by
    have h : ∀w∈records,4196191/w.2∣4196191 := by decide +kernel
    exact h w wr
  rw [eq] at dv
  rcases (pp.dvd_mul).mp dv with dv|dp
  · rcases (pp.dvd_mul).mp dv with dv|dg
    · rcases (pp.dvd_mul).mp dv with db|dz
      · exact (off ((pp.dvd_of_dvd_pow db).trans (by decide : 2∣2*257*4196191))).elim
      · exact (off ((pp.dvd_of_dvd_pow dz).trans (by decide : 257∣2*257*4196191))).elim
    · exact (off ((dg.trans gr).trans (by decide : 4196191∣2*257*4196191))).elim
  · obtain ⟨r,mem,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    exact (Nat.prime_dvd_prime_iff_eq pp (ok r mem).2.1).mp dr ▸ mem

theorem lift_seed {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191) (dv : p∣257^e+1) : p∈V :=
  lift_prime ok wr eq pp off ((dv.mul_right _).mul_right _)

theorem lift_child {j e p c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cp : c.Prime) (off : ¬c∣2*257*4196191) (pm : p∈V) (dv : c∣p+1) : c∈V :=
  lift_prime ok wr eq cp off ((dv.trans (dvd_prod_of_mem (fun x=>x+1) pm)).mul_left _)

theorem no_bad_divisor {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cop : q.Coprime (2*257*4196191)) (rem : q%3=2) : ¬q∣257^e+1 := by
  intro dv
  obtain ⟨p,pp,pq,h3⟩ := exists_prime_mod3 q rem
  have off := pp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pq)
  have m := lift_seed ok wr eq pp off (pq.trans dv)
  exact (ok p m).2.2.1 (by omega)

def squares (b q : ℕ) : ℕ → ℕ
  | 0 => b%q
  | k+1 => let x := squares b q k; (x*x)%q

theorem squares_eq (b q k : ℕ) : b^(2^k)%q=squares b q k := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

theorem witness {t m q : ℕ} (h : (squares (257^m) q t + 1)%q=0) :
    q∣257^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

theorem witness_for {b t m q : ℕ} (h : (squares (b^m) q t + 1)%q=0) :
    q∣b^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

theorem lift_index {b e q : ℕ} (dv : b∣e) (hit : q∣257^b+1)
    (reject : ¬q∣257^e+1) : 2*b∣e := by
  obtain ⟨k,hk⟩ := dv
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨s,hs⟩ := ev
    exact ⟨s,by rw [hk,hs]; ring⟩
  · apply (reject _).elim
    rw [hk,pow_mul]
    exact hit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^b) 1)

theorem seed_order {b e q t : ℕ} (qp : q.Prime) (big : 2<q)
    (phase : 2^t∣e) (divides : q∣b^e+1) : 2^(t+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact (2<q) := ⟨big⟩
  obtain ⟨k,hk⟩ := phase
  let x := (b : ZMod q)^k
  have z := (ZMod.natCast_eq_zero_iff (b^e+1) q).mpr divides
  rw [hk,Nat.mul_comm (2^t) k,pow_mul] at z
  push_cast at z
  have half : x^(2^t)=-1 := eq_neg_of_add_eq_zero_left z
  have whole : x^(2^(t+1))=1 := by rw [pow_succ 2,pow_mul,half]; norm_num
  have xpos : x≠0 := by
    intro zx
    rw [zx,zero_pow (by positivity : (2:ℕ)^t≠0)] at half
    exact (neg_ne_zero.mpr one_ne_zero) half.symm
  obtain ⟨l,le,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one whole)
  have endp : l=t+1 := by
    by_contra ne
    have low : l≤t := by omega
    have dv : orderOf x∣2^t := ord ▸ pow_dvd_pow 2 low
    exact ZMod.neg_one_ne_one (half.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dv))
  rw [endp] at ord
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xpos)


/-- The modular hit itself proves primality when its odd modulus falls below
the square of the smallest possible prime factor. -/
theorem prime_of_short_hit {b q t m : ℕ} (two : 2≤q) (odd : ¬2∣q)
    (short : q<(2^(t+1)+1)^2) (hit : q∣b^(2^t*m)+1) : q.Prime := by
  by_contra np
  have prime := Nat.minFac_prime (show q≠1 by omega)
  have div := Nat.minFac_dvd q
  have lower : 2<q.minFac := by
    have lo := prime.two_le
    by_contra! le
    have eq : q.minFac=2 := by omega
    exact odd (eq ▸ div)
  have order := seed_order prime lower (show 2^t∣2^t*m by exact dvd_mul_right _ _) (div.trans hit)
  have size := Nat.le_of_dvd (by omega : 0<q.minFac-1) order
  have floor : 2^(t+1)+1≤q.minFac := by omega
  have sq := Nat.minFac_sq_le_self (by omega : 0<q) np
  exact (not_lt_of_ge ((Nat.pow_le_pow_left floor 2).trans sq)) short

theorem no_small_child {j e q c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (cp : c.Prime)
    (off : ¬q∣2*257*4196191) (coff : ¬c∣2*257*4196191)
    (small : c<607) (edge : c∣q+1) : ¬q∣257^e+1 := by
  intro source
  have cm := lift_child ok wr eq cp coff (lift_seed ok wr eq qp off source) edge
  exact (not_le_of_gt small) (ok c cm).1

theorem no_grandchild {j e q b c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (bp : b.Prime) (cp : c.Prime)
    (off : ¬q∣2*257*4196191) (boff : ¬b∣2*257*4196191) (coff : ¬c∣2*257*4196191)
    (small : c<607) (one : b∣q+1) (two : c∣b+1) : ¬q∣257^e+1 := by
  intro source
  have bm := lift_child ok wr eq bp boff (lift_seed ok wr eq qp off source) one
  have cm := lift_child ok wr eq cp coff bm two
  exact (not_le_of_gt small) (ok c cm).1

/-- A witness on an odd-coindex sublayer excludes every odd multiple of its index. -/
theorem block_layer {e t m q : ℕ}
    (hit : q∣257^(2^t*m)+1) (ban : ¬q∣257^e+1)
    (cop : (2^t).Coprime m) (dy : 2^t∣e) (oddpart : m∣e) : 2^(t+1)∣e := by
  have d := lift_index (cop.mul_dvd_of_dvd_of_dvd dy oddpart) hit ban
  exact (show 2^(t+1)∣2*(2^t*m) from ⟨m,by rw [pow_succ]; ring⟩).trans d

end OMA.Weight257High607
#print axioms OMA.Weight257High607.prime_of_short_hit
#print axioms OMA.Weight257High607.no_small_child
#print axioms OMA.Weight257High607.block_layer
