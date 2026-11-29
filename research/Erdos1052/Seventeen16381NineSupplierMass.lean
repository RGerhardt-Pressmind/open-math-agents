import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1

/-! The Q-component in the three-repeated-prime branch with 16381. -/
namespace OMA.Triple16381
open Finset
private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem pair_supply {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (yr : y∣r^(n.factorization r)+1) (ys : y∣s^(n.factorization s)+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | s+1 => let r:=residue b m s; (r*r)%m

private theorem residue_eq (b m s : ℕ) : b^(2^s)%m=residue b m s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721
abbrev F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
abbrev rows : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
  (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}

structure Data (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
  lower : ∀p∈S, 25000≤p
  five : 5∣n
  small : ∀p : ℕ,p.Prime → p≠2 → p∣n → n.factorization p=1 → p<50000 → p∈insert 16381 F
  qmem : Q∈S
  expo : 4096∣n.factorization Q

private theorem simple {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (out : p∉S) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd D.perfect.2.ne' pn
  have no : ¬2≤n.factorization p := fun le => out ((D.kernel p).mpr
    ⟨pp,p2,(pp.pow_dvd_iff_le_factorization D.perfect.2.ne').mpr le⟩)
  omega

private theorem red_member {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (p5 : p≠5) (div : p∣n) (red : p%3=2) : p∈S := by
  by_contra outside
  have fiveOut : 5∉S := fun hm => (by decide : ¬25000≤5) (D.lower 5 hm)
  have fiveOne := simple D (by decide : Nat.Prime 5) (by decide) D.five fiveOut
  have one := simple D pp p2 div outside
  have k : 3∣p^(n.factorization p)+1 := by rw [one,pow_one]; omega
  have l : 3∣5^(n.factorization 5)+1 := by rw [fiveOne];decide
  have sq := pair_supply D.perfect pp div (by decide) D.five p5 k l
  have nd := (show Nat.Coprime (3^2) 2 from by decide).dvd_of_dvd_mul_left sq
  have inc := (D.kernel 3).mpr ⟨by decide,by decide,nd⟩
  exact (by decide : ¬25000≤3) (D.lower 3 inc)

private theorem qsource {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (hit : p∣Q^(n.factorization Q)+1) : p∣n := by
  have ⟨qp,_,sq⟩ := (D.kernel Q).mp D.qmem
  exact from_component D.perfect qp ((dvd_pow_self Q (by decide : 2≠0)).trans sq) pp p2 hit

private theorem no_small {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (bound : p<25000) (absent : p∉insert 16381 F) : ¬p∣n := by
  intro pn
  have out : p∉S := fun hm => (Nat.not_le_of_gt bound) (D.lower p hm)
  exact absent (D.small p pp p2 pn (simple D pp p2 pn out) (by omega))

private theorem in_by_child {n p c : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (cp : c.Prime) (c2 : c≠2) (d : c∣p+1) (off : ¬c∣n) : p∈S := by
  by_contra outside
  exact off (from_component D.perfect pp pn cp c2 (by rwa [simple D pp p2 pn outside,pow_one]))

private theorem dyadic_divisor {b e : ℕ} (pos : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  let u := e/2^(e.factorization 2)
  have nd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have eq : 2^(padicValNat 2 e)*u=e := by
    simpa only [u,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,eq] at d

namespace SeventeenPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end SeventeenPratt



private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime23 : Nat.Prime 23 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime149 : Nat.Prime 149 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime433 : Nat.Prime 433 := by decide +kernel

private theorem prime719 : Nat.Prime 719 := by decide +kernel

private theorem prime727 : Nat.Prime 727 := by decide +kernel

private theorem prime1153 : Nat.Prime 1153 := by decide +kernel

private theorem prime5197 : Nat.Prime 5197 := by
  apply SeventeenPratt.certify 5197 7 13 [2,2,3,433] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,3,433] : List ℕ), r=2 ∨ r=3 ∨ r=433 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime433
  · decide +kernel

private theorem prime9239 : Nat.Prime 9239 := by
  apply SeventeenPratt.certify 9239 19 14 [2,31,149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,31,149] : List ℕ), r=2 ∨ r=31 ∨ r=149 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime31
    · exact prime149
  · decide +kernel

private theorem prime40193 : Nat.Prime 40193 := by
  apply SeventeenPratt.certify 40193 3 16 [2,2,2,2,2,2,2,2,157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,157] : List ℕ), r=2 ∨ r=157 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime157
  · decide +kernel

private theorem prime166303 : Nat.Prime 166303 := by
  apply SeventeenPratt.certify 166303 7 18 [2,3,3,9239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,3,3,9239] : List ℕ), r=2 ∨ r=3 ∨ r=9239 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime9239
  · decide +kernel

private theorem prime75270673 : Nat.Prime 75270673 := by
  apply SeventeenPratt.certify 75270673 5 27 [2,2,2,2,3,3,719,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,3,3,719,727] : List ℕ), r=2 ∨ r=3 ∨ r=719 ∨ r=727 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime719
    · exact prime727
  · decide +kernel

private theorem prime201891841 : Nat.Prime 201891841 := by
  apply SeventeenPratt.certify 201891841 13 28 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,31,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,31,53] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=31 ∨ r=53 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime31
    · exact prime53
  · decide +kernel

private theorem start {n b t c : ℕ} {S : Finset ℕ} (D : Data n S) (bS : b∈S)
    (v : padicValNat 2 (n.factorization b)=t) (cp : c.Prime) (c2 : c≠2)
    (cert : (residue b c t+1)%c=0) : c∣n := by
  have ⟨bp,_,sq⟩ := (D.kernel b).mp bS
  have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
  have edge : c∣b^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,residue_eq,Nat.add_mod_mod]
    exact cert
  have natural := dyadic_divisor (b:=b) (bp.factorization_pos_of_dvd D.perfect.2.ne' bn)
  exact from_component D.perfect bp bn cp c2 (edge.trans (v ▸ natural))

private theorem excluded_t {n : ℕ} {S : Finset ℕ} (D : Data n S) (sh : S=insert 166303 {P,Q}) :
    8≤padicValNat 2 (n.factorization 166303) := by
  have zS : 166303∈S := sh ▸ by simp
  by_contra! low
  generalize ht : padicValNat 2 (n.factorization 166303)=t at low
  interval_cases t
  · have div := start (c:=5197) D zS ht prime5197 (by decide) (by decide +kernel)
    exact no_small D prime5197 (by decide) (by decide) (by decide) div
  · have div := start (c:=29) D zS ht prime29 (by decide) (by decide +kernel)
    exact no_small D prime29 (by decide) (by decide) (by decide) div
  · have div := start (c:=17) D zS ht prime17 (by decide) (by decide +kernel)
    exact no_small D prime17 (by decide) (by decide) (by decide) div
  · have div := start (c:=75270673) D zS ht prime75270673 (by decide) (by decide +kernel)
    have ord := simple D prime75270673 (by decide) div (sh ▸ (by decide))
    have next := from_component D.perfect prime75270673 div prime23 (by decide) (by rw [ord,pow_one];decide)
    exact no_small D prime23 (by decide) (by decide) (by decide) next
  · have div := start (c:=97) D zS ht prime97 (by decide) (by decide +kernel)
    exact no_small D prime97 (by decide) (by decide) (by decide) div
  · have div := start (c:=1153) D zS ht prime1153 (by decide) (by decide +kernel)
    exact no_small D prime1153 (by decide) (by decide) (by decide) div
  · have div := start (c:=40193) D zS ht prime40193 (by decide) (by decide +kernel)
    have ord := simple D prime40193 (by decide) div (sh ▸ (by decide))
    exact (by decide : 40193∉insert 16381 F) (D.small 40193 prime40193 (by decide) div ord (by decide))
  · have div := start (c:=257) D zS ht prime257 (by decide) (by decide +kernel)
    exact no_small D prime257 (by decide) (by decide) (by decide) div

private theorem odd_period {b z d : ℕ} (zp : z.Prime) (z2 : z≠2) (odd : Odd d)
    (pos : b^d%z=1) (e : ℕ) : ¬z∣b^e+1 := by
  let : Fact z.Prime := ⟨zp⟩
  have one : (b:ZMod z)^d=1 := by
    have w := (ZMod.natCast_eq_natCast_iff' (b^d) 1 z).mpr (by simpa only [Nat.mod_eq_of_lt zp.one_lt] using pos)
    simpa only [Nat.cast_pow,Nat.cast_one] using w
  intro hit
  have neg : (b:ZMod z)^e= -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  have eq : ((b:ZMod z)^d)^e=((b:ZMod z)^e)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [one,one_pow,neg,odd.neg_one_pow] at eq
  have nd : ¬z∣2 := fun dv => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp dv)
  apply nd ((ZMod.natCast_eq_zero_iff 2 z).mp ?_)
  push_cast
  linear_combination eq

private theorem absent {b d : ℕ} (bits : ℕ) (bound : d<2^bits) (odd : Odd d)
    (cert : SeventeenPratt.modPow 166303 b bits d=1) (e : ℕ) : ¬166303∣b^e+1 :=
  odd_period prime166303 (by decide) odd
    ((SeventeenPratt.modPow_correct 166303 b bits d (by decide) bound).symm.trans cert) e

set_option maxRecDepth 4096 in

/-- In phase nine, all but one copy of the third repeated prime have to come
from ordinary components outside the three repeated primes and the first
known supplier. The whole residual sum is at least 255. -/
theorem nine_allocation {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (sh : S=insert 166303 {P,Q}) (nine : padicValNat 2 (n.factorization P)=9) :
    let U:=n.primeFactors.filter (fun r => r∉({2,P,Q,166303,201891841}:Finset ℕ))
    256∣n.factorization 166303 ∧
    201891841∈n.primeFactors ∧ n.factorization 201891841=1 ∧
    (∑r∈U,(r+1).factorization 166303)+1=n.factorization 166303 ∧
    255≤∑r∈U,(r+1).factorization 166303 ∧
    ∃r∈U,166303∣r+1 := by
  let G : Finset ℕ:={2,P,Q,166303,201891841}
  let U:=n.primeFactors.filter (fun r => r∉G)
  let W (r : ℕ):=(1+r^(n.factorization r)).factorization 166303
  have pS : P∈S := sh ▸ (by simp)
  have zS : 166303∈S := sh ▸ (by simp)
  have zn := (D.kernel 166303).mp zS
  have vz := (prime166303.pow_dvd_iff_le_factorization D.perfect.2.ne').mp zn.2.2
  have pow : 256∣n.factorization 166303 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : (2:ℕ)≠1) (by omega)).mpr (excluded_t D sh)
  have height := Nat.le_of_dvd (by omega : 0<n.factorization 166303) pow
  have rn := start (c:=201891841) D pS nine prime201891841 (by decide) (by decide +kernel)
  have mr := Nat.mem_primeFactors.mpr ⟨prime201891841,rn,D.perfect.2.ne'⟩
  have ro := simple D prime201891841 (by decide) rn (sh ▸ (by decide))
  have w2 : W 2=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.add_comm .. ▸
    absent (b:=2) (d:=27717) 15 (by decide) (by decide) (by decide +kernel) _)
  have wp : W P=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.add_comm .. ▸
    absent (b:=P) (d:=83151) 17 (by decide) (by decide) (by decide +kernel) _)
  have wq : W Q=0 := Nat.factorization_eq_zero_of_not_dvd (Nat.add_comm .. ▸
    absent (b:=Q) (d:=27717) 15 (by decide) (by decide) (by decide +kernel) _)
  have wz : W 166303=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    exact prime166303.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self 166303 (by omega))).mpr dv)
  have wr : W 201891841=1 := by
    dsimp only [W]
    rw [ro,pow_one,Nat.factorization_def _ prime166303]
    decide +kernel
  have balance := congrArg (fun x : ℕ => x.factorization 166303)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul D.perfect)
  change (∏r∈n.primeFactors,(1+r^n.factorization r)).factorization 166303=(2*n).factorization 166303 at balance
  rw [Nat.factorization_prod_apply (fun i _ => (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _)).ne'),Nat.factorization_mul (by decide : (2:ℕ)≠0)
    D.perfect.2.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬166303∣2),zero_add] at balance
  change (∑r∈n.primeFactors,W r)=n.factorization 166303 at balance
  have reindex : (∑r∈n.primeFactors,W r)=(∑r∈U,(r+1).factorization 166303)+1 := by
    calc
      _ = ∑r∈n.primeFactors,((if r∉G then (r+1).factorization 166303 else 0)
        +(if r=201891841 then 1 else 0)) := by
          apply sum_congr rfl
          intro r hr
          by_cases mem : r∈G
          · simp only [G,mem_insert,mem_singleton] at mem
            rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp [G,w2,wp,wq,wz,wr,P,Q]
          · have noR : r≠201891841 := fun eq => mem (eq ▸ (by simp [G]))
            have ou : r∉S := by
              rw [sh]
              intro hy
              apply mem
              simp only [G,mem_insert,mem_singleton] at hy ⊢
              rcases hy with hz|hp|hq
              · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
              · exact Or.inr (Or.inl hp)
              · exact Or.inr (Or.inr (Or.inl hq))
            have div := Nat.mem_primeFactors.mp hr
            have ord := simple D div.1 (fun eq => mem (eq ▸ (by simp [G]))) div.2.1 ou
            simp [W,mem,ord,noR,add_comm 1]
      _ = _ := by simp [sum_add_distrib,U,sum_filter,mr]
  have bal:=reindex.symm.trans balance
  have lo : 255≤∑r∈U,(r+1).factorization 166303 := by omega
  refine ⟨pow,mr,ro,bal,lo,?_⟩
  by_contra! no
  have zero : (∑r∈U,(r+1).factorization 166303)=0 := sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd (no r hr)
  omega


/-- In the physical mass window, a second ordinary supplier reaches the square of 166303. -/
theorem nine_mass_supplier {n : ℕ} {S : Finset ℕ} (D : Data n S)
    (sh : S=insert 166303 {P,Q}) (nine : padicValNat 2 (n.factorization P)=9)
    (upper : (∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p)≤4398379319617/4398046511104) :
    ∃r∈n.primeFactors,r∉({2,P,Q,166303,201891841}:Finset ℕ) ∧
      n.factorization r=1 ∧ 166303∣r+1 ∧ 166303^2≤r+1 := by
  let Z:ℕ:=166303
  let G:Finset ℕ:={2,P,Q,166303,201891841}
  let U:=n.primeFactors.filter fun r=>r∉G
  let T:=U.filter fun r=>Z∣r+1
  let O:=(n.primeFactors.erase 2)\S
  let H:=O.filter fun p=>p<Z
  have pZ:Z.Prime:=prime166303
  have Udata {r:ℕ} (hr:r∈U) : r∈n.primeFactors ∧ r∉G ∧ n.factorization r=1 := by
    obtain ⟨mn,ng⟩:=mem_filter.mp hr
    have ou : r∉S := by
      rw [sh]
      intro hy
      apply ng
      simp only [G,mem_insert,mem_singleton] at hy ⊢
      rcases hy with hz|hp|hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl hz)))
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr (Or.inl hq))
    have pr:=Nat.mem_primeFactors.mp mn
    exact ⟨mn,ng,simple D pr.1 (fun eq=>ng (eq ▸ (by simp [G]))) pr.2.1 ou⟩
  obtain ⟨_,_,_,_,low,_⟩:=nine_allocation D sh nine
  change 255≤∑r∈U,(r+1).factorization Z at low
  by_contra! no
  have bound {r:ℕ} (hr:r∈T) : r+1<Z^2 := by
    obtain ⟨u,d⟩:=mem_filter.mp hr
    obtain ⟨rn,ng,ord⟩:=Udata u
    have := no r rn ng ord d
    dsimp [Z]
    omega
  have many : 255≤T.card := by
    have eq : (∑r∈U,(r+1).factorization Z)=T.card := by
      calc
        _=∑r∈U,(if Z∣r+1 then (1:ℕ) else 0) := by
          apply sum_congr rfl
          intro r u
          by_cases d : Z∣r+1
          · rw [if_pos d]
            have pos : 0<(r+1).factorization Z := pZ.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
            have b:=bound (mem_filter.mpr ⟨u,d⟩)
            have top : ¬2≤(r+1).factorization Z := by
              intro h
              have sq:Z^2∣r+1 := (pZ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h
              have sz:=Nat.le_of_dvd (Nat.succ_pos _) sq
              clear * - b sz
              omega
            clear * - pos top
            omega
          · rw [if_neg d,Nat.factorization_eq_zero_of_not_dvd d]
        _=T.card := by simp [T]
    exact eq ▸ low
  let charge (p:ℕ):=T.filter fun r=>p∣r+1
  have limit {c:ℕ} (hc:c∈H) : (charge c).card≤1 := by
    have ⟨co,_⟩:=mem_filter.mp hc
    have ⟨cn,cs⟩:=mem_sdiff.mp co
    have ⟨c2,cm⟩:=mem_erase.mp cn
    have cp:=Nat.prime_of_mem_primeFactors cm
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨tr,dr⟩:=mem_filter.mp hr
    obtain ⟨ts,ds⟩:=mem_filter.mp hs
    have ⟨mr,_,orr⟩:=Udata (mem_filter.mp tr).1
    have ⟨ms,_,ors⟩:=Udata (mem_filter.mp ts).1
    obtain ⟨rp,rn,_⟩:=Nat.mem_primeFactors.mp mr
    obtain ⟨sp,sn,_⟩:=Nat.mem_primeFactors.mp ms
    by_contra neq
    have dsq:=pair_supply D.perfect rp rn sp sn neq
      (show c∣r^(n.factorization r)+1 by rwa [orr,pow_one])
      (show c∣s^(n.factorization s)+1 by rwa [ors,pow_one])
    have cop : Nat.Coprime (c^2) 2 := ((Nat.coprime_primes cp Nat.prime_two).mpr c2).pow_left 2
    have cin := (D.kernel c).mpr ⟨cp,c2,cop.dvd_of_dvd_mul_left dsq⟩
    exact cs cin
  let B:=(range 18).image fun k=>Z*2^k-1
  have cover : T⊆B ∪ H.biUnion charge := by
    intro r tr
    obtain ⟨u,d⟩:=mem_filter.mp tr
    let m:=(r+1)/Z
    have mul : Z*m=r+1 := Nat.mul_div_cancel' d
    have small : m<Z := Nat.lt_of_mul_lt_mul_left (show Z*m<Z*Z from (by rw [mul,←pow_two];exact bound tr))
    have mpos : m≠0 := by intro h; rw [h,mul_zero] at mul;omega
    let V:=ordCompl[2] m
    by_cases dy : V=1
    · apply mem_union_left
      have val := Nat.ordProj_mul_ordCompl_eq_self m 2
      change 2^(m.factorization 2)*V=m at val
      rw [dy,mul_one] at val
      have bh : m.factorization 2<18 := by
        by_contra! big
        have hpow := Nat.pow_le_pow_right (by decide : 0<2) big
        have gt : Z<2^18 := by decide
        omega
      apply mem_image.mpr
      exact ⟨m.factorization 2,mem_range.mpr bh,by rw [val,mul];omega⟩
    · obtain ⟨p,pr,pv⟩:=Nat.exists_prime_and_dvd dy
      have pm:=pv.trans (Nat.ordCompl_dvd m 2)
      have p2:p≠2:=by rintro rfl;exact (Nat.not_dvd_ordCompl Nat.prime_two mpos) pv
      have dp:p∣r+1:=mul ▸ dvd_mul_of_dvd_right pm Z
      have rp:=Nat.mem_primeFactors.mp (Udata u).1
      have rn:=from_component D.perfect rp.1 rp.2.1 pr p2 (by rwa [(Udata u).2.2,pow_one])
      have ph:= (Nat.le_of_dvd (Nat.pos_of_ne_zero mpos) pm).trans_lt small
      have ou : p∉S := by
        rw [sh]
        intro inc
        simp only [mem_insert,mem_singleton] at inc
        rcases inc with rfl|rfl|rfl
        · exact (by decide : ¬166303<Z) ph
        · exact (by decide : ¬P<Z) ph
        · exact (by decide : ¬Q<Z) ph
      have mn:=Nat.mem_primeFactors.mpr ⟨pr,rn,D.perfect.2.ne'⟩
      have inH:p∈H:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨p2,mn⟩,ou⟩,ph⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,inH,mem_filter.mpr ⟨tr,dp⟩⟩)
  have cap:=card_le_card cover
  have union:=card_union_le B (H.biUnion charge)
  have cnt: B.card≤18 := card_image_le.trans (by simp)
  have one:=Finset.card_biUnion_le_card_mul H charge 1 (fun p h=>limit h)
  let B0:=O\F
  let L:=B0.filter fun p=>p<Z
  have ppos {p:ℕ} (pB:p∈B0) : 0<(p:ℚ) := by
    have pm := (mem_erase.mp (mem_sdiff.mp (mem_sdiff.mp pB).1).1).2
    exact_mod_cast (Nat.prime_of_mem_primeFactors pm).pos
  have sub : L⊆B0 := filter_subset _ _
  have large : (1+1/166303:ℚ)^L.card ≤ ∏p∈B0,(1+(p:ℚ))/p := calc
    _ = ∏p∈L,(1+1/166303:ℚ) := by simp
    _ ≤ ∏p∈L,(1+(p:ℚ))/p := Finset.prod_le_prod (fun _ _=>by norm_num) (by
      intro p pm
      have hp:=ppos (sub pm)
      have up:= (mem_filter.mp pm).2
      have hq : (p:ℚ)<166303 := by exact_mod_cast up
      field_simp
      linarith)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => (1+(p:ℚ))/p) sub
      (fun p pm=>div_nonneg (add_nonneg zero_le_one (ppos (sub pm)).le) (ppos (sub pm)).le) (by
      intro p pm _
      have hp:=ppos pm
      field_simp
      linarith)
  have cardSmall : L.card<17 := by
    by_contra! big
    have pows:=pow_le_pow_right₀ (by norm_num : (1:ℚ)≤1+1/166303) big
    have eq : (4398379319617:ℚ)/4398046511104<(1+1/166303)^17 := by norm_num
    exact (not_le_of_gt eq) (pows.trans (large.trans upper))
  have split : H⊆F∪L := by
    intro p ph
    obtain ⟨po,pz⟩:=mem_filter.mp ph
    by_cases pf:p∈F
    · exact mem_union_left _ pf
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,pf⟩,pz⟩)
  have countH: H.card≤F.card+L.card:=(card_le_card split).trans (card_union_le _ _)
  have size:F.card=9:=by decide
  clear * - many cap union cnt one countH size cardSmall
  omega

/-- The supplier height directly on the original registered triple-branch data. -/
theorem nine_mass_original :
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let v := padicValNat 2
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    let s := v (e Q)
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ v n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ P∈S ∧ Q∈S ∧
    (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s) ∧
    (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 16381 F) ∧ 16381∣ n
  let C (n : ℕ) (S : Finset ℕ) :=
    3≤ S.card ∧ S.card≤950 ∧ (∃z∈S\{P,Q},z<500006*(S.card-2)) ∧
    (v (n.factorization P)∈({18,24}:Finset ℕ) → v (n.factorization Q)∈({11,20,28}:Finset ℕ) →
      7≤ S.card ∧ (55∣ v n/128 → 11≤ S.card))
  let T (n : ℕ) (S : Finset ℕ) :=
    let a := v n
    let e := n.factorization
    let J : Finset ℕ := {3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}
    let E : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
      (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}
    (∑b∈S.filter (fun b => 16≤ v (e b)),((e b)/2^v (e b)).divisors.card)+46≤ a ∧
    (∀d∈J,¬d∣ a/128) ∧ (a=128 ∨ 2176≤ a) ∧ 4096∣ e Q ∧
    ∃z∈S,z.Prime ∧ 25000≤ z ∧ z≤500000 ∧ S=insert z {P,Q} ∧ (v (e P)=9 → z=166303) ∧
      (∀r∈S,r∣ Q^(e Q)+1 → r=z ∧ ∃t∈E,t.1=z ∧ e Q/4096%t.2.1=t.2.2)
  let M (n : ℕ) (S : Finset ℕ) :=
    let W := ∏p∈(n.primeFactors.erase 2\ S)\ F,(1+(p:ℚ))/p
    let e := n.factorization P
    1000075670/1000000000≤ W ∧ W≤4398379319617/4398046511104 ∧
    (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧ 16∣ e ∧ e%128≠64 ∧ e%256≠128 ∧ ¬19423∣ n
  ∀n S,R n S → C n S → S.card=3 → T n S → M n S → v (n.factorization P)=9 →
    ∃r∈n.primeFactors,r∉({2,P,Q,166303,201891841}:Finset ℕ) ∧ n.factorization r=1 ∧
      166303∣r+1 ∧ 166303^2≤r+1 := by
  dsimp only
  intro n S raw _ _ ex mass phase
  obtain ⟨hn,ker,floor,fixed,_,_,_,qm,_,loc,_⟩:=raw
  obtain ⟨_,_,_,dq,z,_,_,_,_,shape,select,_⟩:=ex
  have handle:=select phase
  subst z
  exact nine_mass_supplier ⟨hn,ker,fun p h=>(floor p h).1,fixed 5 (by decide),loc,qm,dq⟩ shape phase mass.2.1

end OMA.Triple16381
#print axioms OMA.Triple16381.nine_mass_supplier
#print axioms OMA.Triple16381.nine_mass_original
