import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-! A zero-ternary-charge forest has no mass just below 257/256. -/
namespace Thirteen43SmallSource
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

private def supportList : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]
private def possible : Finset ℕ := {1531,2251,3061,6007,6091,6121,8191,9007,9187,12241,16381,18013,24481,24571,26947,48991,72031,73327,73483,97927,98047}

private theorem finite_filter :
    ∀p∈supportList, 256<p → ¬3∣p+1 → ¬47∣p+1 → ¬281∣p+1 → p∈possible := by decide +kernel

private theorem checked_cap :
    mass possible*((100002:ℚ)/100000)^(possible.card+1)*(100002/99998)<2007/2000 := by
  norm_num [possible,mass,Finset.prod_insert,Finset.card_insert_of_notMem]

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 8192 in
theorem zero_gap {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)=0) (upper : mass S<257/256) :
    mass S<2007/2000 := by
  have cap : mass S≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) := upper.le.trans (by norm_num)
  have one : (∑p∈S,(p+1).factorization 3)≤1 := by omega
  obtain ⟨large,_,tail⟩ := PhiTenLaw.metric prime child unique one cap
  have pool := PhiTenLaw.finite prime child square one large
  have minimum {p : ℕ} (m : p∈S) : 256<p := by
    by_contra! h
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p m).1.pos
    have hp : (p:ℚ)≤256 := by exact_mod_cast h
    have lo := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,Finset.prod_singleton] at lo
    have bad : (1:ℚ)/256 ≤ 1/p := one_div_le_one_div_of_le pos hp
    linarith
  have no3 {p : ℕ} (m : p∈S) : ¬3∣p+1 := by
    intro edge
    have v : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have bound : (p+1).factorization 3 ≤ ∑q∈S,(q+1).factorization 3 :=
      single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) m
    rw [budget] at bound
    exact (Nat.not_lt_of_ge bound) v
  let T := S.filter (·≤100000)
  have incl : T⊆possible := by
    intro p mem
    obtain ⟨m,le⟩ := mem_filter.mp mem
    apply finite_filter _ (pool p m le) (minimum m) (no3 m)
    · intro edge
      exact no3 (child 47 (by decide) (by decide) (by decide) p m edge) (by decide)
    · intro edge
      exact no3 (child 281 (by decide) (by decide) (by decide) p m edge) (by decide)
  have c := Nat.add_le_add_right (Finset.card_le_card incl) 1
  have pw := pow_le_pow_right₀ (show 1≤((100002:ℚ)/100000) by norm_num) c
  have pos : 0≤ mass possible := Finset.prod_nonneg fun p _ => by positivity
  exact lt_of_le_of_lt (tail.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mass_mono incl) pw (by positivity) pos) (by norm_num))) checked_cap

end Thirteen43SmallSource



/- Every nontrivial divisor part (2^t+1)/257 takes the full ternary budget. -/
namespace Thirteen43SmallSource
open Finset

private theorem alternatives {s i j : ℕ} (hj : j ≤ 7)
    (lo : 255*2^s < 256*(2^i*3^j)) (hi : 8*(2^i*3^j) < 9*2^s) :
    (j=0 ∧ i=s) ∨ j=7 := by
  let d := Nat.log 2 (3^j)
  have low : 2^d ≤ 3^j := Nat.pow_log_le_self 2 (by positivity)
  have high : 3^j < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have blo : 2^(i+d) ≤ 2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ low
  have bhi : 2^i*3^j < 2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have hh : i+d < s+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  have ll : s < i+d+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  rcases (show s=i+d ∨ s=i+(d+1) by omega) with eq|eq
  · rw [eq,pow_add] at hi
    have hh' : 8*3^j < 9*2^d := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
    have finite : ∀ v : Fin 8, 8*3^v.val < 9*2^(Nat.log 2 (3^v.val)) →
        (v.val=0 ∧ Nat.log 2 (3^v.val)=0) ∨ v.val=7 := by decide +kernel
    rcases finite ⟨j,by omega⟩ hh' with ⟨zero,dd⟩|seven
    · left; refine ⟨zero,?_⟩; change d=0 at dd; omega
    · exact Or.inr seven
  · rw [eq,pow_add] at lo
    have low' : 255*2^(d+1) < 256*3^j := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lo
    have finite : ∀v : Fin 8, ¬255*2^(Nat.log 2 (3^v.val)+1) < 256*3^v.val := by decide +kernel
    exact (finite ⟨j,by omega⟩ low').elim

theorem takes_seven {t i j : ℕ} {S : Finset ℕ} (ht : 16 ≤ t) (hj : j ≤ 7) (dv : 257∣2^t+1)
    (pr : ∀p∈S,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : ((2^t+1)/257)*(∏p∈S,(p+1))=2^i*3^j*(∏p∈S,p))
    (cap : mass S ≤ 27/25) : j=7 := by
  let s := t-8
  have ts : t=s+8 := by dsimp [s]; omega
  have s8 : 8 ≤ s := by dsimp [s]; omega
  let K : ℚ := 2^s
  have kp : 0 < K := by dsimp [K]; positivity
  have kl : 256 ≤ K := by
    change (2:ℚ)^8 ≤ 2^s
    exact pow_le_pow_right₀ (by norm_num) s8
  have split : (2:ℚ)^t=256*K := by rw [ts,pow_add]; dsimp [K]; ring
  have val := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) bal
  change (((2^t+1)/257 : ℕ):ℚ)*mass S = ((2^i*3^j : ℕ):ℚ) at val
  have integral := Nat.mul_div_cancel' dv
  have req : (257:ℚ)*(((2^t+1)/257 : ℕ):ℚ)=(2:ℚ)^t+1 := by exact_mod_cast integral
  have eq : (256*K+1)*mass S=257*((2:ℚ)^i*3^j) := by
    rw [←split,←req,mul_assoc,val]; norm_cast
  have one : 1 ≤ mass S := ThirteenPhase.weight_one_le S
  have bpos : 0 ≤ 256*K+1 := by positivity
  have lower := mul_le_mul_of_nonneg_left one bpos
  have upper := mul_le_mul_of_nonneg_left cap bpos
  have lo : (255:ℚ)*K < 256*(2^i*3^j) := by nlinarith only [eq,lower,kp]
  have hi : 8*((2:ℚ)^i*3^j) < 9*K := by nlinarith only [eq,upper,kl]
  change (255:ℚ)*2^s < 256*(2^i*3^j) at lo
  change 8*((2:ℚ)^i*3^j) < 9*2^s at hi
  have loN : 255*2^s < 256*(2^i*3^j) := by exact_mod_cast lo
  have hiN : 8*(2^i*3^j) < 9*2^s := by exact_mod_cast hi
  rcases alternatives hj loN hiN with ⟨zero,is⟩|seven
  · have small : (256*K+1)*mass S=257*K := by simpa [zero,is,K] using eq
    have up : mass S < 257/256 := by
      by_contra! h
      have bad := mul_le_mul_of_nonneg_left h bpos
      nlinarith only [small,bad]
    have pv := ThirteenEleven.pool_valuation (fun p m => (pr p m).1) bal 3
    have no : 3∉S := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,add_zero,zero] at pv
    have budget : (∑p∈S,(p+1).factorization 3)=0 := by omega
    have forest := @ThirteenEleven.forest_facts S ((2^t+1)/257) i j (fun p m => (pr p m).1) bal
    have gap := zero_gap pr (fun c hc c2 c3 => (forest hc c2 c3).1)
      (fun c hc c2 c3 => (forest hc c2 c3).2.1) (fun c hc c2 c3 => (forest hc c2 c3).2.2.1) budget up
    have bad := mul_le_mul_of_nonneg_left gap.le bpos
    nlinarith only [small,bad,kl]
  · exact seven

end Thirteen43SmallSource



/- Reduced dyadic source factors of coprime odd index. -/
namespace Thirteen43SmallSource

def part (d : ℕ) := (256^d+1)/257

theorem base_dvd {d : ℕ} (od : Odd d) : 257 ∣ 256^d+1 := by
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 256 1

theorem part_eq {d : ℕ} (od : Odd d) : 257*part d=256^d+1 :=
  Nat.mul_div_cancel' (base_dvd od)

theorem divides_part {d u : ℕ} (odd : Odd u) (du : d∣u) : part d ∣ part u := by
  obtain ⟨v,eq⟩ := du
  have both := Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))
  have full : 256^d+1 ∣ 256^u+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using both.2.nat_add_dvd_pow_add_pow (256^d) 1
  rw [←part_eq both.1,←part_eq odd] at full
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257) full

private theorem divides_square {x c : ℕ} (pos : 1 ≤ x) (h : c∣x+1) : c∣x^2-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pos
  apply h.trans
  refine ⟨t,?_⟩
  have id : (1+t)^2=(1+t+1)*t+1 := by ring
  omega

private theorem not_mod_255 {c r : ℕ} (pc : c.Prime) (cr : c∣256^r+1) (hd : c∣255) : False := by
  have one : 256 ≡ 1 [MOD c] := (show 256 ≡ 1 [MOD 255] by decide).of_dvd hd
  have cong : 256^r+1 ≡ 2 [MOD c] := by simpa using (one.pow r).add_right 1
  have two : c∣2 := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr cr))
  have same := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp two
  exact (by decide : ¬2∣255) (same ▸ hd)

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) (clean : ¬257∣part u) : (part p).Coprime (part q) := by
  apply Nat.coprime_of_dvd
  intro c pc hp hq
  have odd_of {r : ℕ} (d : r∣u) : Odd r := by
    obtain ⟨v,eq⟩ := d
    exact (Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).1
  have whole {r : ℕ} (d : r∣u) (h : c∣part r) : c∣256^r+1 := by
    rw [←part_eq (odd_of d)]
    exact h.mul_left _
  have square {r : ℕ} (h : c∣256^r+1) : c∣256^(2*r)-1 := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact divides_square (Nat.one_le_of_lt (pow_pos (by decide : 0 < 256) r)) h
  have gcddiv := Nat.dvd_gcd (square (whole pu hp)) (square (whole qu hq))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at gcddiv
  change c∣255*257 at gcddiv
  rcases pc.dvd_mul.mp gcddiv with bad|bad
  · exact not_mod_255 pc (whole pu hp) bad
  · have same := (Nat.prime_dvd_prime_iff_eq pc (by decide : Nat.Prime 257)).mp bad
    exact clean ((same ▸ hp).trans (divides_part odd pu))

end Thirteen43SmallSource



/- The quotient a/8 is a prime power in the case 257 divides the seed. -/
namespace Thirteen43SmallSource
open Finset

private theorem dyadic (u : ℕ) : 2^(8*u)=256^u := by rw [pow_mul]; rfl

set_option maxRecDepth 4096 in
theorem erase_seed {u : ℕ} {U : Finset ℕ} (odd : Odd u) (floor : 16 ≤ 8*u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (bal : (2^(8*u)+1)*2^19*(∏p∈U,(p+1))=2^(8*u+1)*(3^8*43)*(∏p∈U,p)) :
    let R := U.erase 257
    (∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ ¬257∣part u ∧
    part u*(∏p∈R,(p+1))=2^(8*u-19)*3^7*(∏p∈R,p) ∧ mass R ≤ 27/25 := by
  let R := U.erase 257
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p m
    obtain ⟨a,b,_,_,bans⟩ := pr p (mem_of_mem_erase m)
    exact ⟨a,b,fun e => bans (by simp [e])⟩
  have pp : Nat.Prime 257 := by decide
  have hd : 257∣2^(8*u)+1 := by rw [dyadic]; exact base_dvd odd
  have mem : 257∈U := by
    have h := (hd.mul_right (2^19)).mul_right (∏p∈U,(p+1))
    rw [bal] at h
    rcases pp.dvd_mul.mp h with d|d
    · rcases pp.dvd_mul.mp d with d|d
      · exact ((by decide : ¬257∣2) (pp.dvd_of_dvd_pow d)).elim
      · exact ((by decide : ¬257∣3^8*43) d).elim
    · obtain ⟨q,m,e⟩ := pp.prime.exists_mem_finset_dvd d
      exact ((Nat.prime_dvd_prime_iff_eq pp (pr q m).1).mp e).symm ▸ m
  have hu : 19 ≤ 8*u := by obtain ⟨v,eq⟩ := odd; omega
  have norm : 8*u+1=(8*u-19)+20 := by omega
  have eq : part u*(∏p∈R,(p+1))=2^(8*u-19)*3^7*(∏p∈R,p) := by
    have h := bal
    rw [←mul_prod_erase U (fun p : ℕ => p+1) mem,
        ←mul_prod_erase U (fun p : ℕ => p) mem,dyadic,←part_eq odd,norm,pow_add] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 257*2^19*258)
    change 257*2^19*258*(part u*(∏p∈U.erase 257,(p+1)))=
      257*2^19*258*(2^(8*u-19)*3^7*(∏p∈U.erase 257,p))
    linear_combination h
  have clean : ¬257∣part u := fun h => (Finset.notMem_erase 257 U)
    (ThirteenEleven.source_divisor (fun p m => (rp p m).1) eq pp (by decide) (by decide) h)
  have ex : 8*u=(8*u-19)+19 := by omega
  have poweq : (2:ℚ)^(8*u) = 2^(8*u-19)*524288 := by
    conv_lhs => rw [ex,pow_add]
    norm_num
  have w := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) eq
  change (part u : ℚ)*mass R = ((2^(8*u-19)*3^7 : ℕ):ℚ) at w
  have pc : (257:ℚ)*(part u : ℚ)=(2:ℚ)^(8*u)+1 := by
    exact_mod_cast ((part_eq odd).trans (congrArg (·+1) (dyadic u).symm))
  have whole : ((2:ℚ)^(8*u-19)*524288+1)*mass R=562059*2^(8*u-19) := by
    rw [←poweq,←pc,mul_assoc,w]
    push_cast
    ring
  have cap : mass R ≤ 27/25 := by
    by_contra! neg
    have bad := mul_lt_mul_of_pos_left neg (show (0:ℚ)<2^(8*u-19)*524288+1 by positivity)
    have positive : (0:ℚ) ≤ 2^(8*u-19) := by positivity
    nlinarith only [whole,bad,positive]
  exact ⟨rp,clean,eq,cap⟩

theorem cannot_split {u n : ℕ} {R : Finset ℕ} (odd : Odd u)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) (clean : ¬257∣part u)
    (eq : part u*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p)) (cap : mass R ≤ 27/25)
    {p q : ℕ} (pbig : 2 ≤ p) (qbig : 2 ≤ q) (pu : p∣u) (qu : q∣u)
    (cop : p.Coprime q) : False := by
  have dvd := (coprime_parts odd pu qu cop clean).mul_dvd_of_dvd_of_dvd
    (divides_part odd pu) (divides_part odd qu)
  obtain ⟨D,du⟩ := dvd
  have triple : part p*(part q*D)*(∏p∈R,(p+1))=2^n*3^7*(∏p∈R,p) := by
    rw [←mul_assoc,←du]
    exact eq
  have get {d i j : ℕ} {S : Finset ℕ} (d2 : 2 ≤ d) (dU : d∣u) (jle : j ≤ 7)
      (sub : S⊆R) (src : part d*(∏p∈S,(p+1))=2^i*3^j*(∏p∈S,p)) : j=7 := by
    have od : Odd d := by obtain ⟨v,ev⟩ := dU; exact (Nat.odd_mul.mp (ev ▸ odd : Odd (d*v))).1
    apply takes_seven (t:=8*d) (i:=i) (S:=S) (by omega) jle
    · rw [dyadic]; exact base_dvd od
    · exact fun p m => pr p (sub m)
    · rw [dyadic]; exact src
    · exact (mass_mono sub).trans cap
  obtain ⟨X,sx,i,j,k,l,bx,cy,_,sum⟩ := ThirteenEleven.allocation pr triple
  have j7 := get pbig pu (by omega) sx bx
  have yp : ∀r∈R\X,r.Prime ∧ r≠2 ∧ r≠3 := fun r m => pr r (mem_sdiff.mp m).1
  obtain ⟨Y,sy,h,b,_,_,qy,_,_,sum2⟩ := ThirteenEleven.allocation yp cy
  have b7 := get qbig qu (by omega) (sy.trans Finset.sdiff_subset) qy
  omega

theorem prime_power {a : ℕ} {U : Finset ℕ} (floor : 16 ≤ a) (residue : a%16=8)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    IsPrimePow (a/8) := by
  let u := a/8
  have au : a=8*u := by dsimp [u]; omega
  have big : 2 ≤ u := by omega
  have odd : Odd u := ⟨a/16,by dsimp [u]; omega⟩
  have src := erase_seed (u:=u) (U:=U) odd (au ▸ floor) pr (au ▸ bal)
  obtain ⟨rp,clean,eq,cap⟩ := src
  change IsPrimePow u
  by_contra no
  obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le big).mp no
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp mp
  obtain ⟨qq,qu,_⟩ := Nat.mem_primeFactors.mp mq
  have cop := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))
  exact cannot_split odd rp clean eq cap pp.two_le qq.two_le pu qu cop

end Thirteen43SmallSource


#print axioms Thirteen43SmallSource.prime_power
