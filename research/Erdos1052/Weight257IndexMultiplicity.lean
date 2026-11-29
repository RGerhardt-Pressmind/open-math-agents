import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

/-!
# A multiplicity bound for the binary exponent in the 991 companion branch

For every witness to the hypotheses of Left to Solve #62857.H4, write
`m=a/8` and `H=j−1+44 v₁₉(w₂)+525 v₉₉₁(w₂)+320 v₁₇₈₃(w₂)`.
The final theorem proves `888 ω(m) ≤ H`, `444 Ω(m) ≤ H`, and the sharper
layer-by-layer sum. If the primes of `m` are at most `B ≥ 1`, then
`a ≤ 8 B^(H/444)`. Here all payments and H depend solely on the fixed companion V.

The proof reuses the odd-pool allocation originating with #48327, the QIndex
dyadic forest lemmas from #50486, and the earlier prime-forest work imported
by the registered parent. The numerical interval inequalities are verified
by the Lean kernel with explicit integer arithmetic.
-/

namespace OMA.Weight257Raw991
def F : Finset ℕ := {4111,7927,8191}
def indicator (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def blockTwos (S : Finset ℕ) : ℕ := 4*indicator 4111 S+3*indicator 7927 S+13*indicator 8191 S
end OMA.Weight257Raw991

/-
# Allocation of a product of two sources

Repeatedly move the greatest odd prime into the source divisible by it.
This generalizes the factor allocation in Left to Solve #48327 to an arbitrary odd multiplier.
-/

namespace OMA.OddPool
open Finset

private theorem split_source {R : Finset ℕ} {D F T : ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=T*(∏p∈R,p)) :
    ∃X⊆R,∃A B : ℕ,A*B=T ∧
      D*(∏p∈X,(p+1))=A*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=B*(∏p∈R\X,p) := by
  induction R using Finset.induction_on_max generalizing D F with
  | empty =>
    exact ⟨∅,Subset.rfl,D,F,by simpa using eq,by simp,by simp⟩
  | insert p S lt ih =>
    have ps : p∉S := fun h => (lt_irrefl p) (lt p h)
    have prime := (pr p (mem_insert_self ..)).1
    have pOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (pr p (mem_insert_self ..)).2)
    have ordinary (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 := pr q (mem_insert_of_mem m)
    simp only [prod_insert ps] at eq
    have noRest : ¬p∣∏q∈S,(q+1) := by
      intro bad
      obtain ⟨q,m,dv⟩ := prime.prime.exists_mem_finset_dvd bad
      have qOdd := Nat.odd_iff.mp ((ordinary q m).1.odd_of_ne_two (ordinary q m).2)
      have smaller := lt q m
      have lower := Nat.le_of_dvd (Nat.succ_pos q) dv
      omega
    have noSelf : ¬p∣p+1 := fun d => prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp d))
    have hit : p∣D*F*((p+1)*∏q∈S,(q+1)) := eq ▸ (dvd_mul_right p _).mul_left _
    have side := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right
      (fun other => (prime.dvd_mul.mp other).elim noSelf noRest))
    have remove {A B : ℕ} (bal : (p*A)*B*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q)) :
        (A*(p+1))*B*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bal
    rcases side with ⟨d,rfl⟩|⟨f,rfl⟩
    · obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary (remove eq)
      have px : p∉X := fun h => ps (sub h)
      have comp : insert p S \ insert p X=S\X := by
        ext t
        simp only [mem_sdiff,mem_insert]
        by_cases same : t=p
        · subst t; simp [ps]
        · simp [same]
      refine ⟨insert p X,insert_subset_insert p sub,A,B,total,?_,by simpa only [comp] using right⟩
      simp only [prod_insert px]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) left
    · have flip : (p*f)*D*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using eq
      have rest : D*(f*(p+1))*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using remove flip
      obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary rest
      have px : p∉X := fun h => ps (sub h)
      have pc : p∉S\X := fun h => ps (mem_sdiff.mp h).1
      refine ⟨X,sub.trans (subset_insert _ _),A,B,total,left,?_⟩
      rw [insert_sdiff_of_notMem _ px]
      simp only [prod_insert pc]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) right

/-- The four terminal factors include the exact complementary binary exponents and odd multipliers. -/
theorem allocate {R : Finset ℕ} {D F I G : ℕ} (oddG : Odd G)
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=2^I*G*(∏p∈R,p)) :
    ∃ X⊆R,∃ i k g h : ℕ,i+k=I ∧ g*h=G ∧ 0<g ∧ 0<h ∧ Odd g ∧ Odd h ∧
      D*(∏p∈X,(p+1))=2^i*g*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=2^k*h*(∏p∈R\X,p) := by
  obtain ⟨X,sub,A,B,total,left,right⟩ := split_source pr eq
  have dvd : A∣2^I*G := total ▸ dvd_mul_right A B
  obtain ⟨a,g,da,dg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨h,gh⟩ := dg
  have oddBoth := Nat.odd_mul.mp (show Odd (g*h) from gh ▸ oddG)
  have gpos : 0<g := by obtain ⟨l,hl⟩ := oddBoth.1; omega
  have hpos : 0<h := by obtain ⟨l,hl⟩ := oddBoth.2; omega
  have ik : i+(I-i)=I := by omega
  have other : B=2^(I-i)*h := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*g)
    rw [total,gh]
    conv_lhs => rw [← ik,pow_add]
    ring
  exact ⟨X,sub,i,I-i,g,h,ik,gh.symm,gpos,hpos,oddBoth.1,oddBoth.2,left,by simpa only [other] using right⟩

end OMA.OddPool

/- Reduced dyadic source factors of coprime odd index. -/
namespace OMA.QIndex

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

/-- A reduced alternating geometric sum of odd length is that length modulo 257. -/
theorem part_mod {d : ℕ} (od : Odd d) : part d ≡ d [MOD 257] := by
  obtain ⟨k,rfl⟩ := od
  induction k with
  | zero => decide
  | succ k ih =>
    let t := 2*k+1
    have ot : Odd t := ⟨k,rfl⟩
    have os : Odd (t+2) := ⟨k+1, by dsimp [t]; omega⟩
    have first := part_eq ot
    have next := part_eq os
    rw [pow_add] at next
    change 257*part (t+2)=256^t*65536+1 at next
    have recurrence : part (t+2)+255=65536*part t := by omega
    have same : part (t+2)+255 ≡ t [MOD 257] := by
      rw [recurrence]
      simpa only [one_mul] using (show 65536 ≡ 1 [MOD 257] by decide).mul ih
    have back := same.add_right 2
    rw [Nat.add_assoc] at back
    change part (t+2)+257 ≡ t+2 [MOD 257] at back
    have cancel : part (t+2)+257 ≡ part (t+2) [MOD 257] := Nat.modEq_iff_dvd.mpr (by simp)
    have : part (t+2) ≡ t+2 [MOD 257] := cancel.symm.trans back
    exact this

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) : (part p).Coprime (part q) := by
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
    subst c
    have pd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of pu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp))
    have qd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of qu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq))
    have bad := Nat.dvd_gcd pd qd
    rw [cp.gcd_eq_one] at bad
    exact (by decide : ¬257∣1) bad

private theorem div_three_square {p : ℕ} (good : ¬3∣p) : 3∣8*p^2+1 := by
  have small := Nat.mod_lt p (by decide : 0 < 3)
  have off : p%3≠0 := fun h => good (Nat.dvd_of_mod_eq_zero h)
  have cases : p%3=1 ∨ p%3=2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases cases with d|d <;> rw [d]

/-- If every proper divisor forces the indicated Mersenne prime, a prime power
index has exponent at most two. The result also records the forced leaf. -/
theorem of_prime_power {u : ℕ} {R : Finset ℕ} (pow : IsPrimePow u)
    (proper_leaf : ∀d, 2≤d → d∣u → d<u → 2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  obtain ⟨p,k,pp,positive,pk⟩ := (isPrimePow_nat_iff u).mp pow
  have div : p∣u := pk ▸ dvd_pow_self p positive.ne'
  by_cases one : k=1
  · left
    rw [one,pow_one] at pk
    exact pk ▸ pp
  have lower : p<u := by
    rw [←pk]
    simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (show 1<k by omega)
  obtain ⟨mem,mers⟩ := proper_leaf p pp.two_le div lower
  have idx := Nat.Prime.of_mersenne mers
  have p3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    subst p
    exact (by decide : ¬(8*3+1 : ℕ).Prime) idx
  have k2 : k=2 := by
    by_contra ne
    have gt : 2<k := by omega
    have sub : p^2∣u := pk ▸ (pow_dvd_pow p gt.le)
    have low : p^2<u := pk ▸ pow_lt_pow_right₀ pp.one_lt gt
    have big : 2≤p^2 := (Nat.le_self_pow (by decide) p).trans' pp.two_le
    have bad := Nat.Prime.of_mersenne ((proper_leaf _ big sub low).2)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three bad).mp (div_three_square p3)
    omega
  have index : ¬3∣8*p+1 := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three idx).mp d
    have := pp.two_le
    omega
  exact Or.inr ⟨p,pp,by simpa [k2] using pk.symm,by omega,idx,mem,mers⟩

end OMA.QIndex

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end OMA.QIndex

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.QIndex
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

/-- A pure complementary factor of the reduced binary seed forces the leaf
of Mersenne exponent 8d+1 in its own denominator. -/
theorem pure_leaf {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  apply tail_forces_leaf (by omega : 16≤8*d) (show Even (8*d) from ⟨4*d,by omega⟩) k4 pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QIndex

/- Exact recovery of the pre-normalized sources. A wrong floor loses more than the joint mass permits. -/
namespace OMA.Weight257Large
open Finset
open OMA.Weight257Raw991 (F indicator blockTwos)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

abbrev P (S : Finset ℕ) := ∏p∈S,p
abbrev M (S : Finset ℕ) := ∏p∈S,(p+1)
abbrev records : Finset (ℕ×ℕ) :=
  {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
private abbrev eff (g k : ℕ) := (g/991^k)*991^k

private theorem block (S : Finset ℕ) (s : S⊆F) :
    M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by
  have tab : ∀S∈F.powerset,M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by decide +kernel
  exact tab S (mem_powerset.mpr s)

private theorem split (S T : Finset ℕ) (f : ℕ→ℕ) :
    (∏p∈S,f p)=(∏p∈T∩S,f p)*(∏p∈S\T,f p) := by
  calc _ = ∏p∈(S\T)∪(S∩T),f p := by rw [sdiff_union_inter]
       _ = _ := by rw [prod_union (disjoint_sdiff_inter _ _),inter_comm S T]; exact Nat.mul_comm _ _

private theorem attach {S : Finset ℕ} {T h i z g : ℕ} (enough : indicator 4111 (F∩S)≤z)
    (eq : T*2^(h+blockTwos (F∩S))*M (S\F) =
      2^i*257^(z-indicator 4111 (F∩S))*(g/991^(indicator 7927 (F∩S)))*P (F∩S)*P (S\F)) :
    T*2^h*M S=2^i*257^z*eff g (indicator 7927 (F∩S))*P S := by
  let B:=F∩S
  have blockB := block B inter_subset_left
  have sum : 257^z=257^(z-indicator 4111 B)*257^(indicator 4111 B) := by rw [←pow_add,Nat.sub_add_cancel enough]
  have cutM : M S=M B*M (S\F) := split S F (fun p=>p+1)
  have cutP : P S=P B*P (S\F) := split S F (fun p=>p)
  calc _ = (T*2^(h+blockTwos B)*M (S\F))*(257^(indicator 4111 B)*991^(indicator 7927 B)) := by
            rw [cutM,blockB,pow_add]; ring
       _ = _ := by rw [eq,sum,cutP]; unfold eff; change _=2^i*(257^(z-indicator 4111 B)*257^(indicator 4111 B))*((g/991^(indicator 7927 B))*991^(indicator 7927 B))*(P B*P (S\F)); ring

theorem mass_le (S : Finset ℕ) : P S≤M S := prod_le_prod' (fun p _ => Nat.le_succ p)

private theorem mass_pos {S : Finset ℕ} (pr : ∀p∈S,0<p) : 0<P S := prod_pos pr

private theorem mass_global {a e d j h g t : ℕ} {U V : Finset ℕ}
    (da : d≤a) (je : j≤e) (hu : h≤26) (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (left : (2^a+1)*2^h*M U=2^(a-d)*257^j*g*P U)
    (right : (257^e+1)*2^(26-h)*M V=2^(d+1)*257^(e-j)*t*P V) :
    33554432*(M U*M V)<g*t*(P U*P V) := by
  have powers : 2^h*2^(26-h)=2^26 := by rw [←pow_add,Nat.add_sub_of_le hu]
  have I : 2^(a-d)*2^(d+1)=2^(a+1) := by rw [←pow_add]; congr 1; omega
  have J : 257^j*257^(e-j)=257^e := by rw [←pow_add,Nat.add_sub_of_le je]
  have both : (2^a+1)*(257^e+1)*2^26*(M U*M V)=2^(a+1)*257^e*(g*t)*(P U*P V) := by
    calc _ = ((2^a+1)*2^h*M U)*((257^e+1)*2^(26-h)*M V) := by rw [←powers]; ring
         _ = (2^(a-d)*2^(d+1))*(257^j*257^(e-j))*(g*t)*(P U*P V) := by rw [left,right]; ring
         _ = _ := by rw [I,J]
  have mup := lt_of_lt_of_le (mass_pos up) (mass_le U)
  have mvp := lt_of_lt_of_le (mass_pos vp) (mass_le V)
  have gap : 2^a*257^e<(2^a+1)*(257^e+1) := by
    calc _ ≤ 2^a*(257^e+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
         _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(a+1)*257^e)
  calc _ = 2^a*257^e*2^26*(M U*M V) := by rw [pow_succ 2]; ring
       _ < (2^a+1)*(257^e+1)*2^26*(M U*M V) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gap (by positivity)) (Nat.mul_pos mup mvp)
       _ = _ := by rw [both]; ring

private theorem subset_mass {U V : Finset ℕ} (all : 33554432*(M U*M V)<33572107*(P U*P V)) {S : Finset ℕ} (sub : S⊆U) :
    33554432*M S<33572107*P S := by
  have along : U∩S=S := inter_eq_right.mpr sub
  have pcut : P U=P S*P (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p)
  have mcut : M U=M S*M (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p+1)
  by_contra! no
  have left := Nat.mul_le_mul no (Nat.mul_le_mul (mass_le (U\S)) (mass_le V))
  rw [pcut,mcut] at all
  exact (not_lt_of_ge (by simpa only [Nat.mul_assoc] using left)) (by simpa only [Nat.mul_assoc] using all)

abbrev Raw (a e j : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*M U=2^(a-(257^j:ℕ).log2)*257^j*w.2*P U ∧
  (257^e+1)*2^(26-w.1)*M V=2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*P V

theorem recover {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (big : 0<j) (da : (257^j:ℕ).log2≤a) (je : j≤e)
    (ej : e=j+∑p∈V,(p+1).factorization 257)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p) (wr : w∈records)
    (l : (2^a+1)*2^(w.1+blockTwos (F∩U))*M (U\F) =
      2^(a-(257^j:ℕ).log2)*257^(j-indicator 4111 (F∩U))*(w.2/991^(indicator 7927 (F∩U)))*P (F∩U)*P (U\F))
    (r : (257^e+1)*2^(26-w.1+blockTwos (F∩V))*M (V\F) =
      2^((257^j:ℕ).log2+1)*257^(e-j-indicator 4111 (F∩V))*((33572107/w.2)/991^(indicator 7927 (F∩V)))*P (F∩V)*P (V\F)) :
    Raw a e j U V w ∧ (∀S⊆U,33554432*M S<33572107*P S) := by
  have hu : indicator 4111 (F∩U)≤j := by unfold indicator; split <;> omega
  have hv : indicator 4111 (F∩V)≤e-j := by
    by_cases m : 4111∈V
    · have charge := single_le_sum (s:=V) (f:=fun p:ℕ=>(p+1).factorization 257) (fun _ _ => Nat.zero_le _) m
      rw [show (4111+1:ℕ).factorization 257=1 by decide +kernel] at charge
      have positive : 1≤e-j := by omega
      simpa [indicator,F,m] using positive
    · simp [indicator,F,m]
  have left := attach hu l
  have right := attach hv r
  have hw : ∀w∈records,w.1≤26 := by decide +kernel
  have mg := mass_global da je (hw _ wr) up vp left right
  have base : P U*P V≤M U*M V := Nat.mul_le_mul (mass_le U) (mass_le V)
  have paid : 33554432<eff w.2 (indicator 7927 (F∩U))*eff (33572107/w.2) (indicator 7927 (F∩V)) := by
    by_contra! lo
    exact (not_lt_of_ge (Nat.mul_le_mul lo base)) mg
  have table : ∀w∈records,∀b∈([0,1]:List ℕ),∀c∈([0,1]:List ℕ),
      33554432<eff w.2 b*eff (33572107/w.2) c →
      eff w.2 b=w.2 ∧ eff (33572107/w.2) c=33572107/w.2 ∧ w.2*(33572107/w.2)=33572107 := by decide +kernel
  have ib (S : Finset ℕ) : indicator 7927 S∈([0,1]:List ℕ) := by unfold indicator; split <;> decide
  obtain ⟨g,h,gh⟩ := table _ wr _ (ib _) _ (ib _) paid
  rw [g] at left
  rw [h] at right
  rw [g,h,gh] at mg
  exact ⟨⟨left,right⟩,fun _ sub => subset_mass mg sub⟩

end OMA.Weight257Large

/- An odd 257 source close to a binary power has a large 257-adic charge. -/
namespace OMA.Weight257Large
open Finset

def cost (n : ℕ) := n.factorization 257+44*n.factorization 19+525*n.factorization 991+320*n.factorization 1783

theorem cost_mul {a b : ℕ} (ap : 0<a) (bp : 0<b) : cost (a*b)=cost a+cost b := by
  simp only [cost,Nat.factorization_mul ap.ne' bp.ne',Finsupp.add_apply]
  omega

def heads : List ℕ := [1,19,991,1783,18829,33877,1766953,33572107]

/-- A whole interval is certified by its two endpoints since (257/256)^n increases. -/
private theorem transferable {l n : ℕ} (low : l≤n) : 257^l*256^n≤257^n*256^l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [pow_add,pow_add]
  have h := Nat.mul_le_mul_left (257^l*256^l) (Nat.pow_le_pow_left (by decide : 256≤257) k)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem band {c l h s n : ℕ} (low : l≤n) (high : n≤h)
    (lower : 5003*(256^l*2^s)≤5000*(257^l*c))
    (upper : 10001*(257^h*c)≤10000*(256^h*2^(s+1))) :
    5003*2^(257^n*c:ℕ).log2≤5000*(257^n*c) ∧
    10001*(257^n*c)≤10000*2^((257^n*c:ℕ).log2+1) := by
  have mn := transferable low
  have mx := transferable high
  have L : 5003*(256^n*2^s)≤5000*(257^n*c) := by
    refine Nat.le_of_mul_le_mul_right (c:=256^l) ?_ (by positivity)
    calc _ = (5003*(256^l*2^s))*256^n := by ring
         _ ≤ (5000*(257^l*c))*256^n := Nat.mul_le_mul_right _ lower
         _ = (5000*c)*(257^l*256^n) := by ring
         _ ≤ (5000*c)*(257^n*256^l) := Nat.mul_le_mul_left _ mn
         _ = _ := by ring
  have H : 10001*(257^n*c)≤10000*(256^n*2^(s+1)) := by
    refine Nat.le_of_mul_le_mul_right (c:=256^h) ?_ (by positivity)
    calc _ = (10001*c)*(257^n*256^h) := by ring
         _ ≤ (10001*c)*(257^h*256^n) := Nat.mul_le_mul_left _ mx
         _ = (10001*(257^h*c))*256^n := by ring
         _ ≤ (10000*(256^h*2^(s+1)))*256^n := Nat.mul_le_mul_right _ upper
         _ = _ := by ring
  have bin : 256^n*2^s=2^(8*n+s) := by rw [pow_add,pow_mul];rfl
  have bin1 : 256^n*2^(s+1)=2^(8*n+s+1) := by rw [pow_succ 2 s,pow_succ 2 (8*n+s),←bin];ring
  rw [bin] at L
  rw [bin1] at H
  have pos : 0<2^(8*n+s) := by positivity
  have lo : 2^(8*n+s)≤257^n*c := by omega
  have hi : 257^n*c<2^(8*n+s+1) := by omega
  have ly : (257^n*c:ℕ).log2=8*n+s := by rw [Nat.log2_eq_log_two]; exact Nat.log_eq_of_pow_le_of_lt_pow lo hi
  rw [ly]
  exact ⟨L,H⟩

private def bandClaim (c n : ℕ) : Prop :=
  5003*2^(257^n*c:ℕ).log2≤5000*(257^n*c) ∧
  10001*(257^n*c)≤10000*2^((257^n*c:ℕ).log2+1)

set_option maxRecDepth 32000
set_option maxHeartbeats 1000000
private theorem group_1 {n : ℕ} (pos : 1≤n) (low : n≤888) : bandClaim 1 n := by
  by_cases h177 : n≤177
  · exact band (c:=1) (l:=1) (h:=177) (s:=0) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h355 : n≤355
  · exact band (c:=1) (l:=178) (h:=355) (s:=1) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h533 : n≤533
  · exact band (c:=1) (l:=356) (h:=533) (s:=2) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h711 : n≤711
  · exact band (c:=1) (l:=534) (h:=711) (s:=3) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=1) (l:=712) (h:=888) (s:=4) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_19 {n : ℕ} (pos : 1≤n) (low : n≤844) : bandClaim 19 n := by
  by_cases h133 : n≤133
  · exact band (c:=19) (l:=1) (h:=133) (s:=4) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h311 : n≤311
  · exact band (c:=19) (l:=134) (h:=311) (s:=5) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h489 : n≤489
  · exact band (c:=19) (l:=312) (h:=489) (s:=6) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h667 : n≤667
  · exact band (c:=19) (l:=490) (h:=667) (s:=7) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=19) (l:=668) (h:=844) (s:=8) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_991 {n : ℕ} (pos : 1≤n) (low : n≤363) : bandClaim 991 n := by
  by_cases h8 : n≤8
  · exact band (c:=991) (l:=1) (h:=8) (s:=9) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h186 : n≤186
  · exact band (c:=991) (l:=9) (h:=186) (s:=10) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=991) (l:=187) (h:=363) (s:=11) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_1783 {n : ℕ} (pos : 1≤n) (low : n≤568) : bandClaim 1783 n := by
  by_cases h35 : n≤35
  · exact band (c:=1783) (l:=1) (h:=35) (s:=10) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h213 : n≤213
  · exact band (c:=1783) (l:=36) (h:=213) (s:=11) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h391 : n≤391
  · exact band (c:=1783) (l:=214) (h:=391) (s:=12) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=1783) (l:=392) (h:=568) (s:=13) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_18829 {n : ℕ} (pos : 1≤n) (low : n≤319) : bandClaim 18829 n := by
  by_cases h142 : n≤142
  · exact band (c:=18829) (l:=1) (h:=142) (s:=14) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=18829) (l:=143) (h:=319) (s:=15) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_33877 {n : ℕ} (pos : 1≤n) (low : n≤524) : bandClaim 33877 n := by
  by_cases h169 : n≤169
  · exact band (c:=33877) (l:=1) (h:=169) (s:=15) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  by_cases h347 : n≤347
  · exact band (c:=33877) (l:=170) (h:=347) (s:=16) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
  exact band (c:=33877) (l:=348) (h:=524) (s:=17) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
private theorem group_1766953 {n : ℕ} (pos : 1≤n) (low : n≤43) : bandClaim 1766953 n := by
  exact band (c:=1766953) (l:=1) (h:=43) (s:=20) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
theorem sparse_band {n c : ℕ} (pos : 1≤n) (hc : c∈heads) (cheap : n+cost c≤888) :
  5003*2^(257^n*c:ℕ).log2≤5000*(257^n*c) ∧
  10001*(257^n*c)≤10000*2^((257^n*c:ℕ).log2+1) := by
  have tab : ∀c∈heads,(c=1 ∧ cost c=0) ∨ (c=19 ∧ cost c=44) ∨ (c=991 ∧ cost c=525) ∨
    (c=1783 ∧ cost c=320) ∨ (c=18829 ∧ cost c=569) ∨ (c=33877 ∧ cost c=364) ∨
    (c=1766953 ∧ cost c=845) ∨ 888≤cost c := by decide +kernel
  rcases tab _ hc with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|h
  · exact group_1 pos (by omega)
  · exact group_19 pos (by omega)
  · exact group_991 pos (by omega)
  · exact group_1783 pos (by omega)
  · exact group_18829 pos (by omega)
  · exact group_33877 pos (by omega)
  · exact group_1766953 pos (by omega)
  · omega

theorem head_bill {b c : ℕ} (hc : c∈heads)
    (near : 5000*(257^(b+1)*c)<5003*2^(257^(b+1)*c:ℕ).log2) : 888≤b+cost c := by
  by_contra! h
  exact (not_lt_of_ge (sparse_band (n:=b+1) (by omega) hc (by omega)).1) near

end OMA.Weight257Large

/- Every independently allocatable reduced factor at an odd index pays at least 888 weighted endpoint units. -/
namespace OMA.Weight257Large
open Finset OMA.QIndex
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

private theorem nearby {z i t : ℕ} (lo : 2^t<2^i*z) (hi : 5000*(2^i*z)<5003*2^t) :
    5000*z<5003*2^z.log2 := by
  have pos : 0<z := by by_contra! n; simp [show z=0 by omega] at lo
  let b:=z.log2
  have L : 2^b≤z := by simpa [b,Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 pos.ne'
  have H : z<2^(b+1) := by simpa [b,Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have l : 2^(i+b)≤2^i*z := by rw [pow_add]; exact Nat.mul_le_mul_left _ L
  have h : 2^i*z<2^(i+b+1) := by rw [Nat.add_assoc,pow_add (2:ℕ) i (b+1)]; exact Nat.mul_lt_mul_of_pos_left H (by positivity)
  have ij : i+b<t+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by rw [pow_succ 2 t]; omega : 2^(i+b)<2^(t+1))
  have ji : t < i+b+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans h)
  have same : t=i+b := by omega
  rw [same,pow_add] at hi
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hi

theorem possible_head {c : ℕ} (dvd : c∣33572107) : c∈heads := by
  change c∣(19*991)*1783 at dvd
  obtain ⟨a,b,da,db,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨v,w,dv,dw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul da
  rcases (Nat.dvd_prime (by decide : Nat.Prime 19)).mp dv with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 991)).mp dw with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 1783)).mp db with rfl|rfl <;> decide +kernel

theorem base_cost (b : ℕ) : cost (257^b)=b := by
  have off {p : ℕ} (pp : p.Prime) (np : ¬p∣257) : (257^b).factorization p=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun v => np (pp.dvd_of_dvd_pow v))
  unfold cost
  rw [Nat.factorization_pow_self (by decide : Nat.Prime 257),off (by decide : Nat.Prime 19) (by decide),
    off (by decide : Nat.Prime 991) (by decide),off (by decide : Nat.Prime 1783) (by decide)]
  omega

theorem part_bill {p i g N v : ℕ} {S : Finset ℕ}
    (floor : 3≤p) (odd : Odd p) (pr : ∀r∈S,0<r) (dv : g∣257^N*v) (vd : v∣33572107)
    (mass : 33554432*M S<33572107*P S) (eq : part p*M S=2^i*g*P S) : 888≤cost g := by
  have pp : 0<P S := prod_pos pr
  have n : 257*part p=2^(8*p)+1 := by rw [part_eq odd,pow_mul]; rfl
  have E : (2^(8*p)+1)*M S=(2^i*(257*g))*P S := by
    calc _ =257*(part p*M S) := by rw [←n]; ring
         _ = _ := by rw [eq]; ring
  have lo : 2^(8*p)<2^i*(257*g) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=P S)
    calc _ < (2^(8*p)+1)*P S := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pp
         _ ≤ (2^(8*p)+1)*M S := Nat.mul_le_mul_left _ (mass_le S)
         _ = _ := E
  have big : 16777216≤2^(8*p) := (by decide : 16777216≤2^24).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have arithmetic : 5000*(2^(8*p)+1)*33572107≤5003*2^(8*p)*33554432 := by omega
  have hi : 5000*(2^i*(257*g))<5003*2^(8*p) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=33554432*P S)
    calc _ = 5000*33554432*((2^i*(257*g))*P S) := by ring
         _ = (5000*(2^(8*p)+1))*(33554432*M S) := by rw [←E]; ring
         _ < (5000*(2^(8*p)+1))*(33572107*P S) := Nat.mul_lt_mul_of_pos_left mass (by positivity)
         _ = (5000*(2^(8*p)+1)*33572107)*P S := by ring
         _ ≤ (5003*2^(8*p)*33554432)*P S := Nat.mul_le_mul_right _ arithmetic
         _ = _ := by ring
  have phase := nearby lo hi
  obtain ⟨b,c,bd,cd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 257)).mp bd
  have head := possible_head (cd.trans vd)
  have posc := Nat.pos_of_dvd_of_pos (cd.trans vd) (by decide)
  have phase' : 5000*(257^(k+1)*c)<5003*2^(257^(k+1)*c:ℕ).log2 := by
    have factor : 257*(257^k*c)=257^(k+1)*c := by rw [pow_succ]; ring
    simpa only [factor] using phase
  simpa only [cost_mul (by positivity : 0<257^k) posc,base_cost] using head_bill head phase'

end OMA.Weight257Large

/- Disjoint allocation bounds the number of distinct prime divisors of the odd dyadic index. -/
namespace OMA.Weight257Large
open Finset OMA.QIndex
set_option maxRecDepth 16000
set_option maxHeartbeats 2100000

private theorem product_parts {m : ℕ} (od : Odd m) (A : Finset ℕ) (sub : A⊆m.primeFactors) :
    (∏p∈A,part p)∣part m := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A fresh ih =>
    have s := insert_subset_iff.mp sub
    obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp s.1
    have cp : (part p).Coprime (∏q∈A,part q) := Nat.coprime_prod_right_iff.mpr (by
      intro q hq
      obtain ⟨pq,qm,_⟩ := Nat.mem_primeFactors.mp (s.2 hq)
      have different : p≠q := fun eq => fresh (eq.symm ▸ hq)
      have cop := pp.coprime_iff_not_dvd.mpr (fun h => different ((Nat.prime_dvd_prime_iff_eq pp pq).mp h))
      exact coprime_parts od pm qm cop)
    rw [prod_insert fresh]
    exact cp.mul_dvd_of_dvd_of_dvd (divides_part od pm) (ih s.2)

/-- Allocate any finite collection of seed factors to disjoint subforests, charging each the
specified price as soon as its own source equation has been isolated. -/
theorem count_allocations {ι : Type*} [DecidableEq ι] (A : Finset ι) (f fee : ι→ℕ)
    {U R : Finset ℕ} {D I G K : ℕ} (subset : R⊆U) (pr : ∀p∈U,p.Prime ∧ p≠2)
    (bill : ∀x∈A,∀S⊆U,∀i g : ℕ,g∣K → f x*M S=2^i*g*P S → fee x≤cost g)
    (divs : (∏x∈A,f x)∣D) (odd : Odd G) (pool : G∣K)
    (eq : D*M R=2^I*G*P R) : (∑x∈A,fee x)≤cost G := by
  induction A using Finset.induction_on generalizing R D I G with
  | empty => simp
  | @insert p A fresh ih =>
    rw [prod_insert fresh] at divs
    obtain ⟨rest,splitD⟩ := divs
    have split0 : f p*((∏q∈A,f q)*rest)*M R=2^I*G*P R := by
      rw [←Nat.mul_assoc,←splitD]; exact eq
    obtain ⟨X,s,i,k,g,h,_,gh,gp,hp,_,ho,one,two⟩ := OMA.OddPool.allocate odd (fun r m => pr r (subset m)) split0
    have pay := bill p (mem_insert_self _ _) X (s.trans subset) i g ((show g∣G from ⟨h,gh.symm⟩).trans pool) one
    have restPool : h∣K := (show h∣G from ⟨g,by rw [←gh,Nat.mul_comm]⟩).trans pool
    have other := ih (R:=R\X) (D:=(∏q∈A,f q)*rest) (I:=k) (G:=h)
      (sdiff_subset.trans subset) (fun q m => bill q (mem_insert_of_mem m))
      (dvd_mul_right _ _) ho restPool two
    rw [sum_insert fresh,←gh,cost_mul gp hp]
    omega

theorem count_parts {N v : ℕ} (vd : v∣33572107) (A : Finset ℕ)
    {R : Finset ℕ} {D I G : ℕ} (pr : ∀p∈R,p.Prime ∧ p≠2)
    (mass : ∀S⊆R,33554432*M S<33572107*P S)
    (members : ∀p∈A,3≤p ∧ Odd p)
    (divs : (∏p∈A,part p)∣D) (odd : Odd G) (pool : G∣257^N*v)
    (eq : D*M R=2^I*G*P R) : 888*A.card≤cost G := by
  have h := count_allocations A part (fun _=>888) (U:=R) (R:=R) (fun _ x=>x) pr
    (fun p hp S sub _ _ dg e => part_bill (members p hp).1 (members p hp).2
      (fun r m=>(pr _ (sub m)).1.pos) dg vd (mass S sub) e) divs odd pool eq
  simpa [Nat.mul_comm] using h

/-- For fixed j and w, each independent index prime costs 888 units. -/
theorem prime_count {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (phase : a%16=8) (jpos : 0<j)
    (pr : ∀r∈U,r.Prime ∧ r≠2)
    (wr : w∈records) (raw : Raw a e j U V w) (mass : ∀S⊆U,33554432*M S<33572107*P S) :
    888*(a/8).primeFactors.card≤ j-1 + 44*w.2.factorization 19+525*w.2.factorization 991+320*w.2.factorization 1783 := by
  let m:=a/8
  have am : a=8*m := by dsimp [m]; omega
  have od : Odd m := by exact ⟨a/16,by dsimp [m]; omega⟩
  have jf : j=j-1+1 := by omega
  have numerator : 257*part m=2^a+1 := by rw [am,part_eq od,pow_mul]; rfl
  have eq : (part m*2^w.1)*M U=2^(a-(257^j:ℕ).log2)*(257^(j-1)*w.2)*P U := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257)
    calc _ = (2^a+1)*2^w.1*M U := by rw [←numerator]; ring
         _ = 2^(a-(257^j:ℕ).log2)*257^j*w.2*P U := raw.1
         _ = _ := by
           have k : 257^j=257^(j-1)*257 := by conv_lhs => rw [jf,pow_succ]
           rw [k]; ring
  have props : ∀w∈records,w.2∣33572107 ∧ Odd w.2 ∧ w.2.factorization 257=0 := by decide +kernel
  obtain ⟨vd,wo,z⟩ := props _ wr
  have mems (p : ℕ) (hp : p∈m.primeFactors) : 3≤p ∧ Odd p := by
    obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨t,mt⟩ := pm
    have po := (Nat.odd_mul.mp (show Odd (p*t) from mt ▸ od)).1
    exact ⟨by have := pp.two_le; obtain ⟨k,hk⟩ := po; omega,po⟩
  have divis := (product_parts od m.primeFactors (fun _ t => t)).trans (dvd_mul_right (part m) (2^w.1))
  have h := count_parts (N:=j-1) vd m.primeFactors pr mass mems divis
    (((by decide : Odd (257:ℕ)).pow (n:=j-1)).mul wo) dvd_rfl eq
  have positive : 0<w.2 := Nat.pos_of_dvd_of_pos vd (by decide)
  rw [cost_mul (by positivity) positive,base_cost] at h
  simpa only [m,cost,z,Nat.zero_add,Nat.add_assoc] using h

end OMA.Weight257Large

/- A higher prime-power index layer either pays 889 endpoint units or has a prescribed Mersenne leaf. -/
namespace OMA.Weight257Large
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem cheap_gap {g N v : ℕ} (pool : g∣257^N*v) (vd : v∣33572107) (nz : g≠1) (cheap : cost g≤888) :
    5003*2^g.log2≤5000*g ∧ 10001*g≤10000*2^(g.log2+1) := by
  obtain ⟨b,c,bd,cd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul pool
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 257)).mp bd
  have head := possible_head (cd.trans vd)
  have posc := Nat.pos_of_dvd_of_pos (cd.trans vd) (by decide)
  rw [cost_mul (by positivity) posc,base_cost] at cheap
  by_cases low : k=0
  · subst k
    simp only [pow_zero,one_mul,Nat.zero_add] at nz cheap ⊢
    have tab : ∀c∈heads,c≠1 → cost c≤888 →
        5003*2^c.log2≤5000*c ∧ 10001*c≤10000*2^(c.log2+1) := by decide +kernel
    exact tab _ head nz cheap
  · exact sparse_band (by omega) head cheap

private theorem impossible_gap {i g k : ℕ} (lo : 10000*2^k<10001*(2^i*g)) (hi : 5000*(2^i*g)<5003*2^k)
    (gap : 5003*2^g.log2≤5000*g ∧ 10001*g≤10000*2^(g.log2+1)) : False := by
  have s1 := Nat.mul_le_mul_left (2^i) gap.1
  have s2 := Nat.mul_le_mul_left (2^i) gap.2
  have a : 5003*2^(i+g.log2)≤5000*(2^i*g) := by
    rw [pow_add]; simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using s1
  have b : 10001*(2^i*g)≤10000*2^(i+g.log2+1) := by
    rw [Nat.add_assoc,pow_add (2:ℕ) i (g.log2+1)]; simpa only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using s2
  have ab := a.trans_lt hi
  have ba := lo.trans_le b
  have aa := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^(i+g.log2)<2^k)
  have bb := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^k<2^(i+g.log2+1))
  omega

theorem deep_bill_or_leaf {d n Z i g N v : ℕ} {S : Finset ℕ}
    (floor : 3≤d) (proper : d<n) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (pool : g∣257^N*v) (vd : v∣33572107) (mass : 33554432*M S<33572107*P S)
    (source : Z*(2^(8*d)+1)=2^(8*n)+1) (balance : Z*M S=2^i*g*P S) :
    889≤cost g ∨ (g=1 ∧ i=8*n-8*d ∧ 2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime) := by
  let k:=8*n-8*d
  let L:=2^(8*d)
  have two : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by dsimp [k];omega))
  have large : 10000≤L := (by decide : 10000≤2^24).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have back : 2^k*L=2^(8*n) := by dsimp [L];rw [←pow_add]; congr 1; dsimp [k];omega
  have zbal : Z*(L+1)=2^k*L+1 := by rw [back];exact source
  have zp : 0<Z := by by_contra! z; simp [show Z=0 by omega] at zbal
  have upperZ : Z<2^k := by
    by_contra! le
    have cmp := Nat.mul_le_mul_right (L+1) le
    rw [zbal,Nat.mul_add,Nat.mul_one] at cmp
    omega
  have nearL : 10000*2^k<10001*Z := by
    have mono := Nat.mul_le_mul_left (2^k-Z) large
    have identity : Z*L+(2^k-Z)*L=2^k*L := by rw [←Nat.add_mul,Nat.add_sub_of_le upperZ.le]
    have expand : 10000*2^k=10000*Z+(2^k-Z)*10000 := by
      rw [Nat.mul_comm 10000 Z,←Nat.add_mul,Nat.add_sub_of_le upperZ.le,Nat.mul_comm]
    rw [Nat.mul_add,Nat.mul_one] at zbal
    rw [expand]
    omega
  have pp : 0<P S := prod_pos (fun p h=>(pr p h).1.pos)
  have Zle : Z≤2^i*g := by
    apply Nat.le_of_mul_le_mul_right (c:=P S) _ pp
    calc _ ≤ Z*M S := Nat.mul_le_mul_left _ (mass_le S)
         _ = _ := balance
  have hi' : 33554432*(2^i*g)<33572107*Z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=P S)
    calc _ = 33554432*(2^i*g*P S) := by ring
         _ = Z*(33554432*M S) := by rw [←balance];ring
         _ < Z*(33572107*P S) := Nat.mul_lt_mul_of_pos_left mass zp
         _ = _ := by ring
  have high : 5000*(2^i*g)<5003*2^k := by omega
  have low := nearL.trans_le (Nat.mul_le_mul_left 10001 Zle)
  by_cases pay : 889≤cost g
  · exact Or.inl pay
  right
  have one : g=1 := by
    by_contra ne
    exact impossible_gap low high (cheap_gap pool vd ne (by omega))
  subst g
  simp only [Nat.mul_one] at low high balance
  have li : k < i+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [pow_succ];omega : 2^k<2^(i+1))
  have ui : i<k+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (by rw [pow_succ];omega : 2^i<2^(k+1))
  have ik : i=8*n-8*d := by change i=k;omega
  exact ⟨rfl,ik,OMA.QIndex.pure_leaf (by omega) proper pr source (ik ▸ balance)⟩

end OMA.Weight257Large

/- The low index 3 and the repeated prime 257 cannot divide the odd index in these source equations. -/
namespace OMA.Weight257Large
open Finset OMA.QIndex
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem index_units {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (phase : a%16=8) (pr : ∀r∈U,607≤r ∧ r.Prime)
    (wr : w∈records) (raw : Raw a e j U V w)
    (charge : j=1+∑r∈U,(r+1).factorization 257) : ¬3∣a/8 ∧ ¬257∣a/8 := by
  let m:=a/8
  have od : Odd m := ⟨a/16,by dsimp [m];omega⟩
  have am : a=8*m := by dsimp [m];omega
  have seed : 257*part m=2^a+1 := by rw [part_eq od,am,pow_mul];rfl
  have head : ∀w∈records,0<w.2 ∧ ¬97∣w.2 ∧ w.2.factorization 257=0 := by decide +kernel
  obtain ⟨wp,off97,off257⟩ := head _ wr
  refine ⟨?_,?_⟩
  · intro dv
    have hits : 97∣2^a+1 := (show 97∣part 3 by decide +kernel).trans
      ((divides_part od dv).trans (seed ▸ dvd_mul_left _ _))
    have right : 97∣2^(a-(257^j:ℕ).log2)*257^j*w.2*P U := raw.1 ▸ (hits.mul_right _).mul_right _
    have qp : Nat.Prime 97 := by decide
    rcases qp.dvd_mul.mp right with h|h
    · rcases qp.dvd_mul.mp h with h|h
      · rcases qp.dvd_mul.mp h with h|h
        · exact (by decide : ¬97∣2) (qp.dvd_of_dvd_pow h)
        · exact (by decide : ¬97∣257) (qp.dvd_of_dvd_pow h)
      · exact off97 h
    · obtain ⟨r,mr,dr⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq qp (pr r mr).2).mp dr
      have := (pr r mr).1
      omega
  · intro dv
    have pos (p : ℕ) (m : p∈U) := (pr p m).2.ne_zero
    have pos' (p : ℕ) (_ : p∈U) : p+1≠0 := Nat.succ_ne_zero _
    have qp : Nat.Prime 257 := by decide
    have zero (r : ℕ) (mr : r∈U) : r.factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
      have := (Nat.prime_dvd_prime_iff_eq qp (pr r mr).2).mp h
      have := (pr r mr).1
      omega
    have two (n : ℕ) : (2^n).factorization 257=0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => (by decide : ¬257∣2) (qp.dvd_of_dvd_pow h)
    have eq := congrArg (fun z:ℕ=>z.factorization 257) raw.1
    change (((2^a+1)*2^w.1)*(∏p∈U,(p+1))).factorization 257=
       (((2^(a-(257^j:ℕ).log2)*257^j)*w.2)*(∏p∈U,p)).factorization 257 at eq
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pos'),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pos',
      Nat.factorization_mul (Nat.mul_ne_zero (by positivity) wp.ne') (prod_ne_zero_iff.mpr pos),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) wp.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pos,
      sum_eq_zero zero,two,two,Nat.factorization_pow_self qp,off257] at eq
    have m0 := Nat.modEq_zero_iff_dvd.mpr dv
    have pp : 257∣part m := Nat.modEq_zero_iff_dvd.mp ((part_mod od).trans m0)
    have ds : 257^2∣2^a+1 := by rw [←seed,pow_two];exact Nat.mul_dvd_mul_left 257 pp
    have z := (qp.pow_dvd_iff_le_factorization (by positivity : 2^a+1≠0)).mp ds
    omega

end OMA.Weight257Large

/- Prime-power layers of the dyadic 991 source. The index k starts at zero,
so the numerator uses the actual divisor p^(k+1). One copy of 257 is removed
from each 257-layer. A prime q in any reduced layer has exact order p^(k+1)
for -256 modulo q. -/

namespace OMA.Weight257PowerLayers
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def layer (p k : ℕ) : ℕ := (256^(p^(k+1))+1)/(256^(p^k)+1)
def reduced (p k : ℕ) : ℕ := if p=257 then layer p k / 257 else layer p k

private theorem divides_next {p : ℕ} (odd : Odd p) (k : ℕ) :
    256^(p^k)+1 ∣ (256:ℕ)^(p^(k+1))+1 := by
  rw [pow_succ p, pow_mul]
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((256:ℕ)^(p^k)) 1

theorem telescope {p : ℕ} (odd : Odd p) (k : ℕ) :
    layer p k*(256^(p^k)+1) = 256^(p^(k+1))+1 :=
  Nat.div_mul_cancel (divides_next odd k)

theorem layer_dvd {p : ℕ} (odd : Odd p) (k : ℕ) :
    layer p k ∣ (256:ℕ)^(p^(k+1))+1 :=
  Nat.div_dvd_of_dvd (divides_next odd k)

theorem layer_large {p : ℕ} (pp : p.Prime) (np : p≠2) (k : ℕ) : 1024 ≤ layer p k := by
  let X : ℕ := 256^(p^k)
  have x : 256≤X := by
    simpa [X] using Nat.pow_le_pow_right (by decide : 0<(256:ℕ))
      (show 1≤p^k from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ pp.ne_zero))
  have p3 : 3≤p := by have h := pp.two_le; omega
  change 1024≤(256^(p^(k+1))+1)/(X+1)
  rw [pow_succ p,pow_mul]
  change 1024≤(X^p+1)/(X+1)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have sq : 2048≤X*X := (by decide : 2048≤256*256).trans (Nat.mul_le_mul x x)
  have pow := Nat.pow_le_pow_right (show 0<X by omega) p3
  have m := Nat.mul_le_mul_left X sq
  nlinarith only [x,m,pow]

private theorem shared_value {p q : ℕ} (pp : p.Prime) (np : p≠2) (qp : q.Prime) (nq : q≠2) (k : ℕ)
    (base : q∣256^(p^k)+1) : padicValNat q (layer p k) = padicValNat q p := by
  let : Fact q.Prime := ⟨qp⟩
  have notbase : ¬q∣(256:ℕ)^(p^k) := by
    intro d
    have single : q∣1 := (Nat.dvd_add_iff_right d).mpr base
    exact qp.not_dvd_one single
  have val := padicValNat.pow_add_pow (qp.odd_of_ne_two nq) base notbase (pp.odd_of_ne_two np)
  simp only [one_pow] at val
  unfold layer
  rw [padicValNat.div_of_dvd (divides_next (pp.odd_of_ne_two np) k),pow_succ p,pow_mul,val]
  omega

private theorem always257 {p : ℕ} (op : Odd p) (k : ℕ) : 257∣(256:ℕ)^(p^k)+1 := by
  simpa only [one_pow] using (op.pow (n:=k)).nat_add_dvd_pow_add_pow 256 1

/-- The only common divisor with the preceding layer is the index-prime itself,
and this can occur only at index-prime 257. -/
theorem value257 {p : ℕ} (pp : p.Prime) (np : p≠2) (k : ℕ) :
    padicValNat 257 (layer p k) = if p=257 then 1 else 0 := by
  rw [shared_value pp np (by decide : Nat.Prime 257) (by decide) k (always257 (pp.odd_of_ne_two np) k)]
  split_ifs with e
  · subst p; exact padicValNat.self (by decide)
  · exact padicValNat.eq_zero_of_not_dvd (fun d =>
      e ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 257) pp).mp d).symm)

theorem copy257 (k : ℕ) : 257∣layer 257 k := by
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have v : padicValNat 257 (layer 257 k)=1 := by
    simpa using value257 (by decide : Nat.Prime 257) (by decide) k
  simpa only [pow_one] using (padicValNat_dvd_iff 1 (layer 257 k)).mpr (Or.inr (by omega))

theorem extracted {p : ℕ} (k : ℕ) :
    (if p=257 then 257 else 1) * reduced p k = layer p k := by
  by_cases e : p=257
  · subst p
    simpa [reduced,mul_comm] using Nat.div_mul_cancel (copy257 k)
  · simp [reduced,e]

theorem reduced_large {p : ℕ} (pp : p.Prime) (np : p≠2) (k : ℕ) : 1 < reduced p k := by
  have h := layer_large pp np k
  by_cases e : p=257
  · subst p
    change 1 < layer 257 k/257
    omega
  · simp [reduced,e]; omega

theorem reduced_dvd_layer {p k : ℕ} : reduced p k ∣ layer p k :=
  ⟨_,by rw [← extracted (p:=p) k,mul_comm]⟩

theorem reduced_coprime257 {p : ℕ} (pp : p.Prime) (np : p≠2) (k : ℕ) :
    (reduced p k).Coprime 257 := by
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have val := value257 pp np k
  have nz := reduced_large pp np k
  have v : padicValNat 257 (reduced p k)=0 := by
    by_cases e : p=257
    · subst p
      change padicValNat 257 (layer 257 k/257) = 0
      rw [padicValNat.div_of_dvd (copy257 k),padicValNat.self (by decide : 1<257)]
      have one : padicValNat 257 (layer 257 k)=1 :=
        value257 (by decide : Nat.Prime 257) (by decide) k
      rw [one]
    · simpa [reduced,e] using val
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 257)).mpr
  intro d
  have hd : (257:ℕ)^1 ∣ reduced p k := by simpa using d
  rcases (padicValNat_dvd_iff 1 (reduced p k)).mp hd with h|h <;> omega

private theorem self_seed {p : ℕ} (pp : p.Prime) (k : ℕ) (dvd : p∣(256:ℕ)^(p^k)+1) : p=257 := by
  let : Fact p.Prime := ⟨pp⟩
  have cast := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
  push_cast at cast
  rw [ZMod.pow_card_pow] at cast
  have d : p∣257 := (ZMod.natCast_eq_zero_iff 257 p).mp (by exact_mod_cast cast)
  exact (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 257)).mp d

private theorem div_iff_power {q n : ℕ} (hn : Odd n) :
    q∣(256:ℕ)^n+1 ↔ (-256:ZMod q)^n=1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hn.neg_pow]
  constructor <;> intro h <;> linear_combination -h

theorem prime_order {p q : ℕ} (pp : p.Prime) (np : p≠2) (k : ℕ)
    (qp : q.Prime) (qd : q∣reduced p k) : orderOf (-256:ZMod q)=p^(k+1) := by
  let : Fact q.Prime := ⟨qp⟩
  have op := pp.odd_of_ne_two np
  have inLayer := qd.trans (reduced_dvd_layer (p:=p) (k:=k))
  have inTop := inLayer.trans (layer_dvd op k)
  have q2 : q≠2 := by
    rintro rfl
    have even : 2∣(256:ℕ)^(p^(k+1)) :=
      (by decide : 2∣256).trans (dvd_pow_self _ (pow_ne_zero _ pp.ne_zero))
    omega
  have qnp : q≠p := by
    intro e
    have ep := self_seed pp (k+1) (show p∣(256:ℕ)^(p^(k+1))+1 from e ▸ inTop)
    have d : 257∣reduced p k := (e.trans ep) ▸ qd
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 257)).mp
      (reduced_coprime257 pp np k).symm d
  have prev : ¬q∣(256:ℕ)^(p^k)+1 := by
    intro dvd
    have v := shared_value pp np qp q2 k dvd
    have zp : padicValNat q p=0 := padicValNat.eq_zero_of_not_dvd (fun d =>
      qnp ((Nat.prime_dvd_prime_iff_eq qp pp).mp d))
    have rawPos := layer_large pp np k
    have one : q^1∣layer p k := by simpa using inLayer
    rcases (padicValNat_dvd_iff 1 (layer p k)).mp one with h|h <;> omega
  have top : orderOf (-256:ZMod q)∣p^(k+1) :=
    orderOf_dvd_iff_pow_eq_one.mpr ((div_iff_power (op.pow (n:=k+1))).mp inTop)
  obtain ⟨j,ub,eq⟩ := (Nat.dvd_prime_pow pp).mp top
  have hi : ¬j≤k := by
    intro le
    have earlier : orderOf (-256:ZMod q) ∣ p^k := eq ▸ pow_dvd_pow p le
    exact prev ((div_iff_power (op.pow (n:=k))).mpr (orderOf_dvd_iff_pow_eq_one.mp earlier))
  simpa only [show j=k+1 by omega] using eq

end OMA.Weight257PowerLayers

/- Composite candidate heads for deeper dyadic layers. -/
namespace OMA.Weight257PowerLayers

private theorem three_witness {p k : ℕ} (pp : p.Prime) (power : p^k ≡ 1 [MOD 3]) :
    ¬(8*p^k+1).Prime := by
  have div : 3∣8*p^k+1 := Nat.modEq_zero_iff_dvd.mp
    ((((Nat.ModEq.refl 8).mul power).add (Nat.ModEq.refl 1)).trans (by decide : 8*1+1 ≡ 0 [MOD 3]))
  intro prime
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp div
  have pos := pow_pos pp.pos k
  omega

theorem head_not_prime {p k : ℕ} (pp : p.Prime) (n3 : p≠3)
    (cases : Even k ∨ 3∣k ∨ p%3=1) : ¬(8*p^k+1).Prime := by
  rcases cases with ⟨s,ks⟩|⟨s,rfl⟩|res
  · have nd : ¬3∣p := fun hd => n3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd).symm
    have opts : p ≡ 1 [MOD 3] ∨ p ≡ 2 [MOD 3] := by
      change p%3=1 ∨ p%3=2
      omega
    have sq : p^2 ≡ 1 [MOD 3] := opts.elim
      (fun h => (h.pow 2).trans (by decide : 1^2 ≡ 1 [MOD 3]))
      (fun h => (h.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3]))
    apply three_witness pp
    rw [show k=2*s by omega,pow_mul]
    simpa only [one_pow] using sq.pow s
  · let a := 2*p^s
    have exp : 8*p^(3*s)+1=a^3+1 := by
      dsimp [a]
      rw [mul_comm 3 s,pow_mul,mul_pow]
      norm_num
    rw [exp]
    have dv : a+1∣a^3+1 := by
      simpa only [one_pow] using (by decide : Odd 3).nat_add_dvd_pow_add_pow a 1
    have pos := pow_pos pp.pos s
    have a2 : 1<a := by dsimp [a];omega
    have strict : a<a^3 := by
      simpa only [pow_one] using (Nat.pow_lt_pow_iff_right a2).mpr (by decide : 1<3)
    intro prime
    rcases (Nat.dvd_prime prime).mp dv with one|equal <;> omega
  · apply three_witness pp
    have h : p ≡ 1 [MOD 3] := res
    simpa only [one_pow] using h.pow k

end OMA.Weight257PowerLayers

/- Disjoint primitive support in the binary seed, indexed with multiplicity. -/

namespace OMA.Weight257PowerLayers
open scoped BigOperators
set_option maxRecDepth 12000

theorem coprime_layers {p q k l : ℕ} (pp : p.Prime) (np : p≠2)
    (qp : q.Prime) (nq : q≠2) (diff : (p,k)≠(q,l)) :
    (reduced p k).Coprime (reduced q l) := by
  by_contra h
  obtain ⟨r,rp,dp,dq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have eq : p^(k+1)=q^(l+1) := (prime_order pp np k rp dp).symm.trans (prime_order qp nq l rp dq)
  have dv : p∣q^(l+1) := by rw [← eq]; exact dvd_pow_self _ (Nat.succ_ne_zero k)
  have pq := (Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow dv)
  subst q
  have kl := Nat.pow_right_injective pp.two_le eq
  exact diff (Prod.ext rfl (by omega))

theorem reduced_dvd_seed {p k m : ℕ} (pp : p.Prime) (np : p≠2) (om : Odd m)
    (dv : p^(k+1)∣m) : reduced p k∣256^m+1 := by
  obtain ⟨r,eq⟩ := dv
  have rd : r∣m := ⟨p^(k+1), by rw [eq,mul_comm]⟩
  have rr := (om.of_dvd_nat rd).nat_add_dvd_pow_add_pow ((256:ℕ)^(p^(k+1))) 1
  have dt : 256^(p^(k+1))+1∣(256:ℕ)^m+1 := by
    simpa only [eq,pow_mul,one_pow] using rr
  exact reduced_dvd_layer.trans ((layer_dvd (pp.odd_of_ne_two np) k).trans dt)

/-- Every finite selection of valid layers divides the common binary seed. -/
theorem family_divides {m : ℕ} (A : Finset (ℕ×ℕ)) (om : Odd m)
    (valid : ∀x∈A,x.1.Prime ∧ x.1≠2 ∧ x.1^(x.2+1)∣m) :
    (∏x∈A,reduced x.1 x.2)∣256^m+1 := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro a ha b hb ne
    exact Nat.coprime_iff_isRelPrime.mp
      (coprime_layers (valid a ha).1 (valid a ha).2.1 (valid b hb).1 (valid b hb).2.1 ne)
  · intro x hx
    exact reduced_dvd_seed (valid x hx).1 (valid x hx).2.1 om (valid x hx).2.2

theorem family_coprime257 (A : Finset (ℕ×ℕ))
    (valid : ∀x∈A,x.1.Prime ∧ x.1≠2) :
    (∏x∈A,reduced x.1 x.2).Coprime 257 := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  exact fun x hx => (reduced_coprime257 (valid x hx).1 (valid x hx).2 x.2).symm

/-- The seed has one initial 257 and one more for each occurrence of 257 in m. -/
theorem seed_value {m : ℕ} (om : Odd m) :
    padicValNat 257 (256^m+1)=1+padicValNat 257 m := by
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have h := padicValNat.pow_add_pow (by decide : Odd (257:ℕ))
    (by decide : 257∣(256:ℕ)+1) (by decide : ¬257∣(256:ℕ)) om
  simpa only [one_pow,show (256:ℕ)+1=257 by decide,padicValNat.self (by decide : 1 < 257)] using h

/-- The product survives removal of every available power of 257. -/
theorem family_divides_stripped {m v : ℕ} (A : Finset (ℕ×ℕ)) (om : Odd m)
    (valid : ∀x∈A,x.1.Prime ∧ x.1≠2 ∧ x.1^(x.2+1)∣m)
    (bound : v≤1+padicValNat 257 m) :
    (∏x∈A,reduced x.1 x.2)∣(256^m+1)/257^v := by
  let : Fact (Nat.Prime 257) := ⟨by decide⟩
  have power : 257^v∣256^m+1 := (padicValNat_dvd_iff v _).mpr (Or.inr ((seed_value om).symm ▸ bound))
  have h := family_divides A om valid
  rw [← Nat.div_mul_cancel power,mul_comm] at h
  exact ((family_coprime257 A (fun x hx => ⟨(valid x hx).1,(valid x hx).2.1⟩)).pow_right v).dvd_of_dvd_mul_left h

/-- Pair (p,k) denotes the occurrence p^(k+1) dividing m. -/
def indices (m : ℕ) : Finset (ℕ×ℕ) :=
  (m.primeFactors.sigma (fun p => Finset.range (m.factorization p))).map
    (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding

theorem mem_indices {m p k : ℕ} : (p,k)∈indices m ↔ p∈m.primeFactors ∧ k < m.factorization p := by
  simp [indices,Equiv.sigmaEquivProd]

theorem card_indices (m : ℕ) : (indices m).card=ArithmeticFunction.cardFactors m := by
  rw [indices,Finset.card_map,Finset.card_sigma,ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp [Finsupp.sum]

theorem indices_valid {m : ℕ} (om : Odd m) (x : ℕ×ℕ) (hx : x∈indices m) :
    x.1.Prime ∧ x.1≠2 ∧ x.1^(x.2+1)∣m := by
  rcases x with ⟨p,k⟩
  obtain ⟨hp,hk⟩ := mem_indices.mp hx
  have pp := Nat.prime_of_mem_primeFactors hp
  have np : p≠2 := by
    rintro rfl
    have := om.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact (by decide : ¬Odd (2:ℕ)) this
  exact ⟨pp,np,(pp.pow_dvd_iff_le_factorization om.pos.ne').mpr hk⟩

/-- For the dyadic exponent in the H4 problem, all Ω(a/8) factors of the
    normalized family simultaneously divide the binary seed after removing 257. -/
theorem dyadic_family {a : ℕ} (ha : a%16=8) :
    (indices (a/8)).card=ArithmeticFunction.cardFactors (a/8) ∧
    (∀x∈indices (a/8),1<reduced x.1 x.2) ∧
    ((indices (a/8) : Set (ℕ×ℕ)).Pairwise (fun x y => (reduced x.1 x.2).Coprime (reduced y.1 y.2))) ∧
    (∏x∈indices (a/8),reduced x.1 x.2)∣(2^a+1)/257 := by
  have om : Odd (a/8) := ⟨a/16,by omega⟩
  have eq : (256:ℕ)^(a/8)=2^a := by
    rw [show (256:ℕ)=2^8 by decide,←pow_mul, show 8*(a/8)=a by omega]
  refine ⟨card_indices _,fun x hx => reduced_large (indices_valid om x hx).1 (indices_valid om x hx).2.1 _,?_,?_⟩
  · intro x hx y hy ne
    exact coprime_layers (indices_valid om x hx).1 (indices_valid om x hx).2.1
      (indices_valid om y hy).1 (indices_valid om y hy).2.1 ne
  · have h := family_divides_stripped (v:=1) _ om (indices_valid om) (by omega)
    simpa only [eq,pow_one] using h

end OMA.Weight257PowerLayers

/- Counting the layers with even zero-based index. -/
namespace OMA.Weight257PowerLayers

/-- The odd indices inject into their even predecessors for each prime. -/
theorem card_le_twice_even (m : ℕ) :
    (indices m).card ≤ 2*((indices m).filter (fun x => x.2%2=0)).card := by
  let E := (indices m).filter (fun x => x.2%2=0)
  let O := (indices m).filter (fun x => ¬ x.2%2=0)
  let pred (x : ℕ×ℕ) : ℕ×ℕ := (x.1,x.2-1)
  have back : Set.MapsTo pred (O : Set (ℕ×ℕ)) E := by
    rintro ⟨p,k⟩ hx
    obtain ⟨hk,ho⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp,hb⟩ := mem_indices.mp hk
    change (p,k-1)∈(indices m).filter (fun x => x.2%2=0)
    exact Finset.mem_filter.mpr ⟨mem_indices.mpr ⟨hp,by omega⟩,by dsimp at ho ⊢; omega⟩
  have inj : (O : Set (ℕ×ℕ)).InjOn pred := by
    rintro ⟨p,k⟩ hx ⟨q,l⟩ hy eq
    have hk := (Finset.mem_filter.mp hx).2
    have hl := (Finset.mem_filter.mp hy).2
    have fst := congrArg Prod.fst eq
    have snd := congrArg Prod.snd eq
    dsimp [pred] at fst snd hk hl
    exact Prod.ext fst (by dsimp; omega)
  have le : O.card≤E.card := Finset.card_le_card_of_injOn pred back inj
  have parts : E.card+O.card=(indices m).card :=
    Finset.card_filter_add_card_filter_not (s:=indices m) (fun x => x.2%2=0)
  change (indices m).card≤2*E.card
  omega

end OMA.Weight257PowerLayers

/- A single additive budget bounds all independent prime-power factors of the index. -/
namespace OMA.Weight257Large
open Finset OMA.QIndex OMA.Weight257PowerLayers
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def allowance (j v : ℕ) := j-1 + 44*v.factorization 19 + 525*v.factorization 991 + 320*v.factorization 1783

def layerFee (x : ℕ×ℕ) : ℕ :=
  if x.2=0 then 888 else if Even x.2 ∨ 3∣x.2 ∨ x.1%3=1 then 889 else 0

private theorem price_layer {p k i g N v : ℕ} {S : Finset ℕ}
    (pp : p.Prime) (n2 : p≠2) (n3 : p≠3) (n257 : p≠257)
    (pr : ∀r∈S,r.Prime ∧ r≠2 ∧ r≠3) (pool : g∣257^N*v) (vd : v∣33572107)
    (mass : 33554432*M S<33572107*P S)
    (eq : reduced p k*M S=2^i*g*P S) : layerFee (p,k)≤cost g := by
  have po := pp.odd_of_ne_two n2
  have floor : 3≤p := by have := pp.two_le;omega
  rw [reduced,if_neg n257] at eq
  by_cases zero : k=0
  · subst k
    have price := part_bill (i:=i) floor po (fun r m => (pr _ m).1.pos) pool vd mass
    apply price
    simpa only [layer,part,pow_zero,pow_one,Nat.zero_add, Nat.reduceAdd] using eq
  by_cases bill : Even k ∨ 3∣k ∨ p%3=1
  · simp only [layerFee,if_neg zero,if_pos bill]
    have low : 3≤p^k := floor.trans (by simpa only [pow_one] using (Nat.pow_le_pow_right pp.pos (show 1≤k by omega)))
    have more : p^k<p^(k+1) := Nat.pow_lt_pow_right pp.one_lt (Nat.lt_succ_self _)
    have source := telescope po k
    have source' : layer p k*(2^(8*p^k)+1)=2^(8*p^(k+1))+1 := by
      simpa only [pow_mul,show (2:ℕ)^8=256 by decide] using source
    rcases deep_bill_or_leaf low more pr pool vd mass source' eq with high|pure
    · exact high
    · exact False.elim (head_not_prime pp n3 bill (Nat.Prime.of_mersenne pure.2.2.2))
  · simp [layerFee,zero,bill]

theorem index_layer_budget {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (phase : a%16=8) (big : 0<j) (pr : ∀r∈U,607≤r ∧ r.Prime)
    (wr : w∈records) (raw : Raw a e j U V w) (mass : ∀S⊆U,33554432*M S<33572107*P S)
    (charge : j=1+∑r∈U,(r+1).factorization 257) :
    (∑x∈indices (a/8),layerFee x)≤ allowance j w.2 := by
  let m:=a/8
  have am : a=8*m := by dsimp [m];omega
  have om : Odd m := ⟨a/16,by dsimp [m];omega⟩
  have numerator : 257*part m=2^a+1 := by rw [am,part_eq om,pow_mul];rfl
  have eq : (part m*2^w.1)*M U=2^(a-(257^j:ℕ).log2)*(257^(j-1)*w.2)*P U := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257)
    calc _ = (2^a+1)*2^w.1*M U := by rw [←numerator];ring
         _ = 2^(a-(257^j:ℕ).log2)*257^j*w.2*P U := raw.1
         _ = _ := by
           have once : 257^j=257^(j-1)*257 := by conv_lhs => rw [show j=j-1+1 by omega,pow_succ]
           rw [once];ring
  have vals : ∀w∈records,w.2∣33572107 ∧ Odd w.2 ∧ w.2.factorization 257=0 := by decide +kernel
  obtain ⟨vd,wo,z⟩ := vals w wr
  have pd : (∏x∈indices m,reduced x.1 x.2)∣part m := by
    have d := (dyadic_family phase).2.2.2
    rw [←numerator,Nat.mul_div_cancel_left _ (by decide : 0<257)] at d
    exact d
  have units := index_units phase pr wr raw charge
  have primes (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2 ∧ r≠3 :=
    ⟨(pr r hr).2,by have := (pr r hr).1;omega,by have := (pr r hr).1;omega⟩
  have bound := count_allocations (indices m) (fun x=>reduced x.1 x.2) layerFee (U:=U) (R:=U)
    (fun _ h=>h) (fun r h=>⟨(primes r h).1,(primes r h).2.1⟩) (K:=257^(j-1)*w.2)
    (by
      intro x hx S sub i g pool e0
      obtain ⟨pp,n2,_⟩ := indices_valid om x hx
      have dvd := Nat.dvd_of_mem_primeFactors (mem_indices.mp (show (x.1,x.2)∈indices m from hx)).1
      exact price_layer pp n2 (fun h=>units.1 (h ▸ dvd)) (fun h=>units.2 (h ▸ dvd))
        (fun r hr=>primes r (sub hr)) pool vd (mass S sub) e0)
    (pd.trans (dvd_mul_right _ _)) (((by decide : Odd (257:ℕ)).pow (n:=j-1)).mul wo) dvd_rfl eq
  rw [cost_mul (by positivity) (Nat.pos_of_dvd_of_pos vd (by decide)),base_cost] at bound
  simpa only [allowance,cost,z,Nat.zero_add,Nat.add_assoc] using bound

end OMA.Weight257Large

/- Bounded multiplicity makes a largest-prime-factor bound effective for the dyadic index. -/
namespace OMA.Weight257Large
open Finset OMA.QIndex OMA.Weight257PowerLayers
set_option maxHeartbeats 1600000

theorem multiplicity_price (m : ℕ) :
    444*ArithmeticFunction.cardFactors m≤∑x∈indices m,layerFee x := by
  let E := (indices m).filter (fun x=>x.2%2=0)
  have per (x : ℕ×ℕ) (h : x∈E) : 888≤layerFee x := by
    have ev : Even x.2 := Nat.even_iff.mpr (mem_filter.mp h).2
    by_cases zero : x.2=0 <;> simp [layerFee,zero,ev]
  have first : 888*E.card≤∑x∈E,layerFee x := by
    have := sum_le_sum per
    simpa [Nat.mul_comm] using this
  have second : (∑x∈E,layerFee x)≤∑x∈indices m,layerFee x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
  have card := card_le_twice_even m
  change (indices m).card≤2*E.card at card
  rw [card_indices] at card
  omega

theorem smooth_bound {m B H : ℕ} (positive : 0 < m) (base : 1≤B)
    (boundedPrimes : ∀p∈m.primeFactors,p≤B) (fees : 444*ArithmeticFunction.cardFactors m≤H) :
    m≤B^(H/444) := by
  have ledger : m=(∏p∈m.primeFactors,p^m.factorization p) := (Nat.prod_factorization_pow_eq_self positive.ne').symm
  calc m = _ := ledger
       _ ≤ ∏p∈m.primeFactors,B^m.factorization p :=
         prod_le_prod' (fun p hp=>Nat.pow_le_pow_left (boundedPrimes _ hp) _)
       _ = B^ArithmeticFunction.cardFactors m := by
         rw [prod_pow_eq_pow_sum,ArithmeticFunction.cardFactors_eq_sum_factorization]
         rfl
       _ ≤ B^(H/444) := Nat.pow_le_pow_right (by omega) (by omega)

end OMA.Weight257Large

/- The fixed-companion hypotheses of the registered 991 branch bound its dyadic index multiplicities. -/
namespace OMA.Weight257Large
open Finset OMA.Weight257Raw991 OMA.Weight257PowerLayers
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem recover_charge (S : Finset ℕ) :
  (∑p∈S,(p+1).factorization 257)=indicator 4111 (F∩S)+∑p∈S\F,(p+1).factorization 257 := by
  have table : ∀B∈F.powerset,(∑p∈B,(p+1).factorization 257)=indicator 4111 B := by decide +kernel
  have d : Disjoint (S\F) (S∩F) := disjoint_sdiff_inter _ _
  calc _ = ∑p∈(S\F)∪(S∩F),(p+1).factorization 257 := by rw [sdiff_union_inter]
       _ = _ := by rw [sum_union d,inter_comm S F,table _ (mem_powerset.mpr inter_subset_left),Nat.add_comm]

/-- The hypotheses are precisely the fixed-companion data of #62857.H4.
The number of prime factors of a/8, with multiplicity, is bounded solely in terms
of V. Once the primes of this index are bounded, a is effectively bounded too. -/
theorem registered_index_budget :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    let H:=allowance j w.2
    (¬3∣a/8 ∧ ¬257∣a/8) ∧
    (∑x∈indices (a/8),layerFee x)≤H ∧
    888*(a/8).primeFactors.card≤H ∧ 444*ArithmeticFunction.cardFactors (a/8)≤H ∧
    ∀B:ℕ,1≤B → (∀p∈(a/8).primeFactors,p≤B) → a≤8*B^(H/444) := by
  intro V
  dsimp only
  intro a U big phase da _ _ _ je _ _ _ _ _ _ pr wr _ _ one two charge
  have pu (r : ℕ) (h : r∈U) : 607≤r ∧ r.Prime := by
    have hr := pr r (mem_union_left _ h)
    exact ⟨hr.1,hr.2.1⟩
  obtain ⟨raw,mass⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have paid := charge
  conv at paid =>
    rhs
    change 1+indicator 4111 (F∩U)+∑p∈U\F,(p+1).factorization 257
    rw [Nat.add_assoc,←recover_charge U]
  have units := index_units phase pu wr raw paid
  have budget := index_layer_budget phase (by omega) pu wr raw mass paid
  have distinct := prime_count phase (by omega)
    (fun r hr=>⟨(pu r hr).2,by have := (pu r hr).1;omega⟩) wr raw mass
  have multi := (multiplicity_price (a/8)).trans budget
  refine ⟨units,budget,distinct,multi,?_⟩
  intro B bp allp
  have bounded := smooth_bound (by omega : 0<a/8) bp allp multi
  exact (show a=8*(a/8) by omega) ▸ Nat.mul_le_mul_left 8 bounded

end OMA.Weight257Large

#print axioms OMA.Weight257Large.registered_index_budget
