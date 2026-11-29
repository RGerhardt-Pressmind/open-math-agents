import HighSources19423

/-! The three possible repeated receipts at high exact dyadic valuations. -/
namespace OMA.Large128.Refined19423
open Finset OMA.Large128 OMA.Large128Pow
open OMA.Large128.With16381.Uniform (component_order isolated_off oddComponent oddIndex index_parts)

private def sieve : List ℕ :=
  [0,3,5,13613,3,13,7,3,17,0,3,19,5,3,379,11,3,5,13,3,7,355867,3,61,0,3,11,5,3,37,19,3,5,47,3,313,41,3,9587,541,3,7,5,3,13,23,3,5,7,3,2129,5443,3,58567,35617,3,166609,5,3]

private theorem candidates {r : ℕ} (pr : r.Prime) (cap : r ≤ 500004191222)
    (hr : 2^33 ∣ r-1) : r=77309411329 ∨ r=206158430209 := by
  obtain ⟨k,hk⟩ := hr
  norm_num at hk
  have pos := pr.two_le
  have eq : r=8589934592*k+1 := by omega
  have small : k < 59 := by omega
  have check : ∀i : Fin 59, let v:=8589934592*i.val+1; let d:=sieve[i.val]?.getD 0
    i.val=0 ∨ i.val=9 ∨ i.val=24 ∨ (d ∣ v ∧ 2 ≤ d ∧ d < v) := by decide +kernel
  rcases check ⟨k,small⟩ with hk|hk|hk|bad
  · change k=0 at hk; omega
  · change k=9 at hk; omega
  · change k=24 at hk; omega
  · exact False.elim (Nat.not_prime_of_dvd_of_lt bad.1 bad.2.1 bad.2.2 (eq ▸ pr))

private theorem exact_phase {r b s t u : ℕ} (rp : r.Prime) (r2 : r≠2) (ou : Odd u)
    (bound : 9*2^t < 2^42) (value : modPow r b 42 (9*2^t)=r-1)
    (dv : r ∣ b^(2^s*u)+1) : s=t := by
  let _ : Fact r.Prime := ⟨rp⟩
  have neg : (-1:ZMod r)≠1 := by
    intro hit
    have bad : ((2:ℕ):ZMod r)=0 := by
      have hh : (2:ZMod r)=0 := by linear_combination -hit
      exact_mod_cast hh
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp bad))
  let y : ZMod r := ((b:ZMod r)^u)^9
  have commute (x : ZMod r) (i j : ℕ) : (x^i)^j=(x^j)^i := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm i j]
  have observed : ((b:ZMod r)^u)^(2^s)=-1 := by
    rw [←pow_mul,Nat.mul_comm u (2^s)]
    have hit := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at hit
    exact eq_neg_of_add_eq_zero_left hit
  have known : ((b:ZMod r)^9)^(2^t)=-1 := by
    rw [←pow_mul]
    have transferred : ((modPow r b 42 (9*2^t):ℕ):ZMod r)=(b:ZMod r)^(9*2^t) := by
      rw [modPow_correct _ _ _ _ rp.pos bound,ZMod.natCast_mod,Nat.cast_pow]
    rw [←transferred,value,Nat.cast_sub (by have := rp.two_le; omega),ZMod.natCast_self,zero_sub,Nat.cast_one]
  have first : y^(2^s)=-1 := by
    change (((b:ZMod r)^u)^9)^(2^s) = -1
    rw [commute _ 9 _,observed]; norm_num
  have second : y^(2^t)=-1 := by
    change (((b:ZMod r)^u)^9)^(2^t) = -1
    rw [commute _ u 9,commute _ u _,known,ou.neg_one_pow]
  have unique (j : ℕ) (hj : y^(2^j)=-1) : orderOf y=2^(j+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=j) (by rw [hj]; exact neg) (by rw [pow_succ,pow_mul,hj]; norm_num)
  exact Nat.succ.inj (Nat.pow_right_injective (by decide : 2 ≤ 2) ((unique s first).symm.trans (unique t second)))

/-- A repeated divisor of a rank-three source above dyadic level 31
has one of three possible source, divisor and valuation triples. -/
theorem three_receipts {n b s u r z : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (shape : S=insert z core) (cap : z ≤ 500004191222) (bm : b∈S) (rm : r∈S)
    (high : 32 ≤ s) (ou : Odd u) (dv : r ∣ b^(2^s*u)+1) :
    r=z ∧ ((b=secondPrime ∧ z=77309411329 ∧ s=32) ∨
      (b=firstPrime ∧ z=206158430209 ∧ s=35) ∨ (b=secondPrime ∧ z=206158430209 ∧ s=33)) := by
  obtain ⟨hit,ord⟩ := only_third hs shape (by omega : 9 ≤ s) (show 2^s ∣ 2^s*u from dvd_mul_right _ _) rm dv
  subst r
  refine ⟨rfl,?_⟩
  obtain ⟨zp,z2,_⟩ := (hs z).mp rm
  have low : 2^33 ∣ z-1 := (pow_dvd_pow 2 (show 33 ≤ s+1 by omega)).trans ord
  have roots := candidates zp cap low
  simp only [shape,core,mem_insert,mem_singleton] at bm
  rcases bm with same|bP|bQ
  · subst b
    have pos : 0 < u := by obtain ⟨k,hk⟩ := ou; omega
    have factor : z ∣ z^(2^s*u) := dvd_pow_self z (Nat.mul_pos (by positivity) pos).ne'
    exact False.elim (zp.not_dvd_one ((Nat.dvd_add_iff_right factor).mpr dv))
  · subst b
    rcases roots with rfl|rfl
    · have t := exact_phase (t:=30) zp z2 ou (by decide) (by decide +kernel) dv
      omega
    · exact Or.inr (Or.inl ⟨rfl,rfl,exact_phase (t:=35) zp z2 ou (by decide) (by decide +kernel) dv⟩)
  · subst b
    rcases roots with rfl|rfl
    · exact Or.inl ⟨rfl,rfl,exact_phase (t:=32) zp z2 ou (by decide) (by decide +kernel) dv⟩
    · exact Or.inr (Or.inr ⟨rfl,rfl,exact_phase (t:=33) zp z2 ou (by decide) (by decide +kernel) dv⟩)

private def trace (r b s i : ℕ) := modPow r (modPow r b 42 (2^s)) 5 i

private theorem trace_cast {r b s i : ℕ} (rp : 0 < r) (sb : 2^s < 2^42) (ib : i < 32) :
    ((trace r b s i:ℕ):ZMod r)=((b:ZMod r)^(2^s))^i := by
  rw [trace,modPow_correct _ _ _ _ rp (by simpa using ib),ZMod.natCast_mod,Nat.cast_pow,
    modPow_correct _ _ _ _ rp sb,ZMod.natCast_mod,Nat.cast_pow]

private theorem period_iff {r b s m j : ℕ} (rp : 0 < r) (sb : 2^s < 2^42)
    (mp : 0 < m) (mb : m < 32) (closed : trace r b s m=1)
    (test : ∀i : Fin m, (r ∣ trace r b s i.val+1 ↔ i.val=j)) (u : ℕ) :
    r ∣ b^(2^s*u)+1 ↔ u%m=j := by
  let x : ZMod r := (b:ZMod r)^(2^s)
  have period : x^m=1 := by
    change ((b:ZMod r)^(2^s))^m=1
    rw [←trace_cast rp sb mb,closed,Nat.cast_one]
  have reduction : x^u=x^(u%m) := by
    calc
      x^u=x^(u%m+m*(u/m)) := by rw [Nat.mod_add_div]
      _=_ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have small := Nat.mod_lt u mp
  have value : ((b^(2^s*u)+1:ℕ):ZMod r)=((trace r b s (u%m)+1:ℕ):ZMod r) := by
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,pow_mul]
    rw [trace_cast rp sb (small.trans mb)]
    exact congrArg (fun w : ZMod r => w+1) reduction
  have transfer : (r ∣ b^(2^s*u)+1) ↔ (r ∣ trace r b s (u%m)+1) := by
    rw [←ZMod.natCast_eq_zero_iff _ r,←ZMod.natCast_eq_zero_iff _ r,value]
  exact transfer.trans (test ⟨_,small⟩)

private theorem pairA (u : ℕ) : 77309411329 ∣ secondPrime^(2^32*u)+1 ↔ u%18=9 :=
  period_iff (m:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) u

private theorem pairB (u : ℕ) : 206158430209 ∣ firstPrime^(2^35*u)+1 ↔ u%6=3 :=
  period_iff (m:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) u

private theorem pairC (u : ℕ) : 206158430209 ∣ secondPrime^(2^33*u)+1 ↔ u%2=1 :=
  period_iff (m:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) u

/-- The high repeated receipts are exactly these three combinations, including
the necessary and sufficient congruences on the odd exponent multiplier. -/
theorem exact_high_receipts {n b s u r z : ℕ} {S : Finset ℕ} (hs : Kernel n S)
    (shape : S=insert z core) (cap : z ≤ 500004191222) (bm : b∈S) (rm : r∈S)
    (high : 32 ≤ s) (ou : Odd u) :
    r ∣ b^(2^s*u)+1 ↔ r=z ∧ ((b=secondPrime ∧ z=77309411329 ∧ s=32 ∧ u%18=9) ∨
      (b=firstPrime ∧ z=206158430209 ∧ s=35 ∧ u%6=3) ∨ (b=secondPrime ∧ z=206158430209 ∧ s=33 ∧ u%2=1)) := by
  constructor
  · intro dv
    obtain ⟨rfl,alternatives⟩ := three_receipts hs shape cap bm rm high ou dv
    refine ⟨rfl,?_⟩
    rcases alternatives with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,rfl,(pairA u).mp dv⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,(pairB u).mp dv⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl,rfl,(pairC u).mp dv⟩)
  · rintro ⟨rfl,alternatives⟩
    rcases alternatives with ⟨rfl,rfl,rfl,rem⟩|⟨rfl,rfl,rfl,rem⟩|⟨rfl,rfl,rfl,rem⟩
    · exact (pairA u).mpr rem
    · exact (pairB u).mpr rem
    · exact (pairC u).mpr rem

/-- At all other high valuations, the whole odd component is squarefree in n
and cannot supply an odd factor to any other component. -/
theorem isolated_away_from_three {n b z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (shape : S=insert z core) (cap : z ≤ 500004191222) (bm : b∈S)
    (high : 32 ≤ valuation n b)
    (avoid : ¬((b=secondPrime ∧ z=77309411329 ∧ valuation n b=32 ∧ oddIndex n b%18=9) ∨
      (b=firstPrime ∧ z=206158430209 ∧ valuation n b=35 ∧ oddIndex n b%6=3) ∨
      (b=secondPrime ∧ z=206158430209 ∧ valuation n b=33 ∧ oddIndex n b%2=1))) :
    let C := oddComponent n b
    C ∣ n ∧ Squarefree C ∧ (∀r : ℕ,r.Prime → r ∣ C →
      r∉S ∧ n.factorization r=1 ∧ 2^(valuation n b+1) ∣ r-1) ∧
    (∀c : ℕ,c.Prime → c ∣ n → b≠c → C.Coprime (c^n.factorization c+1)) := by
  obtain ⟨bp,b2,sq⟩ := (hs b).mp bm
  have bn := (dvd_pow_self b (by decide : 2≠0)).trans sq
  obtain ⟨ou,eq⟩ := index_parts h bp bn
  apply isolated_off h hs bp b2 bn (by omega : 1 ≤ valuation n b) (show 2^valuation n b ∣ n.factorization b from ⟨_,eq⟩)
  intro r rm dv
  rw [eq] at dv
  exact avoid (((exact_high_receipts hs shape cap bm rm high ou).mp dv).2)

end OMA.Large128.Refined19423
#print axioms OMA.Large128.Refined19423.three_receipts
#print axioms OMA.Large128.Refined19423.exact_high_receipts
#print axioms OMA.Large128.Refined19423.isolated_away_from_three
