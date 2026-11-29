import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! The q=47 first window and the classification of its physical supports.
The original exponent-eleven census is by @kaleidoKurt, commit d2b15779,
and the archived q=47 window certificates are by RGerhardt-Pressmind.
The smooth-number wheel uses the equivalent small-factor proof from the q=61 branch. -/

/-
# Two certified partitions in the exponent-eleven branch of Erdős problem 1052

This file is self-contained over the accepted parent reduction. It covers the
normalized balance with five factors of three remaining, at exponent a ≥ 262.
If 37 is present, its removal leaves at least two primes with successors divisible
by three. If 37 is absent, removing the forced 23 and 31 still leaves at least
two such primes. The exact partitions [5] and [4], respectively, are excluded.

The proof classifies the remaining three-adic valuations, enumerates all possible
least primes in a finite interval, and bounds the weight of every possible
completion. The recursive Boolean checker has a proved soundness theorem.
Two closed kernel computations finish the single-part jobs. The theorem
`OMA.ElevenVerifiedCensus.normalized_from_remaining` identifies the six present
jobs and four absent jobs still required for this route to the full bound.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

Verified with Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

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
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
set_option exponentiation.threshold 512
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

theorem no_cap_prune {present a s S first rest} (caps : CapSound) (r : Realizes present a s S)
    (ha : 262≤a) (upper : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) (interval : floor s≤ceiling s)
    (ps : choices present s (floor s) (ceiling s)=first::rest) :
    let v := cap (first::rest) s first (ceiling s)
    ¬2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold) := by
  let v := cap (first::rest) s first (ceiling s)
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  have capQ : (v.denominator:ℚ)*W≤v.numerator := caps r ha upper gap limit interval ps
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have lowQ : 2*(s.denominator:ℚ)*threshold≤ N*W*((threshold:ℚ)+1) := low
  have N0 : 0≤N*((threshold:ℚ)+1) := by dsimp [N]; positivity
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left lowQ (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (N*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left capQ N0
    _ = _ := by ring
  apply not_lt_of_ge
  dsimp only [N] at rat
  exact_mod_cast rat

theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo≤p ∧ p≤hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- A successful finite traversal rules out every genuine integral state.
The remaining-weight estimate is its only mathematical parameter. -/
theorem run_sound (caps : CapSound) {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S := by
  induction fuel generalizing s S with
  | zero => simp [run] at yes
  | succ fuel ih =>
    intro r
    have upper := below_two r ha
    have d : ¬2*s.denominator≤2^s.twos := by omega
    simp only [run,d,if_false] at yes
    by_cases noGap : threshold*(2*s.denominator-2^s.twos)≤2^s.twos
    · simp [noGap] at yes
    rw [if_neg noGap] at yes
    by_cases tooLarge : 2^128≤ceiling s+1
    · rw [if_pos tooLarge] at yes
      contradiction
    rw [if_neg tooLarge] at yes
    have gap := Nat.lt_of_not_ge noGap
    have limit := Nat.lt_of_not_ge tooLarge
    obtain ⟨p,pc,hp,least,short⟩ := next_live r ha upper gap limit
    obtain ⟨le,hi⟩ := choice_bounds pc
    have interval := le.trans hi
    rw [if_neg (not_lt_of_ge interval)] at yes
    cases ps : choices present s (floor s) (ceiling s) with
    | nil => simp [ps] at pc
    | cons first rest =>
      have np := no_cap_prune caps r ha upper gap limit interval ps
      rw [ps] at yes
      simp only [np,if_false] at yes
      have all : (first::rest).all (fun q => run present fuel (after s q))=true := yes
      have child := (List.all_eq_true.mp all) p (ps ▸ pc)
      exact ih (after s p) (S.erase p) child (after_realizes r hp least short)

end OMA.ElevenReplaySound

/- The numerical pruning premise of the recursive exponent-eleven replay. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

set_option exponentiation.threshold 300 in
theorem actual_cap_sound : CapSound := by
  intro present a s S first rest r ha _ gap limit _ head
  have Hle : threshold≤2^a := by
    unfold threshold
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,hp,least,lower,upper⟩ :=
    least_in_window r.state (by unfold threshold; positivity : 0<threshold) Hle r.small
      (r.den ▸ cap_gap gap)
  have lowerAll (q : ℕ) (hq : q∈S) : floor s≤q := by
    unfold floor
    rw [r.den]
    exact max_le (r.lower _ hq) ((Nat.succ_le_of_lt lower).trans (least _ hq))
  have within : ∃p∈S,p≤ceiling s := ⟨p,hp,by simpa only [interval_ceiling r] using upper⟩
  apply choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lowerAll limit within
    (bounded_cost (r.state.total.le.trans r.small)) (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (fun q hq raw short => choice_mem r hq raw short) head


theorem closed_of_replay {present : Bool} {a : ℕ} (ha : 262≤a) (fuel : ℕ)
    (s : Node) (S : Finset ℕ) (yes : run present fuel s=true) : ¬Realizes present a s S :=
  run_sound actual_cap_sound ha fuel s S yes

end OMA.ElevenReplayCap

/- Put the normalized exponent-eleven balance into the exact replay start node. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The part list uses the descending order of the published census job names. -/
def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

private theorem initialNode {present : Bool} {a z b : ℕ} {opens : List ℕ} {D : ℕ} {S : Finset ℕ}
    (r : State a z b opens.toFinset S) (den : denominator b opens.toFinset = D)
    (nd : opens.Nodup) (small : b≤5) (exc : Disjoint (excluded present).toFinset S) :
    Realizes present a ⟨opens,encode (partition S),D,z,4⟩ S := by
  have costSmall := r.total.le.trans small
  have sum : (encode (partition S)).sum=b :=
    (encode_sum _).trans ((partition_value _ (bounded_cost costSmall)).trans r.total)
  refine ⟨?_,?_,nd,encode_positive _,encode_counts costSmall,?_,?_,exc,(show (2:ℕ)≤4 by decide)⟩
  · simpa only [sum] using r
  · simpa only [sum] using den.symm
  · simpa only [sum] using small
  · intro p hp
    exact (by decide : 4≤5).trans (r.future p hp).2

theorem present_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let parts := encode (partition (T.erase 37))
    parts∈jobs true ∧ Realizes true a (start true parts) (T.erase 37) := by
  obtain ⟨s,mem⟩ := present_state h bal no257 budget h37
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([37]:List ℕ).toFinset=({37}:Finset ℕ) := by decide
  apply initialNode (opens:=[37]) (b:=5)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded true).toFinset=fixedPresent by decide] using present_exclusions h

theorem absent_start {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    let parts := encode (partition S)
    parts∈jobs false ∧ Realizes false a (start false parts) S := by
  obtain ⟨s,mem⟩ := absent_state h bal no257 budget h23 h31
  refine ⟨List.mem_map_of_mem (f:=encode) mem,?_⟩
  have setEq : ([19,23,31]:List ℕ).toFinset=({19,23,31}:Finset ℕ) := by decide
  apply initialNode (opens:=[19,23,31]) (b:=4)
  · simpa only [setEq] using s
  · decide
  · decide
  · decide
  · simpa only [show (excluded false).toFinset=fixedAbsent by decide] using absent_exclusions h no37

end OMA.ElevenReplaySound

/- The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/
namespace OMA.FortySeven
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenCensusReplay

def along (parts ps : List ℕ) : Node := ps.foldl after (start true parts)
theorem restore {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let T := insert 37 (insert 31 (insert 47 R))
    InitialPrime T ∧ ElevenPartitionStart.balance a T ∧
    (∀ p∈T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧
    (∃! p, p∈T ∧ 19∣p+1) ∧ (∑ p∈T,cost p) = 5 := by
  dsimp only
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pp,p2,off⟩ := pr p hp
      refine ⟨pp,p2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at off ⊢
      tauto
  · unfold ElevenPartitionStart.balance
    simp only [prod_insert h37,prod_insert h31,prod_insert h47]
    calc
      _ = 19*((2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · exact ⟨(unused p hp).1,(unused p hp).2.2⟩
  · refine ⟨37,⟨by simp,by decide⟩,?_⟩
    rintro p ⟨hp,hd⟩
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · rfl
    · exact ((by decide : ¬19∣31+1) hd).elim
    · exact ((by decide : ¬19∣47+1) hd).elim
    · exact ((unused p hp).2.1 hd).elim
  · simp only [sum_insert h37,sum_insert h31,sum_insert h47,cost,
      show (37+1 : ℕ).factorization 3=0 by decide +kernel,
      show (31+1 : ℕ).factorization 3=0 by decide +kernel,
      show (47+1 : ℕ).factorization 3=1 by decide +kernel,zero_add]
    simpa only [show (47+1 : ℕ).factorization 3=1 by decide +kernel,Nat.add_comm] using budget

theorem live_from_h4 {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    profile∈jobs true ∧ Realizes true a (along profile [31,47]) R := by
  let T := insert 37 (insert 31 (insert 47 R))
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 47 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 47 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l47 (p : ℕ) (hp : p∈insert 47 R) : 47≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r47 := after_realizes r31 (mem_insert_self 47 _) l47 (by decide)
  rw [erase_insert h47] at r47
  exact ⟨hj,r47⟩

end OMA.FortySeven

/- Arithmetic window certificates used in the exponent-eleven q = 47 branch. The existing window and wheel lemmas are included with the census sources. -/

/-
# Closed finite catalogs of possible primes in a census state
A catalog may contain new primes in addition to the old open slots. Finite
closure under the successor formula proves its completeness by strong
induction. No bound on the number of new odd factors is required.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenReplaySound ElevenPartitionBridge ElevenCensusReplay

/-- A lower bound on every actual remaining prime changes only the search floor. -/
theorem raise_floor {side a s S} (r : Realizes side a s S) {k : ℕ}
    (hs : ∀ p∈S,k≤p) : Realizes side a {s with first:=max s.first k} S :=
  {r with lower := fun p hp => max_le (r.lower p hp) (hs p hp),
          first_two := r.first_two.trans (le_max_left _ _)}

private theorem from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

/-- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
theorem catalog_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

end OMA.SixtyOneWindow

/-
# Checking whole finite intervals of residual primes
These bounds apply to the remaining list during a window scan, even when some
admissible primes in the list are ultimately absent.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem empty_budget_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) := by
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let O := s.openPrimes.toFinset ∪ small
  have subS : small⊆S := filter_subset _ _
  have subK : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp hp with old | sm
    · exact disjoint_left.mp r.state.disjoint old (mem_sdiff.mp hf).1
    · exact (mem_sdiff.mp hf).2 sm
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,le⟩)
  have hpos (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp hp with h|h
    · exact r.state.old p h
    · exact r.state.future p (subS h)
  have htotal : ∑ p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have none : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨hf,hd⟩ := mem_filter.mp h
    have one := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    have zero := (single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) ((mem_sdiff.mp hf).1)).trans htotal.le
    exact (Nat.not_lt_of_ge zero) one
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W 0 hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    none tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (by simpa only [Nat.add_zero] using cards)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

/-- A state with no remaining three-adic charge can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
theorem excludes_coarse {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := empty_budget_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

end OMA.SixtyOneWindow

/-
# A sound executable scan of an entire window
Each selected candidate must consume a divisor of the current odd denominator.
Skipping an absent candidate leaves the arithmetic state unchanged. At the
end all remaining members exceed W. Either operation preserves realizability.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def raised (s : Node) (W : ℕ) : Node := {s with first:=max s.first (W+1)}

def may_take (s : Node) (p : ℕ) : Bool :=
  s.denominator % ((p+1)/2^(valuation 2 128 (p+1))) == 0

theorem may_take_true {side a s S p} (r : Realizes side a s S) (hp : p∈S)
    (least : ∀ q∈S,p≤q) (limit : p+1<2^128) : may_take s p=true := by
  obtain ⟨_,_,shape,dvd,_,_⟩ := advance r.state hp least
  have v := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have eq : (p+1)/2^((p+1).factorization 2)=oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  simpa only [may_take,v,eq,r.den,beq_iff_eq] using Nat.mod_eq_zero_of_dvd dvd

def scan (W : ℕ) (cut : Node → List ℕ → Bool) (finish : Node → Bool) :
    List ℕ → Node → Bool
  | [], s => cut s [] || finish (raised s W)
  | p::ps, s => cut s (p::ps) ||
      (scan W cut finish ps s && (!may_take s p || scan W cut finish ps (after s p)))

theorem scan_sound {side : Bool} {a W : ℕ} {cut : Node→List ℕ→Bool} {finish : Node→Bool}
    (limit : W+1<2^128)
    (hcut : ∀ s ps S, Realizes side a s S → (∀ p∈S,p≤W → p∈ps) → cut s ps=true → False)
    (hfinish : ∀ s S, Realizes side a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes side a s S)
    (sorted : ps.Pairwise (·≤·)) (below : ∀p∈ps,p≤W)
    (complete : ∀ p∈S,p≤W → p∈ps) (yes : scan W cut finish ps s=true) : False := by
  induction ps generalizing s S with
  | nil =>
    simp only [scan,Bool.or_eq_true] at yes
    rcases yes with dead|done
    · exact hcut s [] S r complete dead
    · have future (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (complete p hp (by omega))
      exact hfinish (raised s W) S (raise_floor r future) done
  | cons p ps ih =>
    simp only [scan,Bool.or_eq_true,Bool.and_eq_true] at yes
    rcases yes with dead|more
    · exact hcut s (p::ps) S r complete dead
    · obtain ⟨skipped,took⟩ := more
      obtain ⟨head,ord⟩ := List.pairwise_cons.mp sorted
      have subbound (q : ℕ) (hq : q∈ps) := below q (List.mem_cons_of_mem p hq)
      by_cases hp : p∈S
      · have least (q : ℕ) (hq : q∈S) : p≤q := by
          by_cases small : q≤W
          · rcases List.mem_cons.mp (complete q hq small) with rfl|h
            · exact le_rfl
            · exact head q h
          · exact (below p List.mem_cons_self).trans (by omega)
        have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
        have alive := may_take_true r hp least short
        simp only [alive,Bool.not_true,Bool.false_eq_true,false_or] at took
        apply ih (after s p) (S.erase p) (after_realizes r hp least short) ord subbound _ took
        intro q hq small
        exact (List.mem_cons.mp (complete q (mem_of_mem_erase hq) small)).resolve_left (mem_erase.mp hq).1
      · apply ih s S r ord subbound _ skipped
        intro q hq small
        exact (List.mem_cons.mp (complete q hq small)).resolve_left (fun eq => hp (eq ▸ hq))

end OMA.SixtyOneWindow

/- The earlier cap can be used at any larger verified right endpoint.
The original state ensures that an actual least prime occurs by the default
horizon. The longer list sharpens the cap for suppliers beyond that horizon. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def hasWindow (s : Node) : Bool :=
  decide (2^s.twos<2*s.denominator ∧ 2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128)

theorem window_data {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (safe : hasWindow s=true) :
    (∀ p∈S,floor s≤p) ∧ ∃ p∈S,p≤ceiling s := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,_⟩ := next_live r ha up gap limit
  obtain ⟨lo,hi⟩ := choice_bounds hp
  exact ⟨fun q hq => lo.trans (least q hq),p,hs,hi⟩

def wideReject (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
    match choices side s (floor s) hi with
    | [] => false
    | head::tail =>
      let v := cap (head::tail) s head hi
      decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

theorem wide_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (hi : ℕ) (yes : wideReject side s hi=true) : False := by
  simp only [wideReject,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨safe,cover,limit⟩,yes⟩ := yes
  obtain ⟨lower,p,hp,within⟩ := window_data r ha safe
  cases head : choices side s (floor s) hi with
  | nil => simp [head] at yes
  | cons h t =>
    let v := cap (h::t) s h hi
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator :=
      ElevenReplayCap.choices_cap_cross r.state r.nodup (r.first_two.trans (le_max_left _ _)) lower
        limit ⟨p,hp,within.trans cover⟩ (bounded_cost (r.state.total.le.trans r.small))
        (fun j hj => r.counts j (mem_Icc.mp hj).1) (fun p hp raw lim => choice_mem r hp raw lim) head
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have bound : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
        ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
      _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
      _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*(∏p∈S,AW p)*((threshold:ℚ)+1)) :=
        mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
      _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*(∏p∈S,AW p)) := by ring
      _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator :=
        mul_le_mul_of_nonneg_left capQ (by positivity)
      _ = _ := by ring
    have islow : 2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) := by
      simpa only [head,decide_eq_true_eq] using yes
    exact (not_lt_of_ge (show s.denominator*v.denominator*(2*threshold) ≤
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast bound)) islow

end OMA.SixtyOneWindow

/- From a finite, independently generated list of window exits to a proof
that the original arithmetic state is impossible. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private def closedCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.candidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || excludesComposite p || K.contains p)

def coarseCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty &&
    decide ((2^s.twos:ℕ)*(∏p∈K.toFinset,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.toFinset.card) * (((W:ℚ)+1)/(W-3))) <
       2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)))

private theorem coarse_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : coarseCut W s K=true) : False := by
  simp only [coarseCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at cut
  rcases cut with big|⟨parts,low⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  · exact excludes_coarse r ha hw parts _ (fun p hp top => List.mem_toFinset.mpr (complete p hp top)) low

private def eqNode (a b : Node) : Bool :=
  a.first==b.first && a.twos==b.twos && a.denominator==b.denominator &&
    a.parts==b.parts && a.openPrimes==b.openPrimes

private theorem eqNode_eq {s t : Node} (h : eqNode s t=true) : s=t := by
  cases s
  cases t
  simp only [eqNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def exits (side : Bool) (children : List Node) (s : Node) : Bool :=
  run side 1 s || wideReject side s (ceiling s*64) || children.any (eqNode s)

private theorem exits_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {children : List Node} (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : exits side children s=true) : False := by
  simp only [exits,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (trivial|wide)|⟨n,hn,eq⟩
  · exact ElevenReplayCap.closed_of_replay ha 1 s S trivial r
  · exact wide_sound r ha _ wide
  · exact closed n hn S ((eqNode_eq eq) ▸ r)

def windowCertificate (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    closedCatalog side s W K && scan W (coarseCut W) (exits side children) K s

theorem windowCertificate_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : windowCertificate side s W K children=true) : False := by
  simp only [windowCertificate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := catalog_complete r K lower limit nd pos (by
    intro p hp pr exc
    have hit := List.all_eq_true.mp covered p hp
    simp only [Bool.or_eq_true,List.contains_iff_mem] at hit
    exact hit.elim (fun alt => alt.elim (fun h => (exc h).elim) (fun h => (excludesComposite_sound h pr).elim)) id)
  exact scan_sound limit (fun _ _ _ real complete hc => coarse_sound real ha hw complete hc)
    (fun _ _ real hit => exits_sound real ha closed hit) K s S r ord below allS scanOK

theorem children_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    {ps : List ℕ} (safe : hasWindow s=true)
    (choicesEq : choices side s (floor s) (ceiling s)=ps)
    (closed : ∀ p∈ps, ∀ U, ¬Realizes side a (after s p) U) : False := by
  obtain ⟨up,gap,limit⟩ : 2^s.twos<2*s.denominator ∧
      2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128 := of_decide_eq_true safe
  obtain ⟨p,hp,hs,least,short⟩ := next_live r ha up gap limit
  exact closed p (choicesEq ▸ hp) _ (after_realizes r hs least short)

end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def integerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem integerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : integerCut W s K=true) : False := by
  simp only [integerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_coarse r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [ratio_prod V pos,div_pow]
  exact cross c e h (by positivity) low
end OMA.SixtyOneWindow

/- A prime-preserving gcd sieve and lower-window generator for checking the finite catalog. -/

/- Exact lower-window acceleration for kaleidoKurt's candidate list. -/
namespace Core243Event

def windowDoubles (H L fuel z : ℕ) : List ℕ :=
  if z=0 then [] else
    let k := if z≤L then (L/z).log2+1 else 0
    if fuel≤k then [] else doubles H (fuel-k) (z <<< k)

def fastCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  let js := List.range (b+1)
  (products (hi+1) slots).flatMap fun d =>
    js.flatMap fun j =>
      (windowDoubles (hi+1) (lo+1) K (2*(3^j*d))).map (fun z => z-1)

private theorem doubles_empty {H z : ℕ} (fuel : ℕ) (above : H<z) :
    doubles H fuel z=[] := by cases fuel <;> simp [doubles,Nat.not_le.mpr above]

private theorem doubles_bounds {H fuel z x : ℕ} (mem : x∈doubles H fuel z) :
    z≤x ∧ x≤H := by
  induction fuel generalizing z with
  | zero => simp [doubles] at mem
  | succ f ih =>
    rw [doubles] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|rest
      · omega
      · have := ih rest
        omega
    · contradiction

private theorem filter_skip {H L : ℕ} (fuel z k : ℕ)
    (skip : ∀ t<k, z*2^t≤L) :
    (doubles H fuel z).filter (fun x => decide (L<x)) =
      (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) := by
  induction k generalizing fuel z with
  | zero => simp
  | succ k ih =>
    have drop : z≤L := by simpa using skip 0 (Nat.succ_pos _)
    have tail : ∀ t<k, (2*z)*2^t≤L := by
      intro t ht
      have h := skip (t+1) (by omega)
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
    cases fuel with
    | zero => simp [doubles]
    | succ f =>
      have head : (doubles H (f+1) z).filter (fun x => decide (L<x)) =
          (doubles H f (2*z)).filter (fun x => decide (L<x)) := by
        by_cases hz : z≤H
        · simp [doubles,hz,show ¬L<z by omega]
        · rw [doubles_empty _ (by omega),doubles_empty _ (by omega)]
      rw [head,ih f (2*z) tail]
      simp only [Nat.succ_sub_succ_eq_sub,pow_succ,mul_assoc,mul_comm]

theorem windowDoubles_eq (H L fuel z : ℕ) :
    windowDoubles H L fuel z = (doubles H fuel z).filter (fun x => decide (L<x)) := by
  by_cases zero : z=0
  · subst z
    simp only [windowDoubles]
    induction fuel with
    | zero => rfl
    | succ n ih => simpa [doubles] using ih
  let k := if z≤L then (L/z).log2+1 else 0
  have pos : 0<z := Nat.pos_of_ne_zero zero
  have dropped : ∀ t<k, z*2^t ≤ L := by
    intro t ht
    by_cases low : z≤L
    · simp only [k,low,if_true] at ht
      have dp : L/z ≠ 0 := (Nat.div_pos low pos).ne'
      have le : 2^t ≤ L/z := (Nat.le_log2 dp).mp (by omega)
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le pos).mp le
    · simp [k,low] at ht
  have first : L<z*2^k := by
    by_cases low : z≤L
    · simp only [k,low,if_true]
      have lt : L/z < 2^((L/z).log2+1) := Nat.lt_log2_self
      simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pos).mp lt
    · simpa [k,low] using (Nat.lt_of_not_ge low)
  rw [filter_skip fuel z k dropped]
  have all : (doubles H (fuel-k) (z*2^k)).filter (fun x => decide (L<x)) =
      doubles H (fuel-k) (z*2^k) :=
    List.filter_eq_self.mpr fun x hx => by simpa using first.trans_le (doubles_bounds hx).1
  rw [all]
  unfold windowDoubles
  rw [if_neg zero]
  change (if fuel≤k then [] else doubles H (fuel-k) (z <<< k)) = _
  rw [Nat.shiftLeft_eq]
  split
  · rename_i short
    rw [Nat.sub_eq_zero_of_le short]
    rfl
  · rfl

private theorem window_pred (lo hi : ℕ) (xs : List ℕ) (upper : ∀ x∈xs, x≤hi+1) :
    (xs.filter (fun z => decide (lo+1<z))).map (fun z => z-1) =
      (xs.map (fun z => z-1)).filter (fun p => decide (lo<p ∧ p≤hi)) := by
  rw [List.filter_map]
  apply congrArg (List.map (fun z : ℕ => z-1))
  apply List.filter_congr
  intro x hx
  have ub := upper x hx
  have same : (lo+1<x) ↔ (lo<x-1 ∧ x-1≤hi) := by omega
  simp only [Function.comp_apply,same]

theorem fastCandidates_eq (K b lo hi : ℕ) (slots : List ℕ) :
    fastCandidates K b lo hi slots = candidates K b lo hi slots := by
  unfold fastCandidates candidates shifts
  simp only [List.map_flatMap,List.filter_flatMap]
  congr 1
  funext d
  congr 1
  funext j
  rw [windowDoubles_eq]
  exact window_pred lo hi _ (fun _ hx => (doubles_bounds hx).2)

end Core243Event

namespace OMA.SixtyOneWindow
open Finset ElevenCensusReplay ElevenReplaySound
set_option maxRecDepth 100000
private theorem small_product_coprime {p B : ℕ} (hp : p.Prime) (h : B < p) (xs : List ℕ)
    (bound : xs.all (fun n => decide (0 < n ∧ n ≤ B)) = true) : Nat.Coprime p xs.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have lo : 0 < n ∧ n ≤ B := of_decide_eq_true (List.all_eq_true.mp bound n hn)
  exact Nat.coprime_of_lt_prime lo.1.ne' (lo.2.trans_lt h) hp

def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private theorem wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private theorem wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
private def factors8191 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191]
set_option maxRecDepth 100000 in
private theorem wheel8191_coprime {p : ℕ} (hp : p.Prime) (h : 8191 < p) : Nat.Coprime p wheel8191 := by
  have e : factors8191.prod = wheel8191 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors8191 (by decide +kernel)
def wheel (p : ℕ) : ℕ := if 8191<p then wheel8191 else if 1021<p then wheel1021 else if 127<p then wheel127 else 1
theorem wheel_prime {p : ℕ} (prime : p.Prime) : Nat.Coprime p (wheel p) := by
  unfold wheel
  split
  · next h => exact wheel8191_coprime prime h
  · split
    · next h => exact wheel1021_coprime prime h
    · split
      · next h => exact wheel127_coprime prime h
      · exact Nat.coprime_one_right _

def wheelCatalog (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) : Bool :=
  (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => (excluded side).contains p || K.contains p || Nat.gcd p (wheel p) != 1 || excludesComposite p)

theorem wheel_complete {side a s S} (r : Realizes side a s S) (K : List ℕ)
    {W : ℕ} (lower : ∀ p∈S,floor s≤p) (limit : W+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (pos : ∀ p∈K,0<p) (hc : wheelCatalog side s W K=true) :
    ∀ p∈S,p≤W → p∈K := by
  apply catalog_complete r K lower limit nd pos
  intro p hp pr exc
  unfold wheelCatalog at hc
  rw [Core243Event.fastCandidates_eq] at hc
  have hit := List.all_eq_true.mp hc p hp
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime pr
  simp only [Bool.or_eq_true,List.contains_iff_mem,bne_iff_ne,cop] at hit
  rcases hit with ((no|yes)|wrong)|bad
  · exact (exc no).elim
  · exact yes
  · exact (wrong rfl).elim
  · exact (excludesComposite_sound bad pr).elim

end OMA.SixtyOneWindow



/- The number of long paths can be increased only by Mersenne primes.
An ordinary prime in the window consumes a distinct old or smaller prime.
The resulting tail bound uses the actual Mersenne entries of the catalog. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

def binaryRoot (p : ℕ) : Bool := p+1 == 2^(p+1).log2

theorem tight_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have totals : ∑p∈S,cost p = 0 := by simpa only [parts,List.sum_nil] using r.state.total
  have zero {p : ℕ} (hp : p∈S) : cost p=0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans totals.le)
  have no3 : (far.filter (fun p => 3∣p+1)).card ≤ 0 := by
    suffices far.filter (fun p => 3∣p+1) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hf,hd⟩ := mem_filter.mp hp
    have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) hd
    exact (Nat.not_lt_of_ge (zero (farS hf)).le) pos
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W 0 hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) no3 tail
  let roots := small.filter (fun p => binaryRoot p=true)
  have rootsK : roots⊆ K.filter (fun p => binaryRoot p=true) := by
    intro p hp
    obtain ⟨hs,yes⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨sk hs,yes⟩
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero (ss hs),pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := card_le_card rootsK
    change (pool\spent).card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
end OMA.SixtyOneWindow

/- Natural-number arithmetic for the finite-window weight comparison.
The kernel can compare two products directly, without computing a quotient
or normalizing an intermediate rational for each possible subset.
-/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem excludes_tight {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (parts : s.parts=[]) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := tight_window_bound r hw parts K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem tight_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem tight_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def rootCountCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (s.parts.isEmpty && !(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem rootCountCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : rootCountCut W s K=true) : False := by
  simp only [rootCountCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨⟨parts,nz⟩,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have wd : 3≤W := by omega
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : 0<(W:ℚ)-3 := sub_pos.mpr (by exact_mod_cast (by omega : 3<W))
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(W+1)*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(W-3) := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3):ℕ):ℚ) by exact_mod_cast small)
    push_cast [Nat.cast_sub wd] at q
    push_cast
    exact q
  apply excludes_tight r ha hw parts V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [tight_ratio_prod V pos,div_pow]
  exact tight_cross c e h (by positivity) low
private theorem sameNodeTight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def tightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (rootCountCut W) (exits side children) K s

theorem tightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : tightWindow side s W K children=true) : False := by
  simp only [tightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNodeTight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow


/- Proof-carrying ordered successor lists for the certified exponent-eleven census.
Each discarded composite can be supplied with a checked proper divisor. -/
namespace OMA.FortySevenCatalog
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap
open SixtyOneWindow (hasWindow window_data)
set_option exponentiation.threshold 512

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  ps.contains p || !validShape s.parts p || (excluded true).contains p ||
    decide (1<w ∧ w<p ∧ w∣p) || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

def raw (s : Node) (h : ℕ) := Core243Event.fastCandidates 128 s.parts.sum (floor s-1) h s.openPrimes

private theorem named {a s S p h ps ws} (r : Realizes true a s S) (hp : p∈S) (_lim : p+1<2^128)
    (mem : p∈choices true s (floor s) h) (ok : rows s ps (raw s h) ws=true) : p∈ps := by
  simp only [choices,List.mem_insertionSort,List.mem_filter] at mem
  have shape := mem.2
  simp only [Bool.and_eq_true] at shape
  apply rows_sound r hp shape.1.2 _ ok
  simpa only [raw,Core243Event.fastCandidates_eq] using mem.1

private theorem custom_cap {a s S h q qs ws} (r : Realizes true a s S)
    (lo : ∀p∈S,floor s≤p) (bound : h+1<2^128)
    (order : (q::qs).Pairwise (·≤·)) (range : ∀p∈q::qs,2≤p ∧ p≤h)
    (ok : rows s (q::qs) (raw s h) ws=true) (within : ∃p∈S,p≤h) :
    (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h) := by
  have original := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
    lo bound (fun p hp next lim => choice_mem r hp next lim)
  apply cap_sound r.state _ r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  constructor
  · exact List.pairwise_map.mpr order
  · rintro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact range p hp
  · intro p hp ph old
    obtain ⟨v,hv,tagEq⟩ := List.mem_map.mp (original.cover p hp ph old)
    have key : v=p := congrArg ElevenRemainingWeight.Entry.p tagEq
    subst v
    exact List.mem_map.mpr ⟨p,named r hp (by omega) hv ok,tagEq⟩

def capCut (s : Node) (h q : ℕ) (qs : List ℕ) :=
  let v := cap (q::qs) s q h
  decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

private theorem cut_sound {a s S h q qs} (r : Realizes true a s S) (ha : 262≤a)
    (wt : (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h))
    (ok : capCut s h q qs=true) : False := by
  let v := cap (q::qs) s q h
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have bound : (v.denominator:ℚ)*W ≤ v.numerator := by
    change W ≤ (v.numerator:ℚ)/v.denominator at wt
    by_cases zero : v.denominator=0
    · simp [zero]
    · simpa only [mul_comm] using (le_div_iff₀ (show (0:ℚ)<v.denominator by exact_mod_cast Nat.pos_of_ne_zero zero)).mp wt
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have relate : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*W*((threshold:ℚ)+1)) := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring
  have no : s.denominator*v.denominator*(2*threshold)≤2^s.twos*v.numerator*(threshold+1) := by exact_mod_cast relate
  exact (not_lt_of_ge no) (of_decide_eq_true ok)

inductive ProofTree where
  | above
  | split (ws : List ℕ) (next : List (ℕ×ProofTree))
  | bound (H : ℕ) (ps ws : List ℕ)
  | exit

def sameNode (s t : Node) :=
  s.first==t.first && s.twos==t.twos && s.denominator==t.denominator && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem sameNode_sound {s t} (h : sameNode s t=true) : s=t := by
  cases s;cases t
  simp only [sameNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def validate (exits : List Node) : ℕ → Node → ProofTree → Bool
  | 0,_,_ => false
  | _fuel+1,s,.above => decide (2*s.denominator≤2^s.twos)
  | _fuel+1,s,.exit => exits.any (sameNode s)
  | fuel+1,s,.split ws next =>
    hasWindow s && rows s (next.map Prod.fst) (raw s (ceiling s)) ws &&
      next.all (fun z => validate exits fuel (after s z.1) z.2)
  | _fuel+1,s,.bound H ps ws => hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    rows s ps (raw s H) ws && match ps with
      | [] => decide (H=ceiling s)
      | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) && capCut s H q qs

theorem validate_sound {a : ℕ} (ha : 262≤a) (ends : List Node)
    (closed : ∀s∈ends,∀S,¬Realizes true a s S) (fuel : ℕ) {s t S}
    (ok : validate ends fuel s t=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s t S with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases t with
    | above => exact (not_le_of_gt (below_two r ha)) (of_decide_eq_true ok)
    | exit =>
      obtain ⟨u,hu,ss⟩ := List.any_eq_true.mp ok
      exact closed u hu _ ((sameNode_sound ss) ▸ r)
    | split ws next =>
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨⟨win,tab⟩,children⟩ := ok
      simp only [hasWindow,decide_eq_true_eq] at win
      obtain ⟨p,choice,mem,least,short⟩ := next_live r ha win.1 win.2.1 win.2.2
      obtain ⟨⟨q,k⟩,hq,eq⟩ := List.mem_map.mp (named r mem short choice tab)
      dsimp only at eq
      subst q
      exact ih (List.all_eq_true.mp children (p,k) hq) (after_realizes r mem least short)
    | bound H ps ws =>
      simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨win,bounds⟩,tab⟩,numeric⟩ := ok
      have info := window_data r ha win
      obtain ⟨p,hp,ph⟩ := info.2
      have inside : p≤H := ph.trans bounds.1
      cases ps with
      | nil =>
        have eq : H=ceiling s := of_decide_eq_true numeric
        subst H
        have code := win
        simp only [hasWindow,decide_eq_true_eq] at code
        obtain ⟨t,choice,member,_,short⟩ := next_live r ha code.1 code.2.1 code.2.2
        exact List.not_mem_nil (named r member short choice tab)
      | cons q qs =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at numeric
        exact cut_sound r ha (custom_cap r info.1 bounds.2 numeric.1.1 numeric.1.2 tab ⟨p,hp,inside⟩) numeric.2

end OMA.FortySevenCatalog


/- Proof-carrying ordered successor lists for the certified exponent-eleven census.
Each discarded composite can be supplied with a checked proper divisor. -/
namespace OMA.FortySevenHybrid
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge ElevenReplayCap
open SixtyOneWindow (hasWindow window_data)
set_option exponentiation.threshold 512

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
    (excluded true).contains p || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

def raw (s : Node) (h : ℕ) := Core243Event.fastCandidates 128 s.parts.sum (floor s-1) h s.openPrimes

private theorem named {a s S p h ps ws} (r : Realizes true a s S) (hp : p∈S) (_lim : p+1<2^128)
    (mem : p∈choices true s (floor s) h) (ok : rows s ps (raw s h) ws=true) : p∈ps := by
  simp only [choices,List.mem_insertionSort,List.mem_filter] at mem
  have shape := mem.2
  simp only [Bool.and_eq_true] at shape
  apply rows_sound r hp shape.1.2 _ ok
  simpa only [raw,Core243Event.fastCandidates_eq] using mem.1

private theorem custom_cap {a s S h q qs ws} (r : Realizes true a s S)
    (lo : ∀p∈S,floor s≤p) (bound : h+1<2^128)
    (order : (q::qs).Pairwise (·≤·)) (range : ∀p∈q::qs,2≤p ∧ p≤h)
    (ok : rows s (q::qs) (raw s h) ws=true) (within : ∃p∈S,p≤h) :
    (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h) := by
  have original := choices_catalog (present:=true) r.state r.nodup (r.first_two.trans (le_max_left _ _))
    lo bound (fun p hp next lim => choice_mem r hp next lim)
  apply cap_sound r.state _ r.nodup rfl (fun j hj => r.counts j (mem_Icc.mp hj).1)
    (bounded_cost (r.state.total.le.trans r.small)) within
  constructor
  · exact List.pairwise_map.mpr order
  · rintro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact range p hp
  · intro p hp ph old
    obtain ⟨v,hv,tagEq⟩ := List.mem_map.mp (original.cover p hp ph old)
    have key : v=p := congrArg ElevenRemainingWeight.Entry.p tagEq
    subst v
    exact List.mem_map.mpr ⟨p,named r hp (by omega) hv ok,tagEq⟩

def capCut (s : Node) (h q : ℕ) (qs : List ℕ) :=
  let v := cap (q::qs) s q h
  decide (2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold))

private theorem cut_sound {a s S h q qs} (r : Realizes true a s S) (ha : 262≤a)
    (wt : (∏p∈S,ElevenForest.AW p) ≤ val (cap (q::qs) s q h))
    (ok : capCut s h q qs=true) : False := by
  let v := cap (q::qs) s q h
  let W : ℚ := ∏p∈S,ElevenForest.AW p
  have bound : (v.denominator:ℚ)*W ≤ v.numerator := by
    change W ≤ (v.numerator:ℚ)/v.denominator at wt
    by_cases zero : v.denominator=0
    · simp [zero]
    · simpa only [mul_comm] using (le_div_iff₀ (show (0:ℚ)<v.denominator by exact_mod_cast Nat.pos_of_ne_zero zero)).mp wt
  have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
  have relate : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤ ((2^s.twos:ℕ):ℚ)*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _ ≤ (v.denominator:ℚ)*(((2^s.twos:ℕ):ℚ)*W*((threshold:ℚ)+1)) := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _ ≤ (((2^s.twos:ℕ):ℚ)*((threshold:ℚ)+1))*v.numerator := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring
  have no : s.denominator*v.denominator*(2*threshold)≤2^s.twos*v.numerator*(threshold+1) := by exact_mod_cast relate
  exact (not_lt_of_ge no) (of_decide_eq_true ok)

inductive ProofTree where
  | above
  | split (ws : List ℕ) (next : List (ℕ×ProofTree))
  | bound (H : ℕ) (ps ws : List ℕ)
  | pin (state : Node) (plan : ProofTree)
  | jump (w : ℕ) (k : List ℕ) (cs : List (Node × ProofTree))
  | exit

def sameNode (s t : Node) :=
  s.first==t.first && s.twos==t.twos && s.denominator==t.denominator && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem sameNode_sound {s t} (h : sameNode s t=true) : s=t := by
  cases s;cases t
  simp only [sameNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def validate (exits : List Node) : ℕ → Node → ProofTree → Bool
  | 0,_,_ => false
  | _fuel+1,s,.above => decide (2*s.denominator≤2^s.twos)
  | _fuel+1,s,.exit => exits.any (sameNode s)
  | fuel+1,s,.split ws next =>
    hasWindow s && rows s (next.map Prod.fst) (raw s (ceiling s)) ws &&
      next.all (fun z => validate exits fuel (after s z.1) z.2)
  | fuel+1,s,.pin t plan => sameNode s t && validate exits fuel t plan
  | fuel+1,s,.jump w k cs => SixtyOneWindow.tightWindow true s w k (cs.map Prod.fst) &&
    cs.all (fun z => validate exits fuel z.1 z.2)
  | _fuel+1,s,.bound H ps ws => hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    rows s ps (raw s H) ws && match ps with
      | [] => decide (H=ceiling s)
      | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) && capCut s H q qs

theorem validate_sound {a : ℕ} (ha : 262≤a) (ends : List Node)
    (closed : ∀s∈ends,∀S,¬Realizes true a s S) (fuel : ℕ) {s t S}
    (ok : validate ends fuel s t=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s t S with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases t with
    | above => exact (not_le_of_gt (below_two r ha)) (of_decide_eq_true ok)
    | exit =>
      obtain ⟨u,hu,ss⟩ := List.any_eq_true.mp ok
      exact closed u hu _ ((sameNode_sound ss) ▸ r)
    | split ws next =>
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨⟨win,tab⟩,children⟩ := ok
      simp only [hasWindow,decide_eq_true_eq] at win
      obtain ⟨p,choice,mem,least,short⟩ := next_live r ha win.1 win.2.1 win.2.2
      obtain ⟨⟨q,k⟩,hq,eq⟩ := List.mem_map.mp (named r mem short choice tab)
      dsimp only at eq
      subst q
      exact ih (List.all_eq_true.mp children (p,k) hq) (after_realizes r mem least short)
    | pin t plan =>
      simp only [validate,Bool.and_eq_true] at ok
      obtain ⟨eq,run⟩ := ok
      exact ih run (sameNode_sound eq ▸ r)
    | jump w k cs =>
      simp only [validate,Bool.and_eq_true] at ok
      apply SixtyOneWindow.tightWindow_sound r ha w k (cs.map Prod.fst) _ ok.1
      intro n hn V v
      obtain ⟨⟨t,c⟩,hc,rfl⟩ := List.mem_map.mp hn
      exact ih (List.all_eq_true.mp ok.2 (t,c) hc) v
    | bound H ps ws =>
      simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨win,bounds⟩,tab⟩,numeric⟩ := ok
      have info := window_data r ha win
      obtain ⟨p,hp,ph⟩ := info.2
      have inside : p≤H := ph.trans bounds.1
      cases ps with
      | nil =>
        have eq : H=ceiling s := of_decide_eq_true numeric
        subst H
        have code := win
        simp only [hasWindow,decide_eq_true_eq] at code
        obtain ⟨t,choice,member,_,short⟩ := next_live r ha code.1 code.2.1 code.2.2
        exact List.not_mem_nil (named r member short choice tab)
      | cons q qs =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at numeric
        exact cut_sound r ha (custom_cap r info.1 bounds.2 numeric.1.1 numeric.1.2 tab ⟨p,hp,inside⟩) numeric.2

end OMA.FortySevenHybrid


/- A finite-window tail bound with arbitrary remaining powers of three. -/
namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

theorem window_budget {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈S.filter (fun p => p≤W),AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length) *
        (((W:ℚ)+1)/(W-3))) := by
  classical
  let small := S.filter (fun p => p≤W)
  let far := S \ small
  let pool := s.openPrimes.toFinset ∪ small
  let spent := small.biUnion used
  let O := pool \ spent
  have ss : small⊆S := filter_subset _ _
  have sk : small⊆K := by
    intro p hp
    exact complete p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have farS : far⊆S := sdiff_subset
  have tail (p : ℕ) (hp : p∈far) : W<p := by
    by_contra! le
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨farS hp,le⟩)
  obtain ⟨edges,unique,square⟩ := graph r.state
  have spentPool : spent⊆pool := by
    intro c hc
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
    obtain ⟨pp,n2,n3,dv⟩ := used_iff.mp hc
    rcases mem_union.mp (edges _ (ss hp) _ pp n2 n3 dv) with old|future
    · exact mem_union_left _ old
    · have pg := (r.state.future p (ss hp)).1
      have five := (r.state.future p (ss hp)).2
      have odd := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pp).mpr n2.symm
      have hl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd even dv)
      exact mem_union_right _ (mem_filter.mpr ⟨future,(show c≤p by omega).trans (mem_filter.mp hp).2⟩)
  have dis : Disjoint O far := by
    apply disjoint_left.mpr
    intro p hp hf
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact disjoint_left.mp r.state.disjoint ho (farS hf)
    · exact (mem_sdiff.mp hf).2 hs
  have oldPrime (p : ℕ) (hp : p∈O) : p.Prime ∧ 5≤p := by
    rcases mem_union.mp (mem_sdiff.mp hp).1 with ho|hs
    · exact r.state.old _ ho
    · exact r.state.future _ (ss hs)
  have futureEdges (p : ℕ) (hp : p∈far) (c : ℕ) (pc : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (dv : c∣p+1) : c∈O∪far := by
    have fresh : c∉spent := by
      intro hc
      obtain ⟨q,hq,child⟩ := mem_biUnion.mp hc
      have eq := unique p (farS hp) q (ss hq) c pc c2 c3 dv (used_iff.mp child).2.2.2
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
    rcases mem_union.mp (edges p (farS hp) c pc c2 c3 dv) with old|future
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ old,fresh⟩)
    · by_cases hs : c∈small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hs,fresh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨future,hs⟩)
  have cap := geometric_far_weight O far W (far.filter (fun p => 3∣p+1)).card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsK : roots ⊆ (K.filter (fun p => binaryRoot p=true))∪small.filter (fun p => 3∣p+1) := by
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have no3 : ¬3∣p+1 := fun hd => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr hd⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
    have shape := candidate_shape (square p (ss hs))
    rw [em,prod_empty,mul_one,zero,pow_zero,mul_one] at shape
    apply (mem_sdiff.mp hp).2
    apply mem_filter.mpr
    refine ⟨hs,Or.inl ?_⟩
    have lg := congrArg Nat.log2 shape
    rw [Nat.log2_two_pow] at lg
    exact beq_iff_eq.mpr (shape.trans (congrArg (fun k : ℕ => 2^k) lg.symm))
  let choose (p : ℕ) : ℕ := if hn : (used p).Nonempty then (used p).min' hn else 0
  have member (p : ℕ) (hp : p∈small\roots) : choose p∈used p := by
    simp only [choose,dif_pos (consumes p hp)]
    exact min'_mem _ _
  have inject : (small\roots).card ≤ spent.card := by
    apply card_le_card_of_injOn choose
    · intro p hp
      exact mem_biUnion.mpr ⟨p,(mem_sdiff.mp hp).1,member p hp⟩
    · intro p hp q hq eq
      obtain ⟨pc,c2,c3,dv⟩ := used_iff.mp (member p hp)
      exact unique p (ss (mem_sdiff.mp hp).1) q (ss (mem_sdiff.mp hq).1) _ pc c2 c3 dv
        ((eq.symm ▸ used_iff.mp (member q hq)).2.2.2)
  have cardO : O.card+(far.filter (fun p => 3∣p+1)).card ≤
      s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.length := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    have c4 := (card_le_card rootsK).trans (card_union_le _ _)
    have small3 : small.filter (fun p => 3∣p+1) ⊆ S.filter (fun p => 3∣p+1) := by
      intro p hp
      exact mem_filter.mpr ⟨ss (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have split3 : far.filter (fun p => 3∣p+1) =
        S.filter (fun p => 3∣p+1) \ small.filter (fun p => 3∣p+1) := by
      ext p
      simp only [far,mem_filter,mem_sdiff]
      tauto
    have counted := (length_eq r).trans (recipient_count S (bounded_cost (r.state.total.le.trans r.small)))
    have c5 := card_sdiff_add_card_eq_card small3
    rw [←split3,←counted] at c5
    change (pool\spent).card+_ ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    (by simpa only [Nat.add_zero] using cardO)) tailpos)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul_of_nonneg_left farCap (Finset.prod_nonneg (fun p _ => by unfold AW;positivity))

end OMA.FortySevenWindow


/- Integer finite-window checks with a constant bound for the unknown tail. -/
namespace OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def chosen (S : Finset ℕ) : List ℕ → ℚ
  | [] => 1
  | p::xs => if p∈S then AW p*chosen S xs else chosen S xs

private theorem chosen_ge (S : Finset ℕ) (xs : List ℕ) : 1≤chosen S xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [chosen]
    split
    · have h : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le h ih
    · exact ih

private theorem aw_times {p : ℕ} (pos : 0<p) : AW p*(p:ℚ)=(p:ℚ)+1 := by
  have nz : (p:ℚ)≠0 := by exact_mod_cast pos.ne'
  unfold AW
  field_simp

def numerator (xs : List ℕ) := (xs.map (·+1)).prod

private theorem chosen_bound (S : Finset ℕ) (xs : List ℕ) (pos : ∀p∈xs,0<p) :
    chosen S xs*(xs.prod:ℚ) ≤ (numerator xs:ℚ) := by
  induction xs with
  | nil => simp [chosen,numerator]
  | cons p ps ih =>
    have pp := pos p List.mem_cons_self
    have bound := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
    change _≤(((p+1)*numerator ps:ℕ):ℚ)
    rw [List.prod_cons]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    simp only [chosen]
    split
    · calc
        _ = (AW p*(p:ℚ))*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ _ := by rw [aw_times pp];exact mul_le_mul_of_nonneg_left bound (by positivity)
    · calc
        _ = (p:ℚ)*(chosen S ps*(ps.prod:ℚ)) := by ring
        _ ≤ (p:ℚ)*(numerator ps:ℚ) := mul_le_mul_of_nonneg_left bound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem chosen_erase (S : Finset ℕ) (p : ℕ) (xs : List ℕ) (absent : p∉xs) :
    chosen (S.erase p) xs=chosen S xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    have ne : q≠p := fun eq => absent (eq ▸ List.mem_cons_self)
    have rest := ih (fun h => absent (List.mem_cons_of_mem _ h))
    simp [chosen,ne,rest]

theorem chosen_eq (S : Finset ℕ) (xs : List ℕ) (nd : xs.Nodup) :
    chosen S xs = ∏p∈xs.toFinset.filter (·∈S),AW p := by
  induction xs with
  | nil => simp [chosen]
  | cons p ps ih =>
    obtain ⟨off,nd⟩:=List.nodup_cons.mp nd
    by_cases hp : p∈S <;> simp [chosen,hp,Finset.filter_insert,ih nd,off]

def enough (n d P Q u v : ℕ) := decide (d≤n ∨ n*P*u<d*Q*v)

private theorem enough_sound {n d u v : ℕ} {S : Finset ℕ} {xs : List ℕ}
    (pos : ∀p∈xs,0<p) (upper : (n:ℚ)*chosen S xs<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S xs*u) (test : enough n d (numerator xs) xs.prod u v=true) : False := by
  obtain h|h := of_decide_eq_true test
  · have first : (n:ℚ) ≤ (n:ℚ)*chosen S xs := le_mul_of_one_le_right (by positivity) (chosen_ge ..)
    exact (not_le_of_gt (first.trans_lt upper)) (by exact_mod_cast h)
  · have num := chosen_bound S xs pos
    have qpos : 0≤(xs.prod:ℚ) := by positivity
    have cross : (d:ℚ)*xs.prod*v ≤ (n:ℚ)*numerator xs*u := calc
      _ = (d:ℚ)*v*xs.prod := by ring
      _ ≤ (n:ℚ)*chosen S xs*u*xs.prod := mul_le_mul_of_nonneg_right lower qpos
      _ = ((n:ℚ)*u)*(chosen S xs*xs.prod) := by ring
      _ ≤ ((n:ℚ)*u)*(numerator xs:ℚ) := mul_le_mul_of_nonneg_left num (by positivity)
      _ = _ := by ring
    have nat : d*xs.prod*v≤n*numerator xs*u := by exact_mod_cast cross
    exact (not_lt_of_ge nat) h

theorem actual_shape {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

def runWindow (W u v : ℕ) (finish : Node→Bool) : List ℕ→Node→ℕ→ℕ→ℕ→ℕ→Bool
  | [],s,n,d,P,Q => enough n d P Q u v || finish (raised s W)
  | p::ps,s,n,d,P,Q => enough n d P Q u v ||
    (let f := P/(p+1); let g := Q/p
     runWindow W u v finish ps s n d f g &&
       (!(may_take s p && validShape s.parts p) || runWindow W u v finish ps (after s p) (n*(p+1)) (d*p) f g))

theorem window_run_sound {a W u v : ℕ} {finish : Node→Bool}
    (limit : W+1<2^128) (hend : ∀ s S,Realizes true a s S → finish s=true → False)
    (ps : List ℕ) (s : Node) (S : Finset ℕ) (r : Realizes true a s S)
    (sorted : ps.Pairwise (·<·)) (below : ∀p∈ps,p≤W) (positive : ∀p∈ps,0<p)
    (covered : ∀p∈S,p≤W → p∈ps) (n d : ℕ) (upper : (n:ℚ)*chosen S ps<d)
    (lower : (d:ℚ)*v≤(n:ℚ)*chosen S ps*u)
    (ok : runWindow W u v finish ps s n d (numerator ps) ps.prod=true) : False := by
  induction ps generalizing s S n d with
  | nil =>
    simp only [runWindow,Bool.or_eq_true] at ok
    rcases ok with cut|done
    · exact enough_sound positive upper lower cut
    · have far (p : ℕ) (hp : p∈S) : W+1≤p := by
        by_contra! h
        exact List.not_mem_nil (covered p hp (by omega))
      exact hend _ _ (raise_floor r far) done
  | cons p qs ih =>
    have pp := positive p List.mem_cons_self
    have chN : numerator (p::qs)/(p+1)=numerator qs := by
      change ((p+1)*numerator qs)/(p+1)=_
      exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)
    have chD : (p::qs).prod/p=qs.prod := by
      rw [List.prod_cons,Nat.mul_div_cancel_left _ pp]
    simp only [runWindow,Bool.or_eq_true,Bool.and_eq_true,chN,chD] at ok
    rcases ok with cut|⟨no,more⟩
    · exact enough_sound positive upper lower cut
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
    have bd := fun q (hq : q∈qs) => below q (List.mem_cons_of_mem _ hq)
    have po := fun q (hq : q∈qs) => positive q (List.mem_cons_of_mem _ hq)
    by_cases mem : p∈S
    · have least (q : ℕ) (hq : q∈S) : p≤q := by
        by_cases short : q≤W
        · rcases List.mem_cons.mp (covered q hq short) with rfl|rest
          · rfl
          · exact (head q rest).le
        · have := below p List.mem_cons_self;omega
      have short : p+1<2^128 := (Nat.succ_le_succ (below p List.mem_cons_self)).trans_lt limit
      have allow := may_take_true r mem least short
      have fits := actual_shape r mem short
      rcases more with missing|yes
      · simp [allow,fits] at missing
      have covered' (q : ℕ) (hq : q∈S.erase p) (le : q≤W) : q∈qs :=
        (List.mem_cons.mp (covered q (mem_of_mem_erase hq) le)).resolve_left (mem_erase.mp hq).1
      have different : p∉qs := fun h => (lt_irrefl _) (head p h)
      have target := chosen_erase S p qs different
      have weight := aw_times pp
      simp only [chosen,if_pos mem] at upper lower
      have A : ((n*(p+1):ℕ):ℚ)*chosen (S.erase p) qs = (p:ℚ)*((n:ℚ)*(AW p*chosen S qs)) := by
        push_cast
        rw [target,←weight];ring
      have primePositive : 0<(p:ℚ) := by exact_mod_cast pp
      apply ih (after s p) (S.erase p) (after_realizes r mem least short) tail bd po covered' _ _ _ _ yes
      · rw [A];push_cast;simpa only [mul_comm] using mul_lt_mul_of_pos_left upper primePositive
      · rw [A];push_cast;nlinarith only [mul_le_mul_of_nonneg_left lower primePositive.le]
    · simp only [chosen,if_neg mem] at upper lower
      exact ih s S r tail bd po (fun q hq le => (List.mem_cons.mp (covered q hq le)).resolve_left
        (fun eq => mem (eq ▸ hq))) n d upper lower no

end OMA.FortySevenWindow


/- Window certificates for a nonzero residual ternary budget. -/
namespace OMA.FortySevenWindow
open Finset ElevenCensusReplay SixtyOneWindow
def windowExponent (s : Node) (K : List ℕ) :=
  s.openPrimes.toFinset.card+(K.toFinset.filter (fun p => binaryRoot p=true)).card+s.parts.length

def tailNum (W k : ℕ) := (W+2)^k*(W+1)
def tailDen (W k : ℕ) := W^k*(W-3)

end OMA.FortySevenWindow


/- A window leaf carries the proper divisors and path bound for its residual census node. -/
namespace OMA.FortySevenLeaf
open ElevenCensusReplay ElevenReplaySound FortySevenWindow

structure Leaf where
  denominator : ℕ
  ceiling : ℕ
  primes : List ℕ
  divisors : List ℕ

abbrev Table := Array (List Leaf)

end OMA.FortySevenLeaf


/- Window certificates for a nonzero residual ternary budget. -/
namespace OMA.FortySevenHint
open OMA.FortySevenWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound SixtyOneWindow

private theorem from_slots {side a s S} (r : Realizes side a s S)
    {slots : List ℕ} {p L H : ℕ} (hp : p∈S)
    (incl : used p ⊆ slots.toFinset) (nd : slots.Nodup) (pos : ∀ x∈slots, 0<x)
    (low : L≤p) (high : p≤H) (limit : H+1<2^128) :
    p∈Core243Event.candidates 128 s.parts.sum (L-1) H slots := by
  let choose := fun c => decide (c∈used p)
  have selected : (slots.filter choose).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (incl hc),hc⟩⟩
  have prodEq : (slots.filter choose).prod = ∏ c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := r.state.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans r.state.total.le
  apply Core243Event.candidate_of_form choose pos twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph r.state).2.2 p hp)

/-- Every actual prime up to H belongs to K provided the eligible generated
successors of the old primes together with K up to H already belong to K.
The certificate may use any independently proved primality rejection. -/
private theorem flexible_complete {side a s S} (r : Realizes side a s S)
    (K : List ℕ) {L H : ℕ} (lower : ∀ p∈S,L≤p) (limit : H+1<2^128)
    (nd : (s.openPrimes++K).Nodup) (positive : ∀ p∈K,0<p)
    (closure : ∀ p∈Core243Event.candidates 128 s.parts.sum (L-1) H (s.openPrimes++K),
      p≤H → p∈S → p.Prime → p∉excluded side → p∈K) :
    ∀ p∈S,p≤H → p∈K := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp bound
    have inc : used p ⊆ (s.openPrimes++K).toFinset := by
      intro c hc
      obtain ⟨pc,c2,c3,dvd⟩ := used_iff.mp hc
      rcases mem_union.mp ((graph r.state).1 p hp c pc c2 c3 dvd) with old | future
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp old))
      · have pp := (r.state.future p hp).1
        have five := (r.state.future p hp).2
        have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have coprime : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr c2.symm
        have grow := Nat.le_of_dvd (Nat.succ_pos p) (coprime.mul_dvd_of_dvd_of_dvd even dvd)
        have less : c<p := by omega
        exact List.mem_toFinset.mpr (List.mem_append_right _ (ih c less future (less.le.trans bound)))
    have pos (c : ℕ) (hc : c∈s.openPrimes++K) : 0<c := by
      rcases List.mem_append.mp hc with h|h
      · exact (r.state.old c (List.mem_toFinset.mpr h)).1.pos
      · exact positive c h
    exact closure p (from_slots r hp inc nd pos (lower p hp) bound limit)
      bound hp (r.state.future p hp).1 (fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp)

private def row (s : Node) (ps : List ℕ) (p w : ℕ) :=
  decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
    (excluded true).contains p || excludesComposite p

def rows (s : Node) (ps : List ℕ) : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::xs,w::ws => row s ps p w && rows s ps xs ws

private theorem rows_sound {a s S p ps xs ws} (r : Realizes true a s S) (hp : p∈S)
    (shape : validShape s.parts p=true) (mem : p∈xs) (ok : rows s ps xs ws=true) : p∈ps := by
  have pp := (r.state.future p hp).1
  induction xs generalizing ws with
  | nil => simp at mem
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at ok
    | cons w ws =>
      simp only [rows,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl|next
      · have exc : p∉excluded true := fun h => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr h) hp
        have pr : excludesComposite p=false := Bool.eq_false_iff.mpr fun h => excludesComposite_sound h pp
        have nodiv : ¬(1<w ∧ w<p ∧ w∣p) := by
          rintro ⟨one,lt,dv⟩
          rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega
        simpa [row,shape,exc,nodiv,pr] using ok.1
      · exact ih next ok.2

private theorem catalogue_sound {a s S W ws} (r : Realizes true a s S) (K : List ℕ)
    (bound : ∀p∈S,floor s≤p) (lim : W+1<2^128) (nd : (s.openPrimes++K).Nodup)
    (pos : ∀p∈K,0<p) (hc : rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws=true) : ∀p∈S,p≤W → p∈K := by
  apply flexible_complete r K bound lim nd pos
  intro p mem le hp pr exc
  apply rows_sound r hp (actual_shape r hp (by omega)) _ hc
  simpa only [Core243Event.fastCandidates_eq] using mem

private theorem window_initial {a s S W} (r : Realizes true a s S) (ha : 262≤a)
    (K : List ℕ) (hw : 4≤W) (nd : K.Nodup) (below : ∀p∈K,p≤W)
    (complete : ∀p∈S,p≤W → p∈K) :
    let k := windowExponent s K
    (((2^s.twos:ℕ):ℚ)*chosen S K < ((2*s.denominator:ℕ):ℚ)) ∧
    (((2*s.denominator:ℕ):ℚ)*((tailDen W k*threshold:ℕ):ℚ) ≤
      ((2^s.twos:ℕ):ℚ)*chosen S K*((tailNum W k*(threshold+1):ℕ):ℚ)) := by
  let k := windowExponent s K
  let P := 2^s.twos
  let D := 2*s.denominator
  let H := tailNum W k
  let J := tailDen W k
  have castD : (D:ℚ)=2*(s.denominator:ℚ) := by simp [D]
  have equal : K.toFinset.filter (·∈S)=S.filter (fun p=>p≤W) := by
    ext p
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨fun ⟨hk,hs⟩=>⟨hs,below p hk⟩,fun ⟨hs,bd⟩=>⟨complete p hs bd,hs⟩⟩
  have exactW : chosen S K=∏p∈S.filter (fun p=>p≤W),AW p := (chosen_eq S K nd).trans (by rw [equal])
  have near := window_budget r hw K.toFinset (fun p hp bd => List.mem_toFinset.mpr (complete p hp bd))
  have qw : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have qw3 : 0<(W:ℚ)-3 := by
    have l : (3:ℚ)<W := by exact_mod_cast (by omega : 3<W)
    linarith
  have jd : 0<J := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.sub_pos_of_lt (by omega))
  have jp : 0<(J:ℚ) := by exact_mod_cast jd
  have ratio : (((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))=(H:ℚ)/(J:ℚ) := by
    dsimp only [H,J,tailNum,tailDen]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : 3≤W)]
    push_cast
    rw [div_pow]
    field_simp
  change _ ≤ _ * ((((W:ℚ)+2)/W)^k*(((W:ℚ)+1)/(W-3))) at near
  rw [ratio,←exactW] at near
  obtain ⟨wlo,whi⟩ := weight_bounds r ha
  rw [←castD] at wlo whi
  change (D:ℚ)*threshold/((threshold:ℚ)+1) ≤ (P:ℚ)*(∏p∈S,AW p) at wlo
  change (P:ℚ)*(∏p∈S,AW p)<D at whi
  have small : chosen S K≤∏p∈S,AW p := by
    rw [exactW]
    apply Finset.prod_le_prod_of_subset_of_one_le (filter_subset ..)
    · intro p hp;unfold AW;positivity
    · intro p hp off;unfold AW;exact le_add_of_nonneg_right (by positivity)
  change (P:ℚ)*chosen S K<D ∧ (D:ℚ)*((J*threshold:ℕ):ℚ) ≤ (P:ℚ)*chosen S K*((H*(threshold+1):ℕ):ℚ)
  refine ⟨(mul_le_mul_of_nonneg_left small (by positivity)).trans_lt whi,?_⟩
  have l : (D:ℚ)*threshold ≤ ((P:ℚ)*(chosen S K*((H:ℚ)/J)))*((threshold:ℚ)+1) :=
    (div_le_iff₀ (by positivity)).mp (wlo.trans (mul_le_mul_of_nonneg_left near (by positivity)))
  have last := mul_le_mul_of_nonneg_right l jp.le
  push_cast
  calc
    _ = (D:ℚ)*threshold*J := by ring
    _ ≤ _ := last
    _ = _ := by field_simp

def windowCore (s : Node) (W : ℕ) (K ws : List ℕ) (done : Node→Bool) :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) && rows s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) ws &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem windowCore_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (W : ℕ) (K ws : List ℕ) (done : Node→Bool) (closed : ∀u V,Realizes true a u V → done u=true → False)
    (h : windowCore s W K ws done=true) : False := by
  simp only [windowCore,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨win,hw,lim,nd,pos,ord,below⟩,ok⟩,yes⟩:=h
  have complete := catalogue_sound r K (window_data r ha win).1 lim nd pos ok
  have near := window_initial r ha K hw (ord.imp (fun h => ne_of_lt h)) below complete
  exact window_run_sound lim closed K s S r ord below pos complete _ _ near.1 near.2 yes

end OMA.FortySevenHint

namespace OMA.FortySevenLeafHint
open ElevenCensusReplay ElevenReplaySound FortySevenHint
open FortySevenLeaf (Leaf Table)

private def stateMatches (s t : Node) := s.denominator==t.denominator && s.twos==t.twos &&
  s.first==t.first && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem stateMatches_sound {s t : Node} (h : stateMatches s t=true) : s=t := by
  cases s;cases t
  simp only [stateMatches,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

private def checkLeaf (s : Node) (l : Leaf) := s.denominator==l.denominator &&
  FortySevenHybrid.validate [] 1 s (.bound l.ceiling l.primes l.divisors)

private def finish (cs : List Node) (rows : Table) (s : Node) :=
  cs.any (stateMatches s) || (rows[s.denominator % rows.size]?.getD []).any (checkLeaf s)

private theorem finish_sound {a s S} (ha : 262≤a) (r : Realizes true a s S)
    (cs : List Node) (closed : ∀t∈cs,∀V,¬Realizes true a t V) (rs : Table) (h : finish cs rs s=true) : False := by
  simp only [finish,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ⟨t,ht,eq⟩|⟨l,_,check⟩
  · exact closed t ht S (stateMatches_sound eq ▸ r)
  · simp only [checkLeaf,Bool.and_eq_true] at check
    exact FortySevenHybrid.validate_sound ha [] (fun _ hn => (List.not_mem_nil hn).elim) 1 check.2 r

inductive Plan where
  | exit
  | wnd (W : ℕ) (K ws : List ℕ) (rows : Table) (children : List (Node×Plan))

def replay (ends : List Node) : ℕ→Node→Plan→Bool
  | 0,_,_ => false
  | _+1,s,.exit => ends.any (stateMatches s)
  | fuel+1,s,.wnd W K ws rows children => windowCore s W K ws (finish (children.map Prod.fst) rows) &&
    children.all (fun e => replay ends fuel e.1 e.2)

theorem replay_sound {a : ℕ} (ha : 262≤a) (ends : List Node) (close : ∀t∈ends,∀V,¬Realizes true a t V)
    (fuel : ℕ) {s S plan} (ok : replay ends fuel s plan=true) (r : Realizes true a s S) : False := by
  induction fuel generalizing s S plan with
  | zero => simp [replay] at ok
  | succ n ih =>
    cases plan with
    | exit =>
      obtain ⟨t,ht,eq⟩ := List.any_eq_true.mp ok
      exact close t ht S (stateMatches_sound eq ▸ r)
    | wnd W K ws rows cs =>
      simp only [replay,Bool.and_eq_true] at ok
      apply windowCore_sound r ha W K ws _ _ ok.1
      intro u U current checked
      apply finish_sound ha current _ _ rows checked
      intro t ht V real
      obtain ⟨⟨j,z⟩,hz,rfl⟩ := List.mem_map.mp ht
      exact ih (List.all_eq_true.mp ok.2 (j,z) hz) real

end OMA.FortySevenLeafHint

/- Coverage and extraction of the small primes for the residual q=47 profile [3,1].
The abstract state, its transition and the sound wheel catalog are the established
exponent-eleven and q=47 checkers. This module proves the physical support bridge. -/
namespace OMA.FortySeven190
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def root : Node := ⟨[37,31,47],[3,1],1122223653,31,48⟩

def post (s : Node) (xs : List ℕ) : Node :=
  SixtyOneWindow.raised (xs.foldl after s) 190

theorem peel {a s R} (r : Realizes true a s R) (xs : List ℕ)
    (ordered : xs.Pairwise (· < ·)) (small : ∀ p∈xs, p≤190)
    (exactSet : R.filter (·≤190) = xs.toFinset) :
    ∃ V, Realizes true a (post s xs) V := by
  induction xs generalizing R s with
  | nil =>
    refine ⟨R, SixtyOneWindow.raise_floor r ?_⟩
    intro p hp
    by_contra! lt
    have mem : p ∈ R.filter (·≤190) := Finset.mem_filter.mpr ⟨hp,by omega⟩
    rw [exactSet] at mem
    simp at mem
  | cons p ps ih =>
    have order := List.pairwise_cons.mp ordered
    have hsmall := small p List.mem_cons_self
    have pfiltered : p∈R.filter (·≤190) := by
      rw [exactSet]
      simp
    have hp := (Finset.mem_filter.mp pfiltered).1
    have least : ∀ q∈R, p≤q := by
      intro q hq
      by_cases qs : q≤190
      · have mem : q ∈ R.filter (·≤190) := Finset.mem_filter.mpr ⟨hq,qs⟩
        rw [exactSet] at mem
        rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with h|h
        · omega
        · exact (order.1 q h).le
      · omega
    have r' := after_realizes r hp least (by omega : p+1<2^128)
    have filtered : (R.erase p).filter (·≤190) = ps.toFinset := by
      ext q
      constructor
      · intro h
        rcases Finset.mem_filter.mp h with ⟨eqs,qs⟩
        obtain ⟨ne,qr⟩ := Finset.mem_erase.mp eqs
        have mem : q ∈ R.filter (·≤190) := Finset.mem_filter.mpr ⟨qr,qs⟩
        rw [exactSet] at mem
        exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp mem)).resolve_left ne)
      · intro qps
        have qmem := List.mem_toFinset.mp qps
        have qr : q∈R.filter (·≤190) := by
          rw [exactSet]
          exact List.mem_toFinset.mpr (List.mem_cons_of_mem p qmem)
        obtain ⟨qR,qs⟩ := Finset.mem_filter.mp qr
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(order.1 q qmem).ne',qR⟩,qs⟩
    exact ih r' order.2 (fun q h => small q (List.mem_cons_of_mem p h)) filtered

def roots : Finset ℕ := {53,61,73,107,127}

theorem root_cover {a R} (r : Realizes true a root R) : R.filter (·≤190) ⊆ roots := by
  have cover := SixtyOneWindow.wheel_complete r [53,61,71,73,107,127] (W:=190)
    (r.lower) (by decide) (by decide) (by decide) (by decide +kernel)
  intro p hp
  obtain ⟨mem,bound⟩ := Finset.mem_filter.mp hp
  have small := cover p mem bound
  simp only [List.mem_cons,List.not_mem_nil,or_false] at small
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · exact False.elim ((by decide : ¬validShape root.parts 71 = true)
      (FortySevenWindow.actual_shape r mem (by decide)))
  · decide
  · decide
  · decide

theorem unique_three {a R} (r : Realizes true a root R) : ¬(53∈R ∧ 107∈R) := by
  rintro ⟨p,q⟩
  let high := R.filter (fun i => cost i = 3)
  have p' : 53∈high := Finset.mem_filter.mpr ⟨p,by decide +kernel⟩
  have q' : 107∈high := Finset.mem_filter.mpr ⟨q,by decide +kernel⟩
  have incl : ({53,107}:Finset ℕ) ⊆ high := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact p'
    · exact q'
  have lower : 2 ≤ high.card := Finset.card_le_card incl
  have cnt := r.counts 3 (by decide)
  change 1 = high.card at cnt
  omega

end OMA.FortySeven190

/- First-window leaves in the q=47 residual [3,1] profile.
The 56 retained archived windows use the q=47 Lean checker and the original finite data.
The underlying exponent-eleven census is due to @kaleidoKurt (d2b15779). -/
namespace OMA.FortySeven190Leaves
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
def s1738 : Node := ⟨[73,107,487,563],[],550398342287,40,751⟩
private def k1738 : List Node := []
private def d1738 : Table := #[[],[⟨576770783219796481,26047,[16381],[3,0,11,3]⟩,⟨18025243626262009,23270,[16381],[3,0,11,3]⟩,⟨9012179133500281,21718,[],[3,5,11]⟩,⟨281648670860209,19460,[],[3,5,11]⟩],[],[⟨73818759282500801671,32518,[16381],[3,5,5,0,11,7]⟩,⟨2306984263015971919,28302,[16381],[3,5,0,11,7]⟩,⟨70415185352191,18196,[],[3,11]⟩,⟨2200615752199,16584,[],[3]⟩,⟨295373418417363269947,18338,[16381,18013],[3,0,0]⟩,⟨9231011664586787683,16918,[16381],[3,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1738 : PLift (replay k1738 2 s1738 (.wnd 16380 [2251,8191,9007,9343,15583] [3,23,3,0,7,3,3,0,3,0,7,3,5,3,0,29,3,41,3,3,5,3,0,3] d1738 (k1738.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1738 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1738 U) : False := by
  apply replay_sound ha k1738 _ 2 w1738.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1737 : Node := ⟨[131071,149503,219133,1048573,3995647,9199543],[],42535296607453301342170495238961474449,126,28049407⟩
private def k1737 : List Node := []
private def d1737 : Table := #[[⟨356811923255929927113830168854844380850256563,71865481788,[],[3,5]⟩,⟨374144419240010477715236456577723627157337346533351,80848183214,[],[3,17,5,3,7]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1737 : PLift (replay k1737 2 s1737 (.wnd 68718952446 [67108351,448784383,536866807,2147477503,2147483647] [3,7,3,233,3,0,3,7,3,31,9241,3,5,3,5,3,29,3,29,3,5,3,59,3,5,5,3,139,3,5,3,37,31,3,0,3,7,3,761,3,11,3,23,3,5,3,163,3,5,3,13,3,3,23,3,5,3,659,3,5,3,11,3,3,13,3,5,3,0,3,5,3,7,5,3,0,3,5,3,13,3,5,3,5,3,839,3,5,3,71,3,5,3,23563,0,3,11,3,8941,3,13,3,61,3,5,5] d1737 (k1737.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1737 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1737 U) : False := by
  apply replay_sound ha k1737 _ 2 w1737.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1736 : Node := ⟨[73,107,1123,1951],[],4398218356471,43,16381⟩
private def k1736 : List Node := [s1737]
private def d1736 : Table := #[[],[⟨39614085325333514272597569533,136324915,[67108351,127860223],[31,3,7,5,3,0,3,5,3,5,3,5,3,0,3]⟩,⟨5316912653885597546021532352919821649,126829846,[67108351],[31,3,5,3,5,3,5,3,3,5,3,5,3,0]⟩,⟨664614017368397356723308719522918417,545998017,[255721471,448784383],[3,7,3,233,3,23,3,5,3,229,3,7,3,13,3,5,3,5,3,0,3,5,3,839,3109,3,0,3]⟩,⟨83076761201580009092024658056856017,463750740,[33554167,255721471,448784383],[31,3,7,3,0,3,229,3,5,3,7,3,5,3,13,3,3,5,3,0,3,5,3,839,3,3109,3,0]⟩,⟨20769192994561679477334868723692017,59762923,[],[31,3,5,3,3,3,3]⟩,⟨2596149406524350327315703719709617,42505088,[],[31,5,5,3,3,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1736 : PLift (replay k1736 2 s1736 (.wnd 28049406 [109567,131071,143743,149503,219133,249727,438271,499903,524287,1048573,1149943,3995647,4194271,9199543,14024671,16777183,28049341] [7,3,0,3,0,3,7,3,47,3,0,5,7,3,2647,3,5,3,0,3,5,3,7,3,0,3,5,3,0,5,3,269,3,5,113,3,7,3,0,3,19,3,5,3,7,3,5,3,13,3,5,3,3217,5,3,23,3,5,3,7,5,3,0,3,5,3,23,11,3,13,3,0,3,71,0,3,5,3,23,3,5,3,3,149,3,0,3,967,3,0,3,19,5,3,0,3,5,3,29,3,5,3,5,3,7,7,3,0,3,0,3,7,3,37,3,3,3,3,59,3,43,3,23,3,3,19,3,5,3,23,3,5,3,0,3,5,3,41,3,5,3,23,59,5,1291,5,3,7,3,5,3,227,127,3,11,3,7,3,37,3,157,3,5,3,0,3,5,3,11,3,3] d1736 (k1736.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1736 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1736 U) : False := by
  apply replay_sound ha k1736 _ 2 w1736.down r
  intro n hn
  simp only [k1736,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x1737 ha
def s1735 : Node := ⟨[61,73,107,281],[],34409306207,36,751⟩
private def k1735 : List Node := [s1736]
private def d1735 : Table := #[[],[⟨144161657533346461,173736,[16381,26107,31231,109567,131071,143743],[3,7,3,0,5,3,41,3,0,3,7,3,3,5,3,0,7,3,0,0,3,11,5,0,3,17]⟩,⟨137514771781,21766,[],[3,3,3,3]⟩,⟨9229239711305280629,22022,[16381],[3,5,0,7]⟩,⟨1153728882985621997,20007,[16381],[3,5,0,7]⟩],[],[⟨1126383495658171,32611,[16381,26107,31231],[3,0,3,7,3,157,0,0,3]⟩,⟨17600007023971,27006,[26107],[3,5,3,0]⟩,⟨72111152619638819,18851,[16381],[3,0,7,3]⟩,⟨9014471632018667,17355,[16381],[3,0]⟩,⟨1126753718875019,15838,[],[]⟩,⟨140853239285267,14604,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1735 : PLift (replay k1735 2 s1735 (.wnd 16380 [1123,1951,8191,9343,15607] [3,23,3,0,47,3,0,5,3,13,0,3,5,3,3,29,3,41,3,3,5,3,0,3,3,0,3,37,3,3,5] d1735 (k1735.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1735 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1735 U) : False := by
  apply replay_sound ha k1735 _ 2 w1735.down r
  intro n hn
  simp only [k1735,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x1736 ha
def s1734 : Node := ⟨[47,73,487,641],[],275258559089,39,751⟩
private def k1734 : List Node := []
private def d1734 : Table := #[[],[⟨36894269139087370481,2645460,[284407,524287],[0,3,7,3,13,3,307,3,5,3,29,3,7,3,5,3,43,3,3,5,3,41,17,3,5,0,3,11,3]⟩,⟨576473497538767721,542768,[524287],[0,5,307,29,3]⟩,⟨1180637494751099411497,360313,[],[5,3]⟩,⟨2305935710983421669,298499,[],[]⟩,⟨4398280380337,225680,[],[]⟩],[],[⟨75558957795903823959191,966873,[524287],[0,5,3,3,307,3,29,3,3,43]⟩,⟨281483082749711,416703,[284407],[307,29,3,0]⟩,⟨576487007731150927,307398,[284407],[3,0]⟩,⟨9007617968514007,258153,[],[]⟩,⟨17593027526939,209073,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1734 : PLift (replay k1734 2 s1734 (.wnd 284406 [751,6007,8191,9343,13723,15583,16381,41023,131071,149503,187171,262111] [3,23,3,0,3,7,3,0,3,11,5,3,181,3,7,3,5,3,7,3,5,3,311,3,5,3,41,3,0,3,7,3,0,41,3,5,3,19,19,3,0,3,7,3,97,3,3,11,3,5,3,0,3,5,7,3,5,3,0,3,5,3,23,3,5,3,0,3,5,3,0,5,3,3,0,97,3,0,3,31,3,53,3,17,3,11,3,59,3,89,3,5,3,5,3,3,0,3,5,3,7] d1734 (k1734.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1734 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1734 U) : False := by
  apply replay_sound ha k1734 _ 2 w1734.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1733 : Node := ⟨[47,73,107,487],[1],137843989809,38,751⟩
private def k1733 : List Node := []
private def d1733 : Table := #[[⟨17617635037929,9693,[8191,9343],[0,0]⟩,⟨2202570986097,8693,[8191],[0]⟩],[⟨70415656553467,72056,[8191,9343,15583],[0,3,7,3,41,3,5,3,13,3,0,3,5,0,3,5,97]⟩,⟨8803422352531,57660,[8191,9343,15583],[0,3,7,3,13,3,3,7,3,0,3,0,3,5]⟩],[⟨70458481537727,9423,[8191,9343],[0,0]⟩,⟨8808776366711,8336,[8191],[0]⟩,⟨36075044012665949,10922,[8191,9343],[0,0]⟩,⟨4510131189197957,9669,[8191,9343],[0,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1733 : PLift (replay k1733 2 s1733 (.wnd 8190 [751,1283,5843,6007,6143] [3,23,3,13,5,37,0,3,7,43,19,3,0,5,7,3,5,3,23,0,3,29,3,41,0,17,5,3,5,3,5,17,31,7,0,3,31,3,7,5,13,3] d1733 (k1733.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1733 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1733 U) : False := by
  apply replay_sound ha k1733 _ 2 w1733.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1732 : Node := ⟨[107,383,13723,15583,16381],[],36894040427192330693,66,40231⟩
private def k1732 : List Node := []
private def d1732 : Table := #[[],[],[⟨10633824016411934910606542902104943247,13575290924,[1795157887,2147483647],[233,3,0,3,7,3,7,3,5,3,0,3,37,3,5,3,59,3,17,3,5,3,0,3,0,3,11,281,3,5,3,5,3,179,149,3,7,3,3709,3,5]⟩,⟨83076750453611618041394807378778767,1853733905,[1795157887],[233,3,3,0,5,3,5,17,3,3,3,5,3,3709]⟩,⟨10633823992902771499706126561559896591,25562610252,[2147483647,4084987903],[233,3,0,3,7,3,3,167,3,5,3,5,3,17,3,5,3,5,3,0,3,5,17,3,5,3,0,3,0,3,11,3,281,3,5,3,5,3,179,3,149,3,7,3,3,3709,3,5,3]⟩,⟨10633824140808085114898053966975572623,974860466,[],[233,5,13,17,3,3]⟩,⟨83076751425456545318925268148636303,787038057,[],[233,5]⟩,⟨174224575255845639122654790703395460080047,821735267,[],[233,3,17]⟩,⟨1361129499517539215749065904098186203567,684118203,[],[233,3]⟩,⟨87112288404342848824604527173022952616293,563700730,[],[233,3]⟩,⟨680564755824551110252218817069595427173,495346291,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1732 : PLift (replay k1732 2 s1732 (.wnd 536866806 [98047,109567,131071,219133,438271,524287,1048573,1568767,1994623,4194271,14024671,16777183,25100287,28049341,28049407,33548287,33554167,50200543,50200573,56098303,56098687,56098813,67108351,95492623,100382767,112197367,112197373,167856643,200800771,224393551,255311743,448784383] [0,3,0,3,7,3,47,3,31,3,7,3,5,7,11,5,5,3,83,3,19,3,5,3,31,3,5,3,7,0,3,5,5,3,181,5,3,17,5,3,7,17,3,5,3,397,3,5,3,0,3,5,3,1181,3,167,3,0,3,5,3,5,3,19,3,0,3,0,3,13,7,3,0,3,229,3,7,5,3,7,3,5,3,0,3,7,3,5,3,0,3,5,3,5,3,7,3,5,3,13,3,0,3,5,3,0,3,5,3,7,113,3,7,3,0,3,0,3,7,3,5,3,13,3,5,3,3217,3,5,3,0,11,3,13,3,0,3,71,3,0,3,11,0,3,5,3,23,3,5,3,0,3,5,3,157,3,5,3,17,3,5,3,53,3,5,3,7,3,19,3,233,3,7,3,0,3,1381,3,7,7,3,5,3,0,3,5,3,139,3,5,3,7,5,311,3,5,3,139,3,5,3,11,3,5,3,223,5,13,0,3,173,3,0,3,11,3,0,3,131,3,127,3,3,3,5,3,0,3,3,0,3,3,11,3,3,23,3,0,3,29,3,5,3,0,3,5,3,5,3,13,3,5,0,3,0,3,7,3,37,3,0,3,7,3,43,3,3,3,7,3,5,3,3,7,3,3,47,3,5,3,2137,3,0,3,3,5,3,13,3,3,5,3,97,3,3,7,3,17,3,11,3,7,3,7,3,5,3,17,3,5,3,1699,3,5,3,71,3,5,11,3,13,3,23,3,313,3,389,3,11,3,43] d1732 (k1732.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1732 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1732 U) : False := by
  apply replay_sound ha k1732 _ 2 w1732.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1731 : Node := ⟨[9343,524221,1048573,33554167,246535567,255311743],[],2787593173414599620829008661206995935821441,142,306151423⟩
private def k1731 : List Node := []
private def d1731 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1731 : PLift (replay k1731 2 s1731 (.wnd 39182374422 [306151423,1073733343,2147477503,2147483647,32679903103] [233,3,0,3,7,3,31,9241,3,5,3,5,3,29,3,5,3,17,3,5,5,3,41,3,5,3,5,3,7,3,5,3,0,5501,3,5,3,19,3,5,3,0,3,5,3,17,3,5,3,0,3,5,3,7,3,43,3,37,3,73,3,0,3,5,3,1129,3,5,5399,5,3] d1731 (k1731.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1731 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1731 U) : False := by
  apply replay_sound ha k1731 _ 2 w1731.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1730 : Node := ⟨[9343,524221,1048573,5149567,50200573,67108351,255311743],[],5846006618844588908575783602809194108632877672229,163,306151423⟩
private def k1730 : List Node := []
private def d1730 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1730 : PLift (replay k1730 2 s1730 (.wnd 39182374422 [306151423,536866807,2147477503,2147483647,32679903103] [233,3,0,3,7,3,31,9241,3,5,3,5,3,29,3,29,3,5,3,59,3,5,3,41,3,5,3,5,3,7,3,5,3,0,0,3,7,3,761,3,11,17,3,5,3,5179,3,5,3,5,3,31,3,5,3,5,3,0,3,5,3,7,3,43,3,37,3,73,3,0,3,5,3,1129,3,5,5399,5,3] d1730 (k1730.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1730 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1730 U) : False := by
  apply replay_sound ha k1730 _ 2 w1730.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1729 : Node := ⟨[9343,40231,524221,1048573,1994623,4194271,25100287],[],11150372670636963630370859040639757437446783,144,306151423⟩
private def k1729 : List Node := []
private def d1729 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1729 : PLift (replay k1729 2 s1729 (.wnd 137437872126 [306151423,2147477503,2147483647,4084987903,39182374423] [233,3,0,3,7,3,31,3,5,5,3,11,3,5,9241,3,5,3,17,5,3,29,3,5,5,3,41,3,5,3,7,3,3,7,3,5,3,569,3,5,3,7,3,31,3,43,3,7,3,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,7,3,3,43,3,37,3,73,3,17,3,4241,3,19,3,7,3,67,3,181777,5,31,3,0,3,5,3,1129,3,5,3,41,5,29,3,5399,3,431,5,3,0,3,5,3,29,3,5,3,55903,3] d1729 (k1729.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1729 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1729 U) : False := by
  apply replay_sound ha k1729 _ 2 w1729.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1728 : Node := ⟨[383,9343,262111,321847,524287,67108351,255311743],[],696898301426187887598501668589862249920151,140,306151423⟩
private def k1728 : List Node := []
private def d1728 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1728 : PLift (replay k1728 2 s1728 (.wnd 32679903102 [306151423,401554051,536866807,2147483647,2636570623] [233,3,0,3,7,3,5,3,7,9241,3,5,29,3,5,3,59,17,3,5167,3,23,3,5,3,41,3,5,3,5,3,7,3,5,3,0,3,7,3,761,3,3,5,3,59,3,5,3,5,3,0,3,5,3,5197,3,71,3,13,3,0,3,5,3,1129,3,5,1511,3,251,3,51421,5,3,7,127,3,29,3,11,3,29959,3,83,3,5,3,29,3,13,3,5,3,1543,3,5,0,3,1319,3,7,3,31,3,26261,3,5,3,11,3] d1728 (k1728.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1728 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1728 U) : False := by
  apply replay_sound ha k1728 _ 2 w1728.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1727 : Node := ⟨[47,107,383,8191,9343,15583],[],590320517922832932421,70,40231⟩
private def k1727 : List Node := [s1728,s1729,s1730,s1731]
private def d1727 : Table := #[[],[],[],[],[],[⟨20769188051608626440971159752126161,470903778,[306151423],[11,3,0]⟩,⟨162259282288726348547035760819921,416086557,[306151423],[11,3,0]⟩,⟨5444518033908323569885556171901462656837,533863594,[306151423],[5,11,3,0]⟩,⟨42535297306510190892143326553791186757,472157707,[306151423],[11,3,0]⟩,⟨2854495543924752665315765916808189162821906917,324143598,[306151423],[0]⟩,⟨174224582453422014796231384825932434470049,263231280,[],[]⟩,⟨1361129555748604870943611212961935049889,247295860,[],[]⟩,⟨21778071752601481160609285969438083600001,5168691156,[306151423,1073733343,2147477503,2147483647,4084987903],[233,3,0,3,0,3,5,3,3,0,3,5,3,5,3,0,5,3,0,3,3,43,3,37,0,3,5,3,1129]⟩,⟨348449157061500771759707430270861084131033,418103667,[306151423],[0]⟩,⟨2722259050205465300002526376897422020313,379283522,[306151423],[0]⟩,⟨45671926888610252692490353713131335210631640869,4554417956,[306151423,536866807,2147477503,2147483647,4084987903],[233,3,0,3,0,3,7,3,17,3,5,3,3,5,3,31,3,5,3,0,5,3,0,3,3,43,3,37,0,3,5,3]⟩,⟨11417981847573323815331664647873762849762467109,671809236,[306151423],[233,5,17,3,5,5,3,3,0,3]⟩,⟨89202983533555077678147733827252546220256549,586126381,[306151423],[233,17,3,3,5,3,3,0]⟩,⟨46768054968667382025664213123303181615176891414373,327039365,[306151423],[0]⟩,⟨365375430873809198577193645858437314506168158053,305312302,[],[]⟩,⟨730750863339955785576075655560145328102384767229,294430029,[],[]⟩,⟨5708991142204268406459896959460825719933935869,276702360,[],[]⟩],[],[⟨2658456044230791545259273932405445403,3230878964,[306151423,536866807,2147483647,2636570623],[233,3,0,5,3,7,0,3,7,3,43,3,3,5,3,0,0,3,5,3,127,3,29,3,3,17,3,7,13,3,5,3,0,3]⟩,⟨20769187926901404313313112075993883,674376158,[306151423,536866807],[233,0,3,3,3,5,0,3,127,3,13,3]⟩,⟨5192297038760110178071255149665563,460960592,[306151423],[3,0,127,3,3,3]⟩,⟨40564820774196850176668219919643,414219046,[306151423],[3,0,127,3,3]⟩,⟨5444518001217073524602376764580377372311,3004285052,[306151423,401554051,536866807,2147483647,2636570623],[233,3,0,0,3,7,3,5,3,3,5,3,3,5,3,0,0,3,71,0,3,5,3,127,3,29,3,3,83,3,13,3,5,0,3,1319,3,0,3]⟩,⟨1361129515255588274183986612988625438871,515017586,[306151423,401554051],[5,3,0,127,3,13,0,3,3]⟩,⟨10633824379584636850086781672080046231,463117301,[306151423,401554051],[3,0,127,3,0,3,3]⟩,⟨174224574045103910152460953323518404499479,5750029656,[306151423,1073733343,2147477503,2147483647],[233,3,0,3,5,3,7,3,3,0,3,5,5,3,0,3,3,43,3,37,0,3,19,3,7,0,3,5,3,1129,5,3,29,127,3,29,3,3,5,3,3,17,3,7,3,31,3,61,3,0,3,5]⟩,⟨1361129490058619421120916181677613828119,4379973732,[306151423,1073733343,2147477503,2147483647,4084987903],[233,3,0,3,3,0,3,5,3,5,3,0,5,3,0,3,3,43,3,37,0,3,19,3,0,3,5,3,5,3,29,127,3,29,3,3,5,3,5,3,3,17,3,7,3,31,3,61,3,0,3,5]⟩,⟨21778072404680230098964237591032638716927,425288295,[306151423],[0,0,127,3]⟩,⟨170141191327969957890602566120659381247,389264846,[306151423],[0,0]⟩],[],[],[],[⟨41538375622919642129120894158061363,3522808820,[306151423,2147483647],[233,3,0,7,3,31,3,11,3,5,5,3,11,3,0,3,71,7,3,5,0,3,5,3,3,31,3]⟩,⟨1427247696251315714647626021595581875097074303,28984914060,[2147477503,2147483647],[233,3,0,3,7,3,5,3,7,3,5,3,7,3,5,3,569,3,7,3,31,3,43,3,5,3,0,3,5,3,3,43,3,37,3,73,3,19,3,7,3,67,3,5,3,1129,3,5,0,5,3,5,3,29,3,5,3]⟩,⟨2923003367648787395360386218707200381266453018551,565821794,[306151423,536866807],[233,5,0,3,3,5,3,0]⟩,⟨22835963899199604230095752551093633582231414711,503793617,[306151423],[3,3,0]⟩,⟨5708991037510282627824980859269980589643385271,385328320,[306151423],[3,0]⟩,⟨44601492655243329195242487520284824868616631,355519104,[306151423],[3,0]⟩,⟨174224575090044666128713399217348261238023,3887827504,[306151423,2147477503,2147483647],[233,3,0,7,3,31,3,11,3,5,5,3,0,7,3,5,5,3,11,3,7,3,5,0,3,5,3,3,31,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1727 : PLift (replay k1727 2 s1727 (.wnd 306151422 [40231,98047,109567,131071,219133,262111,321847,438271,524221,524287,576031,643693,770047,1048447,1048573,1568767,1756483,1994623,2096893,2929603,4194271,5149567,7563427,10299103,14022991,14024671,16777183,17218867,25100287,28049341,28049407,30253711,33554167,50200543,50200573,56098303,56098687,56098813,67108351,73731967,95492623,98554111,108293827,112183927,112197367,112197373,167856643,197108221,200777791,200800771,216587653,224393551,242029687,246535567,255311743] [3,0,3,0,3,7,3,47,3,31,3,7,3,5,83,17,0,0,5,17,3,31,3,5,3,0,3,5,3,5,3,5,3,17,3,5,13,3,0,0,3,5,1181,3,167,0,3,5,11,3,5,3,5,3,19,3,0,3,0,3,47,3,0,3,5,3,31,3,7,3,5,3,17,13,3,5,3,449,7,3,0,3,229,3,5,3,19,3,5,3,5,3,7,3,5,3,13,5,3,7,3,5,3,0,5,3,7,3,5,3,67,7,3,5,3,0,3,5,5,3,7,3,5,3,13,3,0,3,5,3,29,3,5,3,271,3,5,3,29,3,5,3,5,3,7,3,5,3,859,3,53,3,7,3,79,3,0,3,7,0,3,5,3,0,3,5,3,7,17,3,41,3,1447,3,29,3,17,113,3,7,3,0,3,0,3,7,0,3,5,3,0,3,5,3,7,0,3,13,3,137,3,761,3,41,3,5,3,13,3,5,3,3217,3,5,3,11,3,13,3,0,3,71,3,0,3,11,0,3,5,3,23,3,5,3,0,3,5,157,3,5,3,17,3,5,3,53,3,5,17,3,0,3,7,3,0,3,17,3,7,3,3,7,3,5,3,0,3,5,3,139,3,5,3,41,3,5,3,331,3,5,3,19,3,5,3,11,7,3,0,3,0,3,7,3,1531,3,11,3,7,5,5,3,3,0,3,173,3,0,3,11,3,0,3,131,3,3,3,3,3,0,3,0,3,11,3,3,11,3,0,3,5,3,0,3,3,5,3,7,3,5,3,71,3,19,3,0,3,0,3,0,3,7,3,37,3,0,3,7,3,3,3,3,3,7,3,7,3,5,3,23,3,7,3,5,3,3,97,3,3,47,3,3,2137,3,0,3,5,3,13,3,5,3,97,3,0,3,7,3,911,3,7,3,5,3,17,3,3,23,3,5,3,881,3,5,3,7,3,0,3,53,3,7,11,3,13,3,23,3,313,3,389,3,11,3,17,3,11,3,0,3,31,3,17,3,3659,3,11,3,3,3,3,3,5,3,83,3,5,3,5,3,3,13,3,3,0,3,3,5,3,3,167,3,3,23,3,3,5,3,13,3,607,3,11,3,317,3,5,3,17,3,487,3,3,5,3,53,3,3,5,3,7,3,5,3,0,3,0,3,53,3,3,0,3,5,3,277,3,5,3,0,3,5,3,2111,3,5,3,3,167,3,1607,3,43,3,0,3,3,17,3,0,3,7,3,571,3,17,3,7,3,7,0,3,13,3,241,3,11,3,167,3,19,3,131,37,193,3,17,3,3,223,3,3079,3,7,3] d1727 (k1727.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1727 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1727 U) : False := by
  apply replay_sound ha k1727 _ 2 w1727.down r
  intro n hn
  simp only [k1727,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact x1728 ha
  · exact x1729 ha
  · exact x1730 ha
  · exact x1731 ha
def s1726 : Node := ⟨[47,107,383,487,9343,16381],[],36895147702966177879,66,40231⟩
private def k1726 : List Node := []
private def d1726 : Table := #[[],[⟨696898290357663633043034698070260680211961,15360852844,[1073733343,2147483647],[3,233,3,0,3,7,5,3,83,3,5,3,5,3,0,3,5,3,5,3,1483,3,5,3,3,5,3,17,3,5,3,17,3,5,3,0,0,3,19,3,7,3,0]⟩,⟨340282408110771636635231824976503551791,148703768,[],[3,7,397,3,3,229,5,3,3,7,5,47,3,37,3,3,17]⟩,⟨1329228156689644911340184616591072341,148697352,[],[3,7,17,3,5,3,3,7,3,1381,5,47,3,37,3,5,3,3,17]⟩,⟨1329228159787114736520896121768557651,129679059,[72800653],[3,0,3,5,3,7,3]⟩,⟨348449170975191411794097687391493222186201,818431592,[67108351,72800653],[3,7,3,233,0,3,5,3,397,3,5,3,3,19,3,5,3,449,3,5,0,3,11,3,3,5,3,17]⟩,⟨664614127547479412296295773394425781,92268347,[67108351],[3,3,5,0,3,5,47,5,3]⟩],[],[⟨87112288687881133445717744256591622807463,568923231,[306151423],[3,7,3,233,17,3,5,3,397,3,5,3,3,19,3,5,3,5,3,7,3,0,5,3,0,47,3,5,3,37,3,0,3,5,3,3,17,3]⟩,⟨87112288890876897758392934806274592763793,1884071216,[72800653],[3,7,3,233,3,0,3,5,3,83,397,3,5,3,1483,3,19,3,5,3,3,229,3,7,3,3,5,3,17,3,7,3,0,3,19]⟩,⟨340282378481765342381801830570035966443,7535126176,[72800653,1073733343,2147483647],[3,7,3,233,3,0,3,0,3,5,3,83,3,5,17,3,5,3,0,3,5,3,19,3,5,3,17,3,3,5,3,17,3,5,3,7,3,0,3,19,3,7,3,1381,3,7,3,0,3,281,3,1697,3,881]⟩,⟨166153524538005477886895760875662733,119320825,[],[3,3,5,3,7,3,5,47,37,3,5,3]⟩,⟨43556147568485604717535313230468429917383,170340618,[67108351],[3,7,397,3,3,19,3,449,0,3,3,5,3,47,3,349,37,3,17]⟩,⟨170141201836761755275287653797645479563,592558972,[67108351,72800653],[3,7,3,233,0,3,5,3,3,19,3,5,3,449,3,0,3,11,3,3,5,3,3,1381,3,7]⟩,⟨2722259676882138961953178599569082958193,58739442,[],[]⟩],[],[],[],[⟨5316912468302872963683828670432861997,197262330,[],[3,7,3,19,3,229,3,7,3,3,1381,5,3,47,3,37,3,3,5,5,3,3,17]⟩,⟨2722259183755886540121486365324599019207,197274389,[],[3,7,17,3,397,3,5,3,3,7,3,5,3,47,3,37,3,3,5,3,17]⟩,⟨2722259190099504553002405505785881182577,170988129,[72800653],[3,7,0,3,397,3,3,229,5,3,3,7,3]⟩,⟨10633824961381735304510163377491468427,170978584,[72800653],[3,7,0,3,17,3,5,3,3,7,3,3,1381]⟩,⟨1361129692644981713589369369557607002087,108909144,[67108351],[3,397,3,5,0,3,5,47,37,3]⟩,⟨5316912874312112491591391602905336107,95459198,[67108351,72800653],[3,0,3,5,0,3]⟩,⟨166153554248861330663422346258099597,54600151,[],[]⟩,⟨85070619973180598312931685160272484177,48193626,[],[]⟩],[],[⟨10889036410506268549551655057353645595919,292962691,[],[3,7,3,397,3,5,3,19,3,3,229,3,3,5,7,3,5,3,47,3,5,37,3,3,5,3,17,3]⟩,⟨42535298478762294091924942953636570869,292937786,[],[3,7,3,17,3,5,3,19,3,3,5,7,3,3,1381,3,5,3,47,3,5,37,3,3,5,5,3,17,3,17,3]⟩,⟨42535298577881322589741606331839956659,1003500160,[72800653],[3,7,3,233,0,3,5,3,3,19,3,5,3,229,3,7,3,5,3,17,7,3,0,3,3,1381,3,7]⟩,⟨21778072871753761831007835626944211149529,1003587936,[72800653],[3,7,3,233,0,3,5,3,17,3,5,3,397,3,5,3,5,3,7,3,3,5,3,17,7,3,0,3]⟩,⟨21267650813866075811201506831877983829,132862504,[67108351],[3,3,3,0,3,3,5,47,3,349,37,5,3,3]⟩,⟨10889037242013166317330632575768161256889,116107691,[67108351,72800653],[3,0,397,3,5,0,3]⟩,⟨340282468958602609382723476862224611119,60027683,[],[]⟩,⟨1329228397473955028933519575516363859,52945570,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1726 : PLift (replay k1726 2 s1726 (.wnd 56098302 [40231,98047,109567,131071,219133,321847,438271,524287,576031,643693,770047,1048573,1568767,1756483,3079627,4194271,5149567,7563427,10299103,14024671,16777183,17218867,19592983,25100287,28049341,28049407,30253711,33548287,33554167,36400327,50200543,50200573] [3,0,3,0,3,7,3,47,3,31,0,5,11,5,0,5,3,7,3,13,3,5,7,3,0,17,3,5,3,5,3,7,3,7,3,5,3,0,5,3,7,3,5,271,3,5,3,29,3,5,3,7,3,5,3,53,3,7,3,79,3,0,3,5,3,0,3,113,3,7,3,0,3,0,3,5,3,0,3,5,5,3,13,3,5,3,3217,3,11,3,13,3,0,3,71,3,0,3,5,3,23,3,5,3,157,3,5,3,17,3,5,3,53,17,3,0,3,7,3,0,3,17,3,3,7,3,19,3,233,3,7,3,0,41,3,5,3,331,3,5,3,19,3,5,3,23,3,5,3,7,3,5,3,97,7,3,31,3,0,3,0,3,173,3,0,3,11,3,0,3,3,3,23,3,3,5,3,3,13,3,5,3,11,3,5,3,0,3,0,3,7,3,37,3,0,3,3,3,5,3,5,3,0,3,3,7,3,17,3,3,23,3,5,3,3,5,3,53,3,5,3,1291,3,5,11,3,13,3,23,3,313,3,389,3,3761,17,3,11,3,0,3,31,3,17,3,3659,3,3,3,3,3,317,3,17,3,3,5,3,3,5,3,3,0,3,0,3,0,3,43,3,37,3,0,3,5,3,2111,3,5,3,11,3,5,3,1381,3,5,3,3,17,3,0,3,7,3,571,3,17,601,3,0,3,13,3,241,3,11,3,167,3,19,5,3,0,3,3,223,3,3079] d1726 (k1726.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1726 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1726 U) : False := by
  apply replay_sound ha k1726 _ 2 w1726.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1725 : Node := ⟨[47,107,383,487,8191,9343],[],18448700008241008669,65,40231⟩
private def k1725 : List Node := []
private def d1725 : Table := #[[⟨4952073816988738414217411249,252610,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1725 : PLift (replay k1725 2 s1725 (.wnd 262110 [40231,98047,109567,131071,219133] [3,0,0,157,17,3,41,3,7,3,5,3,23,3,0,3,3,0,3,3,5,11,3,17,3,11,3,5,3,3,17,0,3,13] d1725 (k1725.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1725 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1725 U) : False := by
  apply replay_sound ha k1725 _ 2 w1725.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1724 : Node := ⟨[47,73,107,383,15583,16381],[],9224182227333446521,64,40231⟩
private def k1724 : List Node := []
private def d1724 : Table := #[[],[⟨633865435076951713022163727409,284282,[],[3,11,3,3,3]⟩,⟨2361366566170659088889,206094,[],[]⟩,⟨2476062109340137955138746801,244845,[],[3]⟩],[],[⟨5070797438572448671026977315051,415987,[321847],[3,5,11,3,0,3,3]⟩,⟨18890462979441595904771,265251,[],[3,3,3]⟩,⟨19808004517968401287171788139,328803,[321847],[3,5,11,0,3,3]⟩,⟨73791623620571065219,222298,[],[]⟩,⟨316931944861455591012180304939,295665,[219133],[3,11,0,3,3,7]⟩,⟨4952066296455888774607884499,258815,[219133],[0,3]⟩,⟨1238028036369674659680204971,253243,[219133],[0,3,3,7]⟩,⟨19344206263757232762601811,222165,[219133],[0]⟩],[],[⟨2475991873178389416834239741,354364,[321847],[3,11,0,3,3,3]⟩,⟨38687409408430916610287381,303742,[],[3,5,3,3]⟩,⟨9671941899571870089319549,289071,[],[3,11,3,3,3]⟩,⟨151124234330770355663509,248711,[],[]⟩,⟨649072281542769797576630029168429,332157,[219133],[3,5,11,0,3,3]⟩,⟨2418017294912342097124309,233548,[219133],[0,7]⟩,⟨2535464459196924255426981969581,279548,[219133],[3,11,0,3,3]⟩,⟨9445476393478913410901,203286,[],[]⟩],[],[⟨309506677194554457439770119,257122,[],[3,3,3,7]⟩,⟨4836046380030301996796879,225523,[],[3]⟩,⟨1209022788718822168953991,224428,[],[3,3,7]⟩,⟨18890998842918250071631,197179,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1724 : PLift (replay k1724 2 s1724 (.wnd 219132 [40231,98047,109567,131071,149503] [3,0,157,17,3,3,7,3,7,3,0,3,3,0,11,3,3,0,3,5,3,5,17,3,11,3,17,0,3,13,5,3] d1724 (k1724.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1724 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1724 U) : False := by
  apply replay_sound ha k1724 _ 2 w1724.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1723 : Node := ⟨[47,73,107,383,8191,15583],[],4612372664922059731,63,40231⟩
private def k1723 : List Node := []
private def d1723 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1723 : PLift (replay k1723 2 s1723 (.wnd 219132 [40231,98047,109567,131071,149503] [3,0,157,17,3,3,7,7,3,3,0,3,3,0,11,3,3,0,3,5,3,5,17,3,11,3,17,0,3,13,5,3] d1723 (k1723.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1723 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1723 U) : False := by
  apply replay_sound ha k1723 _ 2 w1723.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1722 : Node := ⟨[47,73,107,383,487,16381],[],288274192691483569,59,40231⟩
private def k1722 : List Node := []
private def d1722 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1722 : PLift (replay k1722 2 s1722 (.wnd 219132 [40231,98047,109567,131071,149503] [3,0,157,17,3,3,7,5,3,3,0,3,3,0,3,5,11,3,3,0,97,3,3,5,3,5,17,3,11,3,5,3,3,17,0,3,13,5,3] d1722 (k1722.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1722 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1722 U) : False := by
  apply replay_sound ha k1722 _ 2 w1722.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1721 : Node := ⟨[47,73,107,383,487],[],17598082698949,45,751⟩
private def k1721 : List Node := [s1722,s1723,s1724,s1725,s1726,s1727,s1732]
private def d1721 : Table := #[[],[⟨1153012750307557277,707640,[98047,109567,131071,438271,524287],[3,0,3,0,3,7,3,19,3,311,3,5,5,3,23,3,3,0,3,173,3,3,0,3,0,3,5,3,11,3,13,3]⟩,⟨2252245920712553,60586,[],[3,3,3]⟩,⟨70387201654817,45763,[],[]⟩,⟨563102510672941,51677,[40231],[3,17,0]⟩,⟨17598082698949,41783,[40231],[0]⟩],[],[⟨18448146336556521623,736740,[98047,109567,131071,262111,438271,524287],[3,0,3,0,3,7,3,5,3,311,3,5,7,3,0,3,3,0,3,173,3,0,3,0,11,3,13,3]⟩,⟨576541568754606047,99877,[98047],[3,3,7,5,3,0,3,11]⟩,⟨144145895387091259,300436,[40231,98047,109567,131071,149503,262111,284407],[3,0,3,7,3,0,5,3,23,3,0,3,3,0,3,3,5,11,3,3,0,3,97,3,0,3,5,3,3,5,3,17,3,11,3,5,3,3,17,3,0,3,13,5,3,7]⟩,⟨72069407633113531,341636,[40231,98047,109567,131071],[3,0,3,3,7,3,41,3,5,3,0,3,3,0,3,11,3,13,17,3,11,3,17,3,0,3,13,3]⟩,⟨2252313515839459,61384,[40231],[3,3,17,3,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1721 : PLift (replay k1721 2 s1721 (.wnd 40230 [8191,9343,13723,15583,16381] [3,0,3,7,181,5,5,5,3,0,3,5,3,0,3,3,11,3,127,3,41,3,7,3,0,3,5,3,157,31,3,53,3,7,89,3,3,0,3] d1721 (k1721.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1721 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1721 U) : False := by
  apply replay_sound ha k1721 _ 2 w1721.down r
  intro n hn
  simp only [k1721,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1722 ha
  · exact x1723 ha
  · exact x1724 ha
  · exact x1725 ha
  · exact x1726 ha
  · exact x1727 ha
  · exact x1732 ha
def s1720 : Node := ⟨[47,61,73,641],[],34477971467,36,751⟩
private def k1720 : List Node := []
private def d1720 : Table := #[[⟨147750625784436714217,11710,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1720 : PLift (replay k1720 2 s1720 (.wnd 11466 [751,1951,6007,8191,9343] [3,23,3,0,47,3,19,3,0,3,11,3,5,3,5,3,0,3,0,3,37,5,0,3,31,3,3,3] d1720 (k1720.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1720 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1720 U) : False := by
  apply replay_sound ha k1720 _ 2 w1720.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1719 : Node := ⟨[9343,1048573,33548287,33554167,49209343,50200543,56098303,63926143],[],25108407104117565285010983122506326044325171432593028080507,195,134184961⟩
private def k1719 : List Node := []
private def d1719 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1719 : PLift (replay k1719 2 s1719 (.wnd 313498161246 [306151423,1073733343,2147477503,2147483647,8182546303] [3,233,3,0,3,7,3,31,3,223,3,5,3,7,3,5,9241,3,5,3,17,3,5,5,3,29,3,5,3,1511,5,3,17,3,5,3,7,3,5,3,41,3,5,3,7,3,5,3,7,3,5,3,0,3,5,3,11,3,3,181,3,5,3,11,3,5,3,7,3,3,7,3,5,3,11,3,5,3,41,3,3,7,3,5,3,607,3,5,3,137,3,5,3,0,3,5,3,17,3,5,3,79,5,3,1483,3,5,3,23,3,5,3,677,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,1129,3,5,3,41,3,5399,3,431,3] d1719 (k1719.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1719 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1719 U) : False := by
  apply replay_sound ha k1719 _ 2 w1719.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1718 : Node := ⟨[73,107,383,1951,6007],[],9010594306842437,54,6121⟩
private def k1718 : List Node := [s1719]
private def d1718 : Table := #[[],[],[],[],[],[],[],[],[],[],[],[⟨2923003600588806924020731970488436513982189110621,161428986,[],[7,3,229,3]⟩,⟨22835965986824259370930700807293292027997478781,141568211,[],[7,3,229]⟩,⟨11417982814859668729499119872683392360711602671,161421424,[],[7,3,1381,3]⟩,⟨89202992136498213819855187324146208272938831,141562395,[],[7,3,1381]⟩,⟨11417983011844525443414123530067764758638818471,139793319,[],[7,3,3]⟩,⟨89202993675442430971100693745233984772922631,124649796,[],[]⟩,⟨1461501852399078587689912681559329019993271932351,122319509,[],[]⟩,⟨5708991610963721575498445792503519602221440901,122315167,[],[]⟩,⟨3138550981551539773451336198935224070508374745519785738691,551308734,[306151423],[7,3,233,3,7,3,181,3,7,3,7,3,5,3,229,3,7,13,3,5,3,0]⟩,⟨24519929926937945376688637049177617535372094019996294051,385205302,[306151423],[7,3,3,3,3,3,5,229,3,13,3,5,3,0]⟩,⟨191561956788277782450547108512699913783845896720268131,270185324,[],[7,3,3,3,3,5,229,3,5,13,3,5,3]⟩,⟨1496577810819464814963098721202969011311532893165891,223049199,[],[7,3,3,229,5,13,3]⟩,⟨748288894004454271058127894676485738835092178005851,268728688,[],[7,3,3,3,3,5,229,3,13,3,5,3,5,3]⟩,⟨5846007075859192152648149092039144879212222154811,222055539,[],[7,3,3,229,13,3,5]⟩,⟨11972622329144957144880422725500722891744091225995771,261373818,[],[7,3,3,3,229,5,13,3,5,3]⟩,⟨93536113409635271318771967187786498064860713907931,217009629,[],[7,3,229,5,13,3,5]⟩,⟨12259964771749742004227068718285858438378407613995504241,551229364,[306151423],[7,3,233,3,7,3,181,3,7,3,7,3,5,3,13,3,5,1381,3,7,3,0,5]⟩,⟨95780976277601659793194395296029017093527126543587601,385166552,[306151423],[7,3,3,3,3,3,5,13,3,5,1381,3,3,0,5]⟩,⟨748288893708118764858095927659066682249891523545681,270166260,[],[7,3,3,3,3,5,5,13,3,5,1381,3,3]⟩,⟨5846007073544070974244838179573481535547789491441,223036206,[],[7,3,3,5,13,1381,3]⟩,⟨2923003492220167766485712895457422617505694689401,268709829,[],[7,3,3,3,3,5,13,3,5,1381,3,3,5,17,3]⟩,⟨22835965140194252708811075797080896557493646361,222042662,[],[7,3,3,13,1381,3,5,17]⟩,⟨46768055973466781170339173879087353010401608895321,261355976,[],[7,3,3,3,5,13,1381,3,5,17,3]⟩,⟨365375443008296312393417842152864487734130975481,216997330,[],[7,3,5,13,1381,3,5,17]⟩],[],[],[],[],[],[⟨23384028107806607121797316387045107566739537918117,220313965,[],[7,3,3,3,5,3]⟩,⟨182687722450032675185633851583494232653826154437,184910036,[],[7,3,3,3]⟩,⟨11692014470740692143514683322193426782580473530327,153383328,[],[7,3,3,3]⟩,⟨91343864481558486836763070295353307707563208247,135342324,[],[7,3,3]⟩,⟨11692014714983278450160208059844410633941820704727,130205762,[],[]⟩,⟨45671932480641998182489794627704509974040248077,130200842,[],[]⟩,⟨196159433569450714511839705767818291055585976654025691227,3616994752,[306151423,1073733343,2147477503,2147483647],[7,3,233,3,0,3,181,3,5,3,3,7,3,5,3,3,7,3,5,3,3,5,3,0,3,3,5,3,1483,3,13,3,5,3,0,5,3,13,3,3,0,3,5,3]⟩,⟨1532495608633933371194976891193309761812903153090639387,452276770,[306151423],[7,3,3,3,7,3,5,3,5,5,3,13,3,5,3,3,0]⟩,⟨11972622129740955997334438649465154517047673772934907,334091936,[306151423],[7,3,3,3,5,3,5,5,13,3,5,5,3,0]⟩,⟨5986310973628255626531449704926842699003251912239827,448209893,[306151423],[7,3,3,3,7,3,5,3,5,13,3,5,3,0,5,3,3]⟩,⟨46768055213065870558923228106905785967163717037747,331867571,[306151423],[7,3,3,3,5,3,5,13,3,5,5,3,0,5,3]⟩,⟨95780975778641594510025913719463147357503642053719667,428116984,[306151423],[7,3,3,3,3,5,3,5,5,3,13,3,3,0,5,3,3]⟩,⟨748288884976159457250231284992674177804322426043987,320722244,[306151423],[7,3,3,3,5,3,5,5,13,3,5,3,0,5,3]⟩,⟨2993155604412198256415755051520645140204358119608137,238347937,[],[7,3,3,229,13,5,1381,3]⟩,⟨23384028525267874988389736497876857013824236903657,200896010,[],[7,3,3,229,13,1381,3]⟩,⟨47890489770889928285893442263441154077764546704603177,232544094,[],[7,3,3,229,5,13,1381,3]⟩,⟨374144457187838794752966100512814788356297410417097,196756964,[],[7,229,13,1381,3]⟩,⟨187072225742599829106317008568531984309020766438417,231464242,[],[7,3,3,229,13,1381,3,5,17,3]⟩,⟨1461501786476409728829786576836364884387973762737,195983349,[],[7,229,13,1381,3]⟩,⟨11417982959217505003382490766943653679538931697,161092355,[],[7,229,13,1381,3]⟩,⟨89202993264293827351734542881764356588764817,143066189,[],[7,229,13,1381]⟩],[],[],[],[],[],[⟨2854495676635924380876950125852725998666643533,176430932,[],[7,3,3,3]⟩,⟨22300747822569918883901834382589701625391213,152975401,[],[7,3,3]⟩,⟨1427247894393095129488537236150718471424256023,127377794,[],[]⟩,⟨1427247889201433510422862234035839793328695823,130743278,[],[]⟩,⟨49039858499406822976138839490093855881853967282306566523,3292098700,[306151423,1073733343,2147477503,2147483647],[7,3,233,3,0,3,7,3,5,3,7,3,5,3,3,7,3,5,3,3,5,3,0,3,3,5,3,1483,3,13,3,5,3,0,5,3,11,3,3,0,3,5,3,11]⟩,⟨383123900519842934231339244644575909828990525864064603,500705248,[306151423],[7,3,3,7,3,7,3,5,3,5,13,3,5,5,3,3,0]⟩,⟨784637737633738354970997524073492224766928640847463878683,757723285,[306151423],[7,3,233,3,7,3,181,3,7,3,5,3,3,5,3,5,3,13,3,5,3,0,3]⟩,⟨6129982421155215174716242405948935592278323480238170363,475761027,[306151423],[7,3,3,181,3,7,3,5,3,5,5,3,13,3,5,3,0]⟩,⟨3064991163861590565577373703544375720445227338141586643,746377244,[306151423],[7,3,233,3,7,3,181,3,7,3,5,3,3,5,3,13,3,5,3,0,3,5,3,3,0]⟩,⟨23945243842245372836467682824931933644611043918239923,471262945,[306151423],[7,3,3,181,3,7,3,5,3,5,13,3,5,3,0,5,3,3,0]⟩,⟨187072221652380885490956995410367737265057760283763,309875485,[306151423],[7,3,3,3,5,3,5,5,13,3,5,3,0,5,3]⟩,⟨1461501754521573731963622700009166616670850012243,249422885,[],[7,3,3,5,13,5,3,5,3]⟩,⟨1532495642141006276383242407421812788801934557980847433,302640113,[],[7,3,3,3,3,3,229,3,13,3,1381,3,3]⟩,⟨11972622391514967164062253417069507985517420670139113,244713743,[],[7,3,3,3,229,13,1381,3]⟩,⟨93536114501130217299095246936051825468560574618153,192620621,[],[7,229,13,1381,3]⟩,⟨730750905971254303801279634695680151248682841033,167400308,[],[7,229,13,1381,3]⟩,⟨365375447416643520851100178160974743296361002513,191879130,[],[7,229,13,1381,3]⟩,⟨2854495727595552841566227517866805904765730993,166839993,[],[7,229,13,1381,3]⟩,⟨5846007170909308811811649419430188542552409855473,188099798,[],[7,229,13,1381,3]⟩,⟨45671931737177381947185666871847454530256145553,163975304,[],[7,229,13,1381,3]⟩],[],[],[],[],[],[⟨356811970213399581306999708301816550151685829,136544165,[],[7,3,229]⟩,⟨2787593560898655485832857385423959129309669,122059941,[],[]⟩,⟨1393796758653372593454483086173475998466279,136538754,[],[7,3,1381]⟩,⟨10889037347317251734408852202236194722119,122055618,[],[]⟩,⟨93536114932250759982885416320205668262222379100079,165990138,[],[7,3,3,3]⟩,⟨730750909339383596206212273355614078899205403919,145063925,[],[7,3,3]⟩,⟨95780984014070885778004651190006445798889299437240339,150718081,[],[7,3,3,19]⟩,⟨6129982495115004786468185201765117489086810624955381699,369664148,[306151423],[7,3,3,3,3,3,5,229,3,13,3,5,3,0]⟩,⟨47890488992239388437251727482152963174271318429880739,286753912,[],[7,3,3,3,3,5,229,3,13,3,5,5,3]⟩,⟨98079720127243731124142070232089215836155627328669287779,355888250,[306151423],[7,3,3,3,3,3,5,229,3,5,13,3,3,0]⟩,⟨766247825480546291197521570189534075918522909592183619,278394627,[],[7,3,3,3,3,5,229,3,5,13,3,5,3]⟩,⟨383123906900770843844067915050275940313688136343079259,353365276,[306151423],[7,3,3,3,3,3,5,229,3,13,3,3,0,5,3]⟩,⟨2993155569484360680811541067606002147498294557155899,276848383,[],[7,3,3,3,3,5,229,3,13,3,5,3,5,3]⟩,⟨23384028403451446998193747086519492489455961677819,211988798,[],[7,3,229,5,13,3,5]⟩,⟨182687724759758022851134875307443849655712292059,181838584,[],[7,3,229,13,3]⟩,⟨23945244121668065113790469530895197516363498322625649,369628461,[306151423],[7,3,3,3,3,3,5,13,3,5,1381,3,3,0,5]⟩,⟨187072222626912280368996728999093097626972542716689,286732438,[],[7,3,3,3,3,5,13,3,5,5,1381,3,3]⟩,⟨383123906749047067374257005785358761653227125001115729,355855174,[306151423],[7,3,3,3,3,3,5,5,13,3,1381,3,3,0,5]⟩,⟨2993155568299018658598776350394567506147518558243569,278374387,[],[7,3,3,3,3,5,5,13,3,5,1381,3,3]⟩,⟨1496577761338953462950968514063338574533277035161209,353332667,[306151423],[7,3,3,3,3,3,5,13,3,1381,3,3,0,5,5,17,3]⟩,⟨11692013943359356989946375275590375300902055309849,276828367,[],[7,3,3,3,3,5,13,3,5,1381,3,3,5,17,3]⟩,⟨91343860951459348288852022215537678693964647769,211977062,[],[7,3,5,13,1381,3,5,17]⟩,⟨713623924846532381915538741183720001789814009,181829949,[],[7,3,13,1381,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1718 : PLift (replay k1718 2 s1718 (.wnd 134184960 [8191,9343,15607,16381,98047,109567,131071,149503,219133,249727,262111,438271,499423,499903,524221,524287,1048447,1048573,1568767,2096893,3995647,4194271,7157503,9114487,14022991,14024671,16777183,25100287,26719183,28049341,28049407,33548287,33554167,36457951,38273023,49209343,50200543,50200573,56098303,56098687,56098813,57260023,63918661,63926143,63987283,67108351,100382767,112183927,112197367,112197373,127860223,127975423] [0,3,7,3,0,3,0,3,7,3,47,3,31,3,5,5,47,5,5,0,5,5,5,5,5,19,17,397,0,3,1181,3,5,3,0,3,5,3,0,3,0,47,3,0,7,3,5,5,3,0,3,7,3,0,3,2647,3,5,3,23,5,3,7,3,5,7,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,29,3,0,3,5,3,0,3,5,17,3,41,3,1447,3,29,5,3,269,3,5,3,11,3,5,3,7,3,5,3,0,3,113,3,7,3,0,3,0,3,0,3,13,3,137,3,761,3,19,3,5,3,7,3,5,3,0,5,3,13,3,5,3,3217,3,5,5,3,23,3,5,3,7,3,5,11,3,13,3,0,3,71,3,0,0,3,5,3,23,3,5,3,0,3,157,3,5,3,17,3,5,3,53,3,181,3,7,3,19,3,233,3,7,3,0,3,7,3,5,3,0,3,5,3,59,3,5,3,7,5,3,41,3,5,3,331,3,5,3,19,3,5,0,3,7,3,0,3,0,3,7,3,1531,3,11,41,3,5,3,19,3,5,3,7,3,5,3,0,3,17,23,3,0,3,149,3,0,3,967,3,0,3,19,3,3109,3,0,3,13,3,5,3,11,3,97,107,3,5,11,3,127,3,0,3,173,3,0,3,11,3,0,3,131,3,3,3,3,3,23,3,0,3,19,3,5,3,5,3,7,3,3,71,3,19,3,3,1427,3,5,3,3,11,3,7,3,23,3,41,3,7,3,0,3,0,3,7,3,37,3,0,3,7,3,3,3,3,3,3,97,3,5,3,47,3,0,3,3,2137,3,3,5,3,3,5,3,3,7,3,17,3,11,3,5,3,0,3,5,3,23,3,5,3,881,3,3,7,3,0,3,53,3,3,5,3,79,3,5,3,3,59,3,43,3,23,3,13,3,11,3,13,3,23,3,313,3,389,3,11,0,3,5,3,0,3,5,3,41,3,5,3,0,3,97,5,29,53,5,3,5,3,6701,3,47,3,7,23,3,37,5,3,4987,1291,3,23,3,11,3,7,3,5,3,541,3,5,3,349,3,0,3,0,3,11,3,7,3,587,3,19,5,3,59,3,5,3,17,19,3,11,3,421,3,23,3,5,3,7,3,5,3,227,3,5,3,5,3,13,3,5,3,0,3,5,3,7,3,3,157,3,5,3,0,3,5,3,11,3,5,3,0,3,3,3,7,3,5,3,23,3,5] d1718 (k1718.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1718 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1718 U) : False := by
  apply replay_sound ha k1718 _ 2 w1718.down r
  intro n hn
  simp only [k1718,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x1719 ha
def s1717 : Node := ⟨[73,107,383,751,1951],[],1126511790317741,51,6121⟩
private def k1717 : List Node := []
private def d1717 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1717 : PLift (replay k1717 2 s1717 (.wnd 109566 [8191,9343,15607,16381,98047] [0,3,7,3,181,3,7,3,5,3,41,0,3,7,3,0,3,149,3,7,3,97,11,3,127,3,0,41,3,7,3,11,0,3,5,3,3,3,157,3] d1717 (k1717.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1717 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1717 U) : False := by
  apply replay_sound ha k1717 _ 2 w1717.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1716 : Node := ⟨[73,1531,6007,16381,26107],[],73788075860703203579,67,48991⟩
private def k1716 : List Node := []
private def d1716 : Table := #[[],[],[⟨22835963207017349907014816304362803607010001169,3322346593,[],[]⟩,⟨10633824028843629144066220823875174127,2719461077,[],[]⟩,⟨11692013123203167585818214506143254219457331795633,8570480296,[],[3,0,3,607,3,5,0,3,3,23,5,3]⟩,⟨5444517884705069228319117675750689532239,6235644282,[],[3,3,3,0,3,5]⟩,⟨46768052505458208715385664012862524634882046561681,7592947992,[],[3,0,7,3,607,3,59,0,3,3,5,3]⟩,⟨21778071544708814593075997478300017357423,5641187951,[],[3,7,3,59,0,3,5]⟩,⟨365375410398429303288533756181392084764402043993,6856980111,[4898937727],[3,0,607,3,59,5,0,3,3,23,5,3,3,3,0,3,11,3]⟩,⟨170141184035954292549047641796264670119,5321669531,[4898937727],[3,3,59,0,3,5,3,3,0,3,11,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1716 : PLift (replay k1716 2 s1716 (.wnd 3210739710 [131071,149503,195967,524287,1048573,3135487,4194271,13366783,15246487,16777183,33548287,33554167,38273023,49209343,67108351,100335583,106934263,153064063,294294943,457781101,487887583,536866807,600050953,612366631,1073733343,1224512503,1224734431,1396956031,1831115647,2147477503,2147483647,2793912061] [0,3,0,3,7,3,47,3,31,3,7,3,233,3,0,0,7,5,5,17,3,5,3,29,3,5,3,14221,3,5,3,37,5,3,0,3,5,3,11,3,5,3,11,3,5,31,3,0,3,7,5,3,7,3,5,3,5,3,19,3,5,3,17,3,5,3,0,3,397,3,5,3,1483,3,5,3,19,3,5,3,17,7,3,5,3,0,3,5,5,3,0,3,5,3,857,7,3,0,3,229,3,7,3,31,23,3,5,3,0,3,5,3,461,3,5,3,7,3,5,3,13,3,5,3,0,0,3,5,3,0,3,5,3,7,3,5,3,31,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,23,3,5,3,7,3,5,3,839,3,5,3,11,3,13,3,0,3,71,3,0,3,11,3,8941,3,3,5,3,37,3,5,3,0,3,5,3,7,3,5,3,7,3,19,3,233,3,7,3,0,3,1381,3,7,3,7247,7,3,3,19,3,5,3,7,3,5,3,0,3,5,3,53,3,5,21871,7,11,3,7,3,41,3,17,3,5,3,103,3,0,3,11,3,0,3,563,3,23,3,67,3,11,3,5,241,3,0,3,5,5,3,31,7019,3,7,3,1487,3,5,3,97,3,41,3,2027,3,31,3,79,3911,3,5,3,0,3,5,3,3,0,3,5,3,41,3,5,3,0,3,5,3,11,3,5,107,13,257,5,3,6199,0,3,7,23,3,0,3,29,97,3,43,3,0,3,179,3,6719,3,37,3,0,23,3,37,3,13,3,0,3,5,3,4987,3,5,3,359,3,11,3,0,3,13,3,383,3,17,3,5,3,541,3,5,3,0,3,5,3,347,19,3,11,3,421,3,23,3,13,3,31,3,5,3,7,3,5,3,31,3,5,3,13,3,5,3,307,3] d1716 (k1716.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1716 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1716 U) : False := by
  apply replay_sound ha k1716 _ 2 w1716.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1715 : Node := ⟨[73,1531,6007,8191,26107],[],36896290176119891369,66,48991⟩
private def k1715 : List Node := []
private def d1715 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1715 : PLift (replay k1715 2 s1715 (.wnd 524220 [48991,131071,149503,195967,262111] [3,0,3,31,5,11,13,3,349,7,3,5,3,7,3,0,3,19,3,0,3,0,3,3,0,3,5,3] d1715 (k1715.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1715 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1715 U) : False := by
  apply replay_sound ha k1715 _ 2 w1715.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1714 : Node := ⟨[73,107,1531,6007,16381,31231],[],9444933063967576793749,74,48991⟩
private def k1714 : List Node := []
private def d1714 : Table := #[[],[⟨302231688920206110191089,20663955,[13366867,18238903],[3,47,3,11,3,3,11,7,3,3,5,37,3,3,3,0,7,3,3,79,3,3,5,3,5,3,5,3,0,3,541,3,3,421,11,3]⟩,⟨324519126396006456498722370044233,10198990,[4194271],[3,47,7,5,3,0,3,3,7,3,37,3,7,3]⟩,⟨5444537949133724652614092266092134000549,5423281,[4194271],[3,3,5,0,3]⟩,⟨2658466643339210924220759090816532537,4991598,[4194271],[3,3,5,0]⟩],[],[],[],[⟨1361132466938339749713529873399147837901,9076473,[4194271],[3,47,23,5,3,0,3,3,3,7,3,3,5,3,3]⟩,⟨664615674337861441240679433904237313,7928869,[4194271],[3,5,0,3,3,3,3,5,3,3,3]⟩,⟨81129678009212443642062151957457,32784135,[],[3,47,3,23,3,5,5,3,3217,5,3,7,3,11,3,7,3,3,5,3]⟩,⟨39614113224549886896675749141,19827246,[],[3,47,3,5,3,5,3,7,3,11,7,3,3,5,3,563,3911]⟩,⟨21267714800676639190682479281885891941,5724985,[],[3,5,5]⟩,⟨10384629679483899821920765667523833,5197743,[],[3,5,5]⟩,⟨1298074844900756192578351618895129,148288560,[16777183,18238903,33548287,38273023,49209343],[3,47,3,31,3,7,5,3,0,3,5,3,5,3,3217,3,5,7,3,5,3,11,3,11,3,19,3,7,3,0,3,1381,3,5,3,0,3,3,5,3,0,3,97,47,3,7,179,3,0,5,3,0,3,5,3,3,541,3,5,3,3,421,3,23,3]⟩,⟨1298079530637013171052080751536409,4395302,[],[3,3]⟩,⟨22300776556119501282484400294882856640697297,56894116,[4194271,14024671,33548287,49209343,56098687],[3,47,3,31,23,3,5,3,3,7,3,5,3,0,3,0,5,3,7,3,0,3,71,3,3,11,3,7,3,0,3,5,3,0]⟩,⟨10889054525634759915599591658796752631061,11593868,[4194271],[3,47,3,7,3,5,3,0,3,3,7,3,3]⟩,⟨21267738684974247174478458147294329189,4218284,[4194271],[3,0]⟩,⟨10384641341742310659915515332548857,3924932,[],[]⟩,⟨5316930243172490959836456465241170353,5241216,[4194271],[3,5,5,0]⟩,⟨340283818108496780561942227909511609933,4689730,[4194271],[3,5,0,5]⟩,⟨5316936153623717023187180008023702053,3959577,[],[]⟩],[],[⟨2722271570732293409180938849190897208631,4308973,[4194271],[3,5,0]⟩],[],[],[],[⟨2722262337717577827366242458691069291879,64008996,[4194271,18238903,33548287,38273023,49209343,56098303],[3,47,3,31,23,3,5,3,3,7,3,5,0,3,71,3,3,5,3,0,3,11,3,19,7,3,0,3,5,3,0,3,5,3,0,5,3,1291,3,23,5,3,0,3,3,541,3,5,3,421,3,23]⟩,⟨1329230081019507226053789157555437827,50995904,[4194271,18238903,33548287,38273023,49209343],[3,47,3,31,3,7,3,5,0,3,71,3,3,5,3,3,11,3,7,3,0,3,5,3,0,3,563,3,23,41,3911,3,3,5,3,0,5,3,1291,3,5,3,0,3,3,541,3,5,3,421,3,3,31,3]⟩,⟨2596159101672060817288107226383923,4378665,[4194271],[3,0]⟩,⟨1267656215656427569710253036799,4063416,[],[]⟩,⟨2535301878680096078282713857563,59810406,[33548287,49209343,56098303],[3,47,3,31,7,3,5,3,5,3,7,3,3,5,3,0,3,11,3,7,3,0,3,5,3,0]⟩,⟨42535389036329158621311417883802069039,8217529,[],[3,23,3,5,3,3,3]⟩,⟨20769239551820799081363686336476907,7173120,[],[3,3,5,3,3,3]⟩,⟨2475886003087538299783041767,6686484,[],[3,7,3,3,5,3]⟩,⟨41538554140841562615448697959957451,4170712,[],[]⟩,⟨20282503607773986103036611721463,3883715,[],[]⟩,⟨11150398911929093128365787386670501967513243,8475311,[4194271],[3,47,23,5,3,3,5,0,3,3,7,3]⟩,⟨5444532455138050828955125787156042589959,7466241,[4194271],[3,5,3,5,0,3,3]⟩,⟨10633850345086008928751986345507955987,7256179,[4194271],[3,3,5,5,0,3]⟩,⟨680566987175880375985247484194268248807,6040535,[4194271],[3,3,0,3,5,3]⟩,⟨10633862165977187742885959221864050287,5010762,[4194271],[3,3,0]⟩,⟨10633869177016748514417257135392967087,4233722,[],[3,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1714 : PLift (replay k1714 2 s1714 (.wnd 4194270 [48991,109567,131071,149503,195967,219133,438271,499903,524287,655267,1048573,3135487] [3,0,3,0,3,7,5,7,3,0,3,5,3,269,113,3,7,5,3,13,3,31,3,5,3,5,3,23,3,11,3,13,3,0,3,5,3,23,13,3,349,3,29,3,7,3,13,3,97,3,7,3,7,3,19,3,233,3,3,19,3,5,3,7,0,3,0,3,11,3,0,3,0,3,0,3,7,3,3,3,5,3,0,3,373,3,0,3,5,3,41,5,19,3,11,5,3,7,3,5,3,5,3,0,3,5,3] d1714 (k1714.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1714 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1714 U) : False := by
  apply replay_sound ha k1714 _ 2 w1714.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1713 : Node := ⟨[73,107,1531,6007,8191,31231],[],4722754821253795343239,73,48991⟩
private def k1713 : List Node := []
private def d1713 : Table := #[[],[⟨20283323601317681206127472100529,1597820,[219133,262111,524287,1048447],[3,0,3,11,3,13,0,3,5,349,3,29,13,3,97,0,3,0,3,5,3,3,5,3,5,19]⟩,⟨316927229377594188296740923689,347812,[219133,262111],[3,5,0,13,0]⟩,⟨81134536469543835253846264112273,298165,[219133,262111],[3,11,0,13,0]⟩,⟨1267728324782898905879598877193,260970,[219133],[0,13]⟩,⟨619016197176556209433678969,241294,[],[3,5]⟩,⟨9672137178656248838359729,211813,[],[]⟩],[],[⟨40566746103729401374537113073699,378954,[262111],[3,5,11,13,0,3]⟩,⟨151125069528441990633979,258831,[],[13,3,3]⟩,⟨1298150524748632235815653904413779,306209,[219133,262111],[3,5,11,0,13,0]⟩,⟨4836056799068360695071659,218877,[],[]⟩,⟨162269468549520107757831324890563,286592,[262111],[3,11,13,0,3]⟩,⟨604509532368806343584923,207458,[],[]⟩],[],[⟨19808113988162420154386261509,332179,[262111],[3,11,13,0,3,3,3]⟩,⟨309502072187817300352763869,290233,[262111],[3,13,0,3]⟩,⟨633866800710689104663737416789,274928,[219133,262111],[3,11,0,13,0,5]⟩,⟨9904178077138590808154770349,240919,[219133],[0]⟩,⟨79233668917111816260019442533,259010,[],[13,3,3]⟩,⟨1238027241338817188835297853,227157,[],[3]⟩],[],[⟨41539968881750647854242129608840919,1876324,[219133,262111,524287,1048447],[3,0,3,5,3,23,11,3,13,0,3,5,3,349,3,29,13,3,97,0,3,0,3,5,3]⟩,⟨154750658813297229792459599,303661,[219133,262111],[3,0,13,0,3]⟩,⟨166162419257619342492544904432563703,335315,[219133,262111],[3,5,11,0,13,0]⟩,⟨619012111523859856519338863,235301,[219133],[0]⟩,⟨1267736692143653191492648039759,265058,[262111],[3,11,13,0,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1713 : PLift (replay k1713 2 s1713 (.wnd 219132 [48991,109567,131071,149503,195967] [3,0,13,3,7,3,7,3,3,19,0,3,0,3,0,3,0,3,5] d1713 (k1713.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1713 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1713 U) : False := by
  apply replay_sound ha k1713 _ 2 w1713.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1712 : Node := ⟨[1531,6007,9343,524287,835453,1048447],[],10141212622210723241729374248839,104,3135487⟩
private def k1712 : List Node := []
private def d1712 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1712 : PLift (replay k1712 2 s1712 (.wnd 294294942 [3135487,16777183,49209343,100335583,106937983] [3,47,3,31,3,7,3,5,5,5,3,5,3,19,3,23,3,5,3,0,3,3,5,3,29,3,5,3,3,293,3,5,3,0,3,5,3,0,3,5,3,7,5,3,19,3,5,3,3,5,3,0,3,5,17,3,0,3,563,3,23,3,67,5,3,14639,3,3911,3,5,3] d1712 (k1712.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1712 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1712 U) : False := by
  apply replay_sound ha k1712 _ 2 w1712.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1711 : Node := ⟨[1531,6007,9343,438271,499711,524287,1048447],[],2658456202022952704995935299834258003,122,3135487⟩
private def k1711 : List Node := []
private def d1711 : Table := #[[],[],[⟨200867255543881539605448455928437987594058177737871098868767,314189044578,[],[31,3,223,3,3,7,3,5,3,17,3,5,3,1783,3,5,3,7,3,5,3,3,11,3,5,3,3,0,3,5,3,7,3,0]⟩,⟨24519928658113823603136567433834251524784731388853724063,103615016000,[],[3,31,3,5,3,17,5,3,1783,3,7,3,3,11,3,3,5,3,5,3,0,23,3,7]⟩,⟨93536104838092645836780360790536901161351743572961,30595563513,[],[3,5,5,3,3,3,5,23]⟩,⟨11417981548948122724930145851692369848711928929,25024192075,[],[3,5,3,3,3,5,23]⟩,⟨191561942828739657847860701630872236211599172277871437,17374953135,[],[3,5,5,3,3,23,7,3,547,3]⟩,⟨23384026226933977897803426356037373968748619999693,15778944725,[],[3,7,3,547,5,3]⟩,⟨6129982164877274658124519530448762286466974153917372631,312196869204,[25685917687,102743670751],[3,31,3,223,3,5,3,7,3,5,3,0,3,0,3,3,7,3,5,3,0,3,5,3,3,0,3,5,3,7,3,433,3,3823,7,3,5,3,37,13,5,3,61,3]⟩,⟨748288838573118445846901427991172563796689560937559,51865224052,[25685917687],[3,31,3,0,3,3,7,3,0,3,0,3,5,7,3,7,3,5,3,7,5,3]⟩],[],[],[⟨401734511402054925886792391327605455500949484812078477680297,23820085930,[],[3,5,3,5,3,3,23,5,3,7,3]⟩,⟨49039857354593351150668687572301254867157979888610792233,20919250898,[],[3,3,5,3,3,3,23,5,17,3,7,3]⟩,⟨187072209822538837655136002685288646345137679556951,13790051457,[],[3,7]⟩,⟨22835963115761668545394370387166564005578190039,12660734480,[],[7]⟩],[],[],[⟨1569275434810745789258749696735918538127308184582633539711,29299525761,[],[3,5,5,3,3,3,67,5,23]⟩,⟨191561942748224605931848559640837678678429360654919679,24631416175,[],[3,5,3,3,3,3,5,23]⟩,⟨730750819454666510556552655665423345655543510913,14814736606,[],[3]⟩,⟨89202980900848091967728292387242415484819457,13373058597,[],[]⟩,⟨11150372599692930959976943730788175801918369,1668829488072,[137422045183],[31,3,223,3,7,3,3,5,3,7,3,5,11,3,5,3,59,3,0,3,5,3,17,3,5,3,0,3,5,3,3,433,3,3823,3,7,13,3,41,3,5,3,983,79,3,7,3,1447,3,0,3,0,13,3,5,3,0,3]⟩,⟨748288838359256926008060675846832659543690236402687,293865108888,[137422045183],[3,31,3,223,3,5,3,17,3,5,3,11,3,5,3,0,3,5,3,3,0,3,5,3,3,5,3,0,3,3,433,3,3823,5,3,41,3,17,3,1447,3,3,13,3,5,3]⟩,⟨2854495386583645117651839060533261718701884289,38978354417,[],[3,31,5,3,3,11,3,0,3,0,7,3,5,3,13]⟩,⟨348449143910643677189342841988511151416321,30365493471,[],[3,3,3,3,3,7,3,5,17,3]⟩,⟨93536104794183349897927620916053064209555776331539,1345422955704,[51371835391,1205432090623],[31,3,223,3,7,3,3,7,3,5,3,13,3,5,3,7,3,5,3,7,3,5,3,11,3,0,3,5,3,17,3,3,433,3,3823,3,7,3,5,3,37,3,5,13,3,59,5,3,61,3,5,3,3,0,3,2099,3,11,5,5,3,7,3,5,367,3,0,3,0,3,5,3,23,3,5,3,0]⟩,⟨11417981543588101247395345603412839117680871571,423667937628,[51365515423,51371835391,137422045183,201536676127],[3,31,3,223,3,19,3,5,3,7,3,7,3,5,3,3,0,3,5,3,3,5,3,0,3,7,3,433,3,3823,7,3,5,3,37,3,13,3,3,7,3,0,3,5,3,61,3,5,547,3,0,3,2099,3,5,3,7,3,5,3,0,3,5,3,367,3,0,3,0,5,3,23,3,5]⟩,⟨6277101735866358863860151021403911391494343855922182491597,1046885690312,[51371835391,768451566097],[3,31,3,223,3,7,5,3,7,3,5,3,5,3,17,3,5,3,3,7,3,5,3,11,3,0,3,5,3,29,3,0,3,5,3,17,7,3,433,3,3823,3,7,3,5,3,37,3,5,0,13,3,59,5,3,61,3,5,3,3,0,3,2099,3,11,5,167,3,5,5,3,7,3,5,367,3,0,3,0,3,5,3,23,3,5,3]⟩,⟨766247770580712841016458333422711523262760275581817933,414837114952,[51365515423,51371835391,137422045183,201536676127],[3,31,3,223,3,5,3,17,3,5,3,7,3,5,3,3,0,3,5,3,3,0,3,5,3,3,5,3,0,3,7,3,433,3,3823,7,3,5,3,37,3,13,3,3,7,3,0,3,5,3,61,3,5,547,3,0,3,2099,3,167,3,5,3,7,3,5,3,0,3,5,3,367,3,0,3,0,5,3,23,3,5]⟩,⟨2923003276246302826379637163031636064185751564851,33205527879,[],[3,5,3,3,0,3,7,3,7,3,5,547,3,367,5]⟩,⟨356811923411453498726669620792093288178953139,27334517250,[],[3,3,3,3,3,7,7,3,3,5,547,3,5,3,367,5]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1711 : PLift (replay k1711 2 s1711 (.wnd 12597568032 [14024671,16777183,28049341,49209343,56098687,63963007,112197367,112197373,127926013,294294943,306151423,1795157887,2046816223,2147483647,3210739711,6298784017,8588877823] [3,31,3,7,3,233,3,0,3,7,7,9241,3,5,3,11,3,5,3,41,3,5,5,3,37,3,5,5,3,97,3,5,3,5,3,7,3,5,3,83,3,5,3,7,3,0,3,5,3,0,3,5,0,3,5,3,167,3,5,5,3,7,3,5,3,607,1181,3,167,3,281,3,587,3,5,3,19,3,5,3,17,3,5,0,3,0,3,13,3,0,3,37,3,29,3,5,3,7,3,5,3,0,0,3,5,3,7,3,5,3,59,3,7,3,0,3,9013,3,7,3,76831,3,0,3,0,3,7,3,13,3,23,3,19,3,5,3,0,3,5,3,1129,3,1511,5,5,3,0,3,5,3,53,3,5,3,821,0,20107,3,653,3,17,3,5519,3,53,3,257,3,23,3,67,3,11,3,0,3,1087,3,241,3,5,11,3,127,3,13,3,11,3,5,3,14639,3,5,3,7,3,5,3911,3,5,3,0,3,5,3,11,3] d1711 (k1711.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1711 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1711 U) : False := by
  apply replay_sound ha k1711 _ 2 w1711.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1710 : Node := ⟨[1531,6007,9343,417727,1048573,2096893],[],20282420506085951757738083622101,105,3135487⟩
private def k1710 : List Node := []
private def d1710 : Table := #[[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1710 : PLift (replay k1710 2 s1710 (.wnd 2147477502 [3135487,49209343,100335583,294294943,306151423] [3,47,3,31,3,7,3,233,3,5,3,5,3,5,3,11,3,5,3,7,3,5,23,3,5,3,0,3,5,3,461,5,3,7,3,5,3,13,3,5,3,3,7,3,5,3,13,3,5,3,5,3,7,3,5,3,11,3,5,3,5,3,19,3,5,3,0,3,5,3,5,3,0,3,5,3,53,3,17,3,5519,3,53,0,3,563,3,23,3,67,3,11,3,79,5,3,14639,3,5,3,7,3911,3,5,3,0,3,5] d1710 (k1710.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1710 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1710 U) : False := by
  apply replay_sound ha k1710 _ 2 w1710.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1709 : Node := ⟨[1531,6007,8191,9343,438271,499711,1048573],[],41538378161369376571682948436298361,116,3135487⟩
private def k1709 : List Node := []
private def d1709 : Table := #[[],[⟨365375409438074170327753283958739050940109251553,55492103234,[],[3,31,29,3,3,3,7,3,11,23,3,7,3,29]⟩,⟨383123885326938571650605331413876932078841359761087581,62428327678,[],[3,31,5,3,3,1783,3,7,3,11,3,7,23,3,7,3,5,3,29]⟩,⟨178405961722761640964712469083531480823817123,21220386205,[],[3,3,3,3,23,7,5]⟩,⟨6129982165791245081210817021986137637785140558820274303,47403088764,[],[3,31,5,3,29,3,3,7,3,11,67,23,3,7,3,29]⟩,⟨2854495387825062716862130788549905841394814849,18926324327,[],[3,29,3,23,7]⟩,⟨2993155355784056951091827124577365270431556270037373,21292081313,[],[3,5,3,3,3,23,7,5]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1709 : PLift (replay k1709 2 s1709 (.wnd 16374529662 [14024671,28049341,49209343,56098687,63963007,100323367,112197367,112197373,127926013,294294943,306151423,612228103,1795157887,2046816223,2147477503,2147483647,3210739711] [3,31,3,7,3,233,3,0,3,7,7,3,9241,3,5,3,5,3,11,3,5,5,3,67559,3,5,3,41,3,5,5,3,37,3,5,5,3,97,3,5,3,5,3,7,3,5,3,1997,83,3,5,3,7,3,5,7,3,5,3,36131,3,5,0,3,5,3,0,3,5,0,3,5,3,167,3,5,3,5,3,7,3,5,3,607,3,1181,3,167,3,281,3,587,3,13,0,3,0,3,13,3,0,3,37,3,3,5,3,13,3,5,3,0,3,5,7,3,0,3,9013,3,7,3,76831,3,0,3,0,3,7,3,13,3,23,3,7,19,3,5,3,0,3,5,3,1129,3,5,5,1531,3,11,3,7,3,19,3,33601,3,31643,3,173,3,5,3,0,3,5,3,97,3,0,3,5,3,53,3,5,3,7,23,20107,3,653,3,17,3,5519,3,53,3,257,3,23,3,5,3,4603,3,5,3,3,23,3,67,3,11,3,0,3,547,5,3,11,11,3,127,3,13,3,11,3,5,3,14639,3,5,3,7,3,5,3,59,3,0,3,19,3,23,3,26981,3,3911,3,5,3,0,3,5,3,11,3] d1709 (k1709.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1709 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1709 U) : False := by
  apply replay_sound ha k1709 _ 2 w1709.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1708 : Node := ⟨[107,6007,8191,9343,195967,499711],[],1237940186735243497565811133,91,3135487⟩
private def k1708 : List Node := []
private def d1708 : Table := #[[],[],[⟨11417981564187290907055466321015425864229686697,8105184162,[],[3,0,5,7,3,607,3,5,1129,23,3]⟩,⟨5316911996111368249713831846941848151,5738395173,[],[3,5,7,3,1129,23]⟩,⟨356811924055178175905548869435247744595243273,6497174708,[],[3,0,7,3,607,3,5,1129,23]⟩,⟨166153499959656817775781120737562359,4780979658,[],[3,7,3,3,23]⟩,⟨2923003275518730572822844432215103937981094553491,218306464604,[16374529663],[3,7,3,31,3,223,0,3,5,3,17,3,3,5,3,7,3,5,5,3,0,3,5,3,607,3,5,3,137,3,3,13,3,53,3,23,5,3,7,3,5,3]⟩,⟨1361129468716615830333652097056040556653,18449524716,[16374529663],[3,7,3,3,5,5,3,0,607,3,3,13,3,3,5,3]⟩,⟨89202981111642586557188190924024273088410131,4494983862,[],[3,0,5,3,3,23]⟩,⟨41538375035478249933880959105633773,3478101324,[],[3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1708 : PLift (replay k1708 2 s1708 (.wnd 3210331392 [14022991,28049407,49209343,56098813,63963007,112183927,127926013,306151423,612228103,1795162111,2046816223,2147483647] [3,31,3,7,3,233,3,0,5,3,5,3,41,5,3,97,3,17,3,5,3,0,3,5,3,0,5,3,7,3,5,5,3,7,3,5,3,0,3,5,3,53,3,47,3,0,3,19,3,14669,7,3,0,3,9013,3,7,3,3,5,3,11,3,5,3,17,3,19,3,5,3,0,3,5,3,1531,3,11,3,7,3,19,3,5,3,0,3,5,5,3,0,3,5,3,53,3,5,21871,17,3,5519,3,53,23,3,5,3,4603,3,3,0,3,7,3,43,3,0,3,3,103,3,7,3,3,5,3,7,3,5,3,5,3,881,3,5,3,29,3,0,3,53,3,7,3,11,3,79,3,5,3,7,3,5,3,311] d1708 (k1708.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1708 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1708 U) : False := by
  apply replay_sound ha k1708 _ 2 w1708.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1707 : Node := ⟨[61,1531,6007,9343,438271,1048573,2096893],[],1298075058052246002608769091956353,111,3135487⟩
private def k1707 : List Node := []
private def d1707 : Table := #[[],[],[⟨383123886250681023453172620291226092566980477739109071,26672485848,[2147477503,2147483647],[233,3,0,3,7,3,5,3,41,3,5,3,11,3,5,3,17,3,3,5,3,607,3,5,281,3,587,3,13,3,47,3,71,3,3,5,3,0,3,5,5,3,0,3,5,3]⟩,⟨11692013168399066373514755119661571466395890648911,3017213998,[2147477503,2147483647],[233,3,0,11,3,3,5,281,3,3,47,3,5,3,5,3,0,3,5,3]⟩,⟨11972621564659559412577668080914780026788342050145519,1421131384,[],[233,3,5,3,3,281,3,3,3,5,5,3]⟩,⟨365375415154004571103081735079790204961038119279,1129778810,[],[233,3,3,281,3,3,3,5,5,3,3]⟩,⟨46768053471224781600583611329446018778382221639879,781903124,[],[233,5,3,5]⟩,⟨1427247730224181040289506283467492337758708039,684746195,[],[233,3,5,3]⟩,⟨1461501685541909661166458819863843409185885101031,545664407,[],[233,3,5]⟩,⟨1532495585979503503783251656185660147513393656654184877,611454454,[],[233,3,5]⟩,⟨46768053924108336533346507501755504687684031878957,550385271,[],[233,3,5]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1707 : PLift (replay k1707 2 s1707 (.wnd 511705020 [3135487,7995391,11725663,14024671,15990781,28049341,31981567,49209343,53469061,56098687,100335583,112197367,112197373,255852511,294294943,306151423,511703623] [3,47,3,31,3,7,3,5,3,83,3,5,3,0,3,5,139,3,17,5,3,7,13,3,5,1181,3,167,3,467,3,43,3,7,0,3,0,3,13,5,3,17,3,5,0,3,619,3,0,23,3,5,3,0,3,5,5,3,7,3,5,3,13,3,7,3,5,3,13,3,7,3,0,3,0,3,7,3,5,3,19,3,5,3,0,3,5,3,0,3,5,3,17,3,5519,0,3,563,3,23,3,67,3,5,3,14639,3,5,3911,3,5,3,0,3,0,3,0,3,11,3,7,5,3,5,3,0,0,3,13,3,17,3,5,3,7,3,5,3,0,3,5,3,17,3,3,7,3,1303,3,79,3] d1707 (k1707.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1707 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1707 U) : False := by
  apply replay_sound ha k1707 _ 2 w1707.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1706 : Node := ⟨[61,1531,6007,9343,438271,1048447,1048573],[],649037838549560308846067075503787,110,3135487⟩
private def k1706 : List Node := []
private def d1706 : Table := #[[⟨11150378718603390411703296176475685251236879,32798780,[28049341],[467,0]⟩,⟨5575189707951918062489807653530375131556869,29443668,[28049341],[0]⟩,⟨348449359801811145454151139699474950303279,29027400,[],[3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1706 : PLift (replay k1706 2 s1706 (.wnd 28049340 [3135487,7995391,11725663,14024671,15990781] [3,47,3,5,0,23,3,5,3,7,3,3,5,3,7,3,0,5,3,19,3,5,3,0,3,563,3,3911,3,0,3,17,3,5,3,0,3,3,7,3] d1706 (k1706.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1706 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1706 U) : False := by
  apply replay_sound ha k1706 _ 2 w1706.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1705 : Node := ⟨[61,1531,6007,9343,262111,438271],[],154742679195663168800830247,88,3135487⟩
private def k1705 : List Node := []
private def d1705 : Table := #[[⟨2658457449597894640999366011606836699,29173184,[28049341],[0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1705 : PLift (replay k1705 2 s1705 (.wnd 28049340 [3135487,7995391,11725663,14024671,15990781] [3,47,3,5,0,23,3,5,7,3,0,3,137,3,5,3,19,3,5,3,0,3,563,3,3911,3,0,3,17,3,5,3,0,3,3,7,3] d1705 (k1705.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1705 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1705 U) : False := by
  apply replay_sound ha k1705 _ 2 w1705.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1704 : Node := ⟨[61,107,6007,8191,9343,195967,524287],[],79228179382992363714437888521,97,3135487⟩
private def k1704 : List Node := []
private def d1704 : Table := #[[],[⟨23384026200123458227895163302201913957238063442951,132252701822,[],[3,7,3,3,17,3,5,41,3]⟩,⟨730750818776171670399415817132613636409131036881,105599627779,[],[3,3,17,3,5,41]⟩,⟨3291009115374202221136989520191834750817926054219160775234139971,89944068656,[],[3,17,3,3,3,11]⟩,⟨1645504557715745887041143129748883984982752337135455556272646081,83413859415,[],[3,17,3,3,3,11]⟩,⟨401734511073576621276570211271806980758970296497601968983041,910028603931,[821844836863],[3,223,3,7,7,3,47,3,17,3,5,3,3,191,3,137,3,5,3,3,5,3,17,5,3,17,3,41,3,5,3,79,3,3,11,3,11,3,23,3,5,5,3,3,5,3,0,3,11,3,5]⟩,⟨12554203471432614157239615358089710803435730149455947565671,380861688173,[130996485247],[3,223,3,17,3,5,3,191,3,0,3,137,3,3,5,3,5,3,41,3,5,79,3,11,11,3,23,5,3,5,3,11,3]⟩,⟨98079714644886869835340513984607965575897090870119457791,59906205905,[],[]⟩],[],[⟨2787593150602975034109888758229672317161913,49610939969,[],[]⟩,⟨47890485660832211242377741147005277340101237461227583,98257223463,[],[3,3,3,3,11]⟩,⟨383123885304053941774927088353931532442177607816632723,78740510803,[],[3,7,17,3,41,5]⟩,⟨11972621416117271715647520453997187617179602066328613,69462092792,[],[3,17,3,3,5]⟩,⟨47890485664871444515942922179212466109683851482877973,67280724270,[],[7,5]⟩,⟨1496577677072930895522626779312663412333550561781363,60388309949,[],[]⟩],[],[],[],[⟨5575186300763389544937911343826950219230537,69028281461,[],[3,3]⟩,⟨11692013101917962486691552833046562917483684965327,64345160761,[],[]⟩,⟨6129982165146751105734854448790912345537286092293284437,72837427830,[],[3,17,3,3,11,3]⟩,⟨2993155353664372559430708981021669083569456187028857,116611695646,[],[3,7,3,3,137,3,41]⟩,⟨93536104804867783381800573614982710053336294312367,95384193729,[],[3,3,3,41]⟩,⟨374144419222614552693734078106537066715027399348607,90834618486,[],[3,7,3,41]⟩,⟨11692013101063722384141955805469100874919835374617,77414559923,[],[3,3,3]⟩],[],[⟨46768052396534449710302384240512616036746820398199,384614327358,[],[3,223,3,7,3,47,7,3,17,3,5,3,5,5,3,41,3,5,3,11]⟩,⟨1461501637436328754998790910246317669185060748769,221805459743,[130996485247],[3,223,7,3,17,3,3,0,3,5,3,41,3,3]⟩,⟨205688069701429045841150828720465022429641866515367463780540309,102055118814,[],[3,7,17,137,3,41]⟩,⟨102844034852504821450033610349834974244512202100871477721188999,92887320114,[],[3,7,17,3,41]⟩,⟨6427752178365930190647827152872922653414323914646564278248179,86994156642,[],[3,17,3,3,41]⟩,⟨3213876089238911924371190547070328244716494609740009251583569,80243101841,[],[3,17,3,3,41]⟩,⟨25711008713679734882885746819384536584340132420938973539421059,83599586916,[],[3,7,17,3,41]⟩,⟨12855504357063654757633861468177982881792554369860532804677249,77346177945,[],[3,7,17,3]⟩,⟨803469022327025778605117835209998504394545429544657262101429,73216197452,[],[3,17,3,3]⟩,⟨401734511170506242933740837677534891352939366231831203769319,68374733953,[],[3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1704 : PLift (replay k1704 2 s1704 (.wnd 65490255870 [7995391,11725663,14022991,15990781,16777183,28049407,31981567,49209343,56098813,112183927,255852511,306151423,511705021,612228103,1023408223,1023410041,1795162111,1950875281,2046820351,2147483647,3210331393,3589885951,4093140991,6001840147,6002807113,6120441343,6298784017,7180648063,8187265783,12597568033,13686439093,15607003231,16374560767,24014159383,25682651143,28722593791,31214004511,32749121311,54752437567,54752442463,57445187581,62445323263] [47,3,31,3,7,3,233,3,0,3,7,3,31,7,0,5,5,2389,11,3,5,3,5,3,5,3,5,3,7,0,3,5,5,3,151,5,3,31,11,3,5,1249,3,251,3,19709,3,7,3,5,3,0,3,9241,3,5,3,241,3,10289,3,67,3,757879,3,17,11,3,7,3,47,41,3,31,3,0,5,3,0,3,5,5,3,67559,3,5,3,0,3,3833,3,7,3,5,3,41,3,5,3,7,0,3,13,3,14303,3,2953,17,3,5,3,7,3,5,3,17,5,3,7,3,5,3,0,3,5,3,5,3,7,3,5,3,607,3,5,3,13,3,5,3,7,3,5,3,11,3,0,3,5,3,53,3,5,3,7,3,5,5,3,19,3,5,3,17,3,5,3,33773,467,3,43,3,7,3,47,3,71,3,7,47,3,0,3,19,3,14669,3,13,3,53,3,5,3,17,3,5,3,1877,3,5,3,17,3,0,3,619,3,0,3,11,3,101,3,0,3,3,0,3,5,3,7,3,5,3,59,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,19,3,5,3,0,3,5,3,1129,3,5,3,1511,3,59,23,3,26737,3,12011,3,1531,3,11,3,7,3,19,3,33601,3,7,3,1447,3,5,0,3,5,3,7,5,3,0,3,5,3,97,3,5,3,5,3,0,3,5,3,53,3,5,3,7,3,5,0,3,7,3,21871,3,13,3,7,17,3,5519,3,53,3,257,3,17,3,23,3,5,3,4603,3,5,3,7,3,37,3,0,3,7,3,43,3,0,3,7,3,0,3,3,3,5,3,7,3,3,7,3,3,5,3,7,3,5,3,19819,3,487,3,5,3,3,401,3,7,3,3,0,3,2243,3,3,37,3,5,3,3,29,3,11,3,0,3,5,3,6871,3,5,3,7,3,5,3,5,3,7,3,5,3,983,3,5,3,3,5,3,881,3,5,3,29,3,5,3,19,3,3,0,3,53,3,7,3,11,3,0,3,7,3,43,3,20183,3,79,3,5,3,7,3,5,3,311,3,5,3,16421,3,683,3,3,5,3,0,3,0,3,11,3,29,3,0,3,103,3,353,17,5,7,3,0,3,5,5,3,48259,3,5,3,0,3,1901,3,5,3,13,11,3,5,3,0,5,3,7,3,5,0,3,3691,3,0,3,13,3,7,3,97,3,5,3,19,3,5,3,7,3,106121,3,0,3,7,31,3,5,3,0,3,5,3,47,3,107,3,5,3,139,3,5,3,0,3,5,3,3,5,3,7,3,5,3,17,3,5,3,401,3,3,29,3,5821,3,491,3,2797,3,0,3,19,3,5,3,221831,3,0,3,5,3,17,3,5,3,509,3,5,3,17,7,3,119173,3,0,3,5,3,157,3,13,3,409,3,23,3,11,3,17,3,173,3,3,5,3,11,3,5,3,859,3,3,1279,3,5,3,7,3,5,3,0,3,241,3,227,3,1231,3,23,3,113,3,5,3,199,3,5,3,11,3,5] d1704 (k1704.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1704 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1704 U) : False := by
  apply replay_sound ha k1704 _ 2 w1704.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1703 : Node := ⟨[61,107,1531,6007,9343,262111,1048573],[],39614102924193137125642007527,96,3135487⟩
private def k1703 : List Node := []
private def d1703 : Table := #[[⟨803469022584704306461749840692915471841959142051686086617083,35301091361,[],[3,31,5,3,29,3,3,3,3,7,107,3,131,3,3]⟩,⟨374144419542909006590330436491987625292477555267589,17438210457,[],[3,29,3,3]⟩,⟨392318858866625877169674087014122473466367495379793338353,19375764388,[],[3,5,3,3,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1703 : PLift (replay k1703 2 s1703 (.wnd 15607003230 [3135487,7995391,11725663,15990781,28049407,31981567,49209343,56098813,100335583,255852511,294294943,306151423,448734031,511703623,511705021,1023410041,1795162111,1950875281,2046820351,2147477503,2147483647,2558166271,3210739711,7180648063] [3,47,3,31,3,7,3,233,3,0,3,7,5,7,3,127,3,9241,3,5,3,241,3,67,3,757879,11,3,7,41,3,31,0,3,3833,3,5,3,19,3,7,3,13,3,17,5,3,41,3,5,5,3,37,3,5,0,3,13,3,14303,5,3,11,3,5,3,17,5,3,7,3,5,3,0,3,5,3,7,3,5,3,607,3,13,3,5,3,7,3,5,3,0,3,5,3,53,3,5,3,7,467,3,43,3,7,3,47,3,71,5,3,17,3,5,3,1877,3,5,3,0,3,619,3,0,3,11,3,101,3,23,3,5,3,0,3,5,3,461,3,5,3,3,7,3,5,3,13,3,5,3,0,3,5,3,137,3,761,3,41,3,5197,3,71,3,13,5,3,19,3,5,3,0,3,5,3,1129,3,5,3,3,5,3,0,3,5,3,53,3,5,3,7,23,23,3,5,17,3,5519,3,53,3,257,3,0,3,563,3,23,3,67,3,11,3,0,3,547,7,5,3,11,11,3,7,3,13,5,3,14639,3,5,3,7,3,5,3,3911,3,5,3,0,3,5,3,11,3,3,37,3,0,3,7,3,43,3,0,3,7,3,3,3,3,5,3,5,3,401,3,3,37,3,3,29,3,11,3,5,3,89,3,3,7,3,5,3,140827,3,3,97,3,0,3,239,3,241,3,23,3,5,3,881,3,5,3,29,3,5,3,3,79,3,5,3,7,3,5,3,311,3,5,3,3,11,3,53,3,13,3,29,3,1019,3,11,3,13,3,3,5,3,3,0,3,0,3,11,3,29,3,0,3,103,5,5,3,5,3,1901,3,11,3,5,0,3,3691,3,5,3,19,3,7,3,106121,3,7,3,5,3,4297,3,5,3,0,3,5,3,79,79,3,7,3,353,3,13,3,7,17,3,5,3,7,3,5,3,17,3,5,3,3,0,3,5,3,17,3,5,3,509,3,5,7,3,3,7,3,1303,3,79,3,7,3,3877,3,2357,5,3,17,3,7,3,5,3,3,157,3,13,3,409,3,23,3,11,3,17,3,3,3,7,3,3,1279,3,5,3,7,3,3,5,3,199,3,5,3,11,3,13,3,17,3,7,3,0,3,593] d1703 (k1703.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1703 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1703 U) : False := by
  apply replay_sound ha k1703 _ 2 w1703.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1702 : Node := ⟨[61,107,1531,6007,8191,9343],[],1180600148339363726419,71,48991⟩
private def k1702 : List Node := [s1703,s1704,s1705,s1706,s1707,s1708,s1709,s1710,s1711,s1712]
private def d1702 : Table := #[[],[⟨38685711398179754909099243,6359009,[3135487],[3,5,3,5,3,0,3]⟩,⟨151116276349098581787641,3854325,[3135487],[3,0]⟩,⟨20769208887783555684380522850408659,69702992,[3135487,14024671,16777183,49209343,56098687,63963007],[3,47,3,31,3,5,3,0,3,5,317,3,7,3,0,7,3,0,3,0,5,3,19,3,7,3,1531,3,11,3,5,3,0,0,3,563,3,23,5,3,59,3,3911,3]⟩,⟨316913579067723673889302036501,6140345,[3135487],[3,5,3,5,0,3,23,3,3,3,17,3,3,3]⟩,⟨1237945439344651640702350087,4126441,[3135487],[0,3,23,7,3,53,3]⟩],[],[⟨9671444038084273680680723,3612488,[3135487],[5,0]⟩,⟨40564853073856927851457210235087,19164563,[],[3,47,3,3,7,3,5,3,317,3,7,5,3,19,7,3,1531,3,5]⟩,⟨1237945323078275912070301873,3748658,[3135487],[0,3]⟩,⟨158456940650464623647948685319,4633080,[3135487],[3,5,5,0,3,23,3,17,3]⟩,⟨618973309972399990033038253,3386142,[3135487],[0,3]⟩,⟨604465776941976555999473,2951562,[],[]⟩],[],[⟨38685652904378687307540709,92810616,[7995391,11725663,28049407,31981567,49209343],[3,47,3,31,3,5,3,7,3,5,7,3,5,3,5,3,19,3,5,3,5,3,0,3,37,3,0,3,3,5,23,3,5,3,881,3,79,3,5,3,3,0,3,0,3,107,3,17,3,5,3,7,3,0,3,5,3,157,3,13,3,3]⟩,⟨151116047857361261512183,7546241,[],[3,7,5,7,3,3,37,23,7,3,3,3,17,53,3,3,157]⟩,⟨2417854091114102151770099,55222760,[3135487,49209343],[3,47,3,31,5,3,7,3,5,3,137,3,761,5,3,19,3,3,5,3,0,0,3,563,3,23,5,3911,3]⟩,⟨309485445213129493039380049,45492524,[3135487,28049407],[3,47,3,31,317,3,7,3,3,137,3,761,5,3,19,3,3,5,3,0,3,563,3,5,3911,3,3,37,3,0,23,3,5,3,3,79,3,5,3,11,3,53]⟩,⟨151116011834683505288849,7439354,[],[3,5,3,5,3,3,17,3]⟩,⟨20282415571817469162026914814741,217499760,[16777183,49209343,106937983],[3,47,3,31,3,7,5,3,7,3,5,3,293,3,5,3,0,3,5,3,0,3,5,3,5,3,19,3,5,3,3,5,3,0,3,5,17,3,563,3,23,3,67,5,3,0,3911,3,5,3]⟩,⟨79228299178239848149696936967,9275692,[3135487],[3,47,3,293,5,3,5,7,3,3,0,3]⟩,⟨10141215089346141106172427758279,63089824,[3135487,49209343],[3,47,3,31,3,7,3,5,3,5,3,29,5,3,7,3,5,5,3,19,3,3,5,3,0,0,3,563,3,23,5,3,3911,3]⟩,⟨1298076041256157007947292645877229,51166284,[3135487,28049407,49209343],[3,47,3,31,3,7,3,5,3,5,3,29,317,3,7,3,5,3,19,3,3,5,3,0,0,3,563,3,23,5,3911,3,3,37,3,0,23,3,5,3,3,79,3,5,3,11,3,53]⟩,⟨633826493125379183254035402029,8500528,[7995391],[3,47,3,7,3,5,5,5,3,3,0,17,3]⟩],[],[⟨10141219924482401691831876891719,42918264,[3135487,16777183],[3,47,3,31,5,3,7,3,5,3,0,3,5,3,7,3,5,3,19,3,3,5,3,0,3,563,3,5,3911,3]⟩,⟨39614197005491149170603795053,5475908,[3135487],[3,5,5,5,7,0]⟩,⟨1237944385419275532183995861,4557411,[3135487],[3,5,7,0,3]⟩,⟨4835727173951787661134407,3237919,[3135487],[0]⟩,⟨1298076660153841435208853860482669,38217448,[3135487,16777183,28049407],[3,47,3,31,5,3,7,3,5,3,0,3,317,3,7,3,5,3,19,3,5,3,0,3,563,3,5,3911,3,3,37,3,0,23,3,5,3,3,79,3,3,11,3]⟩,⟨5070619208190458547859009482703,5430455,[3135487],[3,5,317,5,7,0,3,23,7,3,3]⟩,⟨4951773735433640111066436923,5105565,[],[3,3,317,5]⟩,⟨633826795321657718941992535469,6782491,[],[3,5,5,5,5,3,3,17,3]⟩,⟨2475889461445909913311676303,4221973,[],[3,5,7,3,53]⟩],[],[⟨158456447240203347200812086293,331922896,[3135487,49209343,100323367,106937983,294294943,306151423],[3,47,3,31,3,7,3,3,7,3,5,3,13,3,3,293,3,5,3,0,3,5,3,19,3,5,3,0,7,3,1531,3,11,3,7,5,3,3,5,3,0,3,5,17,3,23,3,0,3,563,3,23,3,67,5,3,0,3,59,3,0,3,3911,3,5,3,0]⟩,⟨10141220111184452384642569765511,42394864,[3135487,14024671],[3,47,3,31,5,3,7,3,317,3,7,3,7,3,0,3,5,3,19,3,3,5,3,0,3,563,3,5,3911,3]⟩,⟨39614197734797078097264518957,5441621,[3135487],[3,317,7,5,7,0]⟩,⟨324519228761024101940425672618553,8652532,[3135487,7995391],[3,47,3,5,5,3,7,3,5,3,0,3,3,0,17,3,3]⟩,⟨5192298716671818039183967735930319,44709719,[16777183],[3,47,3,31,5,3,7,3,5,3,1061,3,5,3,0,3,317,3,7,3,5,3,19,3,3,5,3]⟩,⟨20282445879813067027719525853253,8945797,[],[3,47,5,5,3,317,3,5,7,3,3]⟩],[],[],[],[⟨75557977092248759861689,42655620,[3135487,7995391,11725663,28049407,31981567],[3,47,3,31,41,3,1447,3,5,3,19,3,3,5,3,0,3,563,3,5,3911,3,3,37,3,0,23,3,5,3,3,79,3,5,3,11,3,53,3,0,3,0,17,3,5,3,3,0,3,3,7,3,3,157,3,13,3,13]⟩,⟨5070612473746159460364142730669,8054319,[3135487],[3,3,317,3,7,3,5,3,0,3]⟩,⟨649038147998315710942150637976107,44903992,[3135487,7995391,11725663,14024671,16777183,31981567],[3,47,3,31,5,3,7,3,5,3,0,3,7,3,0,3,5,3,19,3,3,5,3,0,3,563,3,5,3911,3,3,0,3,0,17,3,5,3,3,0,3,3,7,3]⟩,⟨2535308892849660897493174842809,5932558,[3135487],[3,5,7,5,7,0,3,17,53,3]⟩,⟨2596150596429296872910689015048901,19167194,[16777183],[3,47,3,3,5,3,5,3,5,3,0,317,3,7,5,3,19,3,5]⟩],[],[⟨5070612380395089595223054219501,8129662,[3135487],[3,3,5,5,3,5,3,0,3]⟩,⟨618972487895034784269733319,4012379,[3135487],[7,0,3]⟩,⟨649038639600740043111602358089551,7624369,[3135487],[3,3,5,317,5,3,0,3,3,37,23,3,3]⟩,⟨9903542747906810657490969137,6180439,[],[3,5,5,317,5,3]⟩,⟨38685769206203981841471419,3787988,[],[]⟩,⟨316913548795578062615295700751,5641928,[],[3,3,5,5,5,3,17]⟩],[],[⟨19342835676706976260366711,13716578,[7995391,11725663],[3,47,3,5,7,3,5,3,3,5,3,37,23,3,3,79,3,0,17,3,3,0,3,157,3]⟩,⟨19807070351626875080887521613,47979892,[3135487,7995391,11725663,16777183,28049407,31981567],[3,47,3,31,5,3,0,3,3,137,3,761,5,3,19,3,3,5,3,0,3,563,3,5,3911,3,3,37,3,0,23,3,5,3,3,79,3,5,3,11,3,53,3,0,3,0,79,17,3,5,3,3,0,3,5,3,7,3,1303,3,157,3,13,3,13]⟩,⟨79228318452753684068587497287,8129188,[3135487],[3,3,5,3,5,7,3,0,3]⟩,⟨2596150844418217455785196884622151,77395944,[3135487,28049407,49209343,63963007],[3,47,3,31,3,5,3,7,3,5,3,7,3,5,3,317,3,7,3,0,5,3,19,3,5,3,5,3,0,0,3,563,3,23,5,3,3911,3,5,3,37,3,0,3,23,3,5,3,881,3,79,3,5,3,11,3,53]⟩,⟨10141228744923856000442820726637,7623999,[3135487],[3,3,317,5,7,3,0,3,3,37,23,7,3,3,3]⟩,⟨1267652381712338088345051353351,11385137,[7995391],[3,47,5,3,3,7,5,3,5,3,3,3,0,17,3,3]⟩,⟨4951774200498433292320741037,5641700,[],[3,3,5,5,7,3,17,53]⟩],[],[⟨19342878851625925670161337,4119402,[3135487],[5,0]⟩,⟨75558228614272620092819,2899012,[],[]⟩,⟨5070612949972147843198688551211,8652056,[3135487,7995391],[3,47,3,7,7,3,5,7,3,3,0,3,3,0,17,53,3,3,3]⟩,⟨2475889465414632510836343187,4220188,[3135487],[3,5,317,0,3,23]⟩,⟨9671457061095275198238769,3063972,[],[]⟩,⟨79228508108977274124059193901,4126549,[3135487],[0,3,23,3,3]⟩,⟨1208930977349538933717587,3281487,[],[]⟩,⟨4722393386534302611569,2457418,[],[]⟩],[],[⟨37779060613036133035699,4694872,[3135487],[3,3,0,3,23,3,17,3]⟩,⟨19342864923621457792639097,5226815,[3135487],[3,3,3,5,0]⟩,⟨158456865101279694633067615879,5281186,[3135487],[3,3,3,5,0,3,23,3,3,3,17,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1702 : PLift (replay k1702 2 s1702 (.wnd 3135486 [195967,262111,417727,438271,499711,524221,524287,655267,835453,1048447,1048573,2096893] [3,0,3,7,5,0,5,7,3,0,3,17,3,53,3,113,3,0,3,0,3,13,31,3,5,3,3,5,3,331,3,0,3,0,3,19,3,5,3,7,0,3,11,3,3,0,3,7,3,3,3,5,3,0,3,373,3,0,3,991,5,3,181,3,11,3,5,7,3,29,3,53,3,0,3,11] d1702 (k1702.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1702 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1702 U) : False := by
  apply replay_sound ha k1702 _ 2 w1702.down r
  intro n hn
  simp only [k1702,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1703 ha
  · exact x1704 ha
  · exact x1705 ha
  · exact x1706 ha
  · exact x1707 ha
  · exact x1708 ha
  · exact x1709 ha
  · exact x1710 ha
  · exact x1711 ha
  · exact x1712 ha
def s1701 : Node := ⟨[61,73,107,1531,6007,16381],[],18447725558003976319,65,48991⟩
private def k1701 : List Node := []
private def d1701 : Table := #[[],[⟨44601518847144383359166420672167204685512337,31354229,[16777183,25083391],[47,3,7,3,3,0,7,3,3217,3,7,3,0,7,3,5,3]⟩,⟨1393797796283087447441832424257189791821937,22823424,[16777183],[47,3,3,0,7,3,3,7,3,71,3,7,3,5]⟩,⟨10889054093330567601214105600288793962073,11866977,[7995391,11725663],[47,7,7,3,7,0,0]⟩,⟨340283021546993703091367733543076380473,10396258,[7995391],[47,7,3,3,7,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1701 : PLift (replay k1701 2 s1701 (.wnd 7995390 [48991,109567,131071,149503,195967,219133,417727,438271,499711,499903,524287,569983,655267,835453,1048573,3135487,4194271] [3,0,3,0,3,7,3,23,5,3,5,3,293,7,3,5,5,3,7,0,3,5,5,3,269,53,3,317,3,113,3,7,3,0,3,5,3,5,3,13,3,5,31,3,5,3,7,5,3,23,3,5,11,3,13,3,0,0,3,5,3,23,3,13,3,349,3,29,3,11,3,7,3,19,3,233,3,3,19,3,5,3,7,3,0,3,0,3,11,3,0,3,3,0,3,0,3,7,3,37,3,7,3,5,3,3,0,3,373,3,3,0,3,5,3,41,3,5,5,3,19,3,11,3,5,3,7,3,5,3,3,5,3,0,3,5,3,3,11,3,0,3,991,3,7,37,3,17,11,3,5,3,7,3,29,3,53,3,3,17,3,0,3,11,3,157,3,5,3,0,3,5,3,3,7,3,5] d1701 (k1701.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1701 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1701 U) : False := by
  apply replay_sound ha k1701 _ 2 w1701.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1700 : Node := ⟨[61,73,107,1531,6007],[],1126166019046699,51,6121⟩
private def k1700 : List Node := [s1701,s1702,s1713,s1714,s1715,s1716]
private def d1700 : Table := #[[],[⟨9224425862011511509,560216,[48991,109567,131071,149503,195967,262111,417727,438271,499711,499903,524287],[3,0,3,0,7,3,0,3,3,19,3,0,3,0,3,3,0,3,0,3,3,0,3,5,3,3,5,3,0,3,11,3,0,7,3,3,17,3,0,3,5,3]⟩,⟨73794154785613695439,575680,[48991,109567,131071,195967,438271,524287],[3,0,3,0,7,3,13,3,41,3,5,3,19,3,0,3,0,3,3,0,3,0,3]⟩,⟨144133823506209709,433132,[48991,109567,131071,195967,417727],[3,0,3,41,3,5,3,19,3,0,3,0,3,3,0,3,3,3,11,3,7,3,3,17,3,0]⟩,⟨576578540013892729,68532,[48991],[3,7,0,3,3]⟩,⟨1126166019046699,59248,[48991],[0,3,3]⟩],[⟨576513211318617569,527516,[48991,131071,195967,524287],[3,0,3,0,7,3,5,3,41,3,5,3,19,3,0,3,0,3]⟩,⟨4504491536579159,60606,[48991],[7,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1700 : PLift (replay k1700 2 s1700 (.wnd 48990 [8191,9343,16381,26107,31231] [0,3,7,181,5,3,0,3,41,3,5,3,37,3,41,3,7,0,3,5,3,157,37,3,0,3,0,5,3,7] d1700 (k1700.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1700 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1700 U) : False := by
  apply replay_sound ha k1700 _ 2 w1700.down r
  intro n hn
  simp only [k1700,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1701 ha
  · exact x1702 ha
  · exact x1713 ha
  · exact x1714 ha
  · exact x1715 ha
  · exact x1716 ha
def s1699 : Node := ⟨[61,73,107,751,3061],[],281496411427117,49,6121⟩
private def k1699 : List Node := []
private def d1699 : Table := #[[],[],[⟨147578411739461693087,1853360,[149503,524287],[3,0,3,11,3,13,5,3,37,3,3,13,3,661,3,29,3,7,0,3,5,3,5,3,631,3,17,3,5]⟩,⟨1125942517715297,317087,[149503],[3,5,3,3,0,3,3]⟩,⟨19343342598445163540995757,37409280,[149503,219133,524287,4194271,6152191,18238903,18390487,28601983],[3,0,3,7,3,47,3,31,11,3,13,3,0,3,71,3,0,3,5,3,23,3,5,3,13,3,97,3,7,3,11,3,3,13,3,661,3,7,3,83,3,29,3,7,3,0,3,89,7,3,0,3,0,3,5,3,41,3,5,3,5,1291,3,5,3,0,3,5,3,631,3,5,3,0,3,17,3,5,3,349,3,5]⟩,⟨147579118175989834067,1599908,[149503,219133,524287],[3,0,3,0,3,5,13,3,97,3,13,3,661,3,29,3,7,0,3,5,3,5,3,3,17,3]⟩,⟨18890155412064147954097,1753456,[149503,321427,438271,499903,524287],[3,0,3,11,3,13,13,3,97,3,13,3,661,3,29,3,7,3,0,3,7,3,19,3,0,3,7,0,3,5,3,5,3,3,17,3,3,0,3]⟩,⟨144121547955414607,317256,[149503],[3,13,3,3,3,3,0,3,3,3]⟩,⟨75561526695565948732337,288800,[149503,219133],[3,11,0,23,3,0]⟩,⟨576493096837332047,213884,[149503],[23,3,0]⟩,⟨73791226887891030277,243045,[149503],[23,3,3,0]⟩,⟨562986678120187,183961,[149503],[23,0]⟩,⟨37781175706994812077767,269405,[149503,219133],[3,11,0,3,3,0,3,3,3]⟩,⟨288249694493784377,208896,[149503],[3,3,0,3]⟩,⟨36896016142163652307,233521,[149503],[3,3,3,3,0,3,3,3]⟩,⟨281496411427117,183860,[149503],[3,0,3]⟩],[],[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1699 : PLift (replay k1699 2 s1699 (.wnd 149502 [26107,31231,91621,109567,131071] [3,7,3,0,7,3,7,3,47,3,7,7,3,97,3,7,3,0,3,5,3,5,3,157,3,5,3,0,3,11,0,0,3,17,3,7,3,5] d1699 (k1699.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1699 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1699 U) : False := by
  apply replay_sound ha k1699 _ 2 w1699.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1698 : Node := ⟨[61,73,107,751,1531],[],140794186832707,48,6121⟩
private def k1698 : List Node := []
private def d1698 : Table := #[[],[⟨4835994428544998304088207,1063044,[131071,321427,438271,524287],[0,3,0,3,3,349,3,13,3,97,3,19,3,3,5,3,3,29,3,3,0,3,3,0,3]⟩,⟨151127910638737572279787,198476,[131071,195967],[0,3,0,3,3]⟩,⟨18891001917191059977787,172187,[131071],[0,3]⟩,⟨9445604051783320948717,173497,[131071],[0,3,3]⟩,⟨590355859958349754567,137637,[131071],[0]⟩,⟨295181151707053629697,142058,[131071],[0]⟩,⟨2418144824138458037286277,131967,[131071],[0]⟩],[],[],[],[⟨37780969048553264900897,1038564,[131071,524287],[0,3,0,3,349,3,5,3,37,3,19,3,5,3,3,29,3]⟩,⟨1180679382199486611077,188347,[131071],[0,3]⟩,⟨4952013098620465693308715667,1252980,[131071,219133,524287],[0,3,0,3,0,3,5,3,349,3,13,3,97,3,19,3,3,5,3,331,3,29,3]⟩,⟨154753568083687472728779647,895248,[131071,195967,219133,524287],[0,3,0,0,3,5,13,3,3,19,3,5,3,0,3,11,3,29,3]⟩,⟨19344209411783858584917647,193956,[131071],[0,23,3]⟩,⟨9672210272352739498953977,192551,[131071],[0,3,3,3]⟩,⟨604518883252864556622827,151203,[131071],[0,3]⟩,⟨302262740645670514439357,154583,[131071],[0,3]⟩,⟨18891637719107489945867,121783,[],[]⟩,⟨2476157700433443287582668337,142708,[131071],[0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1698 : PLift (replay k1698 2 s1698 (.wnd 131070 [8191,9343,16381,26107,31231,48991,91621,109567] [0,3,7,3,13,7,3,7,3,181,3,7,5,3,41,0,3,7,3,3,37,3,0,3,3,7,3,97,41,3,7,3,0,0,3,5,3,5,3,157,3,5,37,3,0,3,11,0,3,0,3,17,5,3,7,3] d1698 (k1698.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1698 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1698 U) : False := by
  apply replay_sound ha k1698 _ 2 w1698.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1697 : Node := ⟨[47,73,107,1951,3061],[],563453677907759,50,6121⟩
private def k1697 : List Node := []
private def d1697 : Table := #[[],[],[⟨295251965884189625947,39724,[],[]⟩,⟨147632013168921417067,35600,[],[]⟩],[⟨75577078940553225723833,62933,[40231],[11,3,3,17,0]⟩,⟨37790083056709776401513,54224,[40231],[3,17,0]⟩,⟨37790846322084822166163,50751,[40231],[11,17,0]⟩,⟨18896195001374139460643,44932,[40231],[0]⟩,⟨18896585114788051740353,42471,[40231],[0]⟩,⟨590509125833285398463,44293,[40231],[0]⟩],[⟨9447740181522351725969,50269,[40231],[11,17,0]⟩,⟨4724063051428254870209,44553,[40231],[0]⟩,⟨4724158465713300957659,42182,[40231],[0]⟩,⟨2361864393415964885779,48546,[],[]⟩,⟨1180980435431756307619,42525,[],[]⟩,⟨1181004288289491995569,40068,[],[]⟩,⟨590526264979031555809,35876,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1697 : PLift (replay k1697 2 s1697 (.wnd 40230 [6121,8191,9343,12241,13723,15607,16381,24481] [0,3,7,181,7,5,0,5,3,0,3,0,3,0,3,47,3,0,3,41,3,7,0,3,5,3,157,53,3,89,3,3,0,3] d1697 (k1697.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1697 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1697 U) : False := by
  apply replay_sound ha k1697 _ 2 w1697.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1696 : Node := ⟨[47,61,73,107,383],[],2204277299047,42,751⟩
private def k1696 : List Node := [s1697,s1698,s1699,s1700,s1717,s1718]
private def d1696 : Table := #[[],[⟨281725398625007,63008,[8191,9343,26107,31231],[0,3,7,41,3,5,11,3,127,3,41,3,7,3,0,3,5,3,3,157,3,37,3,0,3,3,3,0,3,5,3,7]⟩,⟨35221537267751,53076,[8191,9343,26107,31231],[0,3,7,3,7,3,11,3,127,3,41,3,7,0,3,5,3,157,37,3,0,3,3,0,3,5,3,7]⟩,⟨281818876470689,11474,[8191,9343],[0,3,3,41,0,89,3]⟩,⟨17616952512749,9960,[6121,8191,9343],[0,0,41,0,37,5,3]⟩,⟨8811353902979,8085,[],[3,41,37,3]⟩,⟨70500737876077,7479,[],[11,41,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1696 : PLift (replay k1696 2 s1696 (.wnd 6120 [751,1531,1951,3061,6007] [3,23,3,47,0,19,3,0,3,0,3,3,29,3,3,5,3,3,0,3,0,3,31,3,3] d1696 (k1696.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1696 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1696 U) : False := by
  apply replay_sound ha k1696 _ 2 w1696.down r
  intro n hn
  simp only [k1696,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1697 ha
  · exact x1698 ha
  · exact x1699 ha
  · exact x1700 ha
  · exact x1717 ha
  · exact x1718 ha
def s1695 : Node := ⟨[47,61,73,107],[1],17265879627,35,751⟩
private def k1695 : List Node := []
private def d1695 : Table := #[[⟨282096398225491,5449,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1695 : PLift (replay k1695 2 s1695 (.wnd 6142 [751,1283,1951,2927,6007] [3,23,3,13,5,37,3,47,3,7,19,3,0,5,3,29,3,0,17,5,3,5,3,5,17,31,3,0,3,7,0,5,0,3,31,3,7,5,13,3] d1695 (k1695.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1695 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1695 U) : False := by
  apply replay_sound ha k1695 _ 2 w1695.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1694 : Node := ⟨[47,61,73,107],[1],17265879627,35,191⟩
private def k1694 : List Node := [s1695,s1696,s1720,s1721,s1733,s1734,s1735,s1738]
private def d1694 : Table := #[[⟨68941065461,14940,[1951,2251,8191,9007,9343],[3,23,3,0,3,0,3,0,3,29,3,41,3,3,5,3,0,3,0,3,37,3,5]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1694 : PLift (replay k1694 2 s1694 (.wnd 750 [281,383,487,563,641] [3,7,0,3,3,7,0,3,11,19,3,0,5,17,3,0,0] d1694 (k1694.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1694 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1694 U) : False := by
  apply replay_sound ha k1694 _ 2 w1694.down r
  intro n hn
  simp only [k1694,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1695 ha
  · exact x1696 ha
  · exact x1720 ha
  · exact x1721 ha
  · exact x1733 ha
  · exact x1734 ha
  · exact x1735 ha
  · exact x1738 ha
def s1693 : Node := ⟨[47,61,73],[3,1],4356810747,33,191⟩
private def k1693 : List Node := []
private def d1693 : Table := #[[],[⟨35350327367809,11936,[751,1723,8191,9343],[3,23,3,0,7,3,5,3,3,0,3,5,7,3,5,3,11,3,5,3,0,0,3,31,3,3]⟩,⟨4427864413627,8320,[751,1723,1951,8191],[3,23,3,0,3,0,3,5,7,3,5,3,11,3,5,3,3,0,3,37,0,3,31,3,3,3]⟩,⟨70885734983617,7684,[751,1531,1723],[3,23,3,7,3,5,3,0,3,5,3,0,3,11,11,3,5,3,0,3,31,3,3]⟩,⟨8878911363451,1502,[751],[3,3,3,11,3,3,0]⟩],[],[⟨2214521668053,8008,[751,863,6911,7883],[3,23,3,0,0,0,0,0,0,0,0,0,11,5,0,7,3,5,3,0,0,7,3,5,3,0,0,0,0,0,11,3,5,3,0,0,0,0,0,0,0,7,0,0,3,31,3,0,0,0,0,0,0,0,0,43,5,3]⟩,⟨277383617559,6204,[751,863,1951],[3,23,3,0,0,0,0,0,0,0,0,0,11,5,7,3,5,3,0,0,0,0,11,3,5,3,0,0,0,0,0,0,7,3,0,3,0,0,0,0,0,0,0,37,0,3,31,3,0,0,0,0,0,0,0,43,5,3]⟩,⟨69319437309,1388,[863,1123],[3,0,0,0,0,7,0,11,3,0,0]⟩,⟨8682722127,1124,[863,1123],[3,0,0,0,0,11,0,3,0,0]⟩,⟨4440637690389,1461,[751,863],[3,0,0,0,0,7,3,11,3,0,0,0,0,0,0]⟩,⟨556219505367,1206,[751,863],[3,0,0,0,0,3,11,3,0,3,0,0,0,0,0,0]⟩,⟨555240743997,1419,[563,751],[3,13,7,3,11,3,5,0,0,7]⟩,⟨69547608591,1177,[563,751],[3,13,3,11,3,5,3,17,0,0,7]⟩,⟨34783062849,1152,[563,751,863],[3,13,0,0,0,0,7,11,5,0,0,7,0]⟩,⟨4356810747,988,[563,751,863],[13,0,0,0,11,5,3,17,0,0,0]⟩],[],[⟨1106543610377,1890,[1123,1723],[3,7,3,0,0,11,3]⟩,⟨138601971731,1432,[1123],[3,3,0,11,3,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1693 : PLift (replay k1693 2 s1693 (.wnd 562 [191,281,383,431,487] [3,7,0,0,0,5,0,0,3,3,3,19,3,0,5,3,0] d1693 (k1693.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1693 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1693 U) : False := by
  apply replay_sound ha k1693 _ 2 w1693.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1692 : Node := ⟨[37,47,61,127],[3,1],280447310961,39,191⟩
private def k1692 : List Node := []
private def d1692 : Table := #[[],[⟨285021025748401,5152,[487,751,1723,1951,4513],[7,3,23,3,3,0,3,7,3,5,3,5,3,17,0,3,0,3,0,3,31,3,7,3,5,0,3]⟩,⟨17855145464517,4352,[487,751,863,1951,1997],[7,3,23,3,0,0,0,0,0,0,0,11,5,7,3,5,0,0,0,3,5,3,17,0,0,0,0,0,3,0,3,0,0,0,0,0,37,0,3,31,0,0,0,0,0,0,43,3,7,3,0,0,0,0,0,0,0,5,3]⟩,⟨8921789933753,995,[487],[7,3,3,3,0,3,3]⟩,⟨558905633901,857,[487],[7,0,0,3,3,0,0,0,3,0]⟩,⟨571534308176113,1067,[487,751],[7,3,3,3,3,5,0,3,0,3]⟩,⟨35803773366021,926,[487,751,863],[7,0,0,0,3,3,0,0,0,0,0,0,3,0,0]⟩,⟨17866748890129,913,[487,751],[7,3,3,3,0,0]⟩,⟨4476770037933,911,[487,563,751,761,887],[7,13,3,3,0,0,17,0,0,3,0]⟩,⟨1119262691493,795,[487,751],[7,0,0,3,0,0,0,0,0]⟩,⟨280447310961,807,[487,563,751,761],[7,13,0,0,3,0,0,17,0,0,3,0]⟩],[],[]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1692 : PLift (replay k1692 2 s1692 (.wnd 486 [191,281,383,431,443] [3,0,0,0,5,0,0,3,11,3,5,3,0,5,13,0] d1692 (k1692.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1692 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1692 U) : False := by
  apply replay_sound ha k1692 _ 2 w1692.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1691 : Node := ⟨[37,47,61,107,127],[1],1111402306401,41,191⟩
private def k1691 : List Node := []
private def d1691 : Table := #[[],[⟨8851807021903,2226,[1951],[23,3,29,0]⟩,⟨70904053004539,1856,[],[3,29]⟩],[⟨17718355741907,1968,[],[3]⟩],[⟨17722708771927,1902,[],[29]⟩,⟨2219342300321,1531,[],[]⟩],[⟨70759280174197,2900,[1951],[23,3,3,29,0,3]⟩,⟨35429065895981,2029,[],[3,29]⟩,⟨566675090884153,2131,[],[23,3,3]⟩,⟨141779192653011,2179,[1523],[23,5,3,3,0,29,5]⟩,⟨35470969092173,1734,[],[29]⟩],[⟨1130642966187701,3816,[1951],[23,3,3,5,3,29,3,0,3]⟩,⟨70669344584701,3293,[],[23,5,3,3,29,3]⟩],[⟨4437726939743,1567,[],[]⟩,⟨70979836845859,1628,[],[]⟩,⟨17758790044833,1707,[1523],[5,0]⟩],[⟨564914253193999,4603,[],[23,3,3,5,3,5,3,17,29,3,31,3,3]⟩,⟨141889027783861,1973,[1531,1951],[0,29,0]⟩,⟨4435596592213,1655,[],[]⟩,⟨283186261440791,2318,[],[23,3,29]⟩,⟨35462256756193,1788,[],[]⟩],[⟨17683068413447,2725,[],[23,3,3,3,29,3]⟩,⟨18100476928701071,3366,[1531],[23,3,3,0,3,3,29,3]⟩,⟨565839480588143,2743,[],[23,3,7,3,29]⟩,⟨8881205817817,1462,[],[]⟩],[⟨1132786172635087,2633,[1531],[23,3,0,3,29,3]⟩,⟨35412058039471,2179,[],[23,3,7,3,29]⟩,⟨283116705578131,2416,[],[23,3,3,3]⟩],[⟨141910331259161,1695,[],[]⟩,⟨4442146913123,1412,[],[]⟩],[⟨1132956251200187,2249,[],[23,3,3,3,29]⟩,⟨35464353224441,1775,[],[]⟩,⟨8872998741267,1848,[1523],[5,0,29,5]⟩,⟨2219887546381,1491,[],[]⟩],[⟨9026608598908367,7443,[6007],[23,3,3,0,3,5,3,5,3,3,17,29,3,41,3,5]⟩,⟨2214922326941,1952,[1951],[29,0]⟩,⟨2267205529057013,2356,[1531,1951],[23,0,3,29,0]⟩,⟨70875171079829,1961,[1951],[7,29,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1691 : PLift (replay k1691 2 s1691 (.wnd 1522 [191,281,383,443,487,563,641,751,761,887,1123,1283] [3,7,3,0,0,13,3,19,3,3,7,3,3,3,0,3,7,5,11,3,5,0,3,7,3,0,0,3,0,3,5,17,7,3,0,3,0,0,7,5,3,7,13,0,0] d1691 (k1691.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1691 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1691 U) : False := by
  apply replay_sound ha k1691 _ 2 w1691.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1690 : Node := ⟨[37,47,61,107],[1],8751199263,34,191⟩
private def k1690 : List Node := []
private def d1690 : Table := #[[],[⟨4448143725937,1245,[751],[3,7,7,3,0,3,7]⟩,⟨139236759161,931,[],[3,3]⟩,⟨8919576162481,1013,[751],[7,3,3,0,3]⟩,⟨278835102673,847,[751],[0]⟩,⟨69866131821,855,[563,641,751],[13,3,0,0,0,3]⟩],[],[⟨557159686411,1055,[751],[3,7,3,3,0,3]⟩,⟨17440333283,805,[],[3]⟩,⟨1117236439243,884,[751],[3,3,0,3]⟩,⟨34925957419,742,[],[]⟩,⟨8751199263,761,[563,641,751],[0,17,0,0,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1690 : PLift (replay k1690 2 s1690 (.wnd 562 [191,281,383,443,487] [3,7,0,0,3,3,3,7,3,0,5,3,0,5,13,0] d1690 (k1690.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1690 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1690 U) : False := by
  apply replay_sound ha k1690 _ 2 w1690.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1689 : Node := ⟨[37,47,61],[3,1],2208246543,32,191⟩
private def k1689 : List Node := []
private def d1689 : Table := #[[],[],[],[⟨2244260045263,696,[487],[7,0,3]⟩,⟨140591696571,626,[487],[7,0,0,0,3]⟩,⟨70250314439,552,[487],[7,0]⟩,⟨4400831763,500,[487],[0]⟩,⟨4500270143119,618,[487],[7,0,3]⟩,⟨281919475323,562,[487],[7,0]⟩,⟨140683062127,522,[487],[7,0]⟩,⟨35250157779,556,[487],[7,0]⟩,⟨8813092059,475,[],[]⟩,⟨2208246543,510,[487],[0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1689 : PLift (replay k1689 2 s1689 (.wnd 486 [191,281,383,431,443] [3,0,0,0,5,0,0,3,3,5,3,0,5,13,0] d1689 (k1689.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1689 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1689 U) : False := by
  apply replay_sound ha k1689 _ 2 w1689.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1183 : Node := ⟨[37,31,47,107,127],[1],564811008171,40,191⟩
private def k1183 : List Node := []
private def d1183 : Table := #[[],[⟨35959634186887,744,[],[]⟩,⟨1125616264511,605,[],[]⟩,⟨72107538709831,665,[],[]⟩,⟨2254155645223,574,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1183 : PLift (replay k1183 2 s1183 (.wnd 640 [191,281,383,443,563] [3,7,0,0,3,3,11,3,3,7,3,0,0,13,3,7,5,3,13,0] d1183 (k1183.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1183 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1183 U) : False := by
  apply replay_sound ha k1183 _ 2 w1183.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1182 : Node := ⟨[37,31,47,53,127],[1],279766200309,39,191⟩
private def k1182 : List Node := []
private def d1182 : Table := #[[],[⟨8912498328511,1073,[991],[3,5,0]⟩],[⟨557772864767,976,[],[]⟩,⟨570709159528217,1178,[991],[3,5,0]⟩,⟨1117080643787,892,[],[]⟩,⟨35714386046447,945,[],[]⟩,⟨8928880376657,943,[],[]⟩],[⟨2222293779813,1529,[991,1487,1523],[3,5,0,3,7,0,0,7]⟩,⟨1113786193683,1250,[991],[3,5,7,0,7]⟩],[⟨4533368984176969,9752,[991,1531,2293,3967,6007,7873,8191,9397],[3,23,3,0,19,3,0,3,7,3,0,3,11,5,3,17,3,0,3,0,3,0,7,3,5,3,0,0,3,5]⟩,⟨2272068540763279,1795,[991,1531],[3,19,0,7,5,0,7]⟩,⟨8873414170459,1608,[991],[3,3,5,0,7]⟩,⟨283693519350079,1792,[],[3,19,3,3,5,7]⟩,⟨70925634690049,1785,[991],[3,3,19,3,0,7]⟩,⟨4447245581869,1267,[991],[3,3,5,0,7]⟩,⟨142183687845289,1378,[],[3,5,7]⟩,⟨35547052065559,1374,[991],[3,0,7]⟩,⟨35716818239449,1075,[991],[3,5,0]⟩],[],[],[⟨141717765859177,2025,[991],[3,19,7,3,5,0,3]⟩,⟨71027193815407,1512,[991],[3,19,5,0]⟩,⟨1116544385017,919,[],[]⟩],[⟨283712839222793,2030,[991,1531],[3,3,0,5,3,0,3,7]⟩,⟨142193370726863,1564,[991,1531],[3,0,5,3,0,7]⟩,⟨17754454606463,1533,[],[3,3,5,3,7]⟩,⟨4438754767553,1528,[991],[3,3,3,0,7]⟩,⟨8898313353833,1220,[],[3,5,7]⟩,⟨2224649064023,1217,[991],[3,0,7]⟩],[⟨35509417630629,1749,[991,1487,1523],[3,5,19,3,5,0,0,0,7]⟩,⟨17796881520339,1393,[991],[3,5,5,0,7]⟩],[],[⟨141486037314761,12104,[991,2293,3967,5827,7873,8191,9397],[3,23,3,0,3,7,3,3,5,3,5,3,17,3,3,31,3,53,3,0,3,0,3,3,0,3,0,3,7,3,5,3,0,3,5,0,3,5]⟩,⟨70911054331151,2094,[991],[3,23,7,3,5,3,3,0,3,7]⟩,⟨17758329573821,1498,[991],[3,5,0]⟩,⟨8900255439611,1198,[991],[3,5,0]⟩,⟨17840953896761,1006,[991],[0]⟩],[],[⟨2260766255816713,64576,[991,2293,3967,6007,7873,8191,9397,31153,37591,53887,63487],[3,23,3,0,3,7,19,3,0,3,7,3,3,7,3,19,3,0,3,5,3,17,3,5,5,3,17,3,5,3,3,0,3,0,3,59,3,0,101,43,3,3,11,3,0,3,5,3,7,3,5,3,19,3,7,0,3,3,23,3,0,3,0,0,3,5,3,17]⟩,⟨1133068123461583,2531,[991,2293],[3,23,19,7,3,5,3,0,3,7,3,0]⟩,⟨17811781419673,1299,[991],[3,5,0,7]⟩,⟨4428826610833,8064,[991,1123,2293,3967,7873],[3,23,3,3,7,3,0,3,5,5,3,17,0,3,0,3,0,7,3,5,0,3]⟩,⟨2219673194503,1506,[991,1123],[3,0,5,0,7]⟩,⟨283755436381693,1744,[991],[3,19,3,5,0]⟩,⟨142214719896763,1349,[991],[3,5,0]⟩],[⟨284609528642009,1454,[991],[3,5,0,7]⟩,⟨8869154454569,1701,[991],[3,3,5,3,0]⟩,⟨4445110664879,1324,[991],[3,5,0]⟩,⟨557548243169,1003,[991],[0]⟩,⟨35722180827149,931,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1182 : PLift (replay k1182 2 s1182 (.wnd 990 [191,211,281,317,383,421,443,563,743,751,761,887] [3,7,0,0,13,3,29,3,3,3,0,3,3,7,11,3,0,0,3,7,0,5,3,0,0,0,13,3,7,0,5,3,13,0,0] d1182 (k1182.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1182 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1182 U) : False := by
  apply replay_sound ha k1182 _ 2 w1182.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1181 : Node := ⟨[37,31,47,53],[1],2202883467,32,191⟩
private def k1181 : List Node := []
private def d1181 : Table := #[[⟨8769970029,683,[421,443,563],[7,0,0,3,3,0]⟩,⟨2202883467,558,[443],[7,3,3,0]⟩],[⟨140250247399,700,[],[7,3,3,3]⟩,⟨17477741689,706,[421],[7,3,0,3,3]⟩,⟨281234789287,621,[],[7,3,3,3]⟩],[⟨558354758513,911,[421,751],[7,0,3,7,0,3,3]⟩,⟨1119632840369,781,[421,751],[7,3,0,0,3,3]⟩,⟨4390143647,555,[],[7,3,3]⟩,⟨4391912321,545,[],[7,3]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1181 : PLift (replay k1181 2 s1181 (.wnd 420 [191,211,281,317,383] [3,0,0,3,0,0,3,0,13,7,5,13] d1181 (k1181.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1181 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1181 U) : False := by
  apply replay_sound ha k1181 _ 2 w1181.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1180 : Node := ⟨[31,47,73,127],[3,1],281192850999,39,191⟩
private def k1180 : List Node := []
private def d1180 : Table := #[[⟨17902611513603,924,[751,863],[0,0,7,0,0,0,0,0]⟩,⟨560391426459,739,[],[]⟩,⟨35898953977539,805,[751],[0,3,0,0,0]⟩,⟨4488671065947,794,[743,751,761],[13,0,0,0]⟩,⟨1122777128457,677,[],[]⟩],[⟨285778724531959,1064,[751,991],[3,3,7,5,0,0]⟩,⟨573053672752567,909,[751],[3,3,0]⟩],[⟨8945507585327,840,[],[]⟩,⟨17922849717221,760,[],[]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1180 : PLift (replay k1180 2 s1180 (.wnd 742 [191,281,383,431,563] [3,7,0,0,0,0,5,0,0,0,3,3,11,3,3,11,19,3,0,0,13,3,7,0] d1180 (k1180.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1180 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1180 U) : False := by
  apply replay_sound ha k1180 _ 2 w1180.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1179 : Node := ⟨[31,47,73,107,127],[1],1114356853959,41,191⟩
private def k1179 : List Node := []
private def d1179 : Table := #[[],[⟨70947386368723,7852,[751,991,3967,5827],[3,23,3,7,3,5,3,5,3,17,3,29,3,41,3,5,3,0,3,31,3,3,0,3,0,3,5,3,0]⟩,⟨2220810467819,1429,[991,1123],[3,0,5,3,3,0]⟩,⟨142266225022099,1490,[751,991],[3,3,5,3,3,0,0]⟩,⟨4449524175737,1212,[991],[3,3,5,3,3,0]⟩,⟨2225242191239,1190,[751,991],[3,5,3,0,0]⟩,⟨1114356853959,1203,[743,751,761,991],[3,13,5,0,3,3,5,0,7,0,0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1179 : PLift (replay k1179 2 s1179 (.wnd 742 [191,281,383,563,641] [3,7,0,0,3,3,11,3,3,7,0,3,11,19,3,0,0,13,3,7] d1179 (k1179.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1179 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1179 U) : False := by
  apply replay_sound ha k1179 _ 2 w1179.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1178 : Node := ⟨[31,47,73,107],[1],8774463417,34,191⟩
private def k1178 : List Node := []
private def d1178 : Table := #[[⟨558640837549,882,[751],[7,3,0]⟩,⟨17486696597,685,[],[]⟩,⟨1120206496237,759,[751],[0]⟩]]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def w1178 : PLift (replay k1178 2 s1178 (.wnd 742 [191,281,383,563,641] [3,7,0,0,3,3,3,7,0,3,11,19,3,0,0,13,3,7] d1178 (k1178.map fun t => (t,.exit)))=true) := ⟨by decide +kernel⟩
theorem x1178 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1178 U) : False := by
  apply replay_sound ha k1178 _ 2 w1178.down r
  intro n hn
  exact (List.not_mem_nil hn).elim
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof0 : PLift (FortySevenCatalog.validate [] 1 ⟨[37,31,47],[3,1],1122223653,31,191⟩ (.bound 326 [191,281] [3,0,0,5,0,0,13,5,13])=true) := ⟨by decide +kernel⟩
theorem reject0 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[37,31,47],[3,1],1122223653,31,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof0.down r
theorem reject1 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,31,47,53],[1],2202883467,32,191⟩ V := x1181 ha V
theorem reject2 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,47,61],[3,1],2208246543,32,191⟩ V := x1689 ha V
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof3 : PLift (FortySevenCatalog.validate [] 1 ⟨[31,47,73],[3,1],2214116937,32,191⟩ (.bound 1868 [191,281,383,431,563,743,751,863,991,1487] [3,7,3,0,0,13,5,0,0,0,5,0,0,11,0,0,0,3,11,3,19,5,17,0,3,0,3,0,0,7,0,0,13,3,0,7,0,0,0,0,7])=true) := ⟨by decide +kernel⟩
theorem reject3 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[31,47,73],[3,1],2214116937,32,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof3.down r
theorem reject4 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[47,61,73],[3,1],4356810747,33,191⟩ V := x1693 ha V
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof5 : PLift (FortySevenCatalog.validate [] 1 ⟨[47,53,61,73],[1],8552258133,34,191⟩ .above=true) := ⟨by decide +kernel⟩
theorem reject5 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[47,53,61,73],[1],8552258133,34,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof5.down r
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof6 : PLift (FortySevenCatalog.validate [] 1 ⟨[37,31,47,107],[1],4447330773,33,191⟩ (.bound 410 [191,281,383] [3,0,0,3,3,0,13,7,5,13])=true) := ⟨by decide +kernel⟩
theorem reject6 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[37,31,47,107],[1],4447330773,33,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof6.down r
theorem reject7 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,47,61,107],[1],8751199263,34,191⟩ V := x1690 ha V
theorem reject8 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[31,47,73,107],[1],8774463417,34,191⟩ V := x1178 ha V
theorem reject9 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[47,61,73,107],[1],17265879627,35,191⟩ V := x1694 ha V
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof10 : PLift (FortySevenCatalog.validate [] 1 ⟨[37,31,47,127],[3,1],142522403931,38,191⟩ (.bound 450 [191,281,383,431,443] [3,0,0,0,5,0,0,11,3,0,13,7,5,13,0])=true) := ⟨by decide +kernel⟩
theorem reject10 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[37,31,47,127],[3,1],142522403931,38,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof10.down r
theorem reject11 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,31,47,53,127],[1],279766200309,39,191⟩ V := x1182 ha V
theorem reject12 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,47,61,127],[3,1],280447310961,39,191⟩ V := x1692 ha V
theorem reject13 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[31,47,73,127],[3,1],281192850999,39,191⟩ V := x1180 ha V
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof14 : PLift (FortySevenCatalog.validate [] 1 ⟨[47,53,61,73,127],[1],1086136782891,41,191⟩ .above=true) := ⟨by decide +kernel⟩
theorem reject14 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[47,53,61,73,127],[1],1086136782891,41,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof14.down r
theorem reject15 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,31,47,107,127],[1],564811008171,40,191⟩ V := x1183 ha V
theorem reject16 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[37,47,61,107,127],[1],1111402306401,41,191⟩ V := x1691 ha V
theorem reject17 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) : ¬Realizes true a ⟨[31,47,73,107,127],[1],1114356853959,41,191⟩ V := x1179 ha V
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 80000 in
private def proof18 : PLift (FortySevenCatalog.validate [] 1 ⟨[47,61,73,107,127],[1],2192766712629,42,191⟩ .above=true) := ⟨by decide +kernel⟩
theorem reject18 {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[47,61,73,107,127],[1],2192766712629,42,191⟩ V) : False :=
  FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 proof18.down r
end OMA.FortySeven190Leaves

/- The five possible supports up to 190 in the q=47 branch with residual partition [3,1].
The exclusions are transported from the archived q=47 census through the physical prime order. -/
namespace OMA.FortySeven190
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound
def allowed : List (Finset ℕ) := [{53,61},{53,73},{53,61,127},{53,73,127},{61,73,127}]
private def rejected : List (List ℕ) := [[],[53],[61],[73],[61,73],[53,61,73],[107],[61,107],[73,107],[61,73,107],[127],[53,127],[61,127],[73,127],[53,61,73,127],[107,127],[61,107,127],[73,107,127],[61,73,107,127]]

theorem support {a R} (ha : 262≤a) (r : Realizes true a root R) :
    R.filter (·≤190) ∈ allowed := by
  let T := R.filter (·≤190)
  have split : ∀ X ∈ roots.powerset, X∈allowed ∨ (53∈X ∧ 107∈X) ∨
      ∃ xs∈rejected, xs.toFinset = X := by decide +kernel
  rcases split T (Finset.mem_powerset.mpr (root_cover r)) with h|bad|⟨xs,mem,eq⟩
  · exact h
  · exact False.elim (unique_three r ⟨(Finset.mem_filter.mp bad.1).1,(Finset.mem_filter.mp bad.2).1⟩)
  · have props : ∀ ys∈rejected, ys.Pairwise (· < ·) ∧ (∀ q∈ys,q≤190) := by decide +kernel
    obtain ⟨V,rv⟩ := peel r xs (props xs mem).1 (props xs mem).2 eq.symm
    exfalso
    simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact FortySeven190Leaves.reject0 ha V rv
    · exact FortySeven190Leaves.reject1 ha V rv
    · exact FortySeven190Leaves.reject2 ha V rv
    · exact FortySeven190Leaves.reject3 ha V rv
    · exact FortySeven190Leaves.reject4 ha V rv
    · exact FortySeven190Leaves.reject5 ha V rv
    · exact FortySeven190Leaves.reject6 ha V rv
    · exact FortySeven190Leaves.reject7 ha V rv
    · exact FortySeven190Leaves.reject8 ha V rv
    · exact FortySeven190Leaves.reject9 ha V rv
    · exact FortySeven190Leaves.reject10 ha V rv
    · exact FortySeven190Leaves.reject11 ha V rv
    · exact FortySeven190Leaves.reject12 ha V rv
    · exact FortySeven190Leaves.reject13 ha V rv
    · exact FortySeven190Leaves.reject14 ha V rv
    · exact FortySeven190Leaves.reject15 ha V rv
    · exact FortySeven190Leaves.reject16 ha V rv
    · exact FortySeven190Leaves.reject17 ha V rv
    · exact FortySeven190Leaves.reject18 ha V rv

theorem consequences {a R} (ha : 262≤a) (r : Realizes true a root R) :
    107∉R ∧ (53∈R ∨ 127∈R) ∧ 2≤(R∩({53,61,73}:Finset ℕ)).card := by
  let T := R.filter (·≤190)
  have valid : ∀ X∈allowed, 107∉X ∧ (53∈X ∨ 127∈X) ∧
      2≤(X∩({53,61,73}:Finset ℕ)).card := by decide +kernel
  obtain ⟨exclude,one,two⟩ := valid T (support ha r)
  have small : ∀ {p}, p∈T → p∈R := fun h => (Finset.mem_filter.mp h).1
  refine ⟨fun h => exclude (Finset.mem_filter.mpr ⟨h,by decide⟩), one.imp small small, ?_⟩
  refine two.trans (Finset.card_le_card ?_)
  intro p hp
  exact Finset.mem_inter.mpr ⟨small (Finset.mem_inter.mp hp).1,(Finset.mem_inter.mp hp).2⟩

theorem physical_support {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5)
    (shape : encode (partition (insert 31 (insert 47 R))) = [3,1,1]) :
    R.filter (·≤190)∈allowed := by
  obtain ⟨_,r⟩ := FortySeven.live_from_h4 pr bal unused budget
  rw [shape] at r
  exact support ha r

end OMA.FortySeven190

/- Removing the two 127-free supports in the first [3,1] window. -/
namespace OMA.FortySeven190
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def with127 : List (Finset ℕ) := [{53,61,127},{53,73,127},{61,73,127}]

theorem with127_of_two
    (excludeA : ∀ {a}, 262≤a → ∀ V : Finset ℕ,
      ¬Realizes true a ⟨[31,47,53,73],[1],4346229543,33,191⟩ V)
    (excludeB : ∀ {a}, 262≤a → ∀ V : Finset ℕ,
      ¬Realizes true a ⟨[37,47,53,61],[1],4334706177,33,191⟩ V)
    {a R} (ha : 262≤a) (r : Realizes true a root R) : R.filter (·≤190) ∈ with127 := by
  let T := R.filter (·≤190)
  have masks : ∀ X∈allowed, X∈with127 ∨ X=[53,73].toFinset ∨ X=[53,61].toFinset := by
    decide +kernel
  rcases masks T (support ha r) with yes|p|q
  · exact yes
  · obtain ⟨V,rv⟩ := peel r [53,73] (by decide) (by decide) p
    exact False.elim (excludeA ha V rv)
  · obtain ⟨V,rv⟩ := peel r [53,61] (by decide) (by decide) q
    exact False.elim (excludeB ha V rv)

theorem all_three {R : Finset ℕ} (h : R.filter (·≤190)∈with127) :
    127∈R ∧ (R∩({53,61,73}:Finset ℕ)).card=2 ∧ 107∉R := by
  let T := R.filter (·≤190)
  have all : ∀ X∈with127, 127∈X ∧ (X∩({53,61,73}:Finset ℕ)).card=2 ∧ 107∉X := by
    decide +kernel
  obtain ⟨q,count,outside⟩ := all T h
  have eq : T∩({53,61,73}:Finset ℕ) = R∩({53,61,73}:Finset ℕ) := by
    ext p
    simp only [T,Finset.mem_inter,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨mem,rootMem⟩
      exact ⟨⟨mem,by rcases rootMem with rfl|rfl|rfl <;> decide⟩,rootMem⟩
  exact ⟨(Finset.mem_filter.mp q).1,eq ▸ count,fun h => outside (Finset.mem_filter.mpr ⟨h,by decide⟩)⟩

end OMA.FortySeven190

namespace OMA.FortySevenCompact
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow FortySevenWindow

def same (s t : Node) : Bool :=
  s.denominator==t.denominator && s.first==t.first && s.twos==t.twos &&
  s.parts==t.parts && s.openPrimes==t.openPrimes

theorem same_sound {s t : Node} (h : same s t=true) : s=t := by
  cases s; cases t
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl



structure RawRow where
  width : ℕ
  parent : ℕ
  profile : ℕ
  slots : ℕ
  primes : ℕ
  children : ℕ
  deriving Inhabited

def decode (bits : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | fuel+1,x => if x=0 then [] else
      ((x &&& (2^bits-1))-1)::decode bits fuel (x >>> bits)

structure Book where
  size : ℕ
  initialFloor : ℕ
  widthPrime : ℕ
  widthChild : ℕ
  palette : ℕ → ℕ
  raw : ℕ → RawRow

def profile : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,1]
  | 3 => [1,1,1]
  | 4 => [3]
  | 5 => [3,1]
  | 6 => [2]
  | 7 => [2,1]
  | _ => []

def Book.state (b : Book) (i : ℕ) : Node :=
  let row := b.raw i
  let slots := (decode b.widthPrime 128 row.slots).map b.palette
  let parts := profile row.profile
  let den := 257*3^parts.sum*slots.prod
  let first := if row.parent=0 then b.initialFloor else (b.raw (row.parent-1)).width+1
  ⟨slots,parts,den,(2*den).log2,first⟩

def Book.next (b : Book) (i : ℕ) : List ℕ :=
  (decode b.widthChild b.size (b.raw i).children).filter (fun j => decide (i<j ∧ j<b.size))



def Covers (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ (i : ℕ), lo ≤ i → i < hi → f i = true



theorem join_intervals {f : ℕ→Bool} {lo mid hi : ℕ} (a : Covers f lo mid)
    (b : Covers f mid hi) : Covers f lo hi := by
  intro i low high
  by_cases lt : i < mid
  · exact a i low lt
  · exact b i (Nat.le_of_not_gt lt) high



theorem compare_rows (s : Node) (ps xs ws : List ℕ) :
    FortySevenHint.rows s ps xs ws = FortySevenCatalog.rows s ps xs ws := by
  induction xs generalizing ws with
  | nil => rfl
  | cons p xs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      change ((decide (1<w ∧ w<p ∧ w∣p) || ps.contains p || !validShape s.parts p ||
        (excluded true).contains p || excludesComposite p) && FortySevenHint.rows s ps xs ws) =
        ((ps.contains p || !validShape s.parts p || (excluded true).contains p ||
        decide (1<w ∧ w<p ∧ w∣p) || excludesComposite p) && FortySevenCatalog.rows s ps xs ws)
      rw [ih]
      cases (decide (1<w ∧ w<p ∧ w∣p)) <;> cases ps.contains p <;>
        cases validShape s.parts p <;> cases (excluded true).contains p <;> rfl


end OMA.FortySevenCompact

/- Certified single traversal of an arithmetic catalog. An auxiliary small wheel
discharges common composites before a table lookup. Each proposed divisor is
logically checked once, by the proof that the supplied function divides its input. -/
namespace OMA.FortySevenSinglePass
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow FortySevenWindow FortySevenCompact

def wheel (p : ℕ) : ℕ := Nat.gcd p 100280245065

def rows (divisor : ℕ → ℕ) (s : Node) (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | p::xs =>
    (decide (1<wheel p ∧ wheel p<p) || ps.contains p || !validShape s.parts p ||
     (excluded true).contains p || decide (1<divisor p ∧ divisor p<p) || excludesComposite p) &&
      rows divisor s ps xs

theorem rows_witness {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p)
    (s : Node) (ps xs : List ℕ) (ok : rows divisor s ps xs = true) :
    ∃ ws, FortySevenHint.rows s ps xs ws = true := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons p xs ih =>
    simp only [rows,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨ws,rest⟩ := ih ok.2
    have good (w : ℕ) (h : (((((1<w ∧ w<p ∧ w∣p) ∨ ps.contains p=true) ∨
        (!validShape s.parts p)=true) ∨ (excluded true).contains p=true) ∨ excludesComposite p=true)) :
        FortySevenHint.rows s ps (p::xs) (w::ws)=true := by
      change (_ && FortySevenHint.rows s ps xs ws)=true
      rw [rest,Bool.and_true]
      change ((((decide (1<w ∧ w<p ∧ w∣p) || ps.contains p) || !validShape s.parts p) ||
        (excluded true).contains p) || excludesComposite p)=true
      simpa only [Bool.or_eq_true,decide_eq_true_eq] using h
    rcases ok.1 with ((((h|h)|h)|h)|h)|h
    · exact ⟨wheel p::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.1,h.2,Nat.gcd_dvd_left _ _⟩))))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inl (Or.inr h)))⟩
    · exact ⟨1::ws,good _ (Or.inl (Or.inr h))⟩
    · exact ⟨divisor p::ws,good _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.1,h.2,dvd p⟩))))⟩
    · exact ⟨1::ws,good _ (Or.inr h)⟩

def bound (divisor : ℕ → ℕ) (info : Node → ℕ × List ℕ) (s : Node) : Bool :=
  let aux := info s
  let H := ceiling s * (4^aux.1)
  hasWindow s && decide (ceiling s≤H ∧ H+1<2^128) &&
    rows divisor s aux.2 (FortySevenCatalog.raw s H) && match aux.2 with
    | [] => decide (H=ceiling s)
    | q::qs => decide ((q::qs).Pairwise (·≤·) ∧ ∀p∈q::qs,2≤p ∧ p≤H) &&
      FortySevenCatalog.capCut s H q qs

theorem bound_sound {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p) {info : Node → ℕ × List ℕ}
    {a s V} (ha : 262≤a) (r : Realizes true a s V) (done : bound divisor info s=true) : False := by
  let H := ceiling s * (4^(info s).1)
  simp only [bound,Bool.and_eq_true] at done
  obtain ⟨⟨hw,rr⟩,cap⟩ := done
  obtain ⟨ws,hws⟩ := rows_witness dvd _ _ _ rr
  rw [compare_rows] at hws
  apply FortySevenCatalog.validate_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 1 (t:=.bound H (info s).2 ws) _ r
  simp only [FortySevenCatalog.validate,Bool.and_eq_true]
  exact ⟨⟨hw,hws⟩,cap⟩

def cell (divisor : ℕ → ℕ) (info : Node → ℕ × List ℕ) (s : Node) (W : ℕ)
    (K : List ℕ) (next : List Node) : Bool :=
  let done := fun t => next.any (same t) || bound divisor info t
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) &&
    rows divisor s K (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)) &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem cell_sound {divisor : ℕ → ℕ} (dvd : ∀p,divisor p∣p) {info : Node → ℕ × List ℕ}
    {s W K next} (ok : cell divisor info s W K next=true) {a : ℕ} (ha : 262≤a)
    (prior : ∀t∈next,∀V,¬Realizes true a t V) (V : Finset ℕ) (r : Realizes true a s V) : False := by
  simp only [cell,Bool.and_eq_true] at ok
  obtain ⟨⟨hw,rr⟩,ran⟩ := ok
  obtain ⟨ws,hws⟩ := rows_witness dvd _ _ _ rr
  apply FortySevenHint.windowCore_sound r ha W K ws
    (fun t => next.any (same t) || bound divisor info t) ?_ ?_
  · intro t U live checked
    rcases Bool.or_eq_true_iff.mp checked with nextCase|done
    · obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp nextCase
      exact prior j hj U (same_sound eq ▸ live)
    · exact bound_sound dvd ha live done
  · simp only [FortySevenHint.windowCore,Bool.and_eq_true]
    exact ⟨⟨hw,hws⟩,ran⟩

end OMA.FortySevenSinglePass

/- Induction on the ordered states of a finite q=47 cohort. -/
namespace OMA.FortySevenSinglePass
open ElevenCensusReplay ElevenReplaySound FortySevenCompact

def test (b : Book) (divisor : ℕ→ℕ) (hint : Node→ℕ×List ℕ) (i : ℕ) : Bool :=
  let row := b.raw i
  let primes := (decode b.widthPrime 128 row.primes).map b.palette
  cell divisor hint (b.state i) row.width primes ((b.next i).map b.state)

theorem closed (b : Book) {divisor : ℕ→ℕ} (dvd : ∀p,divisor p∣p)
    {hint : Node→ℕ×List ℕ} (checked : Covers (test b divisor hint) 0 b.size)
    {a : ℕ} (ha : 262≤a) {i : ℕ} (inside : i<b.size) (V : Finset ℕ)
    (r : Realizes true a (b.state i) V) : False := by
  have descend (k : ℕ) : ∀j<b.size, b.size-j≤k → ∀U,¬Realizes true a (b.state j) U := by
    induction k with
    | zero => intro j lo hi; omega
    | succ k ih =>
      intro j insideJ rem V current
      apply cell_sound dvd (checked j (Nat.zero_le _) insideJ) ha _ V current
      intro s member U live
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
      have ord : j<z ∧ z<b.size := of_decide_eq_true (List.mem_filter.mp hz).2
      exact ih z ord.2 (by omega) U live
  exact descend (b.size-i) i inside le_rfl V r

theorem point {f : ℕ → Bool} {i : ℕ} (h : f i = true) : Covers f i (i+1) := by
  intro j lower upper
  have same : j = i := by omega
  simpa only [same] using h

end OMA.FortySevenSinglePass

/- Proper-divisor lookup for the archived candidate windows. -/
namespace OMA.FortySevenH2Wheels
def wheel0 : Array ℕ := #[0x3b3bd473b0854d7cace46be55dea94bf4dd1d3a46cbd,0x2091b2583adf9b95de79411c4a88aca64fc30d3d35c792f96e551dc694b804ac5e46077a0e4f6f7032b30f34c79268479875f35c70ff96dcf6091225151ae0520ba742c88c571cee7,0x1792065cc8744202e772cfd265e19f85f9a8ae3761e5676397c66480b78e46f39bfa1f6b9dd0ad607f99821f2370929f81282ec800c9d0015,0x66a8214995dc8a1058fdae8e072b1df55f0176dd24b95f6e629a30af2b5dd1fc45c7d7cd9e02d5df7dce5c995813555582dbda42f69cfbe614e7e03dadf,0x10503fc4e60703f3ccaf01e4b80db3f8912c30e0451c73a7298916ad7c5dc1c8b19c7a9b984aa9b7b75e417508f45f7e5b8882d83a3468ff7dee6cabc4ba2e01ebc7960ae109884c69b7149864db,0x106c96cb98761859cc0519d74e4d5554b851db591a09b8d0bd4be8a426eca7290e5f4a0234e83b16935782cff8e3cfde2afc1d3b2e278e1623042b165db1ba7ed63254d0589,0x74588bef544158e870e317ddb423b8127f52d579195402af0d3aafb05bf635242966ab0ed58b2b2693eda764bbcba84706a979fcdd33c9ae91c944873bfeaa19800b,0x2285ec6f903366889919a316d06eb234cfe3872a697d8ea2dc33b8337efab264ee879e5f8726b11879745e2e37590e80609d163d071911bf4364d88e69a2597,0x16a80e8dfb7d0764f8bff37b170ba2d0ff34373dd2d08085f02e98c1ad8f7ca227702a7ff62db84f9516db3613cbd,0xa355474c04f69aa5a306e422728ad68e81682ed29bf8e00cdd0cef271b5be19d4ad4b1d3aca04b6fd0d1265df523785367315a253a27fe494e841e0f384e1e948683da366e1a6b,0x1494997e003ba621c64c7f478560e8bb99ee8e67af094199928d4cdbde5f4fedb23ed4c71e861b31bdb1b291951cf842652443786dbf639b95ef1c29efc4a5b74825ad79,0x63cc9898482ed011648f27b3969e411295564e373d61f3624b2ede8de04cff9de6221ea5b7339c2b8e93c72f5ddc2501170374d24df8bc362016f1e44d599,0x180287d98f771be10e02f0ce1c9256b3af9ef7df44fc22b2b0ee5572efee0f4b41ced7a4f29bb2673d6a98bb77e2b73f386ae82bc984f9929e9d93398c12f7571,0x1162a9cc1ba47ebd5804832368b65346d7afc10824608074aa816e368a12246ec517c7cbeabad6d7ba43a6459b2f29dad1dbf266664ca46c066d2b3a07e37db51073d,0x15c5393206b5269972de91629c837feb31680c142a54ac04c75f632315d14a446316592dd1acad7af974bea360b8b0b33f5d3f2b8eac1646af36640220891f32cc3c05f087,0x263d9935cdf3609c32f5417dd09c4c0326f160a80ed7fcdb878bb06947eda8a084fd77b734012a5f8fe153116c769cd719db9411e6940e507a69344d2925ab071037a618196003f27f46918a1,0x2c9706656be8621573a4b5ee41bda7929d38d3b1c83a9bdae65d62b49863d40ae5dfb4e624e4e2cbe6c93bc97039e0eca27047fafe62b854f9c343a0c28ddf180662a7,0x6ca438c00fcbb498b917691f336f8c6e1dfb25a3a22652679c559454aa6d4a6723b1a0e3b9a4d956143398c3a51aad11e7c22a07529bbb4cd1330663587ab,0x355ba2740c2cad7ef1e0fdeabe46fb6459c4a02a2807cd8c49b12da57f416633b474ef6f3df96f6b7eb21e0adaaff1c3edb36d2eba0bc502b6b1116c62f,0x151eee4a0f8cb70f2057eecd0117eb4f9c720f04448557ad9e3d1910e18bb6a5d4bdf57f637f90e9c62bcfe12d5d3c540c98894c0f8e45e994bf64c5,0x4527e7f97b7fdd8a35b623d74b957abff0fec32a7082017934d66b7f6718c9cd07f8512791a4f49ae250315012c342cc40c6e704d320753991a3b99b4f76f6c47a8e1aaa33a5011a2b43949e727c57d,0x319fc82b2bd115e3d7b9cb15e26c4f390d498cb32a11fabafbd91bff917e13320fcbe035b0db2cacf03ae1a8ab3cb19b223e53fdbf5fa8580af2dd5ebb3a4e3cd7d8a68b3fae927464babe3a282fc8a5a70d2db987b46a97557b,0x6fe75de264ab3a8a1a1611295a28465122976eb8534aabfafeb134b9db0eaa30c02dd007deb74565496cc51b899ea6aefc99d3377b79e85e3449cbaea7df8c45905cbe9,0x2cca617c5fd613e4bfdb4df02f5ed68d335e4d13093e4d27d1d5c5b2b972dea18a62741d45745f4087fbb58e3fcb3194dced04ac7f95a51,0x2fc5ace9c28b9ce89a7120996a1973649643b22be04a25b05c626dd73c7d631e3a7b1f9b986a32a30ac38d0f78bb1b4a7c22dbfca5dd4399cc0977e7ff46d6e3c42fea6359d5a36fea8c3,0x2ebba0c83be36fc0838c5ef2e76b373889a3517752f898deb8411f9c9f0d7aeb2588955f166181b7cc32f39e79419ffc51826834a7e71d4222f9,0x1bb0ca7b4943012a91a346586d4c3064f3daaef8ef6ac21b77e86db83b529ea352d45267a8c5870e089b72eda127f1f0351c4bcdfd723982833a5125255f2b,0x4a0fb29ce8562e0d2015316e3f96d8f020c93ac1ea0beb774f484037a6ed7b155f74aa3d1e34cb249c6ce2ec80e564300d475d8ace1b5d8fa8238aeeaf1d772b4a5cc9a3eb11eb519dcdf0b,0x58bfbccd5f79961c7f858f51fb21b922acb476bd0aa326cb3a57c8c54c6109d50fbaac51d295287ab32ce5241e11bc2de40362a33e0ee6e5e6c1a48b21e55f7b79,0x9917f9dc047244a615369631a743fd9fc1327f05f3ff8a0a21b299ac3791ec378f26d3e5c03d598d6527e63819233934e05fae7f2d8c6f9f4042145b36deded321a5c15,0x3b9279abbc9f1477eaa479ff21aab3fd65a4cb71979a19d2d530743eaea7affad7779c82578e5091b07a7abf736b92d0d789bd68a0084989ceacea43934bee91e6715bacfa2a167999e50717aa1721,0x17eeb9789459d3c16d9e2ddc6aa2d3746a0618fd9747d523ffb4de8b054652f56a1e26351727df26d99026acbd1cc778190064bdd7913efd593367d95b63c34cb9ee9eab9f6fc8607de8d61ef234e716b0bcd13f3dd899f,0x596385c2ef93b2c28a814a29b77b42328b016ef7a9bfd89e5f9b4a6e8beee93e17df05fc058bc08c90fdd93005061142ce80a25e104de300e2ea1d26cd5b0697b1bd1351c180ddf72e6d619,0xd620b2e670c4b7b9fa887a835646d565693ee7e5b0ef6abab1c0dc187d4b91871f48f3537570b0be75a3fe9c1ec15b6470cb144aa26bf71763739898c0281fe2637941ced4c55b54b,0x224f3ce09bfe1157941c51eb719a530492387c97e1ea6de0aacf8cbf96158fc4c7972dacaec85a20278aa656cb485df2534c82782f1567890994b,0x785bb38239e53b93d56b3aa238bb06ded5902512a0c3155ecd3076ceb050d63955fae850ecb827be6a378248c57e4fdd23bc7f8263035bb,0x1627709c12421774249be4d3598c2bad428be234ab5c8e9b46a474c656c65ea023bfc0428feddf12a4889d94c2ef825dbf3819b7bcd6780c54e4628296c300bd020fa2cfc713541cc3a0aae5cbbd99,0x50797ab122c0b1665edc84728f7c8916400fd6979311e700732c73e5a9165cdc7d578876e3fa65aae2f385a69d7aadbba31f9b72357d5d84791bebd80f9bfd90253f9cf85b2a951888b02db9d6e4a6f75dcc935,0x15bee351b3644c6a6bcd649142c9201dbcf120f0fa2d4fcfd04aab7a12d3918361c5faeb036a188e78a89f93d17e6d8ae646c02bb69ccb4d2f0219d2a6399be028b7f8ede7,0x697527f43b1fd25df43f4acbaa1ef862a13e26581db312556d0c06627c1ec1cb7a07bead14e96108647f52123cf4462f39a906a01b7600a6e95f417258758ef272367,0x1acb223f0f3186c6d6eadf11ed0c39b06bb7910a1faa330b57f55853377701449dab0ef2f218d5ae3f584f3c481dc279fcf4394459d895480d911621519555dd627,0x78bded60e06ae66af3e4d8ea13d75a989bc55012bc6da21b5b7e4097a19daf4979b569e7a7cb50ef8853bd67d5dd577241fec179803a9f6e4b3032d6e783e3089323a2327,0x5d78ccd32ff1b6f983f8086d0919626d6a2f6c841899a41dfc8f25b28d08683e41f41c9c8b2d0df1cc6d29c8a83a4be44879b57198683aadaa117e17a41454a7c5e3c9e55fc3615c7677209e9,0xc8dd9897e5019c0df1177381c2a7181300e92a3ebf56485bf00fa4b97841d16bf0ad7f4da6e10f43798bbbac8559a194ec04d2a7a6e61ab3e0aeed086bbb76165303bede5f9b1a1036181b08ff5,0x1b62773768e083734434269ee928edf1187f51d2f9bd2668ccfc1aca40efae3d79b3900a762d66abfc9b36610a5ef4fd32552d225d02c44352bb30df644cc44ce57535c2094db5a30066e42b34527,0xcef92c4fb6f808d0e5e772bac2521d584f1558b51edc9e427c0fdf739c09219f9c9494054df9d21b5951f44508352c71716f4d5e3a49816f2985a01e8fb739acae1,0x3d58d52048e0e548b292c646fc90a5ae681598c1ebb63f94e37782bb33d7094e0b135ce6a7f915f18bed79faa84d941dc5e6ee24c9c36d715d37d7eeffdd24b54481c6b7703697a45b3d,0x785e8359ebd8a557270bb8fe5abe97008f4ef17872294568f851a8125aa12919d8489e52258c9ccfc7ab8c7a964dbebec617330e3e7a225816e6c521a3f7df5d,0xbd3d35111abeb205c24e0b0b1c07f2eae392a4e9a21c6fbc5198947c48ceab9fed463598b17c48b198ea658f011b07991b977ff0655b4e9a1b7c9b83f0b66ff805ae6f37686b97,0x7603a4a0dd17ee376c2161a2ea552176d224a3e46976e2ea8811a5fddd877e259c5f0c51a7d3ff6b9c1750a1fbd24a971401daa73b3cdabc50de03b613eb831b2a188c792c211fd,0x6c9d0f4a303f201fd7ff10cfdbb436d94a36ad86b5ae237b456f20b1a1d45c97d21577ca77a95aad69b07dce1e6b05f6185a6771a77f6ad,0x103aefdc0838cacc70e4e01668fd9eb802b4eacb32df0e7507bfe685858218818cd3c55424ea36295865a3fd8ba6cb2ebd53e9a0d5e9a0af1753f8ddd6e61,0xb55383da3b9123937e76bce5c239bd869e84da7253b25dca65fc1360e73f807b88af36805218ed9a55f575d9ee402d9b8e482b344b30711970038c9e424646539d233ed72aa9b8d,0x51b631dccd7f55ba6970cd8045d3ff46353e17b68281bb2dcd14f028d4e24663495aab8460c2f0247706b5184469f000102349c373139f08bda213bc47af1eaae6a1c3339452319df,0xcfaefa2e5d2ebf0c9c4c72b288a5971b864d17d8b2149a72865eef74d9cf4b58b0418d111a84509fd6391a41559617a1eb7b108ed2a4f0e383e4c225244bfc0a12a34dc3c0170633735,0x48a5f33f6c64a80d8115496476ee942996eae548ce17f46e197817c997689e7a42fdd5ddff6b3193c17f2b47fb3154fe6fc3a27902a360a8999ddf4ade2f1ac98fa75635,0x25f74a64208768b6ca87d9cc67e15864d5944c87a3a68ce026d291f8d13bf645957181854a24cc6ada8c50109f3c760dd2d8d83e581b88d836a5b0ad10677eca341168e3bbf,0x21e2e7826fe7c730ec0f8cadb1c7cfc7f105783fb895ce488aac37ecf944a394e0e95d213bb0a9d67dff48ce960bc419e2cd11113a853b311e96c4f85a7ebcf8dce08d,0x120690a11f7691dc88330931d0393db26b8a94c8e62679c480e6bbac6ba6c9abd41192aee92f3957592f928093949c90d5030b44384044328ea1f38c1e2ffb92355c350c1083,0x5a1c584d85bc7aace1dda742dc9eb7c636843d42b8f3afa17c167e86eaa88456f0362fc3e910eb346cd2d2f5953fab7354ad83c846e78feb959d7f65ab86ddee5d40970ffb1c4a05f94d4881c8d3,0x5a1232be990751f9a5ca6d1038c58150dd26e55ce137568f0a8a8486cda099b9643f0edb0b3ae7732e578f06a9634cf82e272bed79ef00ea82e8edc5f10bd7,0x37427d9ebfc1dc207af2d44fe551640cd724aadeb5e4b74b7982eaddef9f8714e50f0023deac6e7a8dcddd1ebdf50d1337b,0x32ef23157a94249357ff4d2fcd105dc6f9339c841d77ae968cb5751ceb3295249084280591c56ca204d9335b1d7251e402416f8e4d9a695db1b2dc4b3eb12c06fa55974b187,0x102ca3b91a9f51796a9fb14d1178defa3e295d7c341c0514c154f0b9ac0e078bed0723f171892d8d3c570332a212a6ede891dc4b00655eb0a025d47672dad34b982f5845f,0x506a25ff11a18194cd00bfa1dbb119b367e3b66b977f312c58f7dbf01d97e37b4bdd74768f26ab50c1ffa07005294899b398dd579,0x10a0ce419df4f0dde524b5bd553ac183057d6e0209504818d4295473d57c16b3c40ff2ea4b256ae8bbe1b5a97211509c6e78423a551db8b68e9311c9435bf2c58609f,0x1b9023ceb4a516770b33e6ed6703a1f3d7b4acfe8cc4658f2d990d7d7291c1d10c89c5bd0d28b8c5323e033f755eed34e1efa0e608cd51566e78ff57453,0x2903688cf378ce986cf57e5aa621fb9ac1932d8d34824f0248671a11e624f7b1b2e21c854ad5c7f8e7f5e44f2d1279096b9b602f0605c72ca14f86e37c3733aa65a80cbc9dddcf729068774e08f2304c9,0x11aec6b4e840d15b8bf67227475770be60107b6a0804a40e1510a3309d6f9b5adbe68394bca85593052d83878a2eb9c0b03d8b41c8d58d4788b616af928c5f74140e91,0x3e68a01894da57eec97ac4756490edafe3d3d467f47a463869ececee1f278b17fc12cf629304d0d9770f220b7d351ef76cd033eae0420be44adba18fdbe464f3cd3,0x103361d3be5005a701fc65ac1f4af12df1c8f881c0caa2d7d0d1b4f050e6e71a99cbb58a9f138cd5a941d7a3271cac99a6d09bbc5931d1121aaee72c2c218cb2ca2039,0x214b2ae7aaa10c4d47c8b52e41b5908c2bafc1886c0eaf37cb04a7753fbade3574c1e1bd603c2eca8f439a670b95167fd3872007d9c9df13d771a2341e60381c98f7e02a94352086075bde31bd8087259ca821,0x99212992148ce8e83464e136c633bf83ea9f3eb148b953cb2bfb27078de11ac5232c06577e7d580d2414dab3fbdfe708c6b8637890d0ffadecf,0xf8fd6109f41caa2a8d29ff5b034cf59f05bf91109f452dc62e49e66ade12ea6a7aa976c314cd61848160cc20cc04c4e2182c7af63ba280f1,0x3c48c626b299a67958f38a3bf3a859cb558e6f27f29e636a09588788d95a744731c3e35f5d4fb0cf028140031de61b3a88b7750fa7cfeb9b04e531a3e6e4301ef,0x155dfec36603f8dc7001188f9f5f601f1ef7f3d8105bb6d5ae708d5261a8323efd3a7e509bad398f653e2b5febc728bfd72fe50ac5,0xaa48a5bcfac73b7322ac2766f12f929f73ea7ea49ffa4f52f13ef63d14beb4be5b6bb1f991dcecfaa107b73d5970ebe3dd4ac222b1f9f3a53de905ba975,0x4c80827704f44bf243d0bdfe4bfa4d49c9cb71de39a012f44bc4121a6ecd5bd62832a22bc11bb1670e9b9486b26215d87e500cde07e70350565a5,0xa3a47a3b51dce6fa5b698f4309a3769b873d4bc91636826047dfcfc5019237fb17961756292bb74b01ff62f5e884f1db0607bd11c1735c344be2916a550ab5bfa98a33,0x1cc0762c5a4262567b17289526cff69429527d9bd4a4d76ef6dd3c8127fb5dde01a9d60744c49bfb921b83bde04b9e3,0x29f6b01291b9de3f234e8f19c845a20cc5fc2c2d97b30c5197f39f8ecf7c2ccdf8638a37ded7ec6eab1641b3e343f80b1f51aa4b7791642fa7dbe2b437b,0x4ec53db159cf60e37210b08a457e66237197411936f65bdc049e53a6f1dda4329ce57417f775310b85cf5e6ce937273f0bd790528507e30dd5,0x13468784381ead6e0a59a4e6745706ef2d259023e3f350812759591c278abbf1743857f3919ee70ec50c52dfc22ae4c7a7aae39276e92656a4fd24d079,0xcb3e275a344dde45ce2a55123d5256fa189c5a6b0871de73681f2597ab048aac17be1f7112b27434e24e9e2244f32a56e03aa0113aecdf364879fb61d035aca19e39273b488c2b5061868e1f,0x1a3cdc331baac59af9865b735e4de268c080bc60aa46bc5e19ec9d41e3d151576f98d15051997b58ca347e0dbcd58ba999161837bb38b61088622dba91ed882bf42dc07ba95f2be14c8ad59f8c728f6c2b9d,0x62674eacc30caa159b5a0d3676db78164bb4282c29ef4da5a24871097a845bb1b30c5f2dbd732989487506475ac9b49467424abec3c7a83,0x2d226e904b1a3e4d3196b7f80cd3409facf658c5281fe58e50491c3c558c74239bf189aedd96bd687669123b4ad097c61a9c5086926c2dededd73d97c0f73b8e14b104f5e7b9b1852813,0x159f1132c68bb17ddb0f6a955e211748c17ca2239928d514d92fdc955154cce097c5f6893025224ba13610aee613d1e23962e43d4112339ea1e741f25be54bb6884a794469d944823243e3eadc7438b881251256c544543ca9,0x1142ddc5cd6708cfdc62d3ed222717d9c6ee3d4d6cc5d3107c1cb0bf905a295ceee1c44dbc1c68cb9b3192c8c0799131a4b5a086984ba310ba8db0c59a9c7d6d5f0ab93cb1d,0xd7db1deb3cb93eb2a083d9e258ce4cb2a19197b5e768963980839a72260cfd6c266bfd47b18de899edf4d4f767b2b2c4432f642d874e84e7aab83630ee283f1d7cbd3174993,0xe1ce8d420363fd67e1af0fe74bf91826d3e614d1832938fa1fe603cbc9daa2acc742ff886daee17af2843339c95dbfaa53f9e659a923be938f375f219a194960ccbf,0x5c56d157138e4c6863b0502eeddd096de75ee61589b319f9e01b93779217bd0693379a70d17dc5ee802c31dc24400f38889169d0a5c12cd64ff3fc4c7313cf3442bc8c3af6ac8aec04767d3fc3,0x1057d36e9c2c222c057d83f39ec95bf1cffbb74ad0bc5580e9d6c19d5c8c9040d1ad48c297dae4ebcfdaf39a60d31b7cdcd90917a40dc209e466e93e9e8acf021529b,0x1a533ded7f3363519128ae47d3e6fb0e5bc3931124035d17084a9a80487490589bd2fc9b65ef0bfd8fd6b91a29c082b6ecc5517dee231ed9fc8c505d47c9fc95ef,0x1335a4a1cfd6ad474c351ad1941cabe37ea6f3cd1ff4ff33ddeae0d9895c3d47af62c190cd0e1e16ccc0153f60f34df49527f8174b240691021caa28277c7b227b68554f9,0x15c1d53d6ea360292ea29b26a511f1467db284d8862be7628a896e708c4d145123ff93f0ec6692fd0e131e0b8fa5a1c88cbf8430ef9d16f23,0x1950a90750840d9b69c9bdf4460af4f85b3773b1033e4c45dcd638d6d782d5272f7bfd731ba9845519dfaf34803828a7dfbd0e7b49c39ef140c5067ae801a4ee269,0x261850bda036ffbc74b55bd22793c7622005c24ad14ecb5db3da8f71750840cfd858c5e4d83599b013f0724e83635b13639fe023f0f1343c7a85a1,0x25eec2bf0dc3cc1c42fff2a304b72a2b21bf2fce6677e4ab53dc2dee4d7236656df55f9310e778ead638efa9b622fbb8845b8c07681aa00528147d0eecaf5b4476f2df,0x1e38fcdf10814b9aeaf672738f5cfb7ac6bf9ef466b9cf2a25c1cb6f5244c2924ecaeaba76fc66ce712b46785d8f974c90b73c37f2b9f66b98ef6a09d3b929fa5108bbeebbec3,0x2c1838da3b89955446576949f927a7e3c9a20e032d1fb8ed17053a1dc5cfc8eaa49c415396763a97e8617d82f70415c9a0f015d9c065d222ed6494dcec6c5cbf75ffe15ee53d56972352e5c3aa9,0x56ec568b1b4c2eb4e34f3239081940574fc03cb64199225ab5facf9dd95c61cd74fdcd936049ea6a5a85de9f33b886b1e3444c776f4d7e2225b0e09744140a0262916dce7c6cf,0x4c95b2988bff1aeefda815890899383d9d9320bf8e7c345e41d80d9a38235aab3337486bb61013ad8bf3d7e029e0c85f,0x10924f2d9e4148dd1c6392d731f37e37d2a4dc14245fef6adb8231822eae6d3bb2bc377b35ab444d53077dddc0d116f2d5052804adea15db2ec2c1eacf951dcd6aa82d831,0xf9c42c6e5aa32476168611a28cb01915e62384ac102988a3956e7851069b0f76a60ccf61b30723e2cee6373f2eca50a6002aa5fcce24eb0bd77d2ed5b470f5d,0x3b53769c39635e6944f17075b1f8bb75bce90256078ce63d06220719cfef2a7b1edd32d99446b36fb50f8a19eafe881265d87ce09e7,0x324a36a36682e22e3f981c76c2b344862c27b919a64a5a18f59640977f3a51369d427e6243a9ecb60121db6c470b9d2d3f4de00a8d9678a8baf69bf84af5cca98c8c06d345b453d031,0x1185b600d2e5153ef39519a20f148f36eeeea10437b2a0730df85e285a864d3f9a94242e94f68725926d7a7ccdebd66246c021b895d9faea0ed0143af5,0x8ac905f2891f2908346e6ecd37287a08b1785cf53be39a97add6915e0abbfbbede30a0f6aaf76cb7b6a6a7a36dc1f1d6014d69e54b0f1b4ad491efe0c12cd4f,0x21619595de3722063896b72fa3309ebcde0f3f93a6b6209e4a004d335a49b57635673bfc30db9ae1757b4a78687f2a2e7a34880fe671c601,0xec34b8c05ded846b098916cd21424ef6fd9602adf41b9fd53f806ca068f4f4ecf486cf875210fa87c0631e658e0e8ae04ed31b434a687eaa7280db981ff77e9605c81,0x13ab83df9836c669d8aa3603ae852d30050f7d8c5964a2e841cb18347c955b9ef1cdc1dfff14a2829a35c89,0x2c8c72cec19af3da05d08e6850758ec13b60ad4b7380a9d763d95fd607a89968d1ffa787814d081678840ecc312bd58386a0a5a4ae5df09261e7aa4c0d6b1656ca873ba0a4b5138b,0x9acc4348536aeacc7ae042bb08562515f88bada3243c81e68b0ac96833a9a1921aee939921b15b152277c5ef60be33de47dfdb07d3acfb238c045c4207a4150a9,0x1111c66a374334d9d5e676d06e11b9bbe09a16f2e7b9cf591a4117fc53081dd39bc4437ab179db8ded736e9eec92b239278f7063ed2ebfae3fb03475551e4a0971f29116a2cc3f6d9eef772478135fa6e95,0x76e1a0e19a8624c70e19ada7d709c9f00de3573828de217d4ccc3645fdba20ea56c3890d7fbdd88537378daefe2f265d8117666ff72f9916fbf143912a156ebd22063c75cf87bad3802c3c8363d5,0x232fbcf3abb761d77564ee98a24fc77b1f277aec07f1e1024b9a0d84255c0ecfaee602b4c86fac66576fb3ad604f1c54ce4b1bb5decb5fee9d64525,0x4c71d9c73f94120e946bb7b4887d5d7df8091fdc87ec7274b736321818375d9d5fefb2073524d7636b97a5a6c949680ba7f2ce982a33456512bb2eb72dc32ba3029,0x37f46f86ee75e9502a8d11bc4d881b1407298070e5b8f77a71674856775e0d1aeb7ce11863268e2e3cc0e62f068e7a0e49f26ed9b,0x15f5d9dbfbe2b8d6c976d1b894379ad43114472499f549633bf3f5f91c54aa2a1f2b7cf52890a669f50e3b6f75f8e9dd5e6b4dbdd40c869c3be07ac7d350a21918a68034faf3b6ad196fb7f,0x62a03fbc18c9a6a8d20377814fa8470926f60e789453f61ee37bbe059d142190458a7708267a9b199264dc515c47327391b445c74b74062544fb,0x2cb26b50b702fb9bee0eb30bcc8610888331b9b1628b5f6205b5b8e8f0b27a806b7ddf052fa947eb922206bd88c7d538aeb409d3fd438dd0d0b4bdda21815,0x7c7891f85f4a6a4e683582f9ebc9b951b23620094d3579a1ec7cbb9980407a26fe144a8d2b8497aff2300d89941f7d3667cc74b3f454a4a80b25add00bb138a2c26da941c7a84a61,0x67df12ece74e2249abb959ec0922c9aff027ba306190194888b19ae720d9cf965b0e648a6173ff7ddfc11019945a52af2b8c456024da906d5c46f,0x9518e23db50c51c493fdd4897439050f4b7fd65787f40b17b3f238a3a0203aebf78ac051ace05cf36317b0c08aa479882e4933ac319a00eb1aef4df07b5fe5,0x6bbf364c19963ced6a41466dcb13db2084edc12643cadf06bfeabdca92444cff3191b743c270bd45f39f5222088d3d93c6de5565d93abec217c683c5042e11c61,0xf91fcd9e74518ba25d743379a665dfc8a4f7d2f3a25156b9f4a547bf609c8d4e67ab9adc5515eeef6c0c44cf5f4a5f7d4b2f4aa07d96f506511dd4c79329f624f72265e29cc91caa844dd,0x5af2b6fe1f659d50d15b2a7f974beffe9c1b1463219ca8ba44ce64bef36ea8eb04386cd76f60a66a7bc6cb4f1bee582cb788d62eec410d44ec328e8f86fb227,0x1a8f18d71b58b267df6d7b4758b12767e13eb5e70ea128ebc43db717d33e41e61f871c07e8ba90017fc3c784e706899a13e0fe7ebcfb1457a77e4921d4dae5ad20ae61e4691b,0x2d836a80395ca1a77622b3095732fb8b460f67ae850c523d54a8bb6a4f7491758bb08fbdc309d9bcd72cb90c4486f0034337df82bfffbeb244ac4ca14e929ff9fac50205,0x4cfaba418bdf0dc83ccde783bab9bc14e3aa8d32e95fb1217f87b7593dc58222bbe2900bddb31a83c36b93a8d866cec515803fafcc375a2f245932b47df18ece0a755d49cb39b281901fe7b3,0x4138934240d6490d47e1169447ebc2ccb1e7d6779887709ab0408f32ebd164baa7351508facfa75f2333da7eba3fc2a9701a8e080440f56e93bbc4ae1f9466d8918aefa35d9b,0x146f28314985de7853f311731dcd7908f4747bc29900eed71642c9f6bcb27429a315f3e57d42b0c40480406d83b82e7394195bd44be2397552a40d,0x2783f9ddcea969208150aa32f7ce7b946f6e335dd16a862067918b2e77a66663e14d93b974915303a4984084bbfbf4ed10629481cf7f551c973f0716471,0xd353c67179c6fa639a9b771f5a00c2028c3873a61ad3056a0005f6c502b3fc0a8822a92816b5dff3cce886f4bdbca5a028668566875c574f3537c6337a030b59,0x21ce0c10263d891d17c3d2d1a7e6bb16dcc9bc4c1f5f557ff5e8d0e962486c83d9548d5999212074a3ca1d9cadbb847979dca4e532080214a4e9e763f92194fbd1aa8a21,0xa5d521375efbe1a60b208b57207c8557928d28cda5e8d2c0b602795299f2f7e3513ad3eeb9d796bac2acc789a2cd3f3258ead14dcb8fa3a2c248419f52ddafa9d3fc483d28d,0x4bb3522562a57303737a111be6c4d8bbc443f35bb257b154731b9f3f6f1fd6dbbb1ba72d68572ac013710c15fa20e0a54e33048f67efca4e4ab2bf8d980d6d6411522aac2e729c74c5e07ba7,0xe6d4de2597c91b74a92cb713640c9ea5f94d1717a0c31e83880a71da7583cde3bed94fc11aaebe8146f94a69d4e71eb2bb3413a24666378b523ce0c0bf9dd61abee7b95d2b08e5ae60eb000655,0x14ae88fe6f22ff6e2aefe4aa12e20dfe429034f9c7666a9d6920f11742a764540c93c4f5d01b3f358f8fcdd3d95211d7c0e627505eff9,0x46c1b9c3354fedcee6b0d64ef59e9a1b80ee41063005d5923dad16dc762fdc397e803dcd81f041a34d2e5017,0x30752979d83f35b567143e5eab16ff652db3ca456e99b33d066d207b1b7224e5d7d4857a882ba3b19c3ea4e4a2276e1e165b373c4d897e0edb5,0x2b622729c73c513b9fe3f1156194c47eec35a39bdbd30538943f204c7d6826b974d984caa5437847a00805027817fb87c4404c256c315079db8f809d09,0x47fb210b7339fe2360d92322d555cc17603ebbf2395296cde9c752c4577b7cc42b7918699d8164aff57a2b58b73b7d8b32f076a3505c957f126c2fd5b5d7708db84b006fc6da78ebe6060b5,0x219703de98193e7d30434c51efa8757f09671ce3eb70afb784ee049554accb07cda1a9d0209777feecc46d20db2030135d5c73e1010ad6b2d218f9f0d6e5e23e8bb40eb60a237bac09827,0x85622a4f86f90c7a5d318912179d3890daf37893490aefa7a57e747cc76595a4dccbaefb8ef75c49db1d8cef8c09f99362af9f347340ce6d2efe16b9573fc8f9b8b,0x2bf28c2573888af3fbd568849374b8ce9edaa5f9006111e6dfe3156a2be4813d15240d8afb5ccada03f72b5a38d6451e6275bd3a230fe0b58155b1,0x1ddab08f94a5789bcbe77dff082bd67832b5beb4e37012e61a48e08e5aa633dd16723f49275dc20c8df89b2b3beeb721551fff3935dde069f5b119e5ba5d6acbacff1bf32b41baab795f20affbfe4b24ec695b31,0xb1757a06b804a513b217f96b8d65a0758a6f4adb9e7166a895aa2fd706c7fc8a077df1dc9464a18d7d292c85c121db3770771b0351ad,0xba978a6dc18cf2ee66ecf2a472c784c13fd0e1b063a13a73e1d89b83066e14367b1e81d9290eff,0x102f4b5b5509b3f944fd6f83b17445ff299d2801d709b99869e0cdb1cf1d020663271ef3ea1bc3b59fda4a88ffbcce204cb17640dfb5a255d04db62c61dd6834c4d70f169813e1fae71241c11,0x11e2154a414d6dbcb86d0c03ae6f9c65cd22ac64281ffed0be85857a2f2f7eb72dd1ed5ffd31ea49d591a34378c586e02d90135d334b32369fbd4470089921e2e5ff57,0x3308c27e78bcaf53bc423b84fe31f21d1a55f30b97ae282810664aa6d83c14a14d34fa006244a9fe209d201ebb463920a2aa9d0504e1119a85b7b18faf77a104bb9eb45eb7,0x1ae78c0cff94209f9334163ed0354d4d3cda88853d0d9f58f6821d8b940bd74f828f14f788d2af303f0471e5f7f83122eae30feaa8e2ec5ffe7caef01,0x624279294bb9c89255bcb37db88d8347d312ba1be26c52cc63509d8b8a7a15c0232cda53b537bd82176765e9e2737b4ae15d87688f6e48473057856a03ee76f,0x2bac0d0fe43de3c99669191a8fc3ea6ebdf16b6e9ae7c4b77369cbb9fb3080bb1a5e12e7cbeaa9ccb8bbee95c1b084639b1fe768720f89,0x558ee50b536c84bd96bae80f1d884aa36777138dbbd17ac0152671d6c2d030119849f33b98caa17ccf5bca9cd2f677b7838358a8e0c83008e8416d2a12b96a9e79cd20a6176285,0x5230bb2c90bb522801090f70ee9902edc0a27d6e50357470a3a9f667dc967cd250f1a8a2afb65b84a4e4df3db028730965ab63124284f4645f3d9cb46fd,0x1ae38626e4f999ecd222ac851e5499c66c81e1a7d9c138ba1e19264c9598a3d9ea820f9951face32fead0c1064c95ec8b885d0b6d2f088fc916d654d61389f209e59760631dee8889b44836f6519b7,0x9164604b7cc80008747c5afd245c5059df61eca373117198d69dcaf3ebbf12b7b72a0f33ca6a870b27a326a51d0a3949c131b81f3250066389fd3ec372b5,0x195e5b2985f582163104dd3a880a494b036375939241e1472f40990d53ab7ede41f586bed4ac5fb87ff931ef712bda79380b8a2d,0x64ab148144c6b4f7d9d20d295a11d4aa2dd06f4214d54b9937ab5c05cc4c073fefe8e597b02e6b76f9b359d4d4f0f9,0xfd27a537314a74c6dc69303fbc4677484e124bc363c3de435d4ffef8f5e390c8ac99b6380d6087a6575bb4f6396ee300b5fa8c975bf35f,0x181815199fb7eeaaa759965d5c89cb41589a0369602881d91322a14f37dee717dd262f987d6606c19e509713df00c202e62272080bdd66205fdf76e7782a115,0x5776294c3116b37245e9b3a3a6105562ac2d94a040f0293f407eb233e7d84968c41d49c53ecfed7c27d636f2f8f40779cc8e7cb853b9416e705e9f87c35e2709d7a08d,0x1a2229f31ba40dce944c14a1c4bbff0e0433781fe8433062389cd38bca57e2433e536d30cd455db62cb2cb7e64f5db8a11fa456a0caa15cc7373128cc1,0x5068a7016ceb257aec4232dec4e819d5b7c8eac16bdec1dd2ba3aa8febeb5fff85a19aeeb56e3ab9fabdf7475cac146b236e431c4c3f37c5a7d734ff9ebfc13983c349556adecc4482df,0x16937ab361decca06a8c2271f01a75257b647bcfe437fb33736de5c5f917e16cfb467244a13f31698b905405bdcb1d2c9a00503fdb1c44390ffa14f3148c2309c5215ab464875136a7e5a0211a477b5172b1369ad,0x15ab42a24cb7bd3a95e4ed923d08461ed5c3a5cf35eeb2c7dc94c839f6782129f7613b539d65229c48462cbf5b8c57d4f44a81816e2fc9d642113cd3389ab639,0x21114e48edc674739ff095e03d651cc92eb973ebab23a9bf819272908afd9828ef18e8c9380b86af04fcc99a86e8ac37ca9e9abace144cc9e24964910fa6b70483631d005cce837ad6ce4d760a0c66b593b6192f07bcd3,0x3f8cb1c39c19914980929c772615a7e18ffeb77f2232694381d58a6a050408198443cb0e10ad743e3bd527b88bc5e45cdf7b12503994e328efaf631fe4e8576e1b02a93df01d1,0x9ac61c7d0a44aa090bf25ba0ff1d96bd1b8045d52570224d084f152c883a024cdd84bd7077474e0a34a7b75ac0d8f8b2b84c4cf720a18a96ab0c7093b296182e817b84eb65250e9b2f0f,0x82707fd279c5174fec4a98205f8d0b595fefa30a043a1bd93dfe68c0b24a89ebdd451ac7ed16df6c273cd6ea003e7a449d81740f7a805d6fde8e34cdbd2d2e456bb,0x84a5a5709b257bb021c713ea8e0086c9071bf91db10b3d71c90ec7c3be4a975009062a549f56e7f3287e2e85e576a21fd4af2b9c34f3f99e4df57c6f,0x1029a0759dd48e908ce61c1997572357cea0fa828cff2e0e4e839783021c10b5e3db47f477684825a8de681f9ed5daab3c69f9e81f55b286778aec12a6c64998de9067db29d,0x14f5876c51e5510ea60d38173389825a4c444e434762ca4cf093c0fd5c91158aa72dc2c72574d3199d6d412de5ecf040479128b13b128bb4c1435e8bf79e4a795dd,0xb099aece316c5957e2101f5a686d06865088dc8fad1056bbb703b2bafaa4d01cc2921385e18450a52cef2ac67d414e21f9e3c109fe8c138c9c3559b4f0c561,0x7f2d88995427f35b216c8b58b2f265177eb785a3e80d094559eeb7462e5cf18476dffd3660d6f136bd36a7722974aa2b2300313193283938fd1ba907,0x795ece52c082d971744cf83e974dc43ce7b16aed0a07b48ebbfec1a1649e8f5de28fda5948aa3ed18be4c328398cc711e7ab4de53fab768bbdeb6dd501,0x741612fecef9817eb77b862c984c32a0c94da48306fc6921655dbb53b53ff291e72f310378921450f4dd5e18219df4c26b,0x45ef1fcd2a1b8ae35a433f918ad56c9bb62af393ae47d57b0f432136cad67511fc4074c0a5428e9ae0c5c092ccae1344fcea913ee722124b9c0ec7c1d01fed5,0x4008b3341fd7af279cc6689f1abe9bf0d91cbfd5e487413f0031e18e6256ae43a79eb5adc2b0c37b9588b72d25b48472cab5c23e54069752f9b1ccda99367beab4f6bd533,0x73f371496b13cec69e2d3e0c3ecbade3765a1d260aceb06aaf4ca492593adeb65d6be092ed96fb79c5d0323261fb122e76d551118db3d38dc011bc7340f41de6988a0c29,0x23033832f1a57a8c100374b7f9a8f363462d616f98541ab57bff45247654f269d97374fbd7431102d06a86f87fe9064ebdff89aee9fe34b059915b8a5d09b44e3559cbcd,0x1bbca448d925862257eca1be09186222abddf828430bfc969836267a35c42a70a09041a4ca95d2113559a543292479da8a6e746caeee4dd62ff9c763a73d97d7,0x2a0ab49c998d11d85d7708e11be092b0305178708f05f38563eb7a441fb7f079c2242df17925cf8ec64b95cdf44dea467a2c193e3b8b8c3ff805b6a3e89a6edc433d7f,0x311721e456d03c51b49b05ff92c62b5293ee1cd6012e275d679fedb38be148a66afead6bf83970e5c1b5beb1a25a999e76b5a141355337a94b09395f574d7,0x1660c043c902823f388c51ce8081b56878dde31c32252413e0c3cc330254077426844866ff518210723d737334b6f8ea188809c56e9aabd,0x4788a86bd8405b1c8fc5561b5f471d93a923002c40b9d967a2efc37357ce35128006e6ce9931b9fe15831978cdb5237d9a5555d13621aad703,0x16b51623b8f324baf34be9de80c117e9f5f579dd5c7a78abca8588c7a9812fd105b20d502b26093d3fd02835044b302d0808f417f6d80334f4e35c0648ffabec17484ab78e249878635f2d5f01bf3b3a1f03ca2c4f,0xf3fdce6cb74ef80dd0a39fd211859d516687c582af32e99aad45e8355efd687773a59b58219aa34da1e52e671a6f673b916e9efdd,0xcfd8d75e505ead7c314a2b94d968e5bb5b624ea40d910cccb643f569baed1203183224b1f8572c303da1c59501e714d12e9c83374beaffca1af5c5c90dbf8c31d41e7,0xc09f1e1bbe4df8b12045f79dd45f65d90d1ab3feb068f42c67ebbb87d3d9a4e2f1edf2f92ca99a49cb3cfa416be517d31b57e0c12455bb1,0x3155241e82e3e7b1b2a610f990a817c06f4a33b3a12dd08a33a109067fb9d7ebc6d77f7aac8f1b4576ba20249f11cc437bd4cd756d4179e357ce9aad6ad63313061,0xaa964926cae903005894e988c3a2ed36d2bf9a9d8f4decdcd1d6cab732580de25abe4bf2c37183b37f8ba412adad31eb88aaf8ab8ede9213ded46c877356401405333341e527ef9eb9e268bf82f74b67dc6ca3286316862375,0x129b156c97096ac2f08201db6071af5e720e71375937d7146b2fa4db81c825336257fc2d9a0dae296905f63e1079615621fadb54fa04c7789e72dc3edced932c48cd257feeffca7,0x1eb865338640e157806fa9a35021a6f8f63e714640c76a5f182ae98f7ec9ab52122758b6d26c38a038b93949bb0279222344a275d3,0x19c5393a78cdbbe22b73679f5f3cb5d825ab91d9e2f3e32f5f822701595ea1eafca302d2d754257bc6c1cdd637952dd6f4dac0d5fc8107eeec08762c8c687ce52b1b55507b9d8b5824f75377e019b,0x3cf379f1f362b570c021a2cb007a17da974d4e94c73ae1b6ad165f3b9342c34b46af61404808a4ed598bfbfecb7043b11ebe3573c2c07fde1a18571c2579a2898269a8dcb,0x4d02133bcd9093d64e6d30df442fcf43145769b59baf44cb068d561605ac5aa38b9afad520c2a86332ff746b507e206e6265d23decc16b814671f45508a2260708cb13e274a76d7e6fb83cde27ae5ec5,0x10f2e9f97c5730f2be3f3d0d2b30560b198a91101457b2a71b0dfcff7591dddf7d04bc171fce5b61251f82c056f8e12086df7954d41740a5e5f71920265bd46ac12b791af,0x26e01901950d4b481b4b3fc20e2738a9abf9b7b4f92f6e2841c1d2b8cc2be0ecbec05eae39fedcae730039a2c9d4045b1efa102191e7ce7da1f2d5fc2ba6962b7f2ab,0x4f6f3dc85c3c21684acf713631b65635887f3fbc03595c707bcff0bba16e59167136fded692f518a4d414b60ba467d60f3b8d3d5564b3941043f0683e04aa3332cb,0x37aebc018fb8dc70f1a75d028d9bb435b799c34f9ff9cd8c9f60823eefac5e0bfcd6f66083ee52a5660f4162ae7206dda93a0ba1ab0678e4b29721ad0295e536d40eba09948e86519049,0x9447e83e778b4953aab325a1080de89a9ceca98560721d064a744c7962b1135d959549fe897fd4b0e0b9c5b8b159654b69ec35f47097d7d8e48b8c68cef101c619d,0x10919566944edd578c6a22cb481a2006894cdc89d7dbe46220dc78b39cd9eb8bfe681eebfd146b389e5f44d67db55f3d2e11c63951ed,0x156006612b7a05f7135a1617061faea7ed5aeaed6e2807ca6fdd06110dbb1b9cb434cb751b3a177504e98e7f37d0069e0f1067c7a10f8aa65aeb74545eb80d29c56a4dfdac3ee0a3a82b41ab34ee9b5,0xc6a96d082c39eb92964d6f8ff79a3f333a17f6a9b5da5f155c9e2b632cda60dc770f50fe26583e253926a3e3a861427df2168e565f9357f7f,0x11ac0de082c0dd46c680d70a00a94b826a9b5ae46234b829a1eae24f08c042a32b16c4cfe0f66910d7520fc249eccfed98bbc84885961d5bfe5183800b8547657838db03fa3c546f44f61eeef9fbb5,0x359a94886c9aa7e2ab288612e3be930a91fbd2811262ca3f6a145edb89e81f24c409771cc5d136a4890878c3135ff1d4c675cdf6eef3a59332d953edca82e9c57ab791,0x4ac43792dccfb3379b60631f99ac4e24258cfd890cfdfb1275e14b1aab50ce5b0b8179bf3868d1a43ca9fa678df01913cdcc34d9766d9ac3d6359459e89018cb89dcc4bf436480c1c6fe8445a9dd9827bf4f103536bba0710c01129f4f,0x12bec6a63fa5d115bf68639023a22b603b73cff865d723c18622c235cbadfc7e6b133c1bcf865fa50da09c41eaf4a1041165a124c622d48aeba58c894f1229501,0xc80cf72bc67f9b0fae12836683db7f2698541f04c131512f4d10f36dde18d152973ef3faf40c31caf8cdc2c80dae5d5bc701a115b89fe7f70095758da74846592faac7,0x3d527699527a404ff64d5707e13a5374e4a7e0fd190032cb90f7bdfcf0f474910fa675dcba9f93c739087908bdcdf1fe6332ccdb9,0x7cdf154d2d11f9aff26f5a8c34ffc11408cee8aa472228b249858e3938959744e2a372e2673308d906edd645e52e09760a8b319c5ede230330ca90161305e41c5645307106490d,0xf7dd0bad326f850cf65fcd65923081159ff4520ccaac363cecc5f384375fbd033466613adf8f6dafd5312365e92d12145936ada00214a60ac675e2d7d,0x26634801fb7ab5937b6459613a82f02199971235fc04b0b30f4146d410b7a1fea814a423420eafbe7ff6f2f6e0e5a0325361a835e97e57a6c1f8d5cf104d6b57ca0e69c2a23dea6dd4923fc422d,0x466d7e50053b430ede7f9b7ab4a64ea264a478f0aa3d611b1a59c358f399950eb43cea563d20a0bbd6fb1f5fe237a029ffdcc00a15b56ba3f,0x1b503de73d08de040c4761ea6bd1fc929563295bb5a4f7ba2371af312760f13415748e79a1e7dbbcf582e38581c149afdfa4378c9703fab4983,0x1c5cca3b3f16c0d2dd06953c02bb9edc3357c93a51f10aa1018080fe3ff0a10073d0d021c758ff4bb1db3cac1bd0c66bd625207cb6e3b8ff02768b1fac4635242c50d926353c52f7305f,0x6e365cbc35a3245b1577f9c1a1b23c40e21bdd244f090471f72335fcef1b6d31238c6d5576f74531dddb9053fcd5aa3e681957e15ab3c0d48ae2405d96fb2773a585c77d3da928b4b6d9,0x13f7ce08c534e145ee279a5a0bc9ede24df8813b1d005e3a37510f6bdc25e5b7d8d6b44345a6a2794b82f8e8a4cd8bddfc1ba57b57a3651ff3c3efe4205,0x268e94e9f66d95ce0cbcccfc4514ecf266639e27b4da2d9614b2fb0c1f1082cbfc41b13f993a187f9bd3e0f89dce788af22f42fec1642cf6aeefedfa6c9dc7bdf1,0xde1412623ce373feff9bd8ef4c253abd0ae01a59c757b1c95554d661660113c428136b2f1d1195b420e3e33610fd8a30ef7600e6104b429f2dd5bc9ecb65cd94a0dbaf0d87e870eae296e3236c1bd93c00ef300fbecd85ba563c6a5,0x18094bddadab6c4c4d592b01d83a63b42bdb2c16c17c06813ac74750ac6c83e23de5fc89c5fb80cc7cae2f7729963700fcefb34eb4d82f5,0x6202dfa5b2f9496aaefddffe4fbb7c0321636424be190cd996ff842edcd2ac0ce642ab735747b1c296cc56b19a6cf823fde796a36c3dbdcf473cb4a6cb5cfd6229406aa47ee0c736faa9,0x75f77c21a6cd2ad790cc2102b411bc9c59f882afc4d3fbc4fc98fa841021aef297199251d1a39fb78106aa5cec0a6ff0d7ab1b9bc7c74700fa6c1c650ed551c75871f11f,0x8af0da83cb45d425ba55c464a53a71a226ce751c460635ed0598a935561dcba70bc36802f0aeeb3a2b42afc2820155068343684813f373fb9921c2408c0e486a14ded426ef,0x209a120a007b8c6b0602f6f84f0a7f4c86178b81c54e360aa4f1cc72e8140ac1241cfd599d88f52bed47dd991a85854beb79a3e775097f09569d9a0a1335159facb41,0x3a647ddfebc4e274afb30edd6149c2ef081202d3f4748672cb1ad0d9fbf5de968ba1500e130871814702130c4c58f30e953c0b74c351f5,0x151283e7e17fa9f469d5649f71c981f837dceb14b9cbebdb2c9e37d294a85df96d829ef99a12be0714e2091526eb1f35f23bd7b45bbcbe5e437a85b5d4faf4db404a6448637dcc579dff8c72d,0x1052e67930ea670286c5cbcde4da66525e5b3682e0cab6254c802d7e21e62c5c448ed0f61ffe4cacde83546c6c7b6eb93fb067f7f1ce63dd9ea6d39ab443498e9dd840faeb6a178df,0x1b51829d2a51deb45e012fce10bde311114cfd0e9b210347e7ea32981e5d2087548c2581ff7e0aa1f65fb68ab2aae12b1ebec407f2f3f139949d10dba67821dc6b4db,0x2c4b94e4c088784245165a6b6c1073cafc6e486be865188b47bb72566562bd54a96ec69c4804af183951bc2ae9bfc0552c4983a18a9f22d,0x7cff3987f2355f2d27192eac2605f3b0285a5207d8cc6d475a5460fe39d83cf9be31e77b0d73f37d8f858b568a8fa9c7f7f42d92f5ad0e7,0x56b6b79692a52668e5a9d3f39e7e4ed01882881748cd0b38a8832f1e1f51f859ad84b195421bc94b9021c6068e22843770550f0415070a3a530aed599ec95d,0x5e1520cdd6f05c0d789e152c89142ca9659aa4bd715cf62b1efa50f40d3372dd5e50fb82e23600b8c13f4f53c0ced08d8920becc5c3a796bde7ccd0a70ff387c9532e5900ede8d2104a71d2110779638fdcb439f,0x9568019d05d2f04723b4e9c27fe9652dc232fdde7b87f5e77bccdef0834d57400f481ca3e73ac4a08d0227d5c144cceb857afb672469073407829fa2d3ac3d,0x46f269cf3508ac0873abbf5fd8cb96f90449bc608b647af22c244f9a2461b6f41d324cd6a37261ac9c14cf4cfbea3d5a152c4b587043776e7534302f3cf7fef0d6009,0xa0fb8db1e7b9c71a72cff6c9a348cbefad289389223ebe5fab0b327a6060057d69a21adb120c602aead5dcf7d7cc95761ae20a03925c355d7e541e7,0x140c1c01b9ec048ff9b62b45e938588ec65744fef647de462c38d3f3b38b25669ffbcf451d1df38f04a5cda377f17d445dd3bc0ff800c3dd90195db0671fdafcbb220b7df39343e6f16fc68477f1c3759c71e6b33,0x13b78e7bc9e031efb93dcabddbee04c468a7d37447ceb34dc2a1003f910a99c16005ce2607dbf4eb79ece181ef787e9f664f3278b3fd279a228e65022295415d721abf922c6404180ec3ffa093,0xdcfc148e80744a079f25f5fdc01ac50948f53ca6857304f1cb5a8bd2675fa199694d168b241d583ec63d61e48433d035e05a96b599a46de4592548be240a290033e3,0x15fc1b1a1884ef4494c91a83cce02478c8ed51bc205b6bd5d94238396602b185bfea5dc3480f4a76a1a6f22a0b2feda168c70bf2f8d3c92ded9dc7be70607b96b4e0a77484e0e1,0x395fbaa8498be51de55a659f466d00277b4db0cf049c4f4b7ee9fca6e6d1397ba0769794b92a146b23dea58dab42bdd82001f66d78efa1ffab07679d0f52c80515a8d53af8fca6452e41eb6288ca6a4c305e88614c2243219cd7,0x90d4cc4410b3a3c213aa97cb8f89e811e1a16b3e70b92ca002e8c57a376a9f6de9323c238353af2225b4e6a30e53fd10e139729c409ccf0bdb387e018e916df0d5b2c700cebd6e0052a3c08733543,0x3643aabb06dc52aff1da9eaa8413f8221533097177153dd9c78df26784ca2bfae65c90a45e12ffd87c5714045c6a621,0x1abc2cb13bed74f2cba6d8e0bcdfc8bd0684af9d443901a3280b830889090c21f3c74f2d6847d632f659ca8ad1c960e51ed7bb970deb2f51ed06e4edf,0xeb565a8fe0aa0d32648527eefdc6c5c1268d70be3db4bea5b6711be95b68546c69ac731a1ec7d4b3124849909ef2d956abefd8e5fa7c8e38a63d72b6bde87d9947f66b770b592809c3da55cd432c09721f315188b09ad7fb287b9283,0x6d22c77e831016fd9b77d8b7bb27d3671aa6ed81eb4cf5b8b8b84c7e76f8325897107f843f4c0927f886cd6c2701cb378e6445e34a260b9628f322bb6b5b0f4bb4649a4ec07ef1d4b81c4feeea8615f9dbb5b,0x1]
def wheel1 : Array ℕ := #[0x35f07,0x55b9,0x564de3,0x11a3,0xff,0x2094f,0x56b8f,0x15,0x136b81,0x69,0x11a3,0x3b02b,0x101fd,0xa6ef,0x173,0xf,0x69,0x69,0x33,0x1b3,0x3079b,0x10169,0xf,0xc3f,0xaf5,0x2a9,0x285,0xcb7,0x15,0x21,0x3,0x2f7,0x3e02b,0x11d,0xf11,0x3,0x3210c84f,0x3,0x23,0x7f5,0x27,0x3,0x285,0x3,0x1b3,0x185b,0x5b,0x247,0xf2d,0x1d7,0x15,0xf,0x135,0x27,0x3,0x1d1,0xf,0xa5,0x261,0x29,0x21]
def wheel2 : Array ℕ := #[0x1f,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1]
def factor (p : ℕ) : ℕ :=
  let g := Nat.gcd p (wheel0[p%251]?.getD 1)
  if g != p then g else
    let g := Nat.gcd p (wheel1[p/251%61]?.getD 1)
    if g != p then g else
      let g := Nat.gcd p (wheel2[p%31]?.getD 1)
      g
theorem factor_dvd (p : ℕ) : factor p ∣ p := by
  simp only [factor]
  repeat' split
  all_goals exact Nat.gcd_dvd_left _ _
end OMA.FortySevenH2Wheels

/- Compact hints for the terminal arithmetic catalogues. -/
namespace OMA.FortySevenNo127PairHints
open FortySevenCompact ElevenCensusReplay
def primeAt0 : Array ℕ := #[563,743,751,991,1123,1487,1951,0x8cb,0x9e3,0xb9b,0xd3f,0xf7f,0x11a1,0x13bb,0x16c3,0x1777,0x17e9,0x17ff,0x19ab,0x1a7d,0x1bbf,0x1ef7,0x1efd,0x1fff,0x232f,0x2333,0x247f,0x2777,0x28c1,0x2ccb,0x2e7f,0x2fd1]
def primeAt1 : Array ℕ := #[0x3509,0x359b,0x377f,0x3cdf,0x3cf7,0x3ffd,0x465d,0x467f,0x5b0f,0x5b4b,0x5fa1,0x5ffb,0x648d,0x69c5,0x6caf,0x79b1,0x79ff,0x8cc5,0x9af3,0xb69f,0xb6ef,0xbf5f,0xc8a1,0xc919,0xd27f,0xddf5,0xddfb,0xf7e7,0xf7ff,0x1195f,0x11a1f,0x1352b]
def primeAt2 : Array ℕ := #[0x135e5,0x13bbf,0x17e87,0x17eff,0x1a4fd,0x1efdf,0x1ffff,0x23327,0x247ff,0x2fd7f,0x2ffe7,0x3c067,0x3cf7f,0x3ffdf,0x430eb,0x4667f,0x467ff,0x4eeb3,0x598c3,0x5fa1f,0x5ffb7,0x65f5f,0x6c865,0x6caff,0x6e959,0x79edf,0x7bffd,0x7ffbd,0x7ffff,0x8c143,0x8cc9f,0x8cffb]
def primeAt3 : Array ℕ := #[0x9af3f,0x9dded,0x9ddf3,0xb6e7f,0xbbfff,0xbf43d,0xbf47f,0xbffff,0xd27ff,0xdd269,0xdd6bf,0xddfbf,0xf7e7f,0xfff7f,0xffffd,0x118bf7,0x11989f,0x119fff,0x11ac49,0x16d12f,0x16d20f,0x17e87f,0x17efff,0x1910f5,0x197d7f,0x1a4ffd,0x1a5fff,0x1b2197,0x1bb5ff,0x1ffefd,0x269857,0x26ae29]
def primeAt4 : Array ℕ := #[0x26bcff,0x2cb6e1,0x2d787f,0x2fd7ff,0x2ffff9,0x324067,0x349fff,0x3c067f,0x3cf7ff,0x3fffdf,0x599479,0x5ddfff,0x5fa1e7,0x5fffed,0x6e9347,0x73f01f,0x7bf3f7,0x7bffc1,0x7bffdf,0x8cc47f,0x9af2f7,0xa3067f,0xb6897f,0xd3277f,0xf7ffbd,0xffffdf,0x119fbff,0x1357e7f,0x135e7f7,0x17ebdff,0x17fefff,0x197d517]
def primeAt5 : Array ℕ := #[0x1a64d7f,0x1efff7f,0x1efffc1,0x1ffe7ff,0x1fffef7,0x2316a9f,0x233f5ff,0x2343b5f,0x247ffff,0x2da25ff,0x2e5901f,0x2eedfff,0x2eefff7,0x2fd0dff,0x33b51ad,0x349ffff,0x34bffdf,0x36432df,0x3657fb5,0x3cf6f7f,0x3cfff7f,0x3deffdf,0x3dffef7,0x3fffdff,0x463ac8f,0x465dfff,0x467ead7,0x49b0d45,0x49fdab5,0x4eef9bf,0x516828d,0x5cb27ff]
def primeAt6 : Array ℕ := #[0x5ddffed,0x5dfd0ff,0x5faffdf,0x6caffff,0x6ceddff,0x6efb5b5,0x79efdff,0x8cfb1d7,0x8cffbff,0x8d6f6df,0x93fb5ff,0xbbbffdf,0xbbfa1fd,0xbf43cdf,0xbfff9c9,0xd27ffff,0xf363fb5,0xf3dffff,0xf3fffdf,0xf7ffbdf,0x119737ff,0x123f7fff,0x127f675f,0x127ffc87,0x165b131f,0x16651dd7,0x16bc3a21,0x16d037fd,0x1a5f2b59,0x1a5ffef7,0x1a64ee7f,0x1b492f6d]
def primeAt7 : Array ℕ := #[0x1cfc0f8d,0x1d01cc7f,0x1e6c487f,0x1e6c7c87,0x1e6f0115,0x1e7bfffd,0x1fffeff7,0x231fafff,0x247ff927,0x26bcffff,0x28aaba7f,0x2cca3b65,0x2da11aff,0x2fd0f7ff,0x2fd7bfdf,0x2fffe727,0x32ed7b17,0x374acfb5,0x39f7f967,0x3cf5245f,0x3cfff85f,0x3fffdedf,0x463f5fdf,0x48fff6df,0x4eef9bff,0x515575ff,0x5af0a21f,0x5af0dfff,0x5b1c5b7f,0x5ddfffff,0x697fffff,0x6e959fff]
def primeAt8 : Array ℕ := #[0x73f4a67f,0x73fcd467,0x79efdfff,0x79ffffff,0x7bffdedf,0x7fffe7ff,0x7fffffff,0x8ccbffff,0x93f90fb5,0x9af3ffff,0x9d5bb09f,0xa2b6c5ff,0xa2cd90ff,0xbbf9f0ff,0xbbfa1fdf,0xbbffa1fd,0xbbffe7c3,0xbf47ffff,0xbf5fffff,0xc887acb5,0xd3787077,0xd95934ff,0xd95fed7f,0xf3dfffff,0xfff38005,0x118ebb0ff,0x11abbbcc7,0x123ff68dd,0x127f650f7,0x135e7fff7,0x13b4a0ac7,0x165b70a21]
def primeAt9 : Array ℕ := #[0x1777fb997,0x17e87ffff,0x17e8ffdff,0x17eb37a77,0x1a5ff2667,0x1cf14c4cf,0x1e7b7bf7f,0x1ffefdfff,0x233f56b7f,0x235bf6727,0x247ecc007,0x26bcfe7c3,0x289a15ad3,0x2eee84197,0x2eefe887f,0x2eefff7ff,0x2fd7a8141,0x3221e9fff,0x32f57f695,0x33c50b9ff,0x377efffff,0x3c06127ff,0x3cf7eff7f,0x3cf7fffff,0x3dfdd001f,0x463af7f7f,0x49fdab5ff,0x49fdaff7f,0x49fff675f,0x598c2f7ff,0x5cb203cfd,0x5dfd0fef7]
def primeAt10 : Array ℕ := #[0x5dfd0ffff,0x5fac6a981,0x5face2807,0x69ba6e683,0x6ef881303,0x6efa5e70b,0x79ea489ff,0x8c5fb7fff,0x93fb521ff,0x93fb56bfd,0x9a5ac9111,0xbbffa1fdf,0xbf43dffff,0xbf43ffdff,0xbf5ffffff,0xc887ac307,0xcbea8bf7f,0xd27e7ffff,0xd626fd4a7,0xd626fdb7f,0xda48d7501,0xffff7ffff,0x127ffd9d7f,0x16d0f4260b,0x1777440001,0x1777ffbdff,0x177ffdffff,0x17ebdfffff,0x1e7b0c1fff,0x1efff7bdff,0x1ffefdffff,0x1fffef7fff]
def primeAt11 : Array ℕ := #[0x2316a99459,0x247fed1b9f,0x34bffdffff,0x34dd283fff,0x377c440fff,0x3c0636ffdf,0x3cf7ffffff,0x3ffde0007f,0x3ffde7ffff,0x463af7f7ff,0x48ffffff6d,0x5fa1e7ffff,0x5facf9877f,0x693bec2811,0x693c0e8c27,0x693c1bb41f,0x693ffdffff,0x6cac9a77ff,0x79ea489fff,0x79ec307fff,0x7bffdef7ff,0x7ffbdfffff,0x93ffb5ffff,0xb96407bdff,0xbbbffdffff,0xbbffeffff7,0xd2fff7ffff,0xd2fffffe59,0xf019ed9fff,0xf3dfffffff,0xffff7fffff,0x123ff7fffff]
def primeAt12 : Array ℕ := #[0x16d08d1103f,0x177f41cbfff,0x1bbefacc2ff,0x1fffeff7fff,0x26bcfedffff,0x26bcfffffff,0x49fda90ff7f,0x49ffdafffb5,0x5ddffef7fff,0x5dffd0e58ff,0x697ff2667ff,0x7ffbf7fffb7,0x7fffe7fffff,0x93ffecebdff,0xf3dffffffff,0xf7f6e3085ff,0x1fffef6f7fff,0x2eefff7fffff,0x3fffdfedffff,0xbbbffdefffdf,0x123ffff7fffff,0x3ffdfbfffdb7f,0x48ffda3c00107,0x48fff2300005f,0x5cb203deff7ff,0xb96407bdfefdf]
def primeAt (i : ℕ) : ℕ :=
  if i<192 then if i<96 then if i<32 then primeAt0[i%32]?.getD 0 else if i<64 then primeAt1[i%32]?.getD 0 else primeAt2[i%32]?.getD 0 else if i<128 then primeAt3[i%32]?.getD 0 else if i<160 then primeAt4[i%32]?.getD 0 else primeAt5[i%32]?.getD 0 else if i<288 then if i<224 then primeAt6[i%32]?.getD 0 else if i<256 then primeAt7[i%32]?.getD 0 else primeAt8[i%32]?.getD 0 else if i<352 then if i<320 then primeAt9[i%32]?.getD 0 else primeAt10[i%32]?.getD 0 else if i<384 then primeAt11[i%32]?.getD 0 else primeAt12[i%32]?.getD 0
def entryAt0 : Array ℕ := #[0,1052,372,736,552,0x45224,0x2e970,444,152,616,1053,840,492,772,516,560,564,1120,984,420,1408,284,1552,1588,0x379b8,296,504,0x379a4,1432,228,628,0x2e96c]
def entryAt1 : Array ℕ := #[660,440,128,96,756,924,0x842e971,676,780,0x13080,1160,460,0x54a94,1416,1220,1164,704,200,44,620,312,0x30974,0x88c38,0x87c1d,172,240,1132,0x2e971,0x4f268,737,0x27134,548]
def entryAt2 : Array ℕ := #[0x8a44a18,536,1264,1520,1332,0x9bc1d,1272,1320,64,0x15898,1228,0x37175,816,0x46228,1016,1352,1404,1624,640,1388,1248,1380,0x73b98,156,260,0x37198,0x4ea68,1092,1088,0x8b41d,0x8541c,204]
def entryAt3 : Array ℕ := #[0x451ec,24,0xa94cd,0x5d2e16c,364,0x8a2e971,0x8a37175,0x60ae0,1536,0x61b04,0x4e6571385c1d,0x2571385c1d,561,0x6f371a4,524,1492,956,1384,1276,1616,1440,832,0x5e2e91d,0x45175,716,404,760,532,276,0x391b0c85fad1,1428,1532]
def entryAt4 : Array ℕ := #[0xf66e2e939,888,776,752,0x8f45225,952,1172,812,0x11187429,1144,0x3d9bc,1140,0x200c,0x9c461ed,40,48,0x220f0,272,0x1148734975,0x34974,1184,0x1e8e4,344,0x114842e971,0x108832e971,0x832e971,0x198ad54a95,0xbad79,1136,0x1fcd25d2e16d,0x5c229,768]
def entryAt5 : Array ℕ := #[0xaad44,1208,1589,0x5badb61a953d,0x83bd9,0x61ae0,0x49a30,0x9a461bd,1468,1216,0x3d1bc,488,1572,0x4520c,1288,0xb057c,1392,0xae568,1509,0x51a80,0x21cfe692e971,0x9441d,632,0x32974,964,1165,0x11983b59,0x6b340,856,1312,0x238c9,0x5d2b91d]
def entryAt6 : Array ℕ := #[0x5e2e971,0x2f174,0xf060,0x9038,1180,0x8a32975,0x31174,608,724,0x5d2c0,0x5c2d4,0x3f18861,1152,1217,0x83b49,0x83c18,948,1344,920,0x2e91d,880,176,184,0x75b78,884,0x3212061,0x200f6752e971,0x1007b2e971,268,0x6f371a8,0x371a8,0x8f45224]
def entryAt7 : Array ℕ := #[0x47a28,0x9e4e0,0x62f1587c35f1,1544,708,0x5eae0,0x88c39,0x8c440,0x8b41c,0x1499ec1d,1368,0x92c1d,0x87c1c,0x94c1d,0x46a05,0xf6672e971,0x409ecca612e971,0x813d99cca612e971,872,0x6d348,224,0x180983c180b0200d,0x2810,0x80301004,0x401ec,0x91451ed,493,0x1077f379,0x1077f315,0xfe6f315,788,0x6c32180b021]
def entryAt8 : Array ℕ := #[0x6020,32,56,0x210f870361a0c048200e06019,36,0x180b040,0x441b0c059,0x14888361807831,0x7830,0x1108030,0x4721900783915899,0x652e9509c472190078391589a,0x2390c783915899,0x3b9ccda692e9309247220f2,0x271248e45220f1,0x1748e4622911,0x4723110,0x8e45220f1,0x2ad5299ca1,0x99ca0,0x1b8d25d27129,0x5d2e158,0x1188a2e971,0x114832e971,0x2e972,0x1528c2e973,0x8c2e971,0x152a551269,0xa951268,0x2e16ea94d265,0xe97033186ad54a96,0x3315aa952a89]
def entryAt9 : Array ℕ := #[0x3516ea952a65,0xa952a88,0x662e16ead54a65,648,612,0xe95c2a5,0x9b4a8,1192,0x289349346229,0x46229,0x9a46229,0x9346228,0x9246229088337175,0x924862707833f9,0x155a8cba,0xaad48,0xaad49,0x20f0682bf8,0x25107833d9,0x6630c,0x61b05,0xf661b05,0x61ae1,0x11383bf1,617,0x1b6a249a32,0x8c451f9,0x45210,528,0x23114843f1bd,0x33194b856aa5,0x54a98]
def entryAt10 : Array ℕ := #[0x190c6e11,0xc8611,1292,1252,0x1188a3d1bd,0x95c1d,0x13995c1d,0x2732f95c1d,0x5d2e16d,0x8c451bd,0x371a4,0x8c452210e7f379a5,0x9e461f9,0x2a5449e49a31,0xa34f269248c4520d,0x279248c4520d,1452,0x170b5d51,0xbb581,1496,1608,0xad55aa54aa34f269,0x152a54f269,0xae569,1356,0x178b3581,0xb0569,0x16bb054d,1405,1409,1604,0xcce632f96cae51]
def entryAt11 : Array ℕ := #[0x33397cae51,0x6632f96cae51,0x197cae51,0xcd659,0x19acbe5a,0xcbe58,1433,0xbfd99,0x54a80,0x20f067b3bd,0x7b3bc,0x10e692e971,0x419fcf2692e971,0x83b51,0x10782b31,0x6a331,0x461bd,0x8c3d1bd,0x3f9bc,0x15cab4c5,1524,0x77ae1,0x10777ae2,0x10783331,992,0xb8d2d,0x8c45175,0x8a42175,0x20efe7db59,0x198ad52a79,0x52a78,0x238e5]
def entryAt12 : Array ℕ := #[0x200e4,0x223077b3a1,928,0x107833c5,0x83bdd,0xc05e8,0x13081,0x1b0c05d,0xd860,0x83b59,0x1077b359,0x5c2c0,0x5c2d8,0x381bc,28,0xc050,0xa040,0x4e238c9,0x5e2e970,0x110802c,0x1e0c01d,0x3116864300d0401e,0xe46e310f061,0x30178a04a230e870301509039,0x7d37194ba5327135,0x5327134,308,0x5821d,0x2893c,0x30175,0x71acd,0x1147137995]
def entryAt13 : Array ℕ := #[384,0x38994,0x34980,0x41dc2d05c2c2,0x64ae1,0x3a1c8d0652e945,0x8a30175,324,0x3d9e6f06fb3d,996,0x5f2e1,828,0x4b239,0x52a69,0x52a68,0x1429448239,0x4d250,0xc040,744,0x1b0ba5c2d5,0xba5c2d4,0x6bb44,836,0x2190771b55,0x2190782409ecf571b56,852,0x71ae1,0xe369ae1,0x10783355,0x692e91c723518063,97,140]
def entryAt14 : Array ℕ := #[0x623016098,0x1308c,0x1d0e4,0x1b8ba4e2691d,0xba4d23896,636,0x38db2d863295,0x5c2b4,0xd05d2d1409c4b23909,0x1a0c8632e954a04d23915,0x642e954a04d23909,264,0x823f9e0dc6c349749c4d238ee,0x5fad0,0x15697c81,0xc6de5,0x994c1,1244,0xb9d1d,0x9acc0,0x26b0d83bfa,0x56ab146a24d5,0x822e971,0x12883c0d,0x1268441d,0x24d0883c19,0x10883c18,1568,0xc7632,1592,0x1459441d,0x11483bb5]
def entryAt15 : Array ℕ := #[0x22907833b5,1476,0xb8d9ecb64aed41,0x183c0dc5,0x174b8d9ecb64aed41,0x2411c,0xc65f2e95c9a4823915,0x2e95c9a4823909,0x2f974,712,0x642e1,0x22b07833d9,0x1078339d,1436,0x158aa4ba39,0x1f0ba5723916,0xba5723915,0x83b71,0x471c8b1,0x15eac52269,373,0x1909c,248,0x2389d,656,0xe25c291,0x12883bad,0x41e02ff7d39d,0x642c12061,0xd0642411861,0x1a0c848230d061,0x15061]
def entryAt16 : Array ℕ := #[916,0xd8662f12861,0x622f168ac,0x178b4,0x2f168ac,180,0xba4d23905,0x21904,0x19cba4e2691d,0x2e9649c4d23905,0x612e968b0542390d,0x8943204f66f37199,0x9a44a18f66f3719a,0x1126f37199,0x44a18f66f37199,0x89431ecec6f371a9,424,0x43204,0xa745225,0x13a8f45225,0x9d45225,0x45225,0x14e8d45225,0x8d45225,0xc45c29d1a8a44a1a,0x11a8a44a19,0x13a8d45225,0x8d45224,0x2c54e9a45225,0x162a745225,0x9a45225,0x184b853a69148943206]
def entryAt17 : Array ℕ := #[1280,0xc2db1,1456,0xee6c2f5,0x6c2f5,0xabcf5,1260,0x2bf579eced,0xea672e1,1528,1612,1564,0x18fc3df9,820,0x107833d9,1335,1333,1316,0xe76f348,0x1288bc1d,0x4f677288bc1d,1328,0x11187428,0x184bb53a,0x5fef769b1d59,0x8c438,1080,0xb958ab9,0xb958ab8,0x9e41d,0x8fc1e,0x177b555ead499ecea]
def entryAt18 : Array ℕ := #[0x1299441d,0x536832c8d41e,0x8fc1d,0x8841c,0xb958c,0x12c94c1d,0x26f2d8b41d,0x2bf4e9441e,0x9e41e,0x279379641d,0x4f26f2c8d41d,0x88c1c,0x11a8b41d,0x63ac5,565,0x58a35,748,0x14da4cf9,0x11a7e3d9bd,0x7e3d9bc,0x3b1bc,0xb4cd1,1232,0x6530974,0x11283b9d,0x20ef67a349,0x7639c,0x2310773b49,0x11284c1e00fd76349,0x11883b49,0x73b48,0x28f2383bda]
def entryAt19 : Array ℕ := #[968,596,556,252,428,0x238cd,0x200f66e2e939,0x114803d9dcdc5d2913a,0x29138,672]
def entryAt (i : ℕ) : ℕ :=
  if i<320 then if i<160 then if i<64 then if i<32 then entryAt0[i%32]?.getD 0 else entryAt1[i%32]?.getD 0 else if i<96 then entryAt2[i%32]?.getD 0 else if i<128 then entryAt3[i%32]?.getD 0 else entryAt4[i%32]?.getD 0 else if i<224 then if i<192 then entryAt5[i%32]?.getD 0 else entryAt6[i%32]?.getD 0 else if i<256 then entryAt7[i%32]?.getD 0 else if i<288 then entryAt8[i%32]?.getD 0 else entryAt9[i%32]?.getD 0 else if i<480 then if i<384 then if i<352 then entryAt10[i%32]?.getD 0 else entryAt11[i%32]?.getD 0 else if i<416 then entryAt12[i%32]?.getD 0 else if i<448 then entryAt13[i%32]?.getD 0 else entryAt14[i%32]?.getD 0 else if i<544 then if i<512 then entryAt15[i%32]?.getD 0 else entryAt16[i%32]?.getD 0 else if i<576 then entryAt17[i%32]?.getD 0 else if i<608 then entryAt18[i%32]?.getD 0 else entryAt19[i%32]?.getD 0
def usedBlock0 : Array ℕ := #[0x105284c102ba012156541e45,0x212085019060104308ce5804,0x591e1ac5100100e438004184,0x405a1842343013aa00820010,0x1417d0c40d01095c25c11379,0x22028bb0599148418a000030,0x65000083692417522304101a,0x48899aa0b601248a56263c0,0x90c1a1460500088200d18200,0x800048063301117c1d26a1f0,0x2738c43a800621401c2036e4,0x211a9a004426080284243083,0x1003051c478420130004206,0x272144502a4035c68225a954,0x14045a0029004082744350e2,0xc0908210c8bc8c2500100500,0x31824c25e83982304ead10,0x134ba8c61005488518440800,0x401821101929400195980348,0x10513044028d0202c1014002,0x13338026104203521890aa02,0x49001594046b44aa82240073,0x5f06c882948580108804023,0x1342aa022058b3564280cab1,0x95bd01119042a44930121320,0x3552102120522040049c6a00,0xa52503410446020e20e3009c,0xa0013e20902b339210004b20,0x3542cedb62005c63a6423202,0xe40f16e9011415a73482a100,0x212c1b603827ca05b1886244,0x90cb4033b60d12d2e2000320]
def usedBlock1 : Array ℕ := #[0xd01e61d430623500f091102,0x5521984831109b0628358140,0x6bc40cda8682248414523392,0x8508a006f60590ca23c8a9c5,0x713116177b9006ac808160d,0x8027a03dc20824496c80a0a0,0x12c7a8037d6a48b432209e24,0x3944d00c702c4a28530a9297,0x71900cd08f840671b5166290,0xc06a806485802c1246097752,0xe5e40d7bc74534006aa221e0,0xd06d6d8902c2690a2f0922c9,0x580980a430e4d297110a9202,0x83a8f55844c3b0043b861711,0x5b044409fe0552540a10cd83,0x314d3a46c0d87aa24064bc53,0xdb1e9a54d09de3470607b1e4,0xe4d640b7cce2218ef37b9679,0xf1d0f36723018f35aca189d,0xe99a2211891dad245c81f64b,0xe521fe2b675ec650c484bf9e,0xa39f752822821800cb425601,0xec55aa3ef2133b5e4178080f,0xc00cb993495d351207b74a0a,0xd2a10cb058839c0109b50a22,0x64c742967d46840eda3c404c,0xf5a334459d0820f85134a382,0x19a194d46e749d797c44c884,0x2324939c89dc818dcf7bf1d5,0x3b9e9232ffe2c53d61a416e1,0xde85d8733833325400fe2150,0xe0db10d4198ea8191b91ae76]
def usedBlock2 : Array ℕ := #[0x12182877440dab]
def usedBlock (i : ℕ) : ℕ :=
  if i<32 then usedBlock0[i%32]?.getD 0 else if i<64 then usedBlock1[i%32]?.getD 0 else usedBlock2[i%32]?.getD 0
def usedValue (i : ℕ) : ℕ := (usedBlock (i/96) >>> (1*(i%96))) &&& 1
def usedLookup (z : ℕ) : ℕ :=
  let x := (z*826537710082895157+728493596999677903)%2305843009213693951
  usedValue (x%2066) ^^^ usedValue (2066+(x/2066)%2066) ^^^
    usedValue (4132+(x/4268356)%2066)
def identityBlock0 : Array ℕ := #[0xe6c00000155e8020ee50cf40000000d4c00000000000000333a262e49800000000000000000001e2279b0da1a170cd65e00050b500000000000ab80000000274002d0001770b00000000005d26600000e37be00000fdd127a5fa00000d8400001f1c88009a400001e7eec46003c300000f4a5d00296,0xf5400fdd200000000000000005d9f500000574ba7adcf001e60036100000b600068ddf001b0002ac00000001d560f8700000a035350c510000000049c9c00f900015c17788d818c000000000000000000015c002eb27c000026b765a0001390024500129000c083652a4d9f000000e9e8236a3002260015c,0x7f97c0000000000d239500000b2400e9fda00000045ee0000000000000b9001ba00345000f2d2000e8a17002eee0cd700000aeb650000007571794000021867000bfcf600282933c0b5c00000fafb252001eaf60000000000000520d7000009f800e1b8727800fa8000035d0022814c000023aa10998c739,0x27b6f36d0010f7dfa2003cf8500011c00001635509529d730031545800001f69063d7384b0000006cda00000188008c800eafe900000d6c007b0a300357000009240000000000531a81ba61410039e003d622000000df00000001a80000000069869e9000000000000335001ac00000002d5a0400,0x37276c000014db300000000000000000002b750f947deed5635d63fb3c0003c000009896ebb4000026571462003419dc007d99f360007e3dc53c034f9af000f955a8302ad10000000000e0000000004a4000000000373ea800000008338a0032e9c4de7c3d5eac0000000001af4240000000003c000000,0x2c8872d1e6000002fd1700000001d92667b1256929800003b579400f2c00003d9a1bf003800408fe0000000000002558747d5f800e489f00260401838e3140018a001fc281d267fa68a80000000d940047b000000000051003780640000057f580000000001726924ea0869000d600000751193080000000,0xd694d98002660036a002f4001909ec000000000000002e2854cb9d0c400139bf31f00000cb970000000011f2480059eb200086000159422900000dbc0000281ca0f300000716b3000008b4003f6a8ccae5000000005b001ef0002dca4002fe841506745400102d1aec0061408bc1900028f001a1002dc,0x63800613589629be01ca002bb000000028c000000002c00000931f31f40039c2400000002ca003c9b25fb000050007d000ce686af0027da28cf0f95103e16cdc0024ee8003f55307ae54009bc505c3f6c85c854c00f4c000180e08800664a5f5c0087400001001e800ef40000258000001ec0000000,0x93c81f0002140000000c0d74eac00000000039a000000016b0326423f17fe0a28a86b2cc00000000002c002c44942800076904000034f220de0000063727001379c4ba00000fc157000945b000001b8000000215700000000f59f0cb957066b40061ac0f980000149000008acdcb90d700125b780000000,0xdb80063eec02db503c001bfa5000f24f7640039cbe00f000003d3d7000006a2f57dd7c7a800de8000011cfb598db668d8d9e0000087df9f0800aa8e8e30003c580003f56387a000de050000030160ccfc8400c1602003c75c7ba003ec003f8000006bb4a404d0002430000000000000000000000367d9c00,0x39267902b127b492db13d70167b8009f76e000000016ce2628ed000002c20038148bc0001e70020800000000005dd261aa703ff2b0020d9a7a60033bf5000a7e8a077f8872a0270ba39000c27d200193050000014f0012d3aacb208fd0000092c7f003a7710e000000003b95e1c97f851003930000000000,0xc9c1ed3400000002bc00acff00e2630024908be0128c4e1676340006982fdb49e30c66b66040d223fe800fd22300000003a8c70000000015c9cc9fc8e880a97e6c9750d22dca488c051800003b182da70016b7e1dba5701630007b000b161200000377c1920102bcd2b84005d400f520d000d7fdd01c4e2b,0x41347aa00067043182abee318f07d8a30fc00079002000a4b585c00003b3b01f500000902d028e9e229cd000bf2300057669456b566ad76df6d000bcd5b12a394fe23420000000025807dbfe48c411d4003911893808c00fc000de3263ae8c0021100000758000027a003b9920891555a2a94200162c740f,0x7936decc8c003d69d80074cc460c006059825e92050555278251158002ddf8802c20007ebf6deca736c00bd800b3c1d0b4d8444341c000120003c0b2000007af665c4000863a003f0000008a51e8a62590b6d001d217c0048f2c6b5116a6632b800e7fb50000025d8fc4029611e8b7ce1e4cff9d311e10ca,0x39ffa00000001694a400164000001d9a5594b3a4def6bebe10f7a7101289508007bf3708400001750000012475e4262001c07fc8538ebdbaa5fbe37920f920001d5cc1e2c3c478fd83ee2a002377a9c00b6573e29900244fdef8e0c00f4a3a2ea70841f50020b831f0b2000db9f6339412fd2e2fa5135d3b,0x3ba9300076400d75db3e036010b69480054c00001e6001d800216441d1000000001c3ec00fd0a4cd400a700066e075a91c002a3a63c6c25372f0000021dc81b54cba6ca12c000cd1d19900000c2800000e68337a3f400712e57e4006e2da6128d12f3c6e4000000097c19018e92840075b290013a1a393,0x14500292003258dc00000b1000007d80001f0906401ede7100000000ec003b3db91bea3dd3fc007c8f6d4800a6f78277b500032b5cfa0700053cafbefb1000d3613abe35c3002b968c16d0094504000e36b10801c1ea6f55ca6f1e90002ad700012400b9a3ebf36ac3400ae2aa003b41e81bbac000fc00,0x350cfb830b1e3c0aa000ba83d68d5a8ca671d000b6744748bb2396382682bd000fadbd000d4194a46c800664f489bcc75b592119a1f4612a40014c02d1ca53c1ec003a1e07675be31cbc0043c00eb8000027f0c00000000bfdc8bd400001cda0a189b153219aafbfe6b4b72c3a46a8400a4ee092dd0717d5,0xd854699758641c8e190c7b7cee9e39bbc89f52a072b8f00c683b409dc004886d73c800215cc6b0ca379530000041800553280013f9f7681841c6041665ae41e07000000990da920009ee2400800a7dbe687b44307fdf8000001a2a51ff6c0000000001fd19b1f0033b94afdec4f87a5d2683ec9d00003c00,0x7f3cd433d938c31a6b0d7e69a99000312f5fc8ebc9732d4669758863a099bfd93f1c0e32ed0147fafb96511dee39000a0400f544d5ec27e0c0000001dc615a291c003fec094760c00540000198900020250b3e00b46080059dff1c8001a7171e4415d3bf7bdf8049be630007ff671b3baacb37111fa98800,0x8a3a3b7cfd8a92ed57c0cdde3f6000da19b43f11d391ecb403a58a952d1684d98ebc00002cf99972e3a61cec7c2a0e5800009500000189489fe688fec59a0d51252374f2b6e572fdc4724165800709eb11144804141c381dcc00654002687ebdf95009f20a05a8a55b4d285bb3b3ff0008c5f6945a96418e,0x6699001b3e321d3c5fd1bc54c2c00539a8365eca3f72f34002080052030369270004883c84756c37d1f5001f0003e8208617f76729d3e34f96061855c8067d6f757e530216a8a4000014fa0358c18bf55800b0f050022e8fd7865000e188e1e5b7f188e24c196a6ec0011899bac80ec1002224b400d4c92,0x89817a02d59d9a272e7d3925257d17c01f0e804ba21c4c5664238b00359ae23830a40a293e8cb2c41598001a74dbadc34b0d5e294cc000012af89366a42bc7bf3b649f665bc6841f01c36d511a7d131171109bbcffe5d18a07f002b8505910d644b88bc8c152001baa601a000070a0e8f80962d40077181,0x3270024c5b000001865100089800948000bed1ea8003d7ec38a968cdfeb54adf80128617ac1db249b65030c0003ed7fe740024e284d3821d4a4c4adba6ce8eeea2c0092b4800194fd500d91100034778f66784700c27d003fd8a01335ff9000cd002307352816cce4a80092d051ac2d3b70995e787d694,0x70cc802911dc7382dc4972034c687d41400002f4064c61b96f0032008b9e002a4002fc0d9f59551001e2b70498509a2e1552001631fa67c0d5820609efcda9ca17a25f8001040ec8700393e6d936f5940013d3de86d056e4aaa0e884d024aa1acdf5786441809272aed34769bddf0b73c57149e59a8027a3,0x35cb8c74adb0212b10b44c44d4851206d678fe339aad440017daf002efff7d7b7b6000202eb3881c22c3896d8d40000066c2741b443e1ccdba9c5abdca7000004f3ad5e3fa2814e00233371850c4007f670252ebb385faac35b45d536f6b8c6d7aa27d0018d3ba0be7a3284c000029281729000b510ca4,0x1462cecae000020e415381f9643dd6ac934a80dc39b38855ecbca00177b48389c63e243b6a96d9fd6aa003d0148bdc412962fb161d4a615d44cc02003f379258de07b8b302964007a8005faf6fc09bfdcb20038f047f313ccfe706e16400d948ff36af977f5c14360c84e95c6ec54007c400c9d834e951,0xc1e75bb4f39cd256fa93059223fb2e3b41700383f7c1269c00002e5ab26ab4225000c82a1745e5a85a8003224968fecf652685b279197f00297022e5ecad4d73c79e9c73c111b71d18d805a2c0020c3d59ba8d0d133771e53221]
def identityBlock (i : ℕ) : ℕ :=
  identityBlock0[i%32]?.getD 0
def identityValue (i : ℕ) : ℕ := (identityBlock (i/96) >>> (10*(i%96))) &&& 1023
def identityLookup (z : ℕ) : ℕ :=
  let x := (z*1149157260895754080+1669340937417129600)%2305843009213693951
  identityValue (x%888) ^^^ identityValue (888+(x/888)%888) ^^^
    identityValue (1776+(x/788544)%888)
def hint (s : Node) : ℕ × List ℕ :=
  let key := (s.denominator+11400714819323198485*s.first)%2305843009213693951
  if usedLookup key=0 then (0,[]) else
    let entry := entryAt (identityLookup key)
    (entry%4,(decode 9 128 (entry >>> 2)).map primeAt)
end OMA.FortySevenNo127PairHints

/- Packed input for the previously checked finite q=47 windows. -/
namespace OMA.FortySevenNo127A
open FortySevenCompact ElevenCensusReplay ElevenReplaySound
def primeAt0 : Array ℕ := #[31,47,53,73,191,211,281,317,383,421,563,743,751,991,1123,1531,0xbf5,0xf7f,0x16c3,0x1777,0x17e9,0x1ef7,0x1efd,0x1fff,0x247f,0x2fd1,0x359b,0x3ffd,0x5b0f,0x5fa1,0x9af3,0xb983]
def primeAt1 : Array ℕ := #[0xbf5f,0xd27f,0xf001,0xf7e7,0xf7ff,0x1352b,0x135e5,0x14083,0x17eff,0x1a4fd,0x1efdf,0x1ffff,0x2317f,0x247ff,0x26a55,0x2d787,0x2fd7f,0x3319f,0x3676f,0x3c067,0x3dfff,0x3ffdf,0x43fe7,0x65f5f,0x67de3,0x73873,0x78007,0x7bffd,0x7ffbd,0x7ffff,0x87e1d,0x8c143]
def primeAt2 : Array ℕ := #[0x9af3f,0xa0417,0xb5f0f,0xb61df,0xbbfff,0xbf47f,0xd27ff,0xd9dbf,0xf7e7f,0xfff7f,0xffffd,0x10ff1b,0x118bf7,0x11a8dd,0x14082d,0x17efff,0x197d7f,0x1a4ffd,0x1a5fff,0x1ef7ff,0x1ffefd,0x269857,0x2d787f,0x2fd7ff,0x32fafd,0x349fff,0x39c397,0x3c067f,0x3fffdf,0x43fe7f,0x4d30ad,0x4d4aff]
def primeAt3 : Array ℕ := #[0x4d8e49,0x5ddfff,0x65d865,0x7bf3f7,0x7bffc1,0x7bffdf,0x8c5fb7,0x9d4f47,0xa03d9b,0xb032b1,0xbf47ff,0xcbebdf,0xf03fc1,0xf7f45f,0xf7ff81,0xf7ffbd,0xffffdf,0x10ff1bf,0x13529cb,0x1357e7f,0x13a9e8d,0x1403239,0x14083ff,0x16be1df,0x17ebdff,0x17effff,0x18b1901,0x197d517,0x197d7e7,0x1a6ee67,0x1b46e7f,0x1ce1cb7]
def primeAt4 : Array ℕ := #[0x1efff7f,0x1efffc1,0x1ffe7ff,0x1fffef7,0x2316a9f,0x231faff,0x247ffff,0x261c631,0x26a550f,0x26afcfd,0x2806471,0x28075ff,0x2c14ba3,0x2d7c3bd,0x2e5901f,0x2eedfff,0x2eee887,0x2eefff7,0x2fd2815,0x2fdffdf,0x2fdfffd,0x32fafc1,0x32fafdf,0x349ffff,0x34bffdf,0x39b677f,0x3c067ff,0x3deffdf,0x3dfe0c1,0x3dffef7,0x3fffdff,0x43fbe95]
def primeAt5 : Array ℕ := #[0x46a377f,0x4ac72a7,0x4c38c61,0x4d2d65f,0x4d30adf,0x5cb203d,0x5cb27ff,0x5ddffed,0x5dfd0ff,0x5fad027,0x5faffdf,0x62c6407,0x62c64c1,0x65f5fff,0x6b37f6d,0x780cf6d,0x8d4b7ff,0x8d6f6df,0x9d5b9d7,0xbbbffdf,0xbbfa1fd,0xbf4a057,0xbf7a03f,0xbf7fa03,0xc58c807,0xcbb75ff,0xcbebfc1,0xd27ffff,0xd66fed9,0xda373f7,0xe70c71b,0xe8990b7]
def primeAt6 : Array ℕ := #[0xe89926d,0xf019e49,0xf7ffbdf,0xf7fffff,0x118a959f,0x123f7fff,0x13529cbf,0x13a9167f,0x13a9e8df,0x16bb8a1d,0x16bc3a21,0x16be1dff,0x17e940a7,0x17ef3a83,0x18b1900d,0x197d517f,0x1acdfdb1,0x1b492f6d,0x1eff0517,0x1fffeff7,0x23c40d09,0x247ddc07,0x247ff927,0x275229b5,0x2d787fff,0x2d7c3fff,0x2fd7bfdf,0x31632001,0x32faf7ff,0x349e4dd7,0x359bfb61,0x3fffdedf]
def primeAt7 : Array ℕ := #[0x48fff6df,0x501cefbf,0x58298bff,0x5af0a21f,0x5af0fdff,0x5af0ff07,0x5af87ffd,0x5c8eef41,0x5cb203df,0x5ddd0b21,0x5ddfffff,0x5fbd01f7,0x65dbacb5,0x6d249b7f,0x780c6dff,0x781fc2f7,0x7bffdedf,0x7ffbc001,0x7fffe7ff,0x7fffffff,0x88eeaf7f,0x8d4b7fff,0x8d6f6dff,0x8d6fdb7f,0x91fb4b7f,0x959a9d57,0xad163cb5,0xb5e1b997,0xb5e1fe0d,0xb964079f,0xbbffe7c3,0xbf47ffff]
def primeAt8 : Array ℕ := #[0xbf59c501,0xbf5fffff,0xd66fed9f,0xe271ce71,0xe6d96997,0xf019ed9f,0xf7ff801f,0xf7ffe007,0xfe38aab5,0x123f6c49f,0x123ff68dd,0x123ffdb7f,0x13529cbff,0x13a914da7,0x13a9167ff,0x1602c76b1,0x1776fd111,0x1777fb997,0x1a4f23a1f,0x1e031b7ff,0x1eff0607f,0x1efff7bdf,0x1ffefdfff,0x235bf6727,0x247ecc007,0x2d7868e5d,0x2e5901e7f,0x2eedfa221,0x2eee84197,0x2eee85907,0x2eefe887f,0x2eefff7ff]
def primeAt9 : Array ℕ := #[0x2efe84001,0x2fd7a8141,0x32facb5ff,0x3589bf529,0x3a260547f,0x3c06127ff,0x3c0636ff7,0x3c0fe13df,0x3dfe00007,0x3dffe007f,0x3dffef7bd,0x4d30521ff,0x5cb203cfd,0x5fa7ee107,0x5fac6a981,0x5faf7fbdf,0x5fafffff7,0x67ba78ec7,0x6b0eefdb7,0x6b10273f7,0x7bffdedff,0x7bffdffff,0x8d6fdb7ff,0x91fb66dff,0xb5e1fdd1f,0xbbbf9ed31,0xbf58d5301,0xbf590507f,0xbf5f60501,0xd2781d185,0xd27e7ffff,0xd626fd4a7]
def primeAt10 : Array ℕ := #[0xd626fdb7f,0xda48d7501,0xf01849fff,0xf7ffbdef7,0xffff7ffff,0x118fd6815f,0x11adfb4b7f,0x16bc39db97,0x17773e61ff,0x1777440001,0x1777ffbdff,0x177ffdffff,0x17ebdfffff,0x1ac40327c7,0x1b491aea01,0x1b4926dfff,0x1efff7bdff,0x1ffefdffff,0x1fffef7fff,0x2d78510f7f,0x2eee76e5ff,0x2eefffff7f,0x2fd7fef7ff,0x3c0636ffdf,0x3dffe7ffff,0x3dffef6f7f,0x3dffef6ff7,0x3dffef7fff,0x3ffde0007f,0x3ffde7ffff,0x3ffde80041,0x46b7b6f7ff]
def primeAt11 : Array ℕ := #[0x48ffffff6d,0x50a9cb2e6d,0x5343f060f7,0x5343ffdb7f,0x59bdd2aed1,0x5dfff3e17f,0x67babbd81d,0x693bec2811,0x693c0e8c27,0x693c1bb41f,0x6b137eb77f,0x7bffc08005,0x7bffdef7ff,0x7ffbdfffff,0x89b20e887f,0x91fffffed9,0xb96407bdff,0xbbbffdffff,0xbf59b31105,0xcbead1bb41,0xd2781d185f,0xf7ff44001f,0xf7ffbdffff,0xfff7effff7,0xfffefc0041,0xffff500017,0xffff7fffff,0x123ff7fffff,0x1777fffffff,0x1efff7b7fb7,0x1ffef800305,0x1fffeff7fff]
def primeAt12 : Array ℕ := #[0x5ddffef7fff,0x693f4b45f01,0x7bffcffffdf,0x7ffbf7fffb7,0x7fffe7fffff,0x123ffff7ffff,0x1fffef6f7fff,0x2eefff7fffff,0x2fd7bfdef7ff,0x3ffdf000609f,0x3ffff3ff7fff,0x5cb203deff7f,0x7bfbfef8c841,0x7bffc7400647,0x91ffffbffff7,0xbbba200007ff,0xbbbffdefffdf,0xf7ffbdef7fff,0x123ffff7fffff,0x1ffef7fffffff,0x2eefff7ffffff,0x369235d401fff,0xbf5eff7bdffff,0xf018dbfdfffff,0x7bffdef79ffffff,0xbf5eff7bdffffff]
def primeAt (i : ℕ) : ℕ :=
  if i<192 then if i<96 then if i<32 then primeAt0[i%32]?.getD 1 else if i<64 then primeAt1[i%32]?.getD 1 else primeAt2[i%32]?.getD 1 else if i<128 then primeAt3[i%32]?.getD 1 else if i<160 then primeAt4[i%32]?.getD 1 else primeAt5[i%32]?.getD 1 else if i<288 then if i<224 then primeAt6[i%32]?.getD 1 else if i<256 then primeAt7[i%32]?.getD 1 else primeAt8[i%32]?.getD 1 else if i<352 then if i<320 then primeAt9[i%32]?.getD 1 else primeAt10[i%32]?.getD 1 else if i<384 then primeAt11[i%32]?.getD 1 else primeAt12[i%32]?.getD 1
def rowAt0 : Array RawRow := #[⟨420,0,1,0x200c0401,0x90401c0c05,0xd818282⟩,⟨0x113640,1,0,0x6028100401,0x259289248229108641200fc7c3d1e0ec72361a8cc6430170b0562712890461f0e87036190c05c2c14098481c0d,515⟩,⟨0x4d5f9fe,2,0,0x5c240e0340c05,0x924520ce862,0⟩,⟨0x4d5f9fe,2,0,0x7c33120701a06,0x4ca4914833a1c4c453,0⟩,⟨1486,1,1,0x30100401,0xe06830160a,0⟩,⟨0xf7e,1,0,0x9030100401,0x11080381a0a,0x35e3c430407⟩,⟨0x3ffc,6,0,0x11050100401,0xd86832180b8542612,0⟩,⟨0xf7e6,6,0,0xd050240801,0x1108038190c05c2812,0x2c509⟩,⟨0x7fffe,8,0,0x441c0b8501204,0x2e160a85224,0⟩,⟨0x7fffe,8,0,0x32180b8501409,0x3d1b0b05224,0⟩,⟨0xbf7a03fe,8,0,0x44190c05c2809,0x7a3cde4ec70359a8ce632e16e9f4aa5120843d1c4c85d2a940964a248f87a36160a85224,0⟩,⟨0xd27e,6,0,0x10068280801,0x210e0643014,0x61c175e8d⟩,⟨0x2d786,12,0,0x3010068280801,0x2e160a84a22,0x3c76e9cb860bd72d5880f9b3464992224078e⟩,⟨0x65f5e,13,0,0x3010068280801,0x361a8d06230,0⟩,⟨0x65f5e,13,0,0xb03010068280801,0x361a8d06230,0⟩,⟨0x7ffbc,13,0,0x4418080340801,0x3c1b0d46230,0⟩,⟨0x7ffbc,13,0,0xb04418080340801,0x3c1b0d46230,0⟩,⟨0x7ffbc,13,0,0x5418080340801,0x3c1b0d46230,0⟩,⟨0xf03fc0,13,0,0xb05418080340801,0x6a33194c45d2c15caa4b250f87a3c1b0d46230,0x182e58a94⟩,⟨0xf7ffbde,19,0,0x331747c36188a81a04,0x9e43a10e270,0⟩,⟨0x3fffdfe,19,0,0x331887c36188b05404,0x9e4921ce270,0⟩,⟨0x5ddffec,19,0,0x311747c361a8c45404,0x9243a110271,0⟩,⟨0x1e03093ff6,19,0,0x33188ba3e1b0c45404,0xa852e8f44a1d06813f9acae4d24904622d0c85be5e8f177385c0c35a2a13c9243a10e270,0⟩,⟨0x123ff68dc,19,0,0x198c45d1e8c45404,0x7a3c5dce061ad1509e4921d0870,0⟩,⟨0x7bffc,13,0,0xb85818080341401,0x381b0d46230,0⟩,⟨0x7bffc,13,0,0x5c18080341401,0x381b0d46230,0⟩,⟨0x3fffde,13,0,0xb858220c0401a01,0x2c15caa4b250f87a3c1b0d46230,0xf1c⟩,⟨0x123ff7ffffe,27,0,0x258f46a31170b0440d,0x5eef579bbddaeb74b95bedb69af572b75aab556a751a7d2e9145a250a7d3d9d4da6b2c95c823f16893d1e6f175b81a8cb61ad1509f4f249088138198c45d,29⟩,⟨0x1fffe9f803017e,28,0,0x57a9f4b4f9c09622,0x196c76170580,0⟩,⟨0x5ddffec,27,0,0x258f06c31170b0440d,0x9f49210c45d,0⟩,⟨0x7ffbc,13,0,0x5c220c0401a01,0x3c1b0d46230,0⟩,⟨0x7ffbc,13,0,0xb8582a0c0401a01,0x3c1b0d46230,0x15aa5291121⟩]
def rowAt1 : Array RawRow := #[⟨0x5cb27fe,32,0,0xd85c2c150401a01,0xa04fa490a84411f0e26f32988ba582b92c7c3d,0⟩,⟨0x2d771439e,32,0,0xc45c2c150601a01,0x233178ac4a110780bf5e8f3793c1d6ea73395c0d96a34da0ca622d1509f4ea492284411f0e26f32988ba572a92c943e,35⟩,⟨0x123ff7ffffe,34,0,0xf4622a13e712a8c45c2a,0x173b453e853f,0⟩,⟨0x3fffdede,32,0,0xd45c2c15060200d,0x6a32d86b455aa9509f4f249228542204e27033188ba582a92c943e,0x509d325⟩,⟨0x226c83ffa20,36,0,0x55a7d3c55258b8540d,0x180bf5f6f968add6aaf569fcd63b127a3cde2eb,0⟩,⟨0xbf5fffffe,36,0,0x492110255258b85410,0x131813d1e6e0,0⟩,⟨0xffff7fffe,36,0,0x31160aa4b1a8b8582a,0x13f9b481e8f3,0⟩,⟨0x118b54f7ffe,36,0,0x21508702a92c5c2a,0x1689fbd1e6e0,0⟩,⟨0x3fffdfe,32,0,0xf05c2c15060200d,0x492450a8438988ba582a92c943e,0⟩,⟨0x3fffdede,32,0,0xd86a2e160a8200d,0xd465b0d68ab5427d3c9242a11027033188ba58,0⟩,⟨0x3fffdfe,32,0,0x602e160a83010,0x421c4ba582a92c943e,0⟩,⟨0x5ddffe,13,0,0x5c2a0c0401a01,0x2c15caa4b250f87a3c1b0d46230,0⟩,⟨0xd27fe,13,0,0x4a18080341404,0x3e1e8d86831,0⟩,⟨0xd27fe,13,0,0xb04a18080341404,0x3e1e8d86831,0⟩,⟨0xffffc,13,0,0x4a220c0401a04,0x4a1f0f46c31,0⟩,⟨0xffffc,13,0,0xb04a220c0401a04,0x4a1f0f46c31,0x376cd5931⟩,⟨0x1fffef6,48,0,0x1f0d85825110401a04,0x7131174b04b,0⟩,⟨0x1fffef6,48,0,0x1f0f45825110401a04,0x7131174b04b,0x1a33⟩,⟨0x3fffdede,50,0,0x2e92c7a25110401a04,0xd75921d0a84,0⟩,⟨0x693c0e8c26,50,0,0x2c12c7a2c128881a04,0xb258ec360af562af56aad528b3e994b24f1f8a44a20f77a3cddeeb7235da8d2592ad3e87,0⟩,⟨0x247fffe,48,0,0x1f0c45825110601a04,0x8438988ba4b,0⟩,⟨0x7ffffffe,48,0,0xd8622c128881a04,0xef773adc8b2,0⟩,⟨0x123f6c49e,48,0,0x250f8622c128881a04,0x7bbd1e6ef773add4e470b81aed45a2c9509f4921d087131174aa4b,0⟩,⟨0xbf5ffffe,13,0,0x54250c0401a04,0x80be5eef479bb9d6ea72385aed5692d164ab552a1249143a14e2622c154964a1f0f46c31,0⟩,⟨0xfff7e,13,0,0xb858250c0401a0a,0x471f0f46c31,0⟩,⟨0x7ffffffe,13,0,0xb8582511060200d,0x79bc9d6ea72381a8b455aa9509f492450a8438988ba582a92c943e,0⟩,⟨0x5ddffe,13,0,0x5c2511060200d,0x2c154964a1f0f46c31,0⟩,⟨0x5ddffec,13,0,0x5c2a12860200d,0x9248a14c458,0⟩,⟨0x2d786,12,0,0x4218068280801,0x2e160a84a22,0xb96ecd8af5aad48b01fbe⟩,⟨0x7bffc,61,0,0x4218068280801,0x381b0d46830,0⟩,⟨0xd27fe,61,0,0xb04218068280801,0x1f0f478381b0d46830,0⟩,⟨0x1ffefc,61,0,0x44210c0340801,0x259287c3d1e0d86a30,0x112141⟩]
def rowAt2 : Array RawRow := #[⟨0x6b137eb77e,64,0,0xf87a35110841a04,0x5a6cb64b1586bd5cadd6ab156aad469b4ba451e8941a04fa6f369acc2592b93c9241188b452210c7c3d1e2ef75b85b6cb61ad1509e4921d0279389c0cc62,0⟩,⟨0x89b20e887e,64,0,0xf87836110841a04,0x2dd6cb5daacf65b2586bf59ac55a9d4da5d2683409dcc25f2c93c92411488431f8f97a3bdd6e16dad15092439e4e262,67⟩,⟨0xbf5eff7bdfffe,66,0,0x2b33093ad0e236,0x194c8e270781,0⟩,⟨0xbbbffde,64,0,0x7a3c110841a04,0xa84921cf262,0⟩,⟨0x2d787e,61,0,0xb044210c0340801,0x2a92c943e1e8f06c35,0x27cb95263c6⟩,⟨0x17ebdfe,69,0,0x258b044210c0340801,0x6f32988ba57,0⟩,⟨0x3dffe007e,69,0,0xd85822108340801,0x2512792c9245208fc6e35148842e0efe7ebe5e8f077badd2e672b81b6d96a31168a85327d248f43a10f26f32988ba57,72⟩,⟨0x2eefff7ffffe,71,0,0x228f474b80c436,0x187b95c6dd58,0⟩,⟨0xffffde,69,0,0x250f85822108340801,0x6f32988ba57,0⟩,⟨0xffffde,69,0,0x2a8f85822108340801,0x6f32988ba57,0⟩,⟨0xbbbf9ed30,69,0,0x259285822108340801,0x4e6713096cb2552893c9649229047e3d1b8d45e2b148944217077f3f5e8f3783bdd6ea74b99cae06db65aed4622d150a64fa75248f43a10f26f32988ba57,0x13a6cc⟩,⟨0x91ffb46cb7e,75,0,0x7a3cdd2e0311284404,0xc25e2e571b8586a541,0⟩,⟨0xbbbffdefffde,75,0,0x7a3a568872e92c9422,0xc7e331586c2e13037fbc5c6a752,0⟩,⟨0x3ffdfbfffdb7e,75,0,0x3cdd2b4439749422,0xc9e471f8cc5e1b0981bc5c6a752,0⟩,⟨0x1fffef7ffe,69,0,0xd45822108601a04,0x5469b4ba55228f45a2506813c9d4de6d359a4c2592b94c9e49229047e31168a44216f87a3c9e2ef75b81b6d465b0d68a84fa79249143a11027938198c45d,0xa74a8d0⟩,⟨0x3ffdffffffffe,79,0,0x261208b4505818,0x192c6e26f758,0⟩,⟨0x3ffdffffffffe,79,0,0x28b3095c50c418,0x195c4e22e558,0⟩,⟨0x580b1cbbab6400,79,0,0x256f4793bcf262,0x198cae22e55d,0⟩,⟨0x1777440000ffdffe,79,0,0x14aa2cc25714,0x19acce5f2189,0⟩,⟨0x197d516,61,0,0x54210c0340801,0x3c9c4c4572a92c943e,0⟩,⟨0xf7ffbde,61,0,0xb858210c0341401,0x2f176b95a2cd5cad562a14ca55127d3c9d4c25d2c9248a3d0882409f4f679389c0de6d361a8cc653117cba5a2c95cac5529144964a238f87a3c1c0d86a30,0⟩,⟨0x7ffbc,61,0,0x5c210c0341401,0x3c1c0d86a30,0⟩,⟨0xbbbffde,61,0,0x5c22108601a01,0x542993c9d492451e82409e4e27036998c4572a92c943e1e8f06c35,0⟩,⟨0xfff7e,61,0,0x4a210c0341404,0x471f0f46c34,0⟩,⟨0x1a4ffffde,61,0,0xb04a210c0341404,0x44e250c85c2a0d047dbe5eef57a3cde4eb75391c2e06f36daed4612f168b3592c150a54fa6d309248a1d087938988be5d2e168ac552912c94471f0f46c34,90⟩,⟨0x7ffbdffffe,89,0,0x35168b01f0d84a21,0x15fa6d2e772f,0⟩,⟨0x3fffdfe,61,0,0xb85825108601a0a,0x4c24922843c988ba5a,0⟩,⟨0x4d30ade,61,0,0x5c25108601a0a,0x9849244f2713117cb4562a948964a238f87a36,0⟩,⟨0x32fafdfe,12,0,0x14080280801,0x375b8d76ab499ec56230d84c1602f176b9582b95aac55a9d48a34f26d30974b241108741204fc7d3d9c4e06d36198b85a2c960a4512591c7c3c1c0d46831,0x2fde⟩,⟨0x9a5ac9110,93,0,0x1025a2c0f82804,0x11c88c31e8e1,0⟩,⟨0x7bffdfffe,93,0,0x156902d0f86a04,0x133863e1e8e1,0⟩,⟨0x7bffc,12,0,0x19080341401,0x1c0d46230160a84a22,0⟩]
def rowAt3 : Array RawRow := #[⟨0xf03fc0,12,0,0x210c8341401,0x361a8cc653117cba5a2c95cac522892c8e3e1e0e06a30160a84a22,0⟩,⟨0x2fd7e,6,0,0x10070280802,0x178b8582a13088421c0d8643016,0⟩,⟨0xd27e,6,0,0x11070280802,0xf070361a0c8602c15,0xd5a7464⟩,⟨0x1acdfdb0,99,0,0x3011070280802,0x33598c963b097ebe5eaf174b65aac560af54a7d389b4c24d1c8d44a1d0c843f9e0ea73389a0c05d2e168aa542912c94472290c7c3d1b0d05e2e160a84c22,0x19f365⟩,⟨0x693bec2810,100,0,0x4e210e255170a82202,0x1669fc35fef4,0⟩,⟨0x177ffdfffe,100,0,0x4f92c8a2e15060220e,0x1469fcba4319,0⟩,⟨0xbbffeffff6,100,0,0x4f9288a3e170a8220e,0x152a651a7f17,0⟩,⟨0x16be1de7e,99,0,0x15070280802,0x43e1d0c84c1a07007fbedf4f67abd1e6ed7439dc6e270b7db4d86bb4598c8612f578ba58ac15e9c4da611c8d439e0e26b30170b4542912c8e462290c7c34,0⟩,⟨0x6b37f6c,99,0,0x16088280802,0x50a7d369846a250e86421fcea73389a0c6602e970b4522712c8e451f0d05e2e160a84c22,0⟩,⟨0x7fffe,99,0,0x19088381402,0x2f160a84c22,0⟩,⟨0x2fd0,6,0,0x11070340c04,0x190c0582a14,0⟩,⟨0x1efc,1,0,0x38180801,0x160903c1c0a,0xe5c786d⟩,⟨0x3dfe0c0,108,0,0x78280801,0x26d34984ba59188b43a110682409f4f87b3b1c4e06f371b4d86733194c25e2e970b4592a948a24d259288e3e1e8f070371b0d4682e168b05425110703218,0x37ee⟩,⟨0x500c65710,109,0,0x1088326894320a,0x12382bd1c0c6,0⟩,⟨0x1efff7bde,109,0,0xcc3e168883819,0xf478b19869e,0⟩,⟨0x1fffef6,108,0,0x70280e04,0x41a00ee72389a4ba5c2d968aa542913c984b2511c843e1e8e86c34170b05428110703218,0⟩,⟨0x3c066,108,0,0xb0280e04,0x2e160a85022,0⟩,⟨0xd27fe,108,0,0x903c1404,0x1f0d05c2d160ac5422,0⟩]
def rowAt (i : ℕ) : RawRow :=
  if i<64 then if i<32 then rowAt0[i%32]?.getD default else rowAt1[i%32]?.getD default else if i<96 then rowAt2[i%32]?.getD default else rowAt3[i%32]?.getD default
def book : Book := ⟨114,191,9,7,primeAt,rowAt⟩
theorem root_node : book.state 0 = ⟨[31,47,53,73],[1],4346229543,33,191⟩ := by apply same_sound; decide +kernel
end OMA.FortySevenNo127A

/- A connected, fully certified subtree of the first q=47 window. -/
namespace OMA.FortySevenNo127A
open ElevenCensusReplay ElevenReplaySound FortySevenCompact FortySevenH2Wheels
def cert := FortySevenSinglePass.test book factor FortySevenNo127PairHints.hint
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c0 : PLift (cert 0=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c1 : PLift (cert 1=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c2 : PLift (cert 2=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c3 : PLift (cert 3=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c4 : PLift (cert 4=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c5 : PLift (cert 5=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c6 : PLift (cert 6=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c7 : PLift (cert 7=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c8 : PLift (cert 8=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c9 : PLift (cert 9=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c10 : PLift (cert 10=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c11 : PLift (cert 11=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c12 : PLift (cert 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c13 : PLift (cert 13=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c14 : PLift (cert 14=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c15 : PLift (cert 15=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c16 : PLift (cert 16=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c17 : PLift (cert 17=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c18 : PLift (cert 18=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c19 : PLift (cert 19=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c20 : PLift (cert 20=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c21 : PLift (cert 21=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c22 : PLift (cert 22=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c23 : PLift (cert 23=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c24 : PLift (cert 24=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c25 : PLift (cert 25=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c26 : PLift (cert 26=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c27 : PLift (cert 27=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c28 : PLift (cert 28=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c29 : PLift (cert 29=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c30 : PLift (cert 30=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c31 : PLift (cert 31=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c32 : PLift (cert 32=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c33 : PLift (cert 33=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c34 : PLift (cert 34=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c35 : PLift (cert 35=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c36 : PLift (cert 36=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c37 : PLift (cert 37=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c38 : PLift (cert 38=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c39 : PLift (cert 39=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c40 : PLift (cert 40=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c41 : PLift (cert 41=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c42 : PLift (cert 42=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c43 : PLift (cert 43=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c44 : PLift (cert 44=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c45 : PLift (cert 45=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c46 : PLift (cert 46=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c47 : PLift (cert 47=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c48 : PLift (cert 48=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c49 : PLift (cert 49=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c50 : PLift (cert 50=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c51 : PLift (cert 51=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c52 : PLift (cert 52=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c53 : PLift (cert 53=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c54 : PLift (cert 54=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c55 : PLift (cert 55=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c56 : PLift (cert 56=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c57 : PLift (cert 57=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c58 : PLift (cert 58=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c59 : PLift (cert 59=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c60 : PLift (cert 60=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c61 : PLift (cert 61=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c62 : PLift (cert 62=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c63 : PLift (cert 63=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c64 : PLift (cert 64=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c65 : PLift (cert 65=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c66 : PLift (cert 66=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c67 : PLift (cert 67=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c68 : PLift (cert 68=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c69 : PLift (cert 69=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c70 : PLift (cert 70=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c71 : PLift (cert 71=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c72 : PLift (cert 72=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c73 : PLift (cert 73=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c74 : PLift (cert 74=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c75 : PLift (cert 75=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c76 : PLift (cert 76=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c77 : PLift (cert 77=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c78 : PLift (cert 78=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c79 : PLift (cert 79=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c80 : PLift (cert 80=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c81 : PLift (cert 81=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c82 : PLift (cert 82=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c83 : PLift (cert 83=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c84 : PLift (cert 84=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c85 : PLift (cert 85=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c86 : PLift (cert 86=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c87 : PLift (cert 87=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c88 : PLift (cert 88=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c89 : PLift (cert 89=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c90 : PLift (cert 90=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c91 : PLift (cert 91=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c92 : PLift (cert 92=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c93 : PLift (cert 93=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c94 : PLift (cert 94=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c95 : PLift (cert 95=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c96 : PLift (cert 96=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c97 : PLift (cert 97=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c98 : PLift (cert 98=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c99 : PLift (cert 99=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c100 : PLift (cert 100=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c101 : PLift (cert 101=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c102 : PLift (cert 102=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c103 : PLift (cert 103=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c104 : PLift (cert 104=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c105 : PLift (cert 105=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c106 : PLift (cert 106=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c107 : PLift (cert 107=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c108 : PLift (cert 108=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c109 : PLift (cert 109=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c110 : PLift (cert 110=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c111 : PLift (cert 111=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c112 : PLift (cert 112=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c113 : PLift (cert 113=true) := ⟨by decide +kernel⟩
private theorem certificates : Covers cert 0 114 := (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c0.down) (join_intervals (FortySevenSinglePass.point c1.down) (FortySevenSinglePass.point c2.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c3.down) (FortySevenSinglePass.point c4.down)) (join_intervals (FortySevenSinglePass.point c5.down) (FortySevenSinglePass.point c6.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c7.down) (join_intervals (FortySevenSinglePass.point c8.down) (FortySevenSinglePass.point c9.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c10.down) (FortySevenSinglePass.point c11.down)) (join_intervals (FortySevenSinglePass.point c12.down) (FortySevenSinglePass.point c13.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c14.down) (join_intervals (FortySevenSinglePass.point c15.down) (FortySevenSinglePass.point c16.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c17.down) (FortySevenSinglePass.point c18.down)) (join_intervals (FortySevenSinglePass.point c19.down) (FortySevenSinglePass.point c20.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c21.down) (join_intervals (FortySevenSinglePass.point c22.down) (FortySevenSinglePass.point c23.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c24.down) (FortySevenSinglePass.point c25.down)) (join_intervals (FortySevenSinglePass.point c26.down) (FortySevenSinglePass.point c27.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c28.down) (join_intervals (FortySevenSinglePass.point c29.down) (FortySevenSinglePass.point c30.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c31.down) (FortySevenSinglePass.point c32.down)) (join_intervals (FortySevenSinglePass.point c33.down) (FortySevenSinglePass.point c34.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c35.down) (join_intervals (FortySevenSinglePass.point c36.down) (FortySevenSinglePass.point c37.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c38.down) (FortySevenSinglePass.point c39.down)) (join_intervals (FortySevenSinglePass.point c40.down) (FortySevenSinglePass.point c41.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c42.down) (join_intervals (FortySevenSinglePass.point c43.down) (FortySevenSinglePass.point c44.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c45.down) (FortySevenSinglePass.point c46.down)) (join_intervals (FortySevenSinglePass.point c47.down) (FortySevenSinglePass.point c48.down)))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c49.down) (FortySevenSinglePass.point c50.down)) (join_intervals (FortySevenSinglePass.point c51.down) (FortySevenSinglePass.point c52.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c53.down) (FortySevenSinglePass.point c54.down)) (join_intervals (FortySevenSinglePass.point c55.down) (FortySevenSinglePass.point c56.down))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c57.down) (join_intervals (FortySevenSinglePass.point c58.down) (FortySevenSinglePass.point c59.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c60.down) (FortySevenSinglePass.point c61.down)) (join_intervals (FortySevenSinglePass.point c62.down) (FortySevenSinglePass.point c63.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c64.down) (join_intervals (FortySevenSinglePass.point c65.down) (FortySevenSinglePass.point c66.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c67.down) (FortySevenSinglePass.point c68.down)) (join_intervals (FortySevenSinglePass.point c69.down) (FortySevenSinglePass.point c70.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c71.down) (join_intervals (FortySevenSinglePass.point c72.down) (FortySevenSinglePass.point c73.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c74.down) (FortySevenSinglePass.point c75.down)) (join_intervals (FortySevenSinglePass.point c76.down) (FortySevenSinglePass.point c77.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c78.down) (join_intervals (FortySevenSinglePass.point c79.down) (FortySevenSinglePass.point c80.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c81.down) (FortySevenSinglePass.point c82.down)) (join_intervals (FortySevenSinglePass.point c83.down) (FortySevenSinglePass.point c84.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c85.down) (join_intervals (FortySevenSinglePass.point c86.down) (FortySevenSinglePass.point c87.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c88.down) (FortySevenSinglePass.point c89.down)) (join_intervals (FortySevenSinglePass.point c90.down) (FortySevenSinglePass.point c91.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c92.down) (join_intervals (FortySevenSinglePass.point c93.down) (FortySevenSinglePass.point c94.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c95.down) (FortySevenSinglePass.point c96.down)) (join_intervals (FortySevenSinglePass.point c97.down) (FortySevenSinglePass.point c98.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c99.down) (join_intervals (FortySevenSinglePass.point c100.down) (FortySevenSinglePass.point c101.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c102.down) (FortySevenSinglePass.point c103.down)) (join_intervals (FortySevenSinglePass.point c104.down) (FortySevenSinglePass.point c105.down)))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c106.down) (FortySevenSinglePass.point c107.down)) (join_intervals (FortySevenSinglePass.point c108.down) (FortySevenSinglePass.point c109.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c110.down) (FortySevenSinglePass.point c111.down)) (join_intervals (FortySevenSinglePass.point c112.down) (FortySevenSinglePass.point c113.down))))))))
theorem eliminated {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[31,47,53,73],[1],4346229543,33,191⟩ V) : False := by
  apply FortySevenSinglePass.closed book factor_dvd certificates ha (i:=0) (by decide) V
  simpa only [root_node] using r
end OMA.FortySevenNo127A

/- Packed input for the previously checked finite q=47 windows. -/
namespace OMA.FortySevenNo127B
open FortySevenCompact ElevenCensusReplay ElevenReplaySound
def primeAt0 : Array ℕ := #[37,47,53,61,191,211,281,317,383,421,443,487,563,751,887,1123,1531,1951,0x8cb,0x9e3,0xb6f,0xbf5,0xd3f,0xddb,0x11a1,0x13bb,0x16d3,0x1777,0x17e9,0x17ff,0x1a7d,0x1bbf]
def primeAt1 : Array ℕ := #[0x1fff,0x232f,0x2333,0x2777,0x2ccb,0x2fd1,0x34ff,0x377f,0x3cdf,0x3cf7,0x3ffd,0x465d,0x467f,0x5fa1,0x5ffb,0x648d,0x69c5,0x69f7,0x6caf,0x6ebf,0x6efb,0x79b1,0x79ff,0x8cc5,0x8ff9,0x9af3,0xa2a9,0xb69f,0xb6ef,0xc8a1,0xc919,0xd27f]
def primeAt2 : Array ℕ := #[0xdd7d,0xddbf,0xddf5,0xddfb,0xecc9,0x1195f,0x11989,0x11a1f,0x1352b,0x135e5,0x13bbf,0x1449d,0x1460f,0x165e5,0x16d3f,0x17e87,0x17eff,0x19237,0x1a4fd,0x1bbef,0x1ffff,0x2317f,0x232bd,0x232e7,0x23327,0x233ff,0x26a55,0x289cf,0x28aa7,0x2da25,0x2da7b,0x2ffe7]
def primeAt3 : Array ℕ := #[0x34f9f,0x39e6b,0x3b323,0x3cf7f,0x3ffdf,0x430eb,0x4667f,0x467ff,0x4eeb3,0x598c3,0x5ad63,0x5fa1f,0x5ffb7,0x69935,0x69f3d,0x6bfab,0x6c865,0x6caff,0x6e959,0x6ebff,0x79edf,0x79fff,0x7ffbd,0x7ffff,0x8c143,0x8cc9f,0x8ccbf,0x8cffb,0x8ff8f,0x9af3f,0x9dded,0x9ddf3]
def primeAt4 : Array ℕ := #[0xb681b,0xbbfff,0xbf43d,0xbf47f,0xbff5f,0xbffff,0xd27ff,0xd3277,0xd32e9,0xdd269,0xddf5f,0xddfbf,0xe777b,0xe8717,0xfff7f,0xffffd,0x118bf7,0x11989f,0x11993f,0x1199fb,0x119ff5,0x119fff,0x11ff1d,0x135e5f,0x13bbe7,0x1449df,0x146227,0x1632d1,0x1632d7,0x16d035,0x16d12f,0x16d20f]
def primeAt5 : Array ℕ := #[0x17e87f,0x17feff,0x1910f5,0x1a4ffd,0x1a5fff,0x1a64d3,0x1a7dff,0x1b2197,0x1baf9f,0x1bb5ff,0x1cecc7,0x1e6f7f,0x1ffefd,0x232d29,0x23326f,0x23fe39,0x23fe7f,0x269857,0x26bcff,0x278803,0x287e01,0x28ae57,0x28c44d,0x2cb3c3,0x2cb6e1,0x2cca3d,0x2da06f,0x2da2bf,0x2db939,0x2efdcb,0x2ffe6f,0x2ffff9]
def primeAt6 : Array ℕ := #[0x324067,0x349fff,0x34f9e7,0x375f7f,0x377eff,0x39ddef,0x39e483,0x3a2385,0x3cf7ff,0x3fffdf,0x467ff9,0x467ffb,0x47fc3f,0x4b1547,0x4d30ad,0x4d4aff,0x4eeff9,0x4eefff,0x515575,0x51889f,0x599479,0x5b457f,0x5ddfff,0x5fa1e7,0x5ffcf9,0x5fffed,0x64507f,0x69f3df,0x6bfabf,0x6e9347,0x6ebefd,0x6efa7f]
def primeAt7 : Array ℕ := #[0x73f01f,0x73f021,0x740731,0x766769,0x77741b,0x79b1ff,0x79ffff,0x88f79f,0x8cbfff,0x8cc47f,0x8cc9bf,0x8ccfff,0x8ff87f,0x8ffff3,0x9af2f7,0x9b1101,0x9ddfed,0x9e5cf1,0xa2c977,0xa3067f,0xb2db87,0xb3185f,0xb6846b,0xb68afb,0xb6e4e3,0xbf47ff,0xd3277f,0xd337c3,0xd37f7b,0xd37ff3,0xd3e7bd,0xe777bf]
def primeAt8 : Array ℕ := #[0xe7819d,0xe79209,0xf3fffd,0xffffdf,0x111cfa1,0x111d079,0x119737f,0x11fffe7,0x127f675,0x12c551f,0x13529cb,0x1357165,0x1358173,0x135e7f7,0x1362203,0x13bbfe7,0x13cc5d7,0x1462267,0x16d0cbf,0x16d3d7f,0x17e72e7,0x19d82af,0x19e285d,0x1a64d7f,0x1a65de7,0x1a6ff0f,0x1a6ffe1,0x1bbe9ff,0x1ceef5f,0x1ceef7d,0x1d11c27,0x1d99da3]
def primeAt9 : Array ℕ := #[0x1e7e91f,0x1e7ffff,0x1ffe7ff,0x1fffef7,0x21744eb,0x224aeab,0x232d29f,0x232ffff,0x233f5ff,0x233feff,0x2343b5f,0x23fffab,0x2598d31,0x26a550f,0x26adefd,0x2777b3f,0x2777fb3,0x27973df,0x2798baf,0x28a9f2f,0x28aaba7,0x28b263f,0x28b2f35,0x2cca835,0x2d924df,0x2da26cb,0x2eedfff,0x2eee887,0x2eefff7,0x2fd0dff,0x33c5e87,0x349ffff]
def primeAt10 : Array ℕ := #[0x34bffdf,0x34c9dbf,0x34cba79,0x34f9fff,0x36432df,0x3657fb5,0x39f738d,0x3cf5245,0x3cf6f7f,0x3d0b7a3,0x3fffdff,0x4308a57,0x460a17f,0x463ac8f,0x465a51f,0x467ead7,0x49fdab5,0x4d2d65f,0x4d30adf,0x4d887b1,0x4f0d0bf,0x5165e69,0x51683ff,0x5994775,0x5b40ddf,0x5ddffed,0x5dfd0ff,0x5fa1fff,0x6480b59,0x6982f51,0x69f3cdf,0x6caffff]
def primeAt11 : Array ℕ := #[0x6e959ff,0x79efdff,0x8c75eff,0x8cb4a3d,0x8cfb1d7,0x93fb5ff,0xa2cbcd1,0xb31850f,0xb328f7f,0xb635b9d,0xb681a7f,0xb681bff,0xbbbffdf,0xbbf72ff,0xbbfa1fd,0xbf43cdf,0xc88465f,0xc887a7f,0xcecdd09,0xd27ffff,0xd305f37,0xd3777c9,0xd3e79ff,0xd95934f,0xe869dc5,0xf363fb5,0xf37bf7f,0xf3dffff,0x119694f7,0x119737ff,0x127f675f,0x127ffc87]
def primeAt12 : Array ℕ := #[0x13621ec7,0x165b131f,0x16651dd7,0x17df380b,0x1910f5ff,0x1a41bebf,0x1a5f2b59,0x1a5ffef7,0x1a659267,0x1a6f0e0f,0x1a7cf7ff,0x1b22bfb5,0x1bbf7dff,0x1e6c487f,0x1e6c7c87,0x1e7bfffd,0x1fffeff7,0x233f56b7,0x24feca1f,0x26a44ad3,0x26bcffff,0x26c43d8d,0x26da597f,0x27694159,0x28b34fff,0x2cca3b65,0x2cca3bad,0x2d8d39df,0x2d924dff,0x2da7bfff,0x2fd0f7ff,0x3221e9ff]
def primeAt13 : Array ℕ := #[0x34837d7d,0x349e4dd7,0x37499a1f,0x374acfb5,0x3a14b1c1,0x3cf5245f,0x3cf60901,0x3fffdedf,0x467c8c09,0x4d4895a5,0x4ed285ff,0x4eebffff,0x5166c2a1,0x5b1c5b7f,0x5ddd0b21,0x5ddfffff,0x5dfd0fff,0x5dffd0ff,0x5fa1e6f7,0x5fa1ffff,0x6443d3fd,0x6480ce59,0x697c999f,0x697fffff,0x6996499f,0x6e959fff,0x79efdfff,0x7ffbc001,0x7fffe7ff,0x7fffffff,0x8c75ccbf,0x8cb9bf7f]
def primeAt14 : Array ℕ := #[0x8ccbffff,0x8cf6e41d,0x93f90fb5,0x9a912b4f,0x9af3ffff,0xa2cd90ff,0xad163cb5,0xb2d88187,0xb646d5df,0xbbf9f0ff,0xbbfa1fdf,0xbbffa1fd,0xbbffe7c3,0xbeffdc2f,0xbf43a05d,0xbf47ffff,0xc886bc1f,0xc887acb5,0xc887aff7,0xcd779c67,0xd3787077,0xd3e79fff,0xd95934ff,0xd95f934f,0xd95fed7f,0xe271ce71,0xe7e74633,0xf3dfffff,0xff6e3167,0xfff38005,0x10658fc1d,0x118ebb0ff]
def primeAt15 : Array ℕ := #[0x127f21fff,0x127f650f7,0x127ffc87f,0x135e7fff7,0x13b4a0ac7,0x13c33cd83,0x15ecfe591,0x166258e79,0x1777fb997,0x17df3ec2f,0x17e8740b9,0x17e87ffff,0x17e8ffdff,0x17e8ffffd,0x19e285dff,0x19e28a743,0x1a41bebff,0x1a4f23a1f,0x1a5ff2667,0x1a7cfff7f,0x1c72cb43f,0x1cf14c4cf,0x1e7b0c1ff,0x1ffefdfff,0x233ec75ff,0x233f56b7f,0x26968411f,0x26bcfe7c3,0x28c146ed7,0x2aab6894d,0x2ac6a9bb5,0x2da06ffff]
def primeAt16 : Array ℕ := #[0x2eee84197,0x2eee85907,0x2eefe887f,0x2eefff7ff,0x33c50b75f,0x33c50b9ff,0x36564827b,0x377d36283,0x377efffff,0x38e59687d,0x3cf7eff7f,0x3cf7fffff,0x463af7f7f,0x467e9cc09,0x49fdab5ff,0x49fdaff7f,0x49fff675f,0x4d79d942f,0x515575fff,0x5556d15e7,0x558d3dd1f,0x56f47c999,0x596dc30c1,0x598c2f7ff,0x5b1c5b7ff,0x5b43dafff,0x5dfd0fef7,0x5dfd0ffff,0x5dffd0fe7,0x6480b59ff,0x69ba6e683,0x6e959ffff]
def primeAt17 : Array ℕ := #[0x6ef881303,0x6efa5e70b,0x6efa6c505,0x73c53133f,0x79ec25117,0x79efffffd,0x939d2241f,0x93fb521ff,0x93fb56bfd,0x9a5a1047f,0x9af3fffff,0x9da4e2c9f,0xa268330b3,0xb2d88187f,0xb2d898f7f,0xb3182673b,0xb634e77ff,0xb638b6fdf,0xb687b5ffd,0xbbfa1fdff,0xbbfa1ffdf,0xbbfa1fffd,0xbbffa1fdf,0xbf43dffff,0xbf43ffdff,0xc886bc1ff,0xc887ac307,0xcf141d957,0xd3786cb07,0xd95fed7ff,0xe78a6267d,0xffff7ffff]
def primeAt18 : Array ℕ := #[0x1195edcd41,0x119977333f,0x119fadcc09,0x1273a5a6d1,0x127ffd9d7f,0x134b4208fd,0x166304ce75,0x16c8d4c731,0x16d0f4260b,0x16d0f6bfff,0x1777ffbdff,0x177f43ffbd,0x17e8ffffdf,0x1a4ffff7ff,0x1a5ff2c967,0x1a6e93b103,0x1bbf72203f,0x1e7a91b005,0x1e7a9220c1,0x1e7bffffdf,0x1ffefdffff,0x1fffef7fff,0x24fffb5fff,0x289a0cc2cf,0x2da0807093,0x2eee76e5ff,0x2eefffff7f,0x2effe87f7f,0x2fd0e8171f,0x33c514ffff,0x34bffdffff,0x34dd283fff]
def primeAt19 : Array ℕ := #[0x36564d321f,0x37499ebed7,0x374ac916a5,0x377c440fff,0x3cf61288b7,0x3cf7ffffbd,0x3cf7ffffff,0x3ffde0007f,0x3ffde7ffff,0x3ffde80041,0x467c856e1d,0x467ead7fff,0x467ebffb5f,0x5165efffff,0x596c40c3f7,0x59950fffff,0x5b4100e125,0x5b43daffe7,0x5dffd0fef7,0x5dffd0fefd,0x5dfff3e17f,0x5fa1e7ffff,0x693ffdffff,0x69ba6e683f,0x6cac9a77ff,0x6e959fffff,0x6efa5e70bf,0x73c6da9e77,0x79ea20907f,0x7ffbdfffff,0x8cf90adc39,0x93fb56bfb5]
def primeAt20 : Array ℕ := #[0x93ffb5ffff,0x93fffffed7,0xa2cbdffed7,0xa2cbdffffd,0xb3182673bf,0xbbbffdffff,0xbbffa1d0ff,0xbf47fffe7f,0xd2ff967fff,0xd2fff7ffff,0xf362d7ffff,0xf3dfffffff,0xfff7d00101,0xfff7effff7,0xffff7fffff,0x127f21f69ff,0x127f6ad7fff,0x134b919e9ff,0x16d08d1103f,0x16d0f6bffff,0x17773b72ff7,0x1777fffffff,0x17e87bfffdf,0x17e87ffbfdf,0x1bbf7c880ff,0x1fffeff7fff,0x24ffed7597f,0x2fd0fff7fbd,0x3221eb0c1ff,0x33c5075e3ff,0x34837d7dfff,0x34dd373417f]
def primeAt21 : Array ℕ := #[0x56884b329f5,0x5b4234440ff,0x5b43daffe7f,0x5ddffef7fff,0x693cad6c101,0x7ffbf7fffb7,0x7fffe7fffff,0xb2d88187fff,0xb681bd4f6bb,0xd95fe3f977f,0x166488e4a255,0x1fffef6f7fff,0x37498762629d,0x374999875fff,0x3cf7efff7fff,0x3fffdfedffff,0x6caff69fffff,0xb3180573d07f,0xbbbffdefffdf,0xd95fe3f977ff,0xffffdfffffff,0x2fd0f37b7ffff,0x5fa1b7260c847,0x697ffbdffffff,0xb312a76330e97]
def primeAt (i : ℕ) : ℕ :=
  if i<352 then if i<160 then if i<64 then if i<32 then primeAt0[i%32]?.getD 1 else primeAt1[i%32]?.getD 1 else if i<96 then primeAt2[i%32]?.getD 1 else if i<128 then primeAt3[i%32]?.getD 1 else primeAt4[i%32]?.getD 1 else if i<256 then if i<192 then primeAt5[i%32]?.getD 1 else if i<224 then primeAt6[i%32]?.getD 1 else primeAt7[i%32]?.getD 1 else if i<288 then primeAt8[i%32]?.getD 1 else if i<320 then primeAt9[i%32]?.getD 1 else primeAt10[i%32]?.getD 1 else if i<512 then if i<416 then if i<384 then primeAt11[i%32]?.getD 1 else primeAt12[i%32]?.getD 1 else if i<448 then primeAt13[i%32]?.getD 1 else if i<480 then primeAt14[i%32]?.getD 1 else primeAt15[i%32]?.getD 1 else if i<608 then if i<544 then primeAt16[i%32]?.getD 1 else if i<576 then primeAt17[i%32]?.getD 1 else primeAt18[i%32]?.getD 1 else if i<640 then primeAt19[i%32]?.getD 1 else if i<672 then primeAt20[i%32]?.getD 1 else primeAt21[i%32]?.getD 1
def rowAt0 : Array RawRow := #[⟨420,0,1,0x100300801,0x90200701805,0xc4c3c2610c0b0302⟩,⟨1950,1,1,0x100300801,0xf0380d0300b,0⟩,⟨0x1776,1,0,0x50100300801,0x1905c120380c,1284⟩,⟨0x8cc4,3,0,0xe0300500c01,0x2b0a4270841c,0⟩,⟨0x1fffe,3,0,0x170380c01401,0x11c380c82b0a42107c1c,0x9080706⟩,⟨0x7ffbc,5,0,0x841f0380c01401,0x6f1ac6518455,0⟩,⟨0x3fffde,5,0,0x841c05c0c01401,0x2d0ad2a0a72408f1e0771c46b19455,0⟩,⟨0x3fffde,5,0,0xc82b0a40e01401,0xac240791e055,0⟩,⟨0x34f9e6f7e,5,0,0x380841f03805,0x20480e02805f87d1f17a9e979de676dd6751ce6f9bd6f1b06bda8685976458b619845dd6d57d5a5554d52d444f53c491043fcdc35cca30cad2489023c791e0771bc6518455,10⟩,⟨0x16e545cdd8c0000,9,0,0x7e1be6a1865b4ff,0x2b3ab2a4a7e4b,0⟩,⟨0xd3e,1,0,0x90100300801,0x16048110380c,0⟩,⟨886,1,1,0x180400801,0xe0340c02c0a,0x605f5e592b282714130e0d⟩,⟨0x11a0,12,1,0x180400801,0x18054140480f,0⟩,⟨0x13ba,12,1,0x280400801,0x19060150480f,0x100f⟩,⟨0x1352a,14,0,0x480f02802,0x421002b0a821,0⟩,⟨0x3cf7e,14,0,0x601202802,0x16c5514c491002b0a821,0x1211⟩,⟨0xf3dfffe,16,0,0x2b0601202802,0x5d1725b968589485013948d043d8d0324c22f8aa290a324087208781a864,0⟩,⟨0xfe38aab4,16,0,0x2a0841802802,0x735cb71dc46f9bd6e5b16a99d66594625745c56f56d4950139410d0308ad2a8a42408f21c821e075,0⟩,⟨0x1bbe,12,1,0x300600801,0x1e06c180500f,0⟩,⟨0x13bbe,12,1,0x300a00801,0x124471003c0e0360cc2d,0x26252423201f1e1d1c1b1a1918171615⟩,⟨0x430ea,20,1,0x300a00801,0x5a1544f1344b,0⟩,⟨0xd27fe,20,0,0xf00a00801,0x821e07217c55,0⟩,⟨0x7fffe,20,1,0x1000c00801,0x1c8681985a1545313c4d,0⟩,⟨0x26a550e,20,0,0x1003c00801,0x4911442d0432890208781c85f15453,0⟩,⟨0x119fbfe,20,0,0xb40c02801,0x41101398c22909021c78,0⟩,⟨0xd328e,20,1,0x4903001,0x861e05b1544f,0⟩,⟨0x3fffde,20,0,0x490f001,0x901e05f16c55,0⟩,⟨0x8cffa,20,1,0x3802802,0x781a05a1544b,0⟩,⟨0x2b7a0c4,20,1,0x4702802,0x4c9314b12a4911b4691844108410fe3f4f23c4ee3a8e2368d2344d0330cb328c2300a6290962549021c862087c1e06e1a05a1544b,0⟩,⟨0x467fe,20,1,0x3603002,0x661785a1544f,0⟩,⟨0x7fffe7fe,20,0,0x3c0d802,0x19e4109020878,0⟩,⟨0x34c9dfe,20,1,0x400e002,0x5093f4c12e4b12a4912046d1a4590f42d08410fe3f4fb3c0ee390da330cb328c0264962549224088218822007f1f0781a05a15453,0x2221⟩]
def rowAt1 : Array RawRow := #[⟨0xffff7fffe,32,0,0x248861e05510002,0x237875cc6f9b2,0⟩,⟨0x9b10f636,32,0,0x902205510002,0x6f9bd6c996645815514b,0⟩,⟨0x223de7a,20,1,0x330300a,0x4911042908410f43c4ee3a0da348d1338ca308c02909021c861e05513c4b,0⟩,⟨0x2ffff8,20,1,0x400cc0c,0x992408620078,0⟩,⟨0xd3277e,20,1,0x12438,0x3b8e1368ca30092240882187816c55,0⟩,⟨0x2ffff8,20,1,0x12447,0xa6240861e06e,0⟩,⟨0x11a0,12,1,0x380601001,0x18054140480f,0⟩,⟨0x26d8e80,12,0,0x340a01001,0x12b4a1274952448d224851f4791d455124350941d0440d003a4e7398db350ca320c6308b72d8ae2b4a426c9023c8d21c781dc761945815453120400f8370d82c0ac2208419,0x2a29⟩,⟨0xa2b6c5fe,40,0,0x10440cad1605514c01,0x1be6458e5f94b,0⟩,⟨0x3ffff3ff7ffe,40,0,0x10941cc224037,0x2a79ddc06f9bd,0⟩,⟨0x17fe,12,1,0x380a01001,0x1c0681905412,0x58575654534a2e2d2c⟩,⟨0x377e,43,1,0x380a01001,0x2408c210801e,0⟩,⟨0xd27e,43,1,0x700a01001,0xf8390dc360d42f0ac28090210801e,0⟩,⟨0x377e,43,1,0x480e02801,0x2408c210801e,0x4544434131302f⟩,⟨0x13bbe,46,1,0x480e02801,0x44100360a828,0⟩,⟨0xb2db86,46,0,0x1e0480e02801,0x398d733cca324c22e4b22b8a428ca224087214781d46415453100360bc2a,0⟩,⟨0xddfa,46,1,0x210480e02801,0x400d82b0a828,0x403f3e3735343332⟩,⟨0x2777fb2,49,1,0x2b0a80e02801,0x4b52c4992448d104210641504408fc3e4f83c4ee3b0e6368d7358d2344cf328c7308c02f4bc2c8a42509021c861e0751b4671544b,0⟩,⟨0x79ede,49,1,0x400a82103801,0x671946015453,0⟩,⟨0x5ddffec,49,1,0x400ac2a03801,0x1574f5233b0d7,0⟩,⟨0x1459b1c20,49,0,0x2b0a0120380a,0x1df779dc769d574dd271dc66f9bd6edb56c1ad6a1a6695a0645906358a6157c5d1725b5625695352d485013d49123410f535ccf328c9314c22e4b2290a32408c21c7819055,54⟩,⟨0x16d0f4260be,53,0,0x19135cc9290900ac28,0x28694a4982604,0⟩,⟨0x349e4dd6,49,0,0x2a0a0210380a,0x6458d609745c56d5695352d495013d4f124410d733cca314c22c8ad2909023c8c21c781dc7519455,0x3d3c3b3a3938⟩,⟨0x16d0f6bfffe,55,0,0x1d4550a0210380a,0xa4a8f9f6789ca719be6896e599464a902338ba1f86a0980dc8719be6f1b0,0⟩,⟨0xb687b5ffdfe,55,0,0x1e0771d4280380a,0xaa6a8a8ea1a8299a5a95a527b9e2729be6996a4a8ce2e88a1f86a097c9c8,0⟩,⟨0x349fe5a2d6,55,0,0x52d3c4102a0a00a,0x24a8ce1a825be,0⟩,⟨0x2eefffff7e,55,0,0x191501040a8280840e,0x24e825c66f9b0,0⟩,⟨0xddfbffffffe,55,0,0x6094b501040a021,0x29a93a2f825be,0⟩,⟨0x69ba6e683e,55,0,0x5b4a41e07519428,0x9aa4b9262387e09821be,0⟩,⟨0x7ffbc,49,0,0x400a0210480e,0x651905514c44,0⟩,⟨0x7fffe,49,1,0xd82b0480e,0x6d19c6417855,0⟩,⟨0x79ede,49,1,0xd82a0840e,0x671946017855,0⟩]
def rowAt2 : Array RawRow := #[⟨0x3fffdede,46,0,0x230841202801,0x1a7695a268193649916418f639856017f5f57c5e9745c96759964589565455053d4b51d404dd2949d2442504398ca324c22b8ad290a32408f21c7b1e077194641545310036,66⟩,⟨0x2ac6a713720,65,0,0x1624108f1544008c01,0xa468fa3a8ba1283a0a81a026e9564590a408fe298921183e0b7e1f6705be,0⟩,⟨0x3cf7e,46,0,0x8c1202801,0x5514c400d82a,0⟩,⟨0x1d096ca0,46,0,0x80120380a,0x615825f1745c9715b5625695352d495013d4911c410f73d4e035ccf328c9308b92c8a428c9022c871e075190551505310c400d42a,0⟩,⟨0xf3dfffe,46,0,0x21080120380a,0x5d1725b55a54d404f53c410f73d4d733cc9308b92c8ad290a32408f21c78,0x49484746⟩,⟨0x3cf7ffffe,69,0,0x4f50421c2108012,0x1f7771be6417c,0⟩,⟨0xc887ac306,69,0,0x35cc22402108012,0x89a17832047dddc6f9bd,0⟩,⟨0xa2caa0440fe,69,0,0x35cc223c7808012,0xa9aa5a8a9da4e8ea368ca1a7799e66982559523b89a2185e0c811f8771be,0⟩,⟨0xbbba1fc010,69,0,0x5013d3249008420,0x2649424e6f9bd,0⟩,⟨0xddfa,43,1,0x701202801,0x400d82a0a024,0x524f4e4d4c4b⟩,⟨0x7fffe,74,1,0xa81c02801,0x751c4591544b,0⟩,⟨0x36432de,74,0,0x901c04801,0x13b4a513324a8,0⟩,⟨0x3fffdfe,74,1,0x1002a07001,0x52949515434ed3a4d9334c12c499244811944508410f93ccee3ace4368ca300bd2bca82649324089218801fc7a1e0751c45915453,0⟩,⟨0x1910f5fe,74,0,0xa01c0480a,0x5f1765d1725895252d404ed24410ca324c5308a428c90230871e06415444,0⟩,⟨0x1e7bfffc,74,0,0x1002807012,0x18d6297c5894b4ed24410ca324c52408c1e06415453,0x5150⟩,⟨0x1e7bffffde,79,0,0x314901544007012,0x91a408f63a8aa26831fb771d16f9bd,0⟩,⟨0x2da1b600fe,79,0,0x5f124240400a01c,0x91a2a825fb6f9bd6a190,0⟩,⟨0x2ffff8,74,1,0x360a81c,0x2f49f24c902187a1e075,0⟩,⟨0x1a4fc,43,0,0x701502801,0x400f4360ac21,0⟩,⟨0x127ffc86,43,0,0x681203801,0x5f1755cd6d5b16b595625795a5655052d494f529491043d4d7328c92ecb927890204781d4641542a,85⟩,⟨0x2eefff7fe,84,0,0x10435c7506801,0x2007e5be6b18c,0⟩,⟨0x5ffa,43,1,0x190380a,0x2b090230841e,0⟩,⟨0x8ff9f8,43,1,0x1c0640a,0xed3ace4374da364d2344cd328c2300bf2d4b12c0af2b4a42889d2709925c932408f22487218852007f1f47a1e0771c06d19463180591545312c45100390c42f0ac240841e,0⟩,⟨0x7fffe,43,0,0x1c06819,0x77194550ac21,0⟩,⟨0x465c,12,0,0x340c01801,0x2b0a42208413,0x5c5b5a⟩,⟨0x3ffde,89,0,0x2104c0c01801,0x571544711838,0⟩,⟨0x8cc47e,89,0,0x2b04c0c01801,0x38cd3328a5248901e0571544711838,0⟩,⟨0x1a5f2b58,89,0,0x290841301801,0x6017f5ed665454b5053549109410d3328ad2b0a52408f1e0771945715446,93⟩,⟨0x79fbfb5ffe,92,0,0x14b2b4a51e0460a401,0x25f95e418a213,0⟩,⟨0x1ffe,12,1,0x380c01801,0x200781c06c14,0⟩,⟨0x465e9ca,12,0,0x300b01802,0x5314b505344bd2448d0e431043bce537cca310be2e0b32b4ac2a4a5280982408f2087e1e0771d06517455128410ec3a0d02b0a421,0⟩,⟨0x79ffe,12,0,0x380b01804,0x751d065190551484e1043f0dc340c02b0a82107012,0⟩]
def rowAt3 : Array RawRow := #[⟨0x1776,1,0,0x90180400801,0x19058120440e,0xc1c0bfbe6362⟩,⟨0x5fa0,97,0,0x160180400801,0x2b098250841d,0⟩,⟨0x135e4,97,0,0x160480600801,0xe8330b82b0a8260841d,0xbdbcbbbab6b5b46564⟩,⟨0x7fffe,99,0,0xac1d0480600801,0x731c86a19055,0⟩,⟨0x5fa1e,99,0,0x98210480600801,0x6a1946415450,0xb3b2b1b0adabaaa99695948e8d6766⟩,⟨0xbf43c,101,0,0x98210480600801,0x821f8781c86c,0⟩,⟨0xbf43c,101,0,0x55098210480600801,0x821f8781c86c,0x8c8b8a8988878685848382816b6a6968⟩,⟨0x26bcfe,103,0,0x55098210480600801,0xad294a123c8a,0⟩,⟨0x3cf7fe,103,0,0x1e055098210480600801,0x304b32b4a52849023c8a,0⟩,⟨0x324066,103,0,0x6c154210480600801,0xb32b4a523c83,0⟩,⟨0x26bcfe,103,0,0x1e06c154210480600801,0xad2949023c83,0x807f7e7d7c7775747372716e6d6c⟩,⟨0x1fffef6,107,0,0x2406c154210480600801,0x10e328c9304b3,0⟩,⟨0xffffde,107,0,0x20c78154210480600801,0xd8328c9304b3,0⟩,⟨0x19e28a742,107,0,0x24083154210480600801,0x791e3775dc761d7731cb715bf6f9bd6f1b86d9b36c9b16a5a868d95645906017c5e5785c16f5996056d4b4a524438d8328c9304b3,0x706f⟩,⟨0x5fa1e7fffe,110,0,0x1be6a1664389020c12,0x267912268420c,0⟩,⟨0x5fa1e7fffe,110,0,0x6f5a85990e20c12,0x267912268420c,0⟩,⟨0x135e7f6,107,0,0x23c781b0550480600801,0x104328c9304b3,0⟩,⟨0x135e7f6,107,0,0x2b4781b0550480600801,0x104328c9304b3,0⟩,⟨0x49fdab4,107,0,0x2408f1b0550480600801,0x52d294910e328c9304b3,0⟩,⟨0x1e7bfffc,107,0,0x2b4901b0550480600801,0x6017c5e56052d294910e328c9304b3,0⟩,⟨0x49fdab5fe,107,0,0x23c831e0550480600801,0x83a0c829fd7e1f57cdf0791dd771d8735cc715bf6f9b86d9b36c9a868d956459061d7c5e5705815152d294910e410d8328c9304b3,118⟩,⟨0x127f6ad7ffe,117,0,0x6f94b410c92cc8f20c01,0x28ea0a7695645,0⟩,⟨0x3fffdfe,107,0,0x2b4831e0550480600801,0x12949104360ca,0x7b7978⟩,⟨0x1fffeff6,119,0,0x360ad1e0550480600801,0x1905f1705814b,0⟩,⟨0xd2fffffe58,119,0,0x410d82b4550480600801,0x289a1e85a0a819fe759d2739c26d9ae6799a6597a5c9625493e4891e45902378c22d8b22b8a2268961d84a1183a0c81de4771d8735cc715be6e1b36c995645905f1705814b,122⟩,⟨0x127ff6bacbf7e,121,0,0x225735be6e1915c001,0x2b4ac2aeaaa9b,0⟩,⟨0x1a5ff2666,119,0,0x328ad20c780480600801,0x791dc715bf6f9b868d95,0⟩,⟨0x233f5fe,107,0,0x294831e0550841200801,0x124410d8328c9,0⟩,⟨0x93fb5fe,107,0,0x2949020c550841200801,0x16056d4b50529,0⟩,⟨0x34bffde,107,0,0x2b4a51e06c1541200801,0x12949104328c9,0⟩,⟨0x3fffdfe,107,0,0x2949023c6c1541200801,0x1414a524328c9,0⟩,⟨0x1e7bfffc,107,0,0x2948f20c781541200801,0x6217c5815152d414a504,0⟩]
def rowAt4 : Array RawRow := #[⟨0x5fa1ffe,103,0,0x20878154260841201801,0x15152d465052949104378ca324c12b4a52849023c8a,0⟩,⟨0x324066,103,0,0x82154260841201801,0xad294a123c8a,0⟩,⟨0x2ac6a9bb4,103,0,0x208781b0550841201801,0x7f5f87ddf378ddc765be6f5bc6e1b66cda96a1a367d916418861d805f1795c1665454b519414a524410d8328c9304ad2949023c83,0⟩,⟨0xf3dffffe,103,0,0x821b0550841201801,0x765be6f1b86d9b36a5a868d9f64590621875f1795c1665454b519414a524360ca324c12b4a523c83,0⟩,⟨0x3fffdfe,103,0,0x7e1e0550982104801,0x4e12949104378ca324ad2849023c8a,0⟩,⟨0x3fffde,103,0,0x1f8550982104801,0xc92b4a123c8a,0⟩,⟨0x2ac6a9bb4,103,0,0x7e1e06c1542104801,0x7f5f87dde3771be6f5bc6cda96a1a367d91641805f1705995152d384a524410d8328c92b49023c83,0⟩,⟨0xbf43cde,103,0,0x1f86c1542104801,0x5995152d384a524360ca324ad23c83,0⟩,⟨0x3cf7fe,103,0,0x1c8550982104806,0xc12b4a52848f,0⟩,⟨0xffff7fffe,103,0,0x781c8550982104806,0x8e63189a2585a0c7e1f77cdec7ade5771cf6f9bd6f1b86d9b46ada86719864590621875f15c52d4149104328c9304ad294a12408f,0⟩,⟨0xf3dfffe,103,0,0x1c86c1542104806,0x5c14b50524360ca324c12b4a523c83,0⟩,⟨0xf3dfffe,103,0,0x781c86c1542104806,0x52d4149104328c9304a5,0⟩,⟨0x467c8c08,101,0,0x140210480600801,0x65590621876017c5e5785bd665815b5454e519414f9384a50e410c9304b32b4a52408f2087e1e072,0⟩,⟨0x9af3fffe,101,0,0x65154260480600801,0x1bf6f9bd6e1b76d9b46cdb26ada869da367d9c6619564d91641886017f5f1795c1635815c52d46505384a52443909410de360ca324c12cca528490228832087e1e0771c86c,0x939291908f⟩,⟨0x177ffdfffe,142,0,0x15c52d043048219401,0x2458fa39845d9,0⟩,⟨0xd2fff7fffe,142,0,0x17c2948a1e06515402,0x27e9aa5f901ca,0⟩,⟨0x3cf7fffffe,142,0,0x425041f85509812,0x99a5d952408c62789a0c7b1eb771cf,0⟩,⟨0x1273a5a6d0,142,0,0x439093289009812,0x23189a0c7b1dc,0⟩,⟨0x17e87ffbfde6,142,0,0x6457c5713841065,0x2aba72989fa39,0⟩,⟨0x127f674,101,0,0x194260480600801,0x104378d8324c12cca528490228832087e1e0771c86c,0⟩,⟨0x135e7f6,101,0,0x194500480600801,0x109324c12cca5,0⟩,⟨0x7ffffffe,101,0,0x64154260840600801,0x1bd6f1bb6e1b46cdb26c5ab6a1a367d98655926458861d805e1705bd6859963589605755c56d515414b519414e12443904378d8328b32b4a52849023c8a20c821f8781c86c,0xa8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897⟩,⟨0x49fff675e,150,0,0x168410ad1542601801,0x1ec7adcf725be,0⟩,⟨0xffff7fffe,150,0,0x163410ad1905501801,0x22887a11835be,0⟩,⟨0x93fb521fe,150,0,0x1b85a1042b45509801,0x2117b1eb73dbe,0⟩,⟨0x463af7f7fe,150,0,0x1b858d042b46415401,0x245902288460d,0⟩,⟨0x127ffd9d7e,150,0,0x1b86d168410ad15401,0x2408f228845be,0⟩,⟨0x93fffffed6,150,0,0x67d6f504ca19001,0x26c98a61959be,0⟩,⟨0x34bffdfffe,150,0,0x1bb6a15b294a11e001,0x2578d21b72dbe,0⟩,⟨0xbf43dfffe,150,0,0x621503286c08402,0x236871fa781be,0⟩,⟨0x467ead6dfe,150,0,0x67d92504ca08402,0x2568da1c7f1be,0⟩,⟨0x4d79fcf58fe,150,0,0x67d88540ca08402,0x29e95a36871fa,0⟩]
def rowAt5 : Array RawRow := #[⟨0x1fffef7ffe,150,0,0x62166588ca1b002,0x2388420b781be,0⟩,⟨0x2fd0f7fffbc,150,0,0x58960504ca1b021,0x29795a3882dbe,0⟩,⟨0x17e87bfffde,150,0,0x1bb5e1242946c,0x28a9e65f8e1be,0⟩,⟨0x1fffef7ffe,150,0,0x1b1621503286c,0x24c8e2357e9be,0⟩,⟨0x3cf7eff7fffe,150,0,0x5e162490a528478,0x28a9e65f82dbe,0⟩,⟨0x1fffef7ffe,150,0,0x56d50504ca28478,0x23486dfa72dbe,0⟩,⟨0xcb7f8be8e0000,150,0,0x168505242b48a,0xae6b8ab5be,0⟩,⟨0xfff7effff6,150,0,0x6455c5410e4108f,0x2558e5fa7e1be,0⟩,⟨0x26bcfe,101,0,0x190260840600801,0x2b4a52849023c8a20c821f8781c86c,0⟩,⟨0x463ac8e,101,0,0x190500840600801,0x1414f90e2cca5,0⟩,⟨0x135e7fff6,101,0,0x194640980600801,0x1e3789e0775d9735ca725c56fdbe6f5bb6e1b76d1b36ada367d9865593649886017f5c16858d625815d57150519414e10e42504378d82cca528490228832087e1e0771c86c,172⟩,⟨0x1e7bf7ffbfff6,171,0,0x1be6edb86cd461e065,0x2b5ac6af9fa6a,0⟩,⟨0x56f47c998,101,0,0x1a8550982101801,0x2148461083e06815ff7f9f87cdef7b1eb7a1e578dcf725be6f5bc6e1b46cdab6a1a367d986458861d805c1665715152d4149117410f6378d8328ad294a12408f228831e06c,0xafae⟩,⟨0x5fa1b7260c846,173,0,0x6f9b3599413d855,0x2b6aca8f90218,0⟩,⟨0x697ffbdfffffe,173,0,0x841be6cd413d855,0x2b7adab2a3e40,0⟩,⟨0xffffc,101,0,0x6a0982101801,0x8f228831e06c,0⟩,⟨0x127ffc86,101,0,0x6a1402101801,0x599515053e45d043d8ad2949023c78,0⟩,⟨0x56f47c998,101,0,0x1a8651542601801,0x8561481a057f9f37bdec7ade573dc96f9b86ddb46ada8661916217f5714b5052445d093d8ca294a1,0⟩,⟨0x127f650f6,101,0,0x6a1942601801,0x725be6f5b86ddb46cdab68d9f66193621805fd705714145d09410f6378d8294a12408a20c781dc6c,0⟩,⟨0x7ffbc,99,0,0xa8210740600801,0x751cc7219455,0⟩,⟨0xbbffe,99,0,0x2e0a80600801,0x7e1e0751c855,0⟩,⟨0xf3dfffe,99,0,0x3a0ac1d04801,0x5a562585585414b5212949123410fa3bcd5328c92e898240841e07319055,0xb9b8b7⟩,⟨0x24ffed7597e,182,0,0x14b48cef1e01d04801,0xa6a90a3288a0a7c9ea6d99e6698e5795253936438ca2688219831ee771d070dbe6e9ae669916417c,0⟩,⟨0x374acfb5e,182,0,0x1043e8981542b04801,0x7b5e1779dc709be699a466d9060d7c,0⟩,⟨0x374acfb4,182,0,0x14b48cfa2607804801,0x19b6459060d7c,0⟩,⟨0x127f675e,99,0,0x3a0a82107401,0x5a969599655855854549425043e8ef354ba2b4982408f210781dc751cc65,0⟩,⟨0x7fffe,99,0,0xe82a09801,0x751b0551404a,0⟩,⟨0x599478,99,0,0xe82e0a801,0xba260901e075,0⟩,⟨0xbf43c,99,0,0xcc2a09806,0x781d46c15450,0⟩,⟨0xc918,97,0,0xe0240601001,0x370c02b0841c,0⟩,⟨0xdd6be,97,0,0x120380901801,0x781a46415451,0⟩,⟨0x9af2,97,0,0x641601802,0x2e0ac260841d,0⟩]
def rowAt6 : Array RawRow := #[⟨0x3ffde,97,0,0x640e02406,0x551442b0841c,0⟩,⟨0x1ffe,1,0,0x200400801,0x1c064120380c,0⟩,⟨0x1a7c,1,0,0x1c0400c01,0x1905c120400c,0⟩,⟨0x267c90,1,0,0x1c0601001,0xad2aca526c9a2449023c8e1e0771d875194641885c158551484c1203f0dc300ac2a0841904810,0⟩]
def rowAt (i : ℕ) : RawRow :=
  if i<96 then if i<32 then rowAt0[i%32]?.getD default else if i<64 then rowAt1[i%32]?.getD default else rowAt2[i%32]?.getD default else if i<160 then if i<128 then rowAt3[i%32]?.getD default else rowAt4[i%32]?.getD default else if i<192 then rowAt5[i%32]?.getD default else rowAt6[i%32]?.getD default
def book : Book := ⟨196,191,10,8,primeAt,rowAt⟩
theorem root_node : book.state 0 = ⟨[37,47,53,61],[1],4334706177,33,191⟩ := by apply same_sound; decide +kernel
end OMA.FortySevenNo127B

/- A connected, fully certified subtree of the first q=47 window. -/
namespace OMA.FortySevenNo127B
open ElevenCensusReplay ElevenReplaySound FortySevenCompact FortySevenH2Wheels
def cert := FortySevenSinglePass.test book factor FortySevenNo127PairHints.hint
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c0 : PLift (cert 0=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c1 : PLift (cert 1=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c2 : PLift (cert 2=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c3 : PLift (cert 3=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c4 : PLift (cert 4=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c5 : PLift (cert 5=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c6 : PLift (cert 6=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c7 : PLift (cert 7=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c8 : PLift (cert 8=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c9 : PLift (cert 9=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c10 : PLift (cert 10=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c11 : PLift (cert 11=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c12 : PLift (cert 12=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c13 : PLift (cert 13=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c14 : PLift (cert 14=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c15 : PLift (cert 15=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c16 : PLift (cert 16=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c17 : PLift (cert 17=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c18 : PLift (cert 18=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c19 : PLift (cert 19=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c20 : PLift (cert 20=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c21 : PLift (cert 21=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c22 : PLift (cert 22=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c23 : PLift (cert 23=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c24 : PLift (cert 24=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c25 : PLift (cert 25=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c26 : PLift (cert 26=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c27 : PLift (cert 27=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c28 : PLift (cert 28=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c29 : PLift (cert 29=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c30 : PLift (cert 30=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c31 : PLift (cert 31=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c32 : PLift (cert 32=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c33 : PLift (cert 33=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c34 : PLift (cert 34=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c35 : PLift (cert 35=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c36 : PLift (cert 36=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c37 : PLift (cert 37=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c38 : PLift (cert 38=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c39 : PLift (cert 39=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c40 : PLift (cert 40=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c41 : PLift (cert 41=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c42 : PLift (cert 42=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c43 : PLift (cert 43=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c44 : PLift (cert 44=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c45 : PLift (cert 45=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c46 : PLift (cert 46=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c47 : PLift (cert 47=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c48 : PLift (cert 48=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c49 : PLift (cert 49=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c50 : PLift (cert 50=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c51 : PLift (cert 51=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c52 : PLift (cert 52=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c53 : PLift (cert 53=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c54 : PLift (cert 54=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c55 : PLift (cert 55=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c56 : PLift (cert 56=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c57 : PLift (cert 57=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c58 : PLift (cert 58=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c59 : PLift (cert 59=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c60 : PLift (cert 60=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c61 : PLift (cert 61=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c62 : PLift (cert 62=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c63 : PLift (cert 63=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c64 : PLift (cert 64=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c65 : PLift (cert 65=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c66 : PLift (cert 66=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c67 : PLift (cert 67=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c68 : PLift (cert 68=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c69 : PLift (cert 69=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c70 : PLift (cert 70=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c71 : PLift (cert 71=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c72 : PLift (cert 72=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c73 : PLift (cert 73=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c74 : PLift (cert 74=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c75 : PLift (cert 75=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c76 : PLift (cert 76=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c77 : PLift (cert 77=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c78 : PLift (cert 78=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c79 : PLift (cert 79=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c80 : PLift (cert 80=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c81 : PLift (cert 81=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c82 : PLift (cert 82=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c83 : PLift (cert 83=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c84 : PLift (cert 84=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c85 : PLift (cert 85=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c86 : PLift (cert 86=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c87 : PLift (cert 87=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c88 : PLift (cert 88=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c89 : PLift (cert 89=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c90 : PLift (cert 90=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c91 : PLift (cert 91=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c92 : PLift (cert 92=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c93 : PLift (cert 93=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c94 : PLift (cert 94=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c95 : PLift (cert 95=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c96 : PLift (cert 96=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c97 : PLift (cert 97=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c98 : PLift (cert 98=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c99 : PLift (cert 99=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c100 : PLift (cert 100=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c101 : PLift (cert 101=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c102 : PLift (cert 102=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c103 : PLift (cert 103=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c104 : PLift (cert 104=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c105 : PLift (cert 105=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c106 : PLift (cert 106=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c107 : PLift (cert 107=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c108 : PLift (cert 108=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c109 : PLift (cert 109=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c110 : PLift (cert 110=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c111 : PLift (cert 111=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c112 : PLift (cert 112=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c113 : PLift (cert 113=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c114 : PLift (cert 114=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c115 : PLift (cert 115=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c116 : PLift (cert 116=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c117 : PLift (cert 117=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c118 : PLift (cert 118=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c119 : PLift (cert 119=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c120 : PLift (cert 120=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c121 : PLift (cert 121=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c122 : PLift (cert 122=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c123 : PLift (cert 123=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c124 : PLift (cert 124=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c125 : PLift (cert 125=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c126 : PLift (cert 126=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c127 : PLift (cert 127=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c128 : PLift (cert 128=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c129 : PLift (cert 129=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c130 : PLift (cert 130=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c131 : PLift (cert 131=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c132 : PLift (cert 132=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c133 : PLift (cert 133=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c134 : PLift (cert 134=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c135 : PLift (cert 135=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c136 : PLift (cert 136=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c137 : PLift (cert 137=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c138 : PLift (cert 138=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c139 : PLift (cert 139=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c140 : PLift (cert 140=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c141 : PLift (cert 141=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c142 : PLift (cert 142=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c143 : PLift (cert 143=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c144 : PLift (cert 144=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c145 : PLift (cert 145=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c146 : PLift (cert 146=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c147 : PLift (cert 147=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c148 : PLift (cert 148=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c149 : PLift (cert 149=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c150 : PLift (cert 150=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c151 : PLift (cert 151=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c152 : PLift (cert 152=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c153 : PLift (cert 153=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c154 : PLift (cert 154=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c155 : PLift (cert 155=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c156 : PLift (cert 156=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c157 : PLift (cert 157=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c158 : PLift (cert 158=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c159 : PLift (cert 159=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c160 : PLift (cert 160=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c161 : PLift (cert 161=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c162 : PLift (cert 162=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c163 : PLift (cert 163=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c164 : PLift (cert 164=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c165 : PLift (cert 165=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c166 : PLift (cert 166=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c167 : PLift (cert 167=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c168 : PLift (cert 168=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c169 : PLift (cert 169=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c170 : PLift (cert 170=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c171 : PLift (cert 171=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c172 : PLift (cert 172=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c173 : PLift (cert 173=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c174 : PLift (cert 174=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c175 : PLift (cert 175=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c176 : PLift (cert 176=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c177 : PLift (cert 177=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c178 : PLift (cert 178=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c179 : PLift (cert 179=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c180 : PLift (cert 180=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c181 : PLift (cert 181=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c182 : PLift (cert 182=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c183 : PLift (cert 183=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c184 : PLift (cert 184=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c185 : PLift (cert 185=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c186 : PLift (cert 186=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c187 : PLift (cert 187=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c188 : PLift (cert 188=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c189 : PLift (cert 189=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c190 : PLift (cert 190=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c191 : PLift (cert 191=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c192 : PLift (cert 192=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c193 : PLift (cert 193=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c194 : PLift (cert 194=true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 100000 in
private def c195 : PLift (cert 195=true) := ⟨by decide +kernel⟩
private theorem certificates : Covers cert 0 196 := (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c0.down) (join_intervals (FortySevenSinglePass.point c1.down) (FortySevenSinglePass.point c2.down))) (join_intervals (FortySevenSinglePass.point c3.down) (join_intervals (FortySevenSinglePass.point c4.down) (FortySevenSinglePass.point c5.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c6.down) (join_intervals (FortySevenSinglePass.point c7.down) (FortySevenSinglePass.point c8.down))) (join_intervals (FortySevenSinglePass.point c9.down) (join_intervals (FortySevenSinglePass.point c10.down) (FortySevenSinglePass.point c11.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c12.down) (join_intervals (FortySevenSinglePass.point c13.down) (FortySevenSinglePass.point c14.down))) (join_intervals (FortySevenSinglePass.point c15.down) (join_intervals (FortySevenSinglePass.point c16.down) (FortySevenSinglePass.point c17.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c18.down) (join_intervals (FortySevenSinglePass.point c19.down) (FortySevenSinglePass.point c20.down))) (join_intervals (FortySevenSinglePass.point c21.down) (join_intervals (FortySevenSinglePass.point c22.down) (FortySevenSinglePass.point c23.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c24.down) (join_intervals (FortySevenSinglePass.point c25.down) (FortySevenSinglePass.point c26.down))) (join_intervals (FortySevenSinglePass.point c27.down) (join_intervals (FortySevenSinglePass.point c28.down) (FortySevenSinglePass.point c29.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c30.down) (join_intervals (FortySevenSinglePass.point c31.down) (FortySevenSinglePass.point c32.down))) (join_intervals (FortySevenSinglePass.point c33.down) (join_intervals (FortySevenSinglePass.point c34.down) (FortySevenSinglePass.point c35.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c36.down) (join_intervals (FortySevenSinglePass.point c37.down) (FortySevenSinglePass.point c38.down))) (join_intervals (FortySevenSinglePass.point c39.down) (join_intervals (FortySevenSinglePass.point c40.down) (FortySevenSinglePass.point c41.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c42.down) (join_intervals (FortySevenSinglePass.point c43.down) (FortySevenSinglePass.point c44.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c45.down) (FortySevenSinglePass.point c46.down)) (join_intervals (FortySevenSinglePass.point c47.down) (FortySevenSinglePass.point c48.down))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c49.down) (join_intervals (FortySevenSinglePass.point c50.down) (FortySevenSinglePass.point c51.down))) (join_intervals (FortySevenSinglePass.point c52.down) (join_intervals (FortySevenSinglePass.point c53.down) (FortySevenSinglePass.point c54.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c55.down) (join_intervals (FortySevenSinglePass.point c56.down) (FortySevenSinglePass.point c57.down))) (join_intervals (FortySevenSinglePass.point c58.down) (join_intervals (FortySevenSinglePass.point c59.down) (FortySevenSinglePass.point c60.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c61.down) (join_intervals (FortySevenSinglePass.point c62.down) (FortySevenSinglePass.point c63.down))) (join_intervals (FortySevenSinglePass.point c64.down) (join_intervals (FortySevenSinglePass.point c65.down) (FortySevenSinglePass.point c66.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c67.down) (join_intervals (FortySevenSinglePass.point c68.down) (FortySevenSinglePass.point c69.down))) (join_intervals (FortySevenSinglePass.point c70.down) (join_intervals (FortySevenSinglePass.point c71.down) (FortySevenSinglePass.point c72.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c73.down) (join_intervals (FortySevenSinglePass.point c74.down) (FortySevenSinglePass.point c75.down))) (join_intervals (FortySevenSinglePass.point c76.down) (join_intervals (FortySevenSinglePass.point c77.down) (FortySevenSinglePass.point c78.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c79.down) (join_intervals (FortySevenSinglePass.point c80.down) (FortySevenSinglePass.point c81.down))) (join_intervals (FortySevenSinglePass.point c82.down) (join_intervals (FortySevenSinglePass.point c83.down) (FortySevenSinglePass.point c84.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c85.down) (join_intervals (FortySevenSinglePass.point c86.down) (FortySevenSinglePass.point c87.down))) (join_intervals (FortySevenSinglePass.point c88.down) (join_intervals (FortySevenSinglePass.point c89.down) (FortySevenSinglePass.point c90.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c91.down) (join_intervals (FortySevenSinglePass.point c92.down) (FortySevenSinglePass.point c93.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c94.down) (FortySevenSinglePass.point c95.down)) (join_intervals (FortySevenSinglePass.point c96.down) (FortySevenSinglePass.point c97.down)))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c98.down) (join_intervals (FortySevenSinglePass.point c99.down) (FortySevenSinglePass.point c100.down))) (join_intervals (FortySevenSinglePass.point c101.down) (join_intervals (FortySevenSinglePass.point c102.down) (FortySevenSinglePass.point c103.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c104.down) (join_intervals (FortySevenSinglePass.point c105.down) (FortySevenSinglePass.point c106.down))) (join_intervals (FortySevenSinglePass.point c107.down) (join_intervals (FortySevenSinglePass.point c108.down) (FortySevenSinglePass.point c109.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c110.down) (join_intervals (FortySevenSinglePass.point c111.down) (FortySevenSinglePass.point c112.down))) (join_intervals (FortySevenSinglePass.point c113.down) (join_intervals (FortySevenSinglePass.point c114.down) (FortySevenSinglePass.point c115.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c116.down) (join_intervals (FortySevenSinglePass.point c117.down) (FortySevenSinglePass.point c118.down))) (join_intervals (FortySevenSinglePass.point c119.down) (join_intervals (FortySevenSinglePass.point c120.down) (FortySevenSinglePass.point c121.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c122.down) (join_intervals (FortySevenSinglePass.point c123.down) (FortySevenSinglePass.point c124.down))) (join_intervals (FortySevenSinglePass.point c125.down) (join_intervals (FortySevenSinglePass.point c126.down) (FortySevenSinglePass.point c127.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c128.down) (join_intervals (FortySevenSinglePass.point c129.down) (FortySevenSinglePass.point c130.down))) (join_intervals (FortySevenSinglePass.point c131.down) (join_intervals (FortySevenSinglePass.point c132.down) (FortySevenSinglePass.point c133.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c134.down) (join_intervals (FortySevenSinglePass.point c135.down) (FortySevenSinglePass.point c136.down))) (join_intervals (FortySevenSinglePass.point c137.down) (join_intervals (FortySevenSinglePass.point c138.down) (FortySevenSinglePass.point c139.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c140.down) (join_intervals (FortySevenSinglePass.point c141.down) (FortySevenSinglePass.point c142.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c143.down) (FortySevenSinglePass.point c144.down)) (join_intervals (FortySevenSinglePass.point c145.down) (FortySevenSinglePass.point c146.down))))))) (join_intervals (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c147.down) (join_intervals (FortySevenSinglePass.point c148.down) (FortySevenSinglePass.point c149.down))) (join_intervals (FortySevenSinglePass.point c150.down) (join_intervals (FortySevenSinglePass.point c151.down) (FortySevenSinglePass.point c152.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c153.down) (join_intervals (FortySevenSinglePass.point c154.down) (FortySevenSinglePass.point c155.down))) (join_intervals (FortySevenSinglePass.point c156.down) (join_intervals (FortySevenSinglePass.point c157.down) (FortySevenSinglePass.point c158.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c159.down) (join_intervals (FortySevenSinglePass.point c160.down) (FortySevenSinglePass.point c161.down))) (join_intervals (FortySevenSinglePass.point c162.down) (join_intervals (FortySevenSinglePass.point c163.down) (FortySevenSinglePass.point c164.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c165.down) (join_intervals (FortySevenSinglePass.point c166.down) (FortySevenSinglePass.point c167.down))) (join_intervals (FortySevenSinglePass.point c168.down) (join_intervals (FortySevenSinglePass.point c169.down) (FortySevenSinglePass.point c170.down)))))) (join_intervals (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c171.down) (join_intervals (FortySevenSinglePass.point c172.down) (FortySevenSinglePass.point c173.down))) (join_intervals (FortySevenSinglePass.point c174.down) (join_intervals (FortySevenSinglePass.point c175.down) (FortySevenSinglePass.point c176.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c177.down) (join_intervals (FortySevenSinglePass.point c178.down) (FortySevenSinglePass.point c179.down))) (join_intervals (FortySevenSinglePass.point c180.down) (join_intervals (FortySevenSinglePass.point c181.down) (FortySevenSinglePass.point c182.down))))) (join_intervals (join_intervals (join_intervals (FortySevenSinglePass.point c183.down) (join_intervals (FortySevenSinglePass.point c184.down) (FortySevenSinglePass.point c185.down))) (join_intervals (FortySevenSinglePass.point c186.down) (join_intervals (FortySevenSinglePass.point c187.down) (FortySevenSinglePass.point c188.down)))) (join_intervals (join_intervals (FortySevenSinglePass.point c189.down) (join_intervals (FortySevenSinglePass.point c190.down) (FortySevenSinglePass.point c191.down))) (join_intervals (join_intervals (FortySevenSinglePass.point c192.down) (FortySevenSinglePass.point c193.down)) (join_intervals (FortySevenSinglePass.point c194.down) (FortySevenSinglePass.point c195.down)))))))))
theorem eliminated {a : ℕ} (ha : 262≤a) (V : Finset ℕ) (r : Realizes true a ⟨[37,47,53,61],[1],4334706177,33,191⟩ V) : False := by
  apply FortySevenSinglePass.closed book factor_dvd certificates ha (i:=0) (by decide) V
  simpa only [root_node] using r
end OMA.FortySevenNo127B

/- The three supports up to 190 for the q=47 residual profile [3,1]. -/
namespace OMA.FortySeven190
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

theorem required_support {a R} (ha : 262≤a) (r : Realizes true a root R) :
    R.filter (·≤190) ∈ with127 :=
  with127_of_two FortySevenNo127A.eliminated FortySevenNo127B.eliminated ha r

theorem physical_required_support {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5)
    (shape : encode (partition (insert 31 (insert 47 R))) = [3,1,1]) :
    R.filter (·≤190)∈with127 ∧ 127∈R ∧ (R∩({53,61,73}:Finset ℕ)).card=2 ∧ 107∉R := by
  obtain ⟨_,r⟩ := FortySeven.live_from_h4 pr bal unused budget
  rw [shape] at r
  have result := required_support ha r
  exact ⟨result,all_three result⟩

end OMA.FortySeven190

#print axioms OMA.FortySeven190.physical_required_support
