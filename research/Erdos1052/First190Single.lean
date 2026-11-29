import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! The q=47 first window and the classification of its physical supports.
The original exponent-eleven census is by @kaleidoKurt, commit d2b15779,
and the archived q=47 window certificates are by RGerhardt-Pressmind.
The smooth-number wheel uses the equivalent small-factor proof from the q=61 branch. -/

/-!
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

/-! The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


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

/-! Arithmetic window certificates used in the exponent-eleven q = 47 branch. The existing window and wheel lemmas are included with the census sources. -/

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

private def catalog (s : Node) (W : ℕ) (K : List ℕ) :=
  (Core243Event.fastCandidates 128 s.parts.sum (floor s-1) W (s.openPrimes++K)).all
    (fun p => K.contains p || !validShape s.parts p || (excluded true).contains p ||
       Nat.gcd p (wheel p) != 1 || excludesComposite p)

private theorem catalogue_sound {a s S W} (r : Realizes true a s S) (K : List ℕ)
    (bound : ∀p∈S,floor s≤p) (lim : W+1<2^128) (nd : (s.openPrimes++K).Nodup)
    (pos : ∀p∈K,0<p) (hc : catalog s W K=true) : ∀p∈S,p≤W → p∈K := by
  apply flexible_complete r K bound lim nd pos
  intro p mem le hp pr exc
  unfold catalog at hc
  rw [Core243Event.fastCandidates_eq] at hc
  have hit := List.all_eq_true.mp hc p mem
  have short : p+1<2^128 := by omega
  have fits := actual_shape r hp short
  have cop : Nat.gcd p (wheel p)=1 := SixtyOneWindow.wheel_prime pr
  have bad : excludesComposite p=false := by
    cases e : excludesComposite p with
    | false => rfl
    | true => exact (excludesComposite_sound e pr).elim
  simpa [fits,exc,cop,bad] using hit

def windowExponent (s : Node) (K : List ℕ) :=
  s.openPrimes.toFinset.card+(K.toFinset.filter (fun p => binaryRoot p=true)).card+s.parts.length

def tailNum (W k : ℕ) := (W+2)^k*(W+1)
def tailDen (W k : ℕ) := W^k*(W-3)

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

private def matchNode (s t : Node) := s.first==t.first && s.twos==t.twos &&
  s.denominator==t.denominator && s.parts==t.parts && s.openPrimes==t.openPrimes

private theorem equalNode {s t : Node} (h : matchNode s t=true) : s=t := by
  cases s;cases t
  simp only [matchNode,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=h
  rfl

private def finish (kids : List Node) (s : Node) :=
  kids.any (matchNode s) || run true 1 s || wideReject true s (ceiling s*64)

private theorem finish_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (kids : List Node) (closed : ∀u∈kids,∀ V,¬Realizes true a u V) (h : finish kids s=true) : False := by
  simp only [finish,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with (⟨t,ht,e⟩|n)|w
  · exact closed t ht _ (equalNode e ▸ r)
  · exact ElevenReplayCap.closed_of_replay ha 1 _ _ n r
  · exact wide_sound r ha _ w

def windowCore (s : Node) (W : ℕ) (K : List ℕ) (done : Node→Bool) :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·<·) ∧ ∀p∈K,p≤W) && catalog s W K &&
  let k := windowExponent s K
  runWindow W (tailNum W k*(threshold+1)) (tailDen W k*threshold) done K s
    (2^s.twos) (2*s.denominator) (numerator K) K.prod

theorem windowCore_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (done : Node→Bool) (closed : ∀u V,Realizes true a u V → done u=true → False)
    (h : windowCore s W K done=true) : False := by
  simp only [windowCore,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨win,hw,lim,nd,pos,ord,below⟩,ok⟩,yes⟩:=h
  have complete := catalogue_sound r K (window_data r ha win).1 lim nd pos ok
  have near := window_initial r ha K hw (ord.imp (fun h => ne_of_lt h)) below complete
  exact window_run_sound lim closed K s S r ord below pos complete _ _ near.1 near.2 yes

def fastWindow (s : Node) (W : ℕ) (K : List ℕ) (kids : List Node) := windowCore s W K (finish kids)

theorem fastWindow_sound {a s S} (r : Realizes true a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (kids : List Node) (closed : ∀u∈kids,∀V,¬Realizes true a u V)
    (h : fastWindow s W K kids=true) : False :=
  windowCore_sound r ha W K _ (fun _ _ real hit => finish_sound real ha kids closed hit) h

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
  | wnd (W : ℕ) (K : List ℕ) (rows : Table) (children : List (Node×Plan))

def replay (ends : List Node) : ℕ→Node→Plan→Bool
  | 0,_,_ => false
  | _+1,s,.exit => ends.any (stateMatches s)
  | fuel+1,s,.wnd W K rows children => windowCore s W K (finish (children.map Prod.fst) rows) &&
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
    | wnd W K rows cs =>
      simp only [replay,Bool.and_eq_true] at ok
      apply windowCore_sound r ha W K _ _ ok.1
      intro u U current checked
      apply finish_sound ha current _ _ rows checked
      intro t ht V real
      obtain ⟨⟨j,z⟩,hz,rfl⟩ := List.mem_map.mp ht
      exact ih (List.all_eq_true.mp ok.2 (j,z) hz) real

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

/-! Coverage and extraction of the small primes for the residual q=47 profile [3,1].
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

/-! First-window leaves in the q=47 residual [3,1] profile.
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

/-! The five possible supports up to 190 in the q=47 branch with residual partition [3,1].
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

#print axioms OMA.FortySeven190.physical_support
#print axioms OMA.FortySeven190.consequences
