import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# The q = 53 branch of the exponent-eleven H4 balance

The final theorem `OMA.ElevenQ53.impossible_q53` excludes the q = 53 balance
for every binary exponent a ≥ 262, under the prime support, unused-factor and
ternary-budget assumptions from the original H4. The two initial residual
profiles are [2] and [1,1] after removing 31 and 53.

The underlying census, finite supports, arithmetic bounds and `Realizes`
soundness are due to @kaleidoKurt, revision
d2b15779c116fcfd970663586039ca67860f14ee (research/erdos1052-e11).
The verified adaptive window method, restoration of the q = 53 balance and
the compact mixed-window plan are contributions by @RGerhardt-Pressmind with
Codex. Both direct and window steps are justified in Lean. No external trace,
primality oracle or state count is an assumption of the conclusion.
-/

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

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- A checked root replay excludes precisely its input partition under the
original normalized balance. Both branches use the proved analytic cap. -/
theorem present_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) {parts : List ℕ} {fuel : ℕ}
    (data : encode (partition (T.erase 37))=parts) (yes : run true fuel (start true parts)=true) :
    False := by
  obtain ⟨_,r⟩ := present_start h bal no257 budget h37
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

theorem absent_job_excluded {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T)
    {parts : List ℕ} {fuel : ℕ} (data : encode (partition ((T.erase 23).erase 31))=parts)
    (yes : run false fuel (start false parts)=true) : False := by
  obtain ⟨_,r⟩ := absent_start h bal no257 budget no37 h23 h31
  rw [data] at r
  exact ElevenReplayCap.closed_of_replay ha fuel _ _ yes r

/-- All twelve successful root jobs imply the desired exponent-eleven
exclusion. The computation premise requires a Lean proof for each job. -/
theorem normalized_exclusion
    (complete : ∀ present : Bool, ∀ parts ∈ jobs present, ∃fuel,run present fuel (start present parts)=true)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  by_cases h37 : 37∈T
  · obtain ⟨mem,r⟩ := present_start h bal no257 budget h37
    obtain ⟨f,y⟩ := complete true _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r
  · obtain ⟨h23,h31⟩ := without37 h37
    obtain ⟨mem,r⟩ := absent_start h bal no257 budget h37 h23 h31
    obtain ⟨f,y⟩ := complete false _ mem
    exact ElevenReplayCap.closed_of_replay ha f _ _ y r

end OMA.ElevenReplaySound

namespace OMA.ElevenVerifiedCensus
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The exact five-step replay with 37 present and a single part of size 5. -/
theorem present_five : run true 5 (start true [5]) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The exact five-step replay with 37 absent and a single part of size 4. -/
theorem absent_four : run false 5 (start false [4]) = true := by decide +kernel

def remaining (side : Bool) : List (List ℕ) :=
  (jobs side).erase (if side then [5] else [4])

theorem remaining_jobs :
    remaining true = [[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    remaining false = [[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

theorem present_partition_exclusion {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    encode (partition (T.erase 37)) ≠ [5] :=
  fun e => present_job_excluded ha pr balance no257 budget h37 e present_five

theorem absent_partition_exclusion {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    encode (partition ((T.erase 23).erase 31)) ≠ [4] :=
  fun e => absent_job_excluded ha pr balance no257 budget no37 h23 h31 e absent_four

private theorem length_of_non_single {side : Bool} {parts : List ℕ}
    (all : parts∈jobs side) (different : parts≠(if side then [5] else [4])) : 2≤parts.length := by
  have table : ∀ s ∈ [true,false], ∀ l ∈ jobs s,
      l≠(if s then [5] else [4]) → 2≤l.length := by decide
  exact table side (by cases side <;> decide) parts all different

/-- Two distinct remaining primes have successors divisible by three after consuming 37. -/
theorem present_two_recipients {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    2 ≤ ((T.erase 37).filter (fun p => 3∣p+1)).card := by
  obtain ⟨mem,r⟩ := present_start pr balance no257 budget h37
  have ne := present_partition_exclusion ha pr balance no257 budget h37
  have length := length_of_non_single (side:=true) mem ne
  have same := length_eq r
  change (encode (partition (T.erase 37))).length = _ at same
  exact length.trans_eq (same.trans (recipient_count _ (bounded_cost (r.state.total.le.trans r.small))))

/-- Two primes still have successors divisible by three after consuming 23 and 31. -/
theorem absent_two_recipients {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    2 ≤ (((T.erase 23).erase 31).filter (fun p => 3∣p+1)).card := by
  obtain ⟨mem,r⟩ := absent_start pr balance no257 budget no37 h23 h31
  have ne := absent_partition_exclusion ha pr balance no257 budget no37 h23 h31
  have length := length_of_non_single (side:=false) mem ne
  have same := length_eq r
  change (encode (partition ((T.erase 23).erase 31))).length = _ at same
  exact length.trans_eq (same.trans (recipient_count _ (bounded_cost (r.state.total.le.trans r.small))))

/-- Every remaining job requires a finite fuel and a kernel proof that its replay returns true. -/
def RemainingChecked (side : Bool) : Prop :=
  ∀ parts∈remaining side, ∃fuel,run side fuel (start side parts)=true

theorem all_from_remaining (side : Bool) (checked : RemainingChecked side) :
    ∀ parts∈jobs side, ∃fuel,run side fuel (start side parts)=true := by
  intro parts mem
  by_cases done : parts=(if side then [5] else [4])
  · subst parts
    cases side
    · exact ⟨5,absent_four⟩
    · exact ⟨5,present_five⟩
  · apply checked
    exact (List.mem_erase_of_ne done).mpr mem

/-- The original normalized balance is impossible if the six remaining present
jobs and the four remaining absent jobs all return true with sufficient fuel. -/
theorem normalized_from_remaining (present : RemainingChecked true) (absent : RemainingChecked false)
    {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (without37 : 37∉T → 23∈T ∧ 31∈T) : False := by
  apply normalized_exclusion _ ha pr balance no257 budget without37
  intro side
  cases side
  · exact all_from_remaining false absent
  · exact all_from_remaining true present

end OMA.ElevenVerifiedCensus

#print axioms OMA.ElevenVerifiedCensus.present_five

#print axioms OMA.ElevenVerifiedCensus.absent_four

#print axioms OMA.ElevenVerifiedCensus.present_partition_exclusion

#print axioms OMA.ElevenVerifiedCensus.absent_partition_exclusion

#print axioms OMA.ElevenVerifiedCensus.present_two_recipients

#print axioms OMA.ElevenVerifiedCensus.absent_two_recipients

#print axioms OMA.ElevenVerifiedCensus.normalized_from_remaining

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
def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
private theorem wheel127_dvd : wheel127 ∣ Nat.factorial 127 := by decide +kernel
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
private theorem wheel1021_dvd : wheel1021 ∣ Nat.factorial 1021 := by decide +kernel
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
private theorem wheel8191_dvd : wheel8191 ∣ Nat.factorial 8191 := by decide +kernel
def wheel (p : ℕ) : ℕ := if 8191<p then wheel8191 else if 1021<p then wheel1021 else if 127<p then wheel127 else 1
theorem wheel_prime {p : ℕ} (prime : p.Prime) : Nat.Coprime p (wheel p) := by
  unfold wheel
  split
  · next h => exact (prime.coprime_factorial_of_lt h).coprime_dvd_right wheel8191_dvd
  · split
    · next h => exact (prime.coprime_factorial_of_lt h).coprime_dvd_right wheel1021_dvd
    · split
      · next h => exact (prime.coprime_factorial_of_lt h).coprime_dvd_right wheel127_dvd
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

/- Integer comparisons for the certified window traversal. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameNode {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def wheelWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (exits side children) K s

theorem wheelWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : wheelWindow side s W K children=true) : False := by
  simp only [wheelWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameNode eq) ▸ real)) K s S r ord below allS scanOK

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

/- A prime-preserving wheel may skip either Fermat test on any chosen candidates. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenReplayCap

def lightChoices (bypass : ℕ → Bool) (side : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.fastCandidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    Nat.gcd p (wheel p)==1 && (bypass p || !excludesComposite p))).insertionSort (·≤·)

private theorem light_member {side a s S p lo hi} (r : Realizes side a s S) (hp : p∈S)
    {bypass : ℕ → Bool} (h : p∈choices side s lo hi) : p∈lightChoices bypass side s lo hi := by
  simp only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at h
  have cop : Nat.gcd p (wheel p)=1 := wheel_prime (r.state.future p hp).1
  simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter,
    Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq]
  exact ⟨h.1,⟨h.2.1,cop⟩,Or.inr h.2.2⟩

private theorem light_catalog {side a s S lo hi} (bypass : ℕ → Bool) (r : Realizes side a s S)
    (lo2 : 2≤lo) (lower : ∀ p∈S,lo≤p) (lim : hi+1<2^128) :
    Cata s.openPrimes.toFinset S ((lightChoices bypass side s lo hi).map (tag s)) hi := by
  have orig := choices_catalog (present:=side) r.state r.nodup lo2 lower lim
    (fun p hp raw cap => choice_mem r hp raw cap)
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simp only [lightChoices,Core243Event.fastCandidates_eq,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp high old
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (orig.cover p hp high old)
    have same : t=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst t
    exact List.mem_map.mpr ⟨p,light_member r hp ht,eq⟩

def lightReject (bypass : ℕ → Bool) (side : Bool) (s : Node) (hi : ℕ) : Bool :=
  decide (2*s.denominator≤2^s.twos) ||
    (hasWindow s && decide (ceiling s≤hi ∧ hi+1<2^128) &&
      match lightChoices bypass side s (floor s) hi with
      | [] => true
      | h::t => let v := cap (h::t) s h hi
                decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold)))

theorem light_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (bypass : ℕ → Bool) (hi : ℕ) (yes : lightReject bypass side s hi=true) : False := by
  simp only [lightReject,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  rcases yes with up|⟨⟨safe,cover,lim⟩,yes⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) up
  obtain ⟨lower,p,hp,bound⟩ := window_data r ha safe
  have cat : Cata s.openPrimes.toFinset S ((lightChoices bypass side s (floor s) hi).map (tag s)) hi :=
    light_catalog bypass r (r.first_two.trans (le_max_left _ _)) lower lim
  cases head : lightChoices bypass side s (floor s) hi with
  | nil =>
    have ne : S.Nonempty := ⟨p,hp⟩
    have mem := min'_mem S ne
    have least := fun q hq => min'_le S q hq
    have orig := cat.cover _ mem ((least p hp).trans (bound.trans cover)) (advance r.state mem least).2.1
    rw [head] at orig
    exact List.not_mem_nil orig
  | cons h t =>
    rw [head] at cat
    let v := cap (h::t) s h hi
    have boundQ := cap_sound r.state cat r.nodup rfl
      (fun j hj => r.counts j (mem_Icc.mp hj).1) (bounded_cost (r.state.total.le.trans r.small))
      ⟨p,hp,bound.trans cover⟩
    have capQ : (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
      change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at boundQ
      by_cases zero : v.denominator=0
      · simp [zero]
      · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
        simpa only [mul_comm] using (le_div_iff₀ pos).mp boundQ
    have low := (div_le_iff₀ (by positivity : 0<(threshold:ℚ)+1)).mp (weight_bounds r ha).1
    have compared : (s.denominator:ℚ)*v.denominator*(2*threshold) ≤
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
      2^s.twos*v.numerator*(threshold+1) by exact_mod_cast compared)) islow

end OMA.SixtyOneWindow

/- Integer comparisons for the certified window traversal. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameLight {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def lightMatch (s n : Node) : Bool :=
  s.first==n.first && s.twos==n.twos && s.denominator==n.denominator &&
          s.parts==n.parts && s.openPrimes==n.openPrimes

def earlyExits (side : Bool) (children : List Node) (s : Node) : Bool :=
  children.any (lightMatch s) || lightReject (fun _ => true) side s (ceiling s) ||
    lightReject (fun _ => true) side s (ceiling s*64) || exits side children s

def lightWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (integerCut W) (earlyExits side children) K s

theorem lightWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : lightWindow side s W K children=true) : False := by
  simp only [lightWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => integerCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [earlyExits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with ((⟨n,hn,eq⟩|quick)|wide)|old
      · exact closed n hn _ ((sameLight eq) ▸ real)
      · exact light_sound real ha _ _ quick
      · exact light_sound real ha _ _ wide
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at old
      rcases old with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameLight eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- Restore the q=53 H4 equation as one of the two exact census states after
31 and 53. The normalized balance is the reconstruction of Q53Tail. -/
namespace OMA.ElevenQ53Window
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

/-- Advance through the two least primes reconstructed from the H4 balance. -/
theorem advance_q53 {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    (lower : ∀ p ∈ R, 53 < p)
    (r : Realizes true a (start true parts) (insert 31 (insert 53 R))) :
    Realizes true a (after (after (start true parts) 31) 53) R := by
  have h53 : 53 ∉ R := fun h => (Nat.lt_irrefl 53) (lower 53 h)
  have h31 : 31 ∉ insert 53 R := by
    intro h
    obtain h | h := Finset.mem_insert.mp h
    · omega
    · have := lower 31 h
      omega
  have least31 (p : ℕ) (h : p ∈ insert 31 (insert 53 R)) : 31 ≤ p := by
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · decide
    · decide
    · have := lower p h
      omega
  have least53 (p : ℕ) (h : p ∈ insert 53 R) : 53 ≤ p := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact le_rfl
    · exact (lower p h).le
  have r31 := after_realizes r (Finset.mem_insert_self 31 _) least31 (by decide)
  rw [Finset.erase_insert h31] at r31
  have r53 := after_realizes r31 (Finset.mem_insert_self 53 _) least53 (by decide)
  rwa [Finset.erase_insert h53] at r53


theorem q53_realizes
    {a : ℕ} {R : Finset ℕ} (_ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5) :
    Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ R ∨
    Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ R := by
  have reduced : (2^a+1)*2^28*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
    calc
      _ = (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) := by ring
      _ = 2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r) := bal
      _ = _ := by ring
  have remaining : (∑ r ∈ R, cost r) = 2 := by
    change (∑ r ∈ R, cost r) + cost 53 = 5 at budget
    rw [show cost 53 = 3 by decide +kernel] at budget
    omega
  let S := insert 31 (insert 53 R)
  let T := insert 37 S
  have outside {p : ℕ} (small : p ≤ 53) : p ∉ R :=
    fun hp => (Nat.not_lt_of_ge small) ((prime p hp).1)
  have h53 : 53 ∉ R := outside (by decide)
  have h31 : 31 ∉ insert 53 R := by simp [outside (p := 31) (by decide)]
  have h37 : 37 ∉ S := by simp [S,outside (p := 37) (by decide)]
  have members {p : ℕ} (hp : p ∈ T) : p = 37 ∨ p = 31 ∨ p = 53 ∨ p ∈ R := by
    simpa only [T,S,mem_insert] using hp
  have initial : InitialPrime T := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pr,n2,ofr⟩ := prime p hr
      refine ⟨pr,n2,?_⟩
      exact fun hp => ofr ((show ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ) ⊆
        {3,5,7,11,17,19,37,43,67,83,257,331,661} by decide +kernel) hp)
  have balance : ElevenPartitionStart.balance a T := by
    unfold ElevenPartitionStart.balance
    simp only [T,prod_insert h37,S,prod_insert h31,prod_insert h53]
    calc
      _ = (19*27)*((2^a+1)*2^28*(∏ r ∈ R, (r+1))) := by ring
      _ = (19*27)*(2^(a+1)*(3^2*257*37*31*53)*(∏ r ∈ R, r)) :=
        congrArg ((19*27) * ·) reduced
      _ = _ := by ring
  have no257 : ∀ p ∈ T, ¬257 ∣ p+1 := by
    intro p hp
    obtain rfl | rfl | rfl | hr := members hp
    · decide
    · decide
    · decide
    · exact (unused p hr).2.2
  have total : ∑ p ∈ T, cost p = 5 := by
    simp only [T,sum_insert h37,S,sum_insert h31,sum_insert h53]
    rw [show cost 37 = 0 by decide +kernel, show cost 31 = 0 by decide +kernel,
      show cost 53 = 3 by decide +kernel, remaining]
    decide
  have present : 37 ∈ T := mem_insert_self _ _
  obtain ⟨allowed,real⟩ := present_start initial balance no257 total present
  have h53set : 53 ∈ T.erase 37 := mem_erase.mpr ⟨by decide,by simp [T,S]⟩
  have pos : 0 < count (T.erase 37) 3 :=
    Finset.card_pos.mpr ⟨53,mem_filter.mpr ⟨h53set,by decide +kernel⟩⟩
  have cost3 := real.counts 3 (by decide)
  change (encode (partition (T.erase 37))).count 3 = count (T.erase 37) 3 at cost3
  have profiles : ∀ ps ∈ jobs true, 0 < ps.count 3 → ps = [3,2] ∨ ps = [3,1,1] := by
    decide +kernel
  have e37 : T.erase 37 = S := Finset.erase_insert h37
  have lower (p : ℕ) (hp : p ∈ R) := (prime p hp).1
  obtain h32 | h311 := profiles _ allowed (cost3 ▸ pos)
  · rw [h32,e37] at real
    exact Or.inl (advance_q53 lower real)
  · rw [h311,e37] at real
    exact Or.inr (advance_q53 lower real)

end OMA.ElevenQ53Window

/- Combine the proven Mersenne endpoint bound with cheap terminal comparisons. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
private theorem sameCombined {s t : Node}
    (h : (s.first==t.first && s.twos==t.twos && s.denominator==t.denominator &&
          s.parts==t.parts && s.openPrimes==t.openPrimes)=true) : s=t := by
  cases s
  cases t
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl
def combinedWindow (side : Bool) (s : Node) (W : ℕ) (K : List ℕ) (children : List Node) : Bool :=
  hasWindow s && decide (4≤W ∧ W+1<2^128 ∧ (s.openPrimes++K).Nodup ∧
    (∀ p∈K,0<p) ∧ K.Pairwise (·≤·) ∧ ∀p∈K,p≤W) &&
    wheelCatalog side s W K && scan W (rootCountCut W) (earlyExits side children) K s

theorem combinedWindow_sound {side a s S} (r : Realizes side a s S) (ha : 262≤a)
    (W : ℕ) (K : List ℕ) (children : List Node)
    (closed : ∀ n∈children, ∀ U, ¬Realizes side a n U)
    (h : combinedWindow side s W K children=true) : False := by
  simp only [combinedWindow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := h
  have lower := (window_data r ha window).1
  have allS := wheel_complete r K lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real hit => by
      simp only [earlyExits,Bool.or_eq_true,List.any_eq_true] at hit
      rcases hit with ((⟨n,hn,eq⟩|quick)|wide)|old
      · exact closed n hn _ ((sameCombined eq) ▸ real)
      · exact light_sound real ha _ _ quick
      · exact light_sound real ha _ _ wide
      simp only [exits,Bool.or_eq_true,List.any_eq_true] at old
      rcases old with (trivial|wide)|⟨n,hn,eq⟩
      · exact OMA.ElevenReplayCap.closed_of_replay ha 1 _ _ trivial real
      · exact wide_sound real ha _ wide
      · exact closed n hn _ ((sameCombined eq) ▸ real)) K s S r ord below allS scanOK

end OMA.SixtyOneWindow

/- Kernel verification of a finite plan mixing original census steps, adaptive windows
and previously certified continuations. Numerical search only supplies candidates. -/
namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow

inductive Plan where
  | tail (fuel : ℕ)
  | wide
  | composite
  | exit
  | next (children : List (ℕ × Plan))
  | jump (w : ℕ) (catalog : List ℕ) (children : List (Node × Plan))

def nodesMatch (a b : Node) : Bool :=
  a.first == b.first && a.twos == b.twos && a.denominator == b.denominator &&
    a.openPrimes == b.openPrimes && a.parts == b.parts

theorem equal_of_match {s t : Node} (eq : nodesMatch s t = true) : s = t := by
  cases s
  cases t
  simp only [nodesMatch,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def plannedWindow (s : Node) (w : ℕ) (k : List ℕ) (children : List Node) : Bool :=
  if k.length ≤ 16 then combinedWindow true s w k children else tightWindow true s w k children

theorem plannedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w : ℕ) (k : List ℕ) (cs : List Node) (done : ∀ n∈cs, ∀V, ¬Realizes true a n V)
    (checked : plannedWindow s w k cs=true) : False := by
  unfold plannedWindow at checked
  split at checked
  · exact combinedWindow_sound r ha w k cs done checked
  · exact tightWindow_sound r ha w k cs done checked

def validate (exits : List Node) : ℕ → Node → Plan → Bool
  | 0, _, _ => false
  | fuel+1, s, cert =>
      match cert with
      | .tail k => lightReject (fun _ => true) true s (ceiling s) || run true k s
      | .wide => lightReject (fun _ => true) true s (ceiling s * 64) || wideReject true s (ceiling s * 64)
      | .composite => s.openPrimes.contains 49141
      | .exit => exits.any (nodesMatch s)
      | .next children =>
          hasWindow s && choices true s (floor s) (ceiling s) == children.map Prod.fst &&
            children.all (fun entry => validate exits fuel (after s entry.1) entry.2)
      | .jump w catalog children =>
          plannedWindow s w catalog (children.map Prod.fst) &&
            children.all (fun entry => validate exits fuel entry.1 entry.2)

set_option maxRecDepth 100000 in
theorem validate_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (previous : ∀ n ∈ ends, ∀ U, ¬Realizes true a n U) (depth : ℕ)
    {s : Node} {U : Finset ℕ} {cert : Plan}
    (ok : validate ends depth s cert = true) (r : Realizes true a s U) : False := by
  induction depth generalizing s U cert with
  | zero => simp [validate] at ok
  | succ f ih =>
    cases cert with
    | tail k =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r)
    | wide =>
      simp only [validate,Bool.or_eq_true] at ok
      exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => wide_sound r ha _ h)
    | composite =>
      change s.openPrimes.contains 49141 = true at ok
      have raw : 49141 ∈ s.openPrimes := List.contains_iff_mem.mp ok
      exact (by decide +kernel : ¬Nat.Prime 49141) (r.state.old 49141 (by simpa using raw)).1
    | exit =>
      obtain ⟨n,hn,eq⟩ := List.any_eq_true.mp ok
      exact previous n hn U (equal_of_match eq ▸ r)
    | next cs =>
      simp only [validate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
      apply children_sound r ha ok.1.1 ok.1.2
      intro p hp V v
      obtain ⟨⟨q,c⟩,hq,rfl⟩ := List.mem_map.mp hp
      exact ih (ok.2 (q,c) hq) v
    | jump w k cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply plannedWindow_sound r ha w k (cs.map Prod.fst) _ ok.1
      intro n hn V v
      obtain ⟨⟨t,c⟩,ht,rfl⟩ := List.mem_map.mp hn
      exact ih (ok.2 (t,c) ht) v

end OMA.ElevenQ53Window

/- The finite inputs and the kernel computations that check them are
independent at the declared cut points. The last group composes the cuts. -/
namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async true
def sz00000 : Node := ⟨[61,211,283,75181,131071,262111],[],2417863657220735098827161,82,524221⟩
def pz00000 : Plan := .jump 2209662 [524221,524287,579583,1048573,1728511] [(⟨[61,211,283,75181,131071,524221,1048573],[],5070603424641236140391449046783,103,2209663⟩,.tail 4),(⟨[61,283,75181,131071,524221,524287,1728511],[],20769199418772414569498280144306377,115,2209663⟩,.tail 9),(⟨[61,211,283,75181,131071,524221,524287],[],2535304130179663001371780168277,102,2209663⟩,.tail 12),(⟨[61,75181,131071,524221,579583,1728511],[],81129699993035618964108905480171,107,2209663⟩,.tail 13),(⟨[61,211,75181,131071,524221,579583],[],9903533560695023405362753871,94,2209663⟩,.tail 13),(⟨[61,283,75181,131071,524221,1728511],[],39614179674057175877903286071,96,2209663⟩,.tail 3),(⟨[61,211,283,75181,131071,524221],[],4835718089862352111289771,83,2209663⟩,.tail 2),(⟨[61,211,75181,131071,262111,579583,1048573],[],5192298852940311889838273715457553,113,2209663⟩,.tail 10),(⟨[61,75181,131071,262111,524287,579583,1728511],[],21267664080081488491598223632010436007,125,2209663⟩,.jump 19708239870 [2405791,4194271,4636663,4811581,7995391,9623161,9623167,15990781,16777183,31981567,33554167,55312351,67108351,76985287,153970591,210878341,255850591,255852511,442498807,511701181,511705021,536866807,593492863,1023408223,1023410041,1073733343,1186985983,1231764607,1231764727,1231764991,1950875281,2046820351,2147483647,2348052991,4696104031,8187218821,8187218911,8187265783,9392211967,15607003231,16374560767,19708097701] []),(⟨[61,211,75181,131071,262111,524287,579583],[],2596151902358269095034526934658907,112,2209663⟩,.tail 13),(⟨[61,283,75181,131071,262111,1048573,1728511],[],20769219230811936499398347034362153,115,2209663⟩,.tail 9),(⟨[61,211,283,75181,131071,262111,1048573],[],2535306548642917864782492691253,102,2209663⟩,.jump 9623160 [2209663,2405791,4194271,4811581,7995391] []),(⟨[61,283,75181,131071,262111,524287,1728511],[],10384619518969778691097387756126307,114,2209663⟩,.tail 4),(⟨[61,211,283,75181,131071,262111,524287],[],1267654483253287542758795759207,101,2209663⟩,.tail 3)]
def sz00001 : Node := ⟨[211,283,8191,75181,131071,499711],[],618974219076376247451503891,90,524221⟩
def pz00001 : Plan := .jump 21786852222 [524287,579583,1048447,1048573,1728511,2096893,2405791,4194271,4636663,4811581,9623161,9623167,16777183,31726381,33554167,55312351,63963007,67108351,76985287,127926013,153970591,170209783,442444633,442498807,507622111,536866807,593421001,593492863,978336103,1073733343,1186985983,1231615141,1231764607,1231764727,1231764991,1312175911,1769996287,2046816223,2147205121,2147477503,2147483647,2723356543,4060973941,4747365751,5446710823,7079929447,8121947881,8588877823,10497405031,13496194687,16243895761,16374529663,19708097701,19708239871,20994814591] [(⟨[1048447,1728511,67108351,593492863,1231764991,2046816223,2147477503,2147483647],[],215679573339893442818495765742676021955418690089046087481379656176161,228,21786852223⟩,.tail 6),(⟨[499711,1048573,55312351,153970591,536866807,1186985983,8588877823],[],6277101735437985241281665542857796506711828274623458280293,193,21786852223⟩,.tail 2),(⟨[211,1048573,2096893,67108351,127926013,1186985983,1231764607],[],1496577676655002072871045162160396592707524079049409,171,21786852223⟩,.tail 3)]
def sz00002 : Node := ⟨[61,211,283,8191,37591],[],288238941405144581,59,71881⟩
def pz00002 : Plan := .jump 524220 [75181,102967,131071,262111,499711] [(⟨[283,75181,102967,262111],[],147574378803610910807,68,524221⟩,.jump 9623166 [524221,524287,579583,1048573,2405791,4636663,4811581,9623161] []),(⟨[283,8191,75181,102967],[],4611716932064571767,63,524221⟩,.jump 9623160 [524287,579583,1048447,1048573,2096893,2405791,4636663,4811581] []),(⟨[211,283,75181,131071,262111,499711],[],19807099442843127163442941811,95,524221⟩,.jump 53984778750 [524221,524287,579583,1048573,1728511,2405791,4194271,4636663,4811581,9623161,9623167,16777183,31726381,33554167,55312351,63963007,67108351,76985287,127926013,153970591,170209783,442498807,507622111,536866807,593492863,978336103,1073733343,1186985983,1231764607,1231764727,1231764991,1312175911,1769773471,1769996287,2046816223,2147477503,2147483647,2723356543,4060973941,5446710823,7079929447,8121947881,10497405031,13496194687,16243895761,16374529663,19708097701,19708239871,20994814591,21786852223,21786852343,23341812121,32487791113,39416496127,43573704703] []),(⟨[61,211,283,75181,131071,262111],[],2417863657220735098827161,82,524221⟩,.exit),(⟨[211,283,8191,75181,131071,499711],[],618974219076376247451503891,90,524221⟩,.exit),(⟨[61,211,283,8191,75181,131071],[],75558527556245412037241,77,524221⟩,.jump 4194270 [524287,579583,1048447,1048573,1728511,2096893,2209663,2405791] []),(⟨[211,283,75181,262111,499711],[],151117329102876510924941,78,524221⟩,.jump 2405790 [524221,524287,579583,1048573,1728511] []),(⟨[61,211,283,75181,262111],[],18446976502969650791,65,524221⟩,.jump 2209662 [524221,524287,579583,1048573,1728511] []),(⟨[283,37591,102967,131071,262111],[],9671489343106403335779467,84,524221⟩,.jump 4636662 [524221,524287,579583,1048573,4194271] [])]
def sz00003 : Node := ⟨[37,61,127,211,283,8191],[],36030826146225809,56,25741⟩
def pz00003 : Plan := .jump 71880 [25741,31231,37591,51481,53593] [(⟨[37,127,283,8191,25741],[],72058852911972539,57,71881⟩,.jump 16777182 [71881,131071,262111,524221,524287,579583,1048447,1048573,2096893,4194271,4600447,4636663] [(⟨[37,127,25741,524221,524287,4194271,4636663],[],166153504662028941006263533854852773,118,16777183⟩,.tail 7)]),(⟨[37,283,8191,31231,53593],[],36893696230041229391,66,71881⟩,.tail 8),(⟨[37,127,211,283,8191,31231],[],18447192317586528539,65,71881⟩,.tail 9),(⟨[61,211,283,8191,37591],[],288238941405144581,59,71881⟩,.exit),(⟨[37,61,283,8191,53593],[],72060307708127021,57,71881⟩,.jump 524286 [72223,131071,262111,499711,524221] []),(⟨[37,61,127,211,283,8191],[],36030826146225809,56,71881⟩,.jump 499710 [71881,72223,102967,131071,262111] [])]
def sz00004 : Node := ⟨[37,61,127,211,283],[],4398831173999,43,487⟩
def pz00004 : Plan := .jump 25740 [8191,9397,15493,16381,18793] [(⟨[37,61,127,211,283,8191],[],36030826146225809,56,25741⟩,.exit),(⟨[61,211,283,18793],[],17592516333893,45,25741⟩,.jump 5190776376 [102967,131071,150343,499711,524287,579583,1048573,1202743,1728511,2209663,4194271,4636663,7995391,9170983,9621943,12561973,15990781,16777183,31981567,33554167,55312351,60964741,63963007,67108351,105439231,127926013,170189407,210878341,253778983,255850591,255852511,442498807,511701181,511703623,511705021,536866807,593492863,695233183,978336103,1023408223,1023410041,1073733343,1186985983,1250669257,1312175911,1687027711,1769996287,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,2347771903,2501338513] []),(⟨[61,211,283,9397],[],8796726227297,44,25741⟩,.tail 10),(⟨[37,61,127,211,283],[],4398831173999,43,25741⟩,.jump 71880 [25741,31231,37591,51481,53593] [])]
def sz00005 : Node := ⟨[37,53,61,71],[],2182724387,32,72⟩
def pz00005 : Plan := .jump 486 [73,127,211,283,421] [(⟨[53,61,71,73],[],4306456223,33,487⟩,.tail 11),(⟨[37,61,127,211,283],[],4398831173999,43,487⟩,.exit),(⟨[37,61,71,127,421],[],2201957071693,42,487⟩,.jump 15606 [1951,4513,8191,9397,15493] []),(⟨[37,61,71,127,211],[],1103593686763,41,487⟩,.tail 2),(⟨[37,53,61,127,283],[],1104919678777,41,487⟩,.tail 2)]
def sz00006 : Node := ⟨[37,53,61],[2],276683373,29,62⟩
def pz00006 : Plan := .next [(71,.exit),(73,.next [(127,.next [(211,.next [(421,.next [(1097,.tail 2),(1151,.jump 15606 [1951,4603,8191,9343,15493] [(⟨[127,421,1951,4603,9343],[],1152931575042914201,61,15607⟩,.tail 6),(⟨[73,127,421,1951,4603],[],9008241997017311,54,15607⟩,.jump 1048572 [15607,18541,53887,74167,107773,131071,149503,245863,249727,499423,524287,862207] []),(⟨[127,421,1151,1951,8191,9343],[],2361428540817763037947,72,15607⟩,.jump 420541950 [15607,16381,53887,107773,131071,249727,262111,499423,524221,524287,584707,862207,1048447,1048573,1178623,1642741,1724413,2096893,3448831,3995647,4194271,7928863,16777183,33292033,33548287,33554167,37421311,55181311,63918661,63926143,66572383,67108351,127860223,149685247,210257503,210270847,219000577,220725247,255721471,268353541,299370241,306151423] []),(⟨[73,127,421,1151,1951,8191],[],18450635072214139117,65,15607⟩,.jump 107772 [15607,16381,18541,53887,74167] [(⟨[1151,15607,16381,18541,53887],[],75558868858383757610623,77,107773⟩,.tail 13)]),(⟨[73,127,421,1151,1951],[],2252549758541587,52,15607⟩,.tail 3)]),(1951,.tail 2),(4391,.tail 1),(7577,.tail 1)]),(487,.tail 4),(1097,.tail 1),(1151,.tail 1),(1951,.tail 1)]),(487,.tail 2),(953,.tail 1),(1097,.tail 1),(1151,.tail 1)]),(211,.tail 2),(487,.tail 1)]),(127,.tail 2),(211,.tail 1)]
def sz00007 : Node := ⟨[73,127,283,421,3967,16381],[],18447216576697962467,65,107773⟩
def pz00007 : Plan := .jump 579582 [126943,131071,149503,245863,524287] [(⟨[127,283,421,16381,126943,131071,149503,524287],[],83076875266390646889362266632392021,117,579583⟩,.jump 36787065822 [862207,1048573,1724413,3448831,4194271,4600447,16248703,16777183,33292033,33548287,33554167,55181311,66572383,67108351,147214303,151895047,219000577,220725247,259979263,294428671,338474791,536866807,1073733343,1149595807,1177499041,1177714687,1752003607,2079833983,2147477503,2147483647,2354998081,2603853001,2903915701,3873576373,3904077823,4127170561,4159668223,4261412863,4294148101,4709996167,4710858751,7063207903,8254341631,8522758417,8522760703,9421645621,9421717471,10831193311,14015946313,14016049183,15613451863,17042530303,18843434941,31232586367,33277345663] []),(⟨[127,283,421,16381,126943,131071,149503],[],158456866690172838329697792683,98,579583⟩,.tail 11),(⟨[127,283,16381,126943,131071,245863,524287],[],324519894740084476194851259763721,109,579583⟩,.jump 16248702 [579583,1048573,4194271,4600447,4636663] []),(⟨[73,127,283,421,16381,126943,131071,524287],[],40565151832715846658083419491011,106,579583⟩,.jump 3933822 [579583,862207,1048573,1724413,3448831] []),(⟨[127,283,421,3967,16381,131071,149503,524287],[],2596172803398152684355183915069749,112,579583⟩,.jump 3448830 [579583,862207,1048573,1724413,2031103] [])]
def sz00008 : Node := ⟨[283,3967,8191,18541,53887],[],2361216695701820157569,72,107773⟩
def pz00008 : Plan := .jump 10497405030 [107773,126943,131071,262111,524221,524287,579583,1048447,1048573,2031103,2096893,2373247,4194271,4636663,4746493,9492991,16248703,16248823,16777183,33554167,35925151,67108351,71850301,122000167,151887871,244000333,259979263,303775741,427539457,519962623,536866807,593421001,593492863,607551103,607551487,1039917313,1073733343,1149595807,1149604831,1186985983,1312175911,2079833983,2147205121,2147477503,2147483647,2430205927,2430205951,4159668223,4159700983,4598417191,4747365751,4860411901,7808010751,8588877823,9196838647] [(⟨[107773,1048573,2031103,9492991,4747365751],[],2658455991583442843345677199728764719,122,10497405031⟩,.tail 2)]
def sz00009 : Node := ⟨[73,127,283,421,3967,8191],[],9224171355822783137,64,16381⟩
def pz00009 : Plan := .jump 107772 [16381,18541,53887,71881,74167] [(⟨[73,127,283,3967,16381,53887],[],2361199904200767466649,72,107773⟩,.tail 5),(⟨[73,421,3967,16381,71881],[],36893919889530793247,66,107773⟩,.jump 7802708166 [126943,131071,149503,245863,524287,862207,1048573,1724413,2031103,3448831,3933823,4194271,16248703,16248823,16777183,33548287,33554167,36803071,37067647,38273023,55181311,62941183,67108351,74135293,125882221,153064063,220725247,251764297,259979263,519962623,536866807,612366631,1039917313,1073733343,1186155391,1224512503,1224734431,1396956031,2079833983,2147477503,2147483647,2297343871,2372328157,2793912061,2903915701,3901369951,4028231071,4159668223,4159700983,4294148101,4898049901,4898908381,4898937727,5587824127,7063207903] []),(⟨[283,421,3967,16381,74167],[],147575742837229833059,68,107773⟩,.jump 4294148100 [126943,131071,524287,579583,862207,1048573,1724413,2031103,3448831,4194271,4636663,16248703,16248823,16777183,33548287,33554167,35925151,55181311,62448613,67108351,71850301,220725247,259979263,519962623,536866807,593492863,607576063,945280561,1039917313,1073733343,1149595807,1149604831,1186985983,1312175911,1890561121,2079833983,2147477503,2147483647,2903915701,3904077823,4159668223,4159700983] [(⟨[74167,2031103,16777183,33548287,33554167,55181311,1186985983],[],47890485653084772747956353064977327578755182801355087,176,4294148101⟩,.tail 3),(⟨[3448831,16777183,33548287,33554167,593492863,607576063,4159700983],[],25108406946797439623188001954110725030912568279217894344463,195,4294148101⟩,.tail 3)]),(⟨[73,127,283,421,3967,16381],[],18447216576697962467,65,107773⟩,.exit),(⟨[283,3967,8191,18541,53887],[],2361216695701820157569,72,107773⟩,.exit),(⟨[283,421,3967,8191,18541],[],18447347762734356827,65,107773⟩,.jump 579582 [126943,131071,262111,524221,524287] []),(⟨[73,3967,8191,53887,71881],[],2361311196516097556399,72,107773⟩,.jump 524220 [107773,126943,131071,149503,262111] []),(⟨[283,3967,8191,53887,74167],[],9445248836099287828403,74,107773⟩,.jump 524286 [107773,126943,131071,262111,524221] []),(⟨[73,127,283,3967,8191,53887],[],1180672023399577945139,71,107773⟩,.jump 524220 [107773,126943,131071,149503,262111] [])]
def sz00010 : Node := ⟨[31,73,127,283,421],[],8800147057151,44,991⟩
def pz00010 : Plan := .jump 16380 [3967,7873,7933,8191,9343] [(⟨[73,127,283,421,7933],[],2251986019496093,52,16381⟩,.jump 245862 [18541,53887,63463,71881,74167,107773,131071,149503] [(⟨[283,7933,18541,53887,131071],[],75558057826804682455811,77,245863⟩,.tail 10),(⟨[283,421,18541,63463,131071],[],4722391837281719251043,73,245863⟩,.jump 151887870 [524287,579583,862207,1048573,1724413,2373247,3448831,4194271,4636663,4746493,9492991,16777183,33554167,35920057,55181311,67108351,143680231] [(⟨[18541,63463,1048573,3448831,4636663,33554167],[],170141184947268943211254671210551324513,128,151887871⟩,.tail 6)])]),(⟨[73,127,283,421,3967,8191],[],9224171355822783137,64,16381⟩,.exit),(⟨[127,283,421,3967,9343],[],144129846787155737,58,16381⟩,.jump 524286 [53887,71881,107773,126943,131071] []),(⟨[73,127,283,421,3967],[],1126134947603807,51,16381⟩,.tail 2),(⟨[283,421,7873,8191,9343],[],18448675030099650599,65,16381⟩,.jump 262110 [16381,53887,62983,107773,131071] []),(⟨[73,283,421,7873,8191],[],144145700224475489,58,16381⟩,.tail 3),(⟨[31,127,283,421,8191,9343],[],9225509157056055431,64,16381⟩,.jump 107772 [16381,53887,63487,70183,71881] []),(⟨[31,73,127,283,421,8191],[],72082004545123841,57,16381⟩,.tail 3)]
def sz00011 : Node := ⟨[37,31,53],[2],140609583,28,54⟩
def pz00011 : Plan := .next [(61,.exit),(71,.jump 990 [73,127,211,283,421] [(⟨[31,73,127,283,421],[],8800147057151,44,991⟩,.exit)]),(73,.tail 2),(127,.tail 1),(211,.tail 1)]
def sz10000 : Node := ⟨[211,16381,18541,131071,499711,783421,1048573],[1],2658457976473710337894219252628841273,122,1048574⟩
def pz10000 : Plan := .next [(1728511,.next [(6267367,.next [(151887871,.next [(1203334463,.jump 56629477380 [2147477503,2147483647,4294148101,19253351407,38506702813] []),(1327496447,.jump 137412739230 [2147477503,2147483647,4294148101,68718952447,84959772607] []),(1535112191,.tail 4),(2147477503,.tail 3),(2147483647,.tail 2),(4294148101,.tail 1),(6442432511,.tail 1)]),(200555743,.next [(402650111,.tail 4),(607551487,.next [(1327496447,.jump 84959772606 [1604445943,2147477503,2147483647,4294148101,68718952447] []),(1535112191,.jump 68718952446 [1604445943,2147477503,2147483647,4294148101,56629477381] []),(1604445943,.tail 6),(2147477503,.tail 4),(2147483647,.tail 3),(3645308921,.tail 2),(4294148101,.tail 1),(4813337831,.tail 1),(6442432511,.tail 1)]),(1327496447,.jump 4860411900 [1604445943,2147477503,2147483647,2430205951,4294148101] []),(1535112191,.jump 4860411900 [1604445943,2147477503,2147483647,2430205951,4294148101] []),(1604445943,.tail 6),(2147477503,.tail 5),(2147483647,.tail 3),(2430205951,.tail 1),(4294148101,.tail 1),(4813337831,.tail 1)]),(402650111,.tail 4),(607551487,.tail 2),(1203334463,.tail 1),(1327496447,.tail 1),(1535112191,.tail 1),(2147477503,.tail 1),(2147483647,.tail 1)]),(6291437,.tail 5),(7119743,.jump 536866806 [55312351,63963007,67108351,127926013,442498807] []),(9492991,.next [(33548287,.next [(37604207,.tail 1),(55312351,.tail 3),(63963007,.next [(67108351,.next [(536866807,.next [(2046816223,.next [(25769730047,.jump 906237575166 [103078920187,206157840373,226559393791,311066329087,410738229247] []),(51539607551,.tail 1),(116649873407,.tail 1),(206156853887,.tail 1),(226559393791,.tail 1)]),(2147477503,.tail 2),(2147483647,.next [(24561794687,.tail 1),(25769730047,.wide),(51539607551,.tail 1),(116649873407,.tail 1),(206156853887,.tail 1),(206158430111,.tail 1),(226559393791,.tail 1)]),(6441271103,.tail 1),(6442432511,.tail 1),(24561794687,.tail 1),(25769730047,.tail 1)]),(805300211,.tail 3),(1327496447,.tail 4),(2046816223,.tail 4),(2147477503,.tail 2),(2147483647,.tail 1),(6441271103,.tail 1),(6442432511,.tail 1)]),(127926013,.tail 4),(150416831,.tail 1),(383778041,.tail 1),(402650111,.tail 1)]),(67108351,.tail 3),(150416831,.tail 1),(402650111,.tail 1)]),(37604207,.jump 16374529662 [55312351,63963007,67108351,127926013,442498807,536866807,2046816223,2147477503,2147483647,2406669247,4294148101,4813338493] []),(55312351,.next [(63963007,.next [(67108351,.next [(127926013,.tail 6),(150416831,.jump 154026834942 [442498807,536866807,2046816223,2147477503,2147483647] []),(383778041,.tail 3),(442498807,.tail 2),(536866807,.tail 1),(805300211,.tail 1)]),(127926013,.tail 3),(150416831,.tail 1),(383778041,.tail 1),(402650111,.tail 1),(442498807,.tail 1)]),(67108351,.tail 2),(150416831,.tail 1),(402650111,.tail 1),(442498807,.tail 1)]),(63963007,.tail 4),(67108351,.tail 1),(150416831,.tail 1)]),(33548287,.next [(37604207,.jump 303775740 [55312351,63963007,67108351,127926013,151887871] []),(55312351,.tail 3),(63963007,.tail 1),(67108351,.tail 1)]),(37604207,.tail 3),(55312351,.tail 2),(63963007,.tail 1),(67108351,.tail 1)]),(2373247,.next [(4194271,.next [(33548287,.next [(33554167,.next [(37604207,.tail 4),(63963007,.next [(127926013,.next [(455663423,.jump 410738229246 [1073733343,1769996287,2147477503,2147483647,16374529663,29162459071,226557735583,384579929011] []),(805300007,.tail 4),(1073733343,.tail 5),(1769996287,.tail 3),(1983621971,.tail 3),(2147477503,.tail 2),(2147483647,.tail 1)]),(150416831,.jump 154026834942 [1073733343,1769996287,2046816223,2147477503,2147483647] []),(201325001,.wide),(383778041,.tail 1),(455663423,.tail 1),(805300007,.tail 1),(1073733343,.tail 1)]),(150416831,.tail 1),(201325001,.tail 1),(455663423,.tail 1)]),(37604207,.tail 3),(63963007,.tail 3),(150416831,.tail 1)]),(33554167,.next [(37604207,.jump 2147477502 [63963007,127926013,1073733343,1769996287,2046816223] []),(63963007,.tail 3),(150416831,.tail 1),(201325001,.tail 1)]),(37604207,.tail 3),(63963007,.tail 2),(150416831,.tail 1)]),(4746493,.tail 6),(6267367,.next [(6291437,.jump 53984778750 [200555743,402651967,1604445943,1769996287,2147483647,4294148101,5309972827,6442431487,12884862973,13496194687,28314755071,42317261983] []),(33548287,.tail 4),(37604201,.tail 2),(63963007,.tail 1),(67108351,.tail 1)]),(6291437,.tail 3),(33548287,.tail 1),(37604207,.tail 1)]),(4194271,.next [(6267367,.next [(6291437,.tail 11),(7119743,.jump 113915880 [28478971,33548287,33554167,56957941,63963007] []),(9492991,.tail 4),(33548287,.tail 1),(33554167,.tail 1),(37604201,.tail 1)]),(6291437,.tail 3),(7119743,.tail 1),(9492991,.tail 1),(33548287,.tail 1),(33554167,.tail 1),(37604207,.tail 1)]),(6267367,.tail 3),(6291437,.tail 2),(7119743,.tail 1),(9492991,.tail 1)]
def sz10001 : Node := ⟨[211,16381,18541,131071,499711,524287,783421],[1],1329230255892028663644349539138445587,121,783422⟩
def pz10001 : Plan := .next [(786431,.jump 226557735582 [2373247,4194271,4746493,6267367,9492991,16777183,33548287,33554167,63963007,67108351,127926013,151887871,200555743,303775741,536866807,607551103,607551487,1073733343,1604445943,1769996287,2046816223,2147483647,2430205927,2430205951,4294148101,4860411901,7079929447,13496194687,16374529663,28314755071,38883294847,42317261983,53984778751,68718952447,77766541183,113278896487,128193362701,137412739231,137437872127,155531957221,155533180927,169919427583] [(⟨[18541,499711,524287,786431,6267367,1073733343,28314755071],[],187072209578607644852134797208022384329372490479429,168,226557735583⟩,.jump 35184094183422 [933197898943,2488530894847,3624288649087,7465583191543,9954123579391] []),(⟨[16381,18541,499711,524287,786431,1073733343,42317261983],[],730750818674975854443552155613461473409413669831,160,226557735583⟩,.tail 2)]),(1048573,.exit),(1728511,.next [(2373247,.next [(3145721,.tail 10),(4194271,.next [(4746493,.next [(6267367,.next [(16777183,.next [(33548287,.tail 5),(33554167,.next [(607551103,.tail 4),(805300007,.tail 2),(1073733343,.next [(1203334463,.jump 906237575166 [2147483647,19253351407,38506702813,56629477381,226559393791] []),(1327496447,.tail 2),(1535112191,.tail 2),(2147483647,.tail 1)]),(1203334463,.tail 2),(1327496447,.tail 2),(1535112191,.tail 2),(2147483647,.tail 1)]),(37604201,.tail 3),(55312351,.tail 7),(63963007,.tail 9),(100663097,.tail 2),(200555743,.tail 1),(607551103,.tail 1)]),(33548287,.next [(33554167,.next [(37604201,.tail 4),(55312351,.next [(200555743,.next [(201325001,.jump 77766541182 [442498807,607551103,805300003,1604445943,2147483647] []),(442498807,.tail 6),(607551103,.tail 4),(805300007,.tail 1),(805304831,.tail 2),(1073733343,.tail 2),(1535112191,.tail 1),(1604445943,.tail 1),(2147483647,.tail 1)]),(201325001,.jump 26388070498302 [442498807,607551103,805300003,2147483647,77766541183] []),(442498807,.tail 4),(607551103,.tail 2),(805300007,.tail 1),(805304831,.tail 1),(1073733343,.tail 1),(1203334463,.tail 1)]),(63963007,.next [(127926013,.next [(200555743,.next [(607551103,.next [(805300007,.tail 3),(805304831,.jump 226559393790 [1604445943,2147483647,16374529663,51539509183,77766541183] []),(1073733343,.tail 6),(1327496447,.tail 4),(1604445943,.tail 4),(2147483647,.tail 2),(3221219327,.tail 1),(4813337831,.tail 1),(6140448623,.tail 1),(6441271103,.tail 1)]),(805300007,.tail 3),(805304831,.jump 226559393790 [1073733343,1604445943,2147483647,16374529663,51539509183] []),(1073733343,.tail 4),(1327496447,.tail 3),(1604445943,.tail 3),(2147483647,.tail 1),(3221219327,.tail 1),(4813337831,.tail 1)]),(201325001,.jump 226559393790 [607551103,805300003,2147483647,16374529663,77766541183] []),(607551103,.tail 3),(805300007,.tail 1),(805304831,.tail 2),(1073733343,.tail 2),(1203334463,.tail 1),(1327496447,.tail 1),(2147483647,.tail 1)]),(200555743,.next [(201325001,.jump 77766541182 [607551103,805300003,1604445943,2046816223,2147483647] []),(383778041,.wide),(607551103,.tail 3),(805300007,.tail 1),(805304831,.tail 1),(1073733343,.tail 1),(1327496447,.tail 1),(1604445943,.tail 1)]),(201325001,.tail 3),(383778041,.tail 1),(607551103,.tail 2),(805300007,.tail 1),(805304831,.tail 1),(1073733343,.tail 1),(1203334463,.tail 1)]),(200555743,.tail 2),(201325001,.tail 1),(607551103,.tail 1)]),(37604201,.tail 5),(55312351,.tail 7),(63963007,.tail 2),(200555743,.tail 1)]),(33554167,.next [(37604201,.tail 5),(55312351,.next [(63963007,.next [(127926013,.next [(200555743,.next [(201325001,.jump 16374529662 [442498807,607551103,805300003,1604445943,2147483647] []),(442498807,.tail 3),(607551103,.tail 2),(805300007,.tail 1),(805304831,.tail 1),(1073733343,.tail 1)]),(201325001,.tail 3),(442498807,.tail 2),(607551103,.tail 1),(805300007,.tail 1),(805304831,.tail 1)]),(200555743,.tail 3),(201325001,.tail 1),(383778041,.tail 1),(442498807,.tail 1),(607551103,.tail 1)]),(200555743,.tail 1),(201325001,.tail 1),(442498807,.tail 1)]),(63963007,.tail 4),(200555743,.tail 1),(201325001,.tail 1)]),(37604201,.tail 4),(55312351,.tail 3),(63963007,.tail 1),(200555743,.tail 1)]),(16777183,.tail 6),(33548287,.tail 3),(33554167,.tail 2),(37604207,.tail 1),(55312351,.tail 1),(63963007,.tail 1)]),(6267367,.tail 5),(16777183,.tail 1),(33548287,.tail 1),(33554167,.tail 1),(37604207,.tail 1)]),(4746493,.tail 5),(6267367,.tail 1),(16777183,.tail 1)]),(3145721,.jump 55312350 [4194271,6267367,9492991,33548287,33554167] []),(4194271,.tail 3),(6267367,.tail 2),(7119743,.tail 1),(9492991,.tail 1),(16777183,.tail 1)]),(2373247,.next [(3145721,.jump 63963006 [4194271,4746493,6267367,33548287,33554167] []),(4194271,.tail 3),(4746493,.tail 2),(6267367,.tail 1)]),(3145721,.tail 3),(4194271,.tail 2),(6267367,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]
def sz10002 : Node := ⟨[211,16381,18541,131071,391711,499711,524287],[1],664615976295915529280925329197787217,120,524288⟩
def pz10002 : Plan := .next [(648191,.jump 311065768542 [783421,1048573,2373247,2592763,4194271,4746493,6267367,9492991,16777183,20742103,33548287,33554167,63963007,67108351,127926013,151887871,200555743,303775741,536866807,607551103,607551487,802224127,1073733343,1604445943,2046816223,2147477503,2147483647,2430205927,2430205951,4294148101,4860411901,16374529663,38883294847,51342344191,58101709207,68718952447,77766541183,137412739231,137437872127,155531957221,155533180927,274825478461] []),(783421,.exit),(786431,.jump 23341812120 [1048573,1728511,2373247,4194271,4746493,9492991,16777183,33548287,33554167,55312351,63963007,67108351,127926013,151887871,303775741,442498807,536866807,607551103,607551487,802224127,1073733343,1769996287,2046816223,2147477503,2147483647,2430205927,2430205951,4294148101,4860411901,7079929447,13496194687,16374529663] []),(1048573,.tail 6),(1728511,.tail 4),(2373247,.tail 2),(3145721,.tail 1),(4194271,.tail 1)]
def sz10003 : Node := ⟨[211,16381,18541,131071,391711,499711],[1],1267656791596807720353404393391,101,499712⟩
def pz10003 : Plan := .next [(524287,.exit),(648191,.jump 6267366 [783421,2373247,2592763,4194271,4746493] []),(783421,.next [(786431,.jump 9492990 [1728511,2373247,4194271,4746493,6267367] []),(1728511,.tail 1),(2373247,.tail 1),(4194271,.tail 1)]),(786431,.tail 2),(1728511,.tail 1),(2373247,.tail 1)]
def sz10004 : Node := ⟨[61,211,16381,18541,131071,391711,524287],[1],81130042272535219929392078783667,107,524288⟩
def pz10004 : Plan := .next [(648191,.jump 4294148100 [783421,1048573,2373247,2592763,4194271,4746493,6267367,7995391,9492991,15990781,16777183,20742103,31975711,31981567,33548287,33554167,67108351,151887871,191154967,200555743,255850591,255852511,303775741,511611391,511701181,511703623,511705021,536866807,607551103,607551487,802224127,1023408223,1023410041,1073733343,1604445943,1950875281,2046820351,2147477503,2147483647,2430205927,2430205951,4092891007] [(⟨[61,16381,1048573,2373247,2592763,4194271,6267367],[],43556142966264418220951534836139646348977,136,4294148101⟩,.jump 19908181812246 [137437872127,1359354527743,4742891411053,5182539137023,8796067856383] [])]),(783421,.next [(786431,.jump 24467804670 [1048573,1728511,2373247,4194271,4746493,6267367,7995391,9492991,15990781,16777183,31975711,31981567,33548287,33554167,55312351,67108351,105439231,151887871,200555743,210878341,255850591,255852511,303775741,442498807,511611391,511701181,511703623,511705021,536866807,607551103,607551487,1023408223,1023410041,1073733343,1604445943,1687027711,1769996287,1950875281,2046820351,2147477503,2147483647,2430205927,2430205951,3070226623,4092891007,4294148101,4860411901,7079929447,8187218821,8187218911,8187265783,13496195953,15607003231,16374560767,23341812121] []),(1048573,.tail 7),(1728511,.tail 3),(2373247,.tail 1),(3145721,.tail 1),(4194271,.tail 1)]),(786431,.jump 7995390 [1048573,1728511,2373247,4194271,4746493] []),(1048573,.tail 2),(1728511,.tail 1),(2373247,.tail 1),(3145721,.tail 1)]
def sz10005 : Node := ⟨[61,211,16381,18541,131071,391711],[1],154743570358477742018001741,88,391712⟩
def pz10005 : Plan := .next [(393143,.jump 7079929446 [499711,524287,783421,1048573,1728511,2373247,4194271,4746493,6267367,7995391,9492991,15990781,16777183,31981567,33554167,55312351,60964741,63963007,67108351,105439231,127926013,151887871,191154967,200555743,210878341,255850591,255852511,303775741,383707567,442498807,511701181,511703623,511705021,536866807,607551103,607551487,767415133,802224127,1023408223,1023410041,1073733343,1604445943,1687027711,1769996287,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,2430205927,2430205951,4860411901,6116958943,6139321063] [(⟨[211,393143,783421,1048573,15990781,67108351,607551487],[],11417981542063801589813140604399209931608553161,154,7079929447⟩,.tail 2),(⟨[18541,393143,524287,7995391,33554167,442498807,1604445943,2147483647],[],401734511092916078916132136079034137213011918776811700945203,199,7079929447⟩,.tail 3),(⟨[393143,524287,7995391,33554167,200555743,442498807,2147483647,4860411901],[],13164036459572138486705772219356590191081431062002257826400755883,214,7079929447⟩,.tail 2),(⟨[393143,524287,4194271,6267367,7995391,607551103,1769996287,2147483647],[],25711008710644431365964352311670048545940542943216547474676673,205,7079929447⟩,.tail 4),(⟨[211,393143,524287,4194271,6267367,7995391,607551103,2147483647],[],3064991083761507923557852264445106286933953642253426669,182,7079929447⟩,.tail 2)]),(499711,.exit),(524287,.exit),(648191,.tail 2),(783421,.tail 3),(786431,.tail 1),(1728511,.tail 1),(2373247,.tail 1)]
def sz10006 : Node := ⟨[61,16381,18541,131071,146891,524287,1728511],[],83076761744626447151477772730968409,117,2373247⟩
def pz10006 : Plan := .jump 261992970750 [7995391,9401023,9492991,15990781,16777183,31975711,31981567,33548287,55312351,67108351,151887871,210878341,255850591,255852511,303775741,442498807,511611391,511701181,511705021,536866807,607551487,1023408223,1023410041,1203330943,1950875281,2046820351,2147483647,2406662143,2430205927,2430205951,4092891007,4294148101,4860411901,8187218821,8187218911,8187265783,9626647543,15607003231,16374560767,19253297143,26992427647,31214004511,32749121311,37060640767,38883294847,56629477381,68718952447,74121281413,130996485247,137412739231,148215419047,155533180927,215939422207,226559393791,261992970493] [(⟨[146891,524287,55312351,2147483647,4860411901,16374560767,137412739231],[],25711008708312388642087265644790879882754582620329835947515361,205,261992970751⟩,.tail 2),(⟨[524287,55312351,4860411901,16374560767,19253297143,137412739231],[],1569275433854146562303384482152262544189252083518372006299,191,261992970751⟩,.tail 2)]
def sz10007 : Node := ⟨[61,211,16381,18541,131071,146891],[],19342863993715736008406107,85,146892⟩
def pz10007 : Plan := .jump 2373246 [499711,524287,587563,1048573,1728511] [(⟨[16381,18541,131071,146891,499711,1728511],[],1298074280494944360580385073447757,111,2373247⟩,.jump 226559393790 [33548287,55312351,63963007,67108351,127926013,151887871,303775741,442498807,536866807,607551487,2046816223,2147483647,2406662143,2430205927,2430205951,4294148101,4860411901,16374529663,19253297143,38883294847,56629477381,68718952447,137412739231,155533180927] []),(⟨[211,16381,18541,131071,146891,499711],[],158456424740388264860600395657,98,2373247⟩,.jump 67108350 [2373247,4194271,4746493,9401023,9492991,33548287,33554167,63963007] []),(⟨[61,16381,18541,131071,146891,524287,1728511],[],83076761744626447151477772730968409,117,2373247⟩,.exit),(⟨[61,211,16381,18541,131071,146891,524287],[],10141212134673242084639212620709,104,2373247⟩,.jump 38883294846 [2373247,4194271,4746493,7995391,9401023,9492991,15990781,16777183,31975711,31981567,33548287,33554167,67108351,105439231,151887871,255850591,255852511,303775741,511611391,511701181,511705021,536866807,607551103,607551487,1023408223,1023410041,1073733343,1203330943,1687027711,1769996287,1950875281,2046820351,2147483647,2406662143,2430205927,2430205951,4092891007,4294148101,4860411901,7079929447,7562536243,8187218821,8187218911,8187265783,9626647543,13496195953,15607003231,16374560767,19253297143,26987500927,28314755071,31214004511,32748867967,32749121311,37060640767] []),(⟨[61,16381,18541,131071,587563,1728511],[],633825521920437474358531894151,100,2373247⟩,.tail 10),(⟨[61,211,16381,18541,131071,587563],[],77371324293112573243473851,87,2373247⟩,.tail 7)]
def sz10008 : Node := ⟨[61,211,12241,16381,18541,131071],[1],4835748918866526699639171,83,131072⟩
def pz10008 : Plan := .next [(146891,.exit),(374783,.jump 1728510 [391711,524287,783421,1048573,1566847] [(⟨[211,16381,18541,131071,374783,783421,1048573],[],664614050785851943467997285202843923,120,1728511⟩,.tail 10),(⟨[211,16381,18541,131071,374783,524287,783421],[],332307342306507947357986418367765937,119,1728511⟩,.jump 311066329086 [1728511,2373247,4194271,4746493,5996527,6267367,9492991,16777183,23986111,33548287,33554167,55312351,67108351,151887871,191888863,191888887,200555743,303775741,316316851,442498807,536866807,607551103,607551487,1073733343,1604445943,1769996287,2147483647,2430205927,2430205951,3070221823,4294148101,4860411901,6140444383,7079929447,10122139231,23341812121,24561774463,27795406411,28314755071,38883294847,42317261983,56629477381,68718952447,77766541183,80977114111,113278896487,128193362701,137412739231,137437872127,155531957221,155533180927,226557735583,226559393791,274825478461,311065768543] [(⟨[16381,131071,524287,5996527,9492991,55312351,200555743],[],182687704666965852727058899457325888378371696909,158,311066329087⟩,.tail 5)]),(⟨[211,16381,18541,131071,374783,391711,1048573],[],332307449567189098361918667720282193,119,1728511⟩,.tail 9),(⟨[211,16381,18541,131071,374783,391711,524287],[],166153883240587799621843450616279067,118,1728511⟩,.jump 9492990 [1728511,2373247,4194271,4746493,5996527] []),(⟨[211,16381,18541,131071,374783,783421],[],633827163951247975551532687951,100,1728511⟩,.jump 6267366 [1728511,2373247,4194271,4746493,5996527] [])]),(391711,.exit),(393143,.jump 7995390 [499711,524287,1048573,1566847,1728511,2373247,4194271,4746493] []),(499711,.next [(524287,.next [(648191,.jump 4746492 [1048573,1566847,2373247,2592763,4194271] []),(786431,.jump 4746492 [1048573,1566847,1728511,2373247,4194271] []),(1048573,.tail 3),(1566847,.tail 2),(1728511,.tail 1),(2373247,.tail 1),(3145721,.tail 1)]),(648191,.tail 1),(786431,.tail 1),(1566847,.tail 1),(1728511,.tail 1),(2373247,.tail 1)]),(524287,.next [(648191,.tail 3),(786431,.wide),(1048573,.tail 1),(1566847,.tail 1),(1728511,.tail 1),(2373247,.tail 1)]),(648191,.tail 1),(786431,.tail 1),(1566847,.tail 1),(1728511,.tail 1)]
def sz10009 : Node := ⟨[61,211,12241,16381,18541],[1],36894117835879231101,66,18542⟩
def pz10009 : Plan := .next [(81023,.jump 15607003230 [391711,499711,524287,783421,1048573,1566847,2373247,4746493,6267367,7995391,9492991,15990781,16777183,31975711,31981567,33548287,60964741,63963007,82967551,100278271,127926013,151887871,165935101,191154967,200555743,255852511,303775741,511611391,511703623,511705021,607551103,607551487,802224127,1023408223,1023410041,1604445943,1604452351,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647,2430205927,2430205951,3967210171,4092891007,4860411901,5309923231,6116958943,6417809407,8187265783,12233924701,15606973687,15606973951] []),(97927,.next [(374783,.tail 14),(393143,.tail 11),(499711,.next [(524287,.next [(648191,.tail 11),(786431,.tail 10),(1048573,.next [(1175123,.jump 33548286 [1728511,2373247,4700491,4746493,9492991] []),(1728511,.tail 4),(2373247,.tail 2),(6291437,.tail 1),(7119743,.tail 1)]),(1175123,.jump 16777182 [1728511,2373247,4700491,4746493,9492991] []),(1728511,.tail 3),(2373247,.tail 1),(3145721,.tail 1)]),(648191,.tail 1),(786431,.tail 2),(1175123,.tail 1),(1728511,.tail 1),(2373247,.tail 1)]),(524287,.tail 5),(648191,.tail 1),(786431,.tail 1),(1175123,.tail 1),(1728511,.tail 1)]),(102967,.next [(146891,.tail 3),(391711,.next [(393143,.jump 6267366 [524287,783421,1048573,2373247,4746493] []),(524287,.next [(617801,.tail 3),(783421,.next [(786431,.jump 200555742 [6267367,9492991,16777183,33548287,151887871] []),(1048573,.next [(2373247,.tail 6),(2471207,.jump 151887870 [6267367,9492991,9884827,19769653,33548287] []),(6267367,.tail 3),(6291437,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(2373247,.next [(2471207,.jump 33548286 [4746493,6267367,9884827,16777183,19769653] []),(3145721,.tail 3),(4746493,.tail 1),(6267367,.tail 1)]),(2471207,.tail 1),(3145721,.tail 1),(6267367,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(786431,.tail 7),(1048573,.tail 3),(2373247,.tail 2),(2471207,.tail 1),(3145721,.tail 1)]),(617801,.tail 2),(783421,.tail 2),(786431,.tail 1),(2373247,.tail 1),(2471207,.tail 1)]),(393143,.jump 9492990 [524287,1048573,1566847,2373247,4746493] []),(524287,.tail 4),(617801,.tail 1),(786431,.tail 1),(1566847,.tail 1)]),(131071,.exit),(146891,.jump 2373246 [499711,524287,587563,1048573,1728511] []),(374783,.tail 3),(391711,.next [(393143,.jump 2373246 [499711,524287,783421,1048573,1728511] []),(499711,.tail 4),(524287,.tail 2),(648191,.tail 1),(783421,.tail 1),(786431,.tail 1)]),(393143,.tail 3),(499711,.tail 3),(524287,.tail 1),(648191,.tail 1),(786431,.tail 1)]
def sz10010 : Node := ⟨[61,73,211,16381,24481,48767,131071,524287],[],324518589764151859191117708952669,109,1048573⟩
def pz10010 : Plan := .jump 19592200062 [12534271,14296903,16777183,31545343,31975711,31981567,33548287,38273023,41159347,47786911,67108351,105439231,114375223,120266623,153064063,190386367,191147647,200548351,255850591,511611391,511701181,536866807,761545471,802193407,872111143,1023408223,1224512503,1224734431,1317099103,1687027711,1769996287,2046820351,2147483647,3058362367,3645430783,3660007423,4092891007,4294148101,4669300021,4898049901,4898937727,6092363743,6116724247,6417498301,7320014263,8187218821,8187218911,8187265783,9338600041,9796099801,10536793087,12781635631,13496195953,18677235223,19101838831] [(⟨[211,48767,131071,12534271,31975711,4898937727],[],680564733842029418595094451048682833293,130,19592200063⟩,.jump 78241125613686 [9780140701711,16764481568767,28999619182591,39120562806847,57999238365181] []),(⟨[73,131071,524287,12534271,31975711,10536793087],[],5444517871330887489449728690802196985559,133,19592200063⟩,.tail 4),(⟨[211,16381,48767,131071,12534271,31981567,4898937727],[],11150372599331661403274514753451146124558201,144,19592200063⟩,.jump 1642891968510 [674354757631,906231185407,1099503239167,1348709515261,1636336500991] []),(⟨[211,16381,48767,131071,524287,31981567,7320014263],[],696898287505279318937676442876087816411393,140,19592200063⟩,.tail 3),(⟨[73,16381,131071,524287,12534271,31981567,10536793087],[],89202980804396071899300043995150303388838363,147,19592200063⟩,.tail 4),(⟨[211,131071,524287,12534271,761545471,9796099801],[],348449143744791980253725924382441220997339,139,19592200063⟩,.tail 4),(⟨[211,48767,131071,12534271,1023408223,2147483647,4898049901],[],46768052395681163405350302238933566423919321007689,166,19592200063⟩,.jump 1099503239166 [68718952447,102680748031,674354757631,906231185407,906238099033] []),(⟨[73,131071,12534271,33548287,2147483647,8187265783,10536793087],[],191561942610242047486232761777591416287184944720525969,178,19592200063⟩,.jump 1873923651582 [102680748031,313532612461,627065224921,1099503239167,1642891968511] []),(⟨[73,131071,12534271,33548287,1023408223,2147483647,10536793087],[],23945242829204949412324103085146802612664272651814889,175,19592200063⟩,.tail 3),(⟨[211,16381,131071,524287,12534271,38273023,190386367],[],5575186300176495631224586723944771100860089,143,19592200063⟩,.tail 4),(⟨[131071,524287,41159347,153064063,2147483647,6116724247],[],1461501637360001344542284344321025210090875687061,161,19592200063⟩,.tail 3),(⟨[48767,524287,12534271,67108351,105439231,153064063,2147483647],[],191561942626205169164322432974994815827355454889078783,178,19592200063⟩,.tail 3),(⟨[48767,131071,524287,114375223,1769996287,2147483647,4092891007],[],1532495540900038523355129472455861545507205981766217527,181,19592200063⟩,.tail 2),(⟨[73,211,48767,16777183,31975711,67108351,200548351,2147483647],[],2993155353336260918780046027628593034140320555347627,172,19592200063⟩,.tail 3),(⟨[73,211,16381,48767,16777183,31981567,67108351,200548351,2147483647],[],49039857309342120359936402303725480919026420414500374239,186,19592200063⟩,.tail 3),(⟨[48767,131071,16777183,47786911,1769996287,9796099801],[],22835963084422517285243357246299923722302420519,155,19592200063⟩,.tail 4),(⟨[131071,16777183,47786911,2147483647,9796099801,10536793087],[],5986310706829232730220023900071023806294420089786279,173,19592200063⟩,.jump 2507801549022 [21073586173,68718952447,78368798407,97867593727,1099503239167] []),(⟨[61,73,16777183,33548287,200548351,536866807,10536793087],[],730750818666649650661466302260315015270676062419,160,19592200063⟩,.tail 3),(⟨[61,16381,24481,131071,16777183,38273023,1317099103,2147483647],[],1496577676635527835741029952592822570732951592066903,171,19592200063⟩,.tail 3),(⟨[16777183,153064063,200548351,1317099103,8187218821],[],1427247692786698882849154540152292742382037189,151,19592200063⟩,.tail 2)]
def sz10011 : Node := ⟨[61,73,211,16381,24481,48767],[],4722412044639161058397,73,48768⟩
def pz10011 : Plan := .jump 1048572 [131071,149503,499711,524287,569983] [(⟨[73,211,16381,24481,48767,131071,499711],[],5070602489420967239231491544737,103,1048573⟩,.jump 1099503239166 [63963007,67108351,127926013,153064063,200548351,536866807,802193407,1224512503,1769996287,2046816223,2147483647,3645430783,3660007423,4294148101,6417498301,10536793087,12781635631,13496194687,16374529663,19101838831,19592200063,21073586173,28314755071,48266347903,53984778751,68718952447,74708793343,113278896487,137412739231,152814710647,205359945631,258417486463,274825478461,313475201023,313532612461,338525617753,466615140223,468480950143,627065224921,674354757631,906231185407,906238099033] []),(⟨[61,73,211,16381,24481,48767,131071,524287],[],324518589764151859191117708952669,109,1048573⟩,.exit),(⟨[211,16381,24481,48767,131071,569983],[],79228183444212430673117644057,97,1048573⟩,.tail 5),(⟨[61,73,211,16381,24481,48767,131071],[],618971269102899479085153187,90,1048573⟩,.jump 14296902 [1728511,3121087,4194271,7995391,12534271] []),(⟨[211,16381,24481,48767,149503,499711],[],79228238420596979088592440217,97,1048573⟩,.tail 8),(⟨[61,211,16381,24481,48767,149503,524287],[],5070607734562559621262435181429,103,1048573⟩,.jump 10536793086 [1048573,1728511,3121087,7995391,12534271,15990781,16777183,31975711,31981567,33548287,41159347,47786911,55312351,72957463,105439231,190386367,191147647,200548351,210878341,252361063,255852511,442498807,511611391,511703623,511705021,761545471,802193407,1023408223,1023410041,1167319423,1317099103,1687027711,1769996287,1950875281,2046820351,2147477503,2147483647,3058362367,4092891007,6092363743,6116724247,8187265783] [])]
def sz10012 : Node := ⟨[61,73,127,211,16381,24481],[1],36894600631728840471,66,24482⟩
def pz10012 : Plan := .next [(48767,.exit),(53593,.next [(106871,.jump 109758462 [524287,1048573,12534271,16777183,33548287] []),(131071,.next [(374783,.tail 3),(393143,.tail 2),(499711,.next [(786431,.jump 38273022 [4194271,12534271,14296903,33548287,33554167] []),(4194271,.tail 1),(4700351,.tail 1)]),(524287,.next [(569983,.next [(12534271,.tail 8),(16777183,.next [(20579711,.jump 802193406 [33548287,67108351,82318843,200548351,536866807] []),(33548287,.tail 2),(41159423,.tail 1),(67108351,.tail 1),(100663097,.tail 1),(109758463,.tail 1)]),(20579711,.tail 2),(33548287,.tail 2),(41159423,.tail 1),(67108351,.tail 1)]),(786431,.jump 67108350 [4194271,7995391,12534271,14296903,15990781,16777183,31975711,31981567,33548287,33554167,38273023,47786911] []),(1048573,.next [(1709951,.jump 2147477502 [4194271,6839803,12534271,33548287,33554167,67108351,109436863,109758463,200548351,536866807,802193407,1073733343] []),(4194271,.next [(4700351,.jump 33548286 [7995391,15990781,18801403,31975711,31981567] []),(6291437,.jump 31981566 [7995391,12534271,14296903,15990781,31975711] []),(7995391,.tail 4),(12534271,.tail 1),(14296903,.tail 1),(20579711,.tail 1),(23473733,.tail 1)]),(4700351,.tail 2),(6291437,.tail 3),(7995391,.tail 1),(12534271,.tail 1),(14296903,.tail 1)]),(1709951,.tail 2),(3145721,.tail 1),(4194271,.tail 1),(4700351,.tail 1),(7995391,.tail 1)]),(569983,.tail 3),(786431,.tail 1),(1709951,.tail 1),(4194271,.tail 1)]),(149503,.tail 9),(374783,.tail 2),(393143,.tail 4),(499711,.tail 3),(524287,.tail 3),(569983,.tail 1),(786431,.tail 1)]),(74167,.next [(81023,.jump 15990780 [499711,524287,1048573,7995391,12534271] []),(102967,.tail 5),(131071,.next [(374783,.tail 4),(393143,.jump 7995390 [499711,524287,1048573,1728511,4194271] []),(445001,.jump 4194270 [499711,524287,1048573,1728511,1780003] []),(499711,.tail 5),(524287,.tail 3),(648191,.tail 1),(786431,.tail 1),(890003,.tail 1),(1728511,.tail 1),(1780007,.tail 1)]),(374783,.tail 1),(393143,.tail 3),(445001,.tail 3),(499711,.tail 3),(524287,.tail 1),(648191,.tail 1),(786431,.tail 1),(890003,.tail 1)]),(81023,.tail 13),(102967,.next [(131071,.next [(149503,.next [(195071,.tail 2),(393143,.jump 33292032 [524287,1048573,4194271,12534271,16777183] []),(524287,.tail 3),(617801,.tail 1),(780287,.tail 1),(786431,.tail 1),(2471207,.tail 1)]),(195071,.tail 2),(393143,.tail 2),(524287,.tail 2),(617801,.tail 1),(780287,.tail 1),(786431,.tail 1)]),(149503,.tail 3),(195071,.tail 1),(393143,.tail 1),(524287,.tail 1),(617801,.tail 1),(780287,.tail 1)]),(106871,.tail 3),(131071,.tail 6),(149503,.tail 3),(160781,.tail 1),(195071,.tail 1),(374783,.tail 1),(393143,.tail 1),(499711,.tail 1),(524287,.tail 1),(569983,.tail 1)]
def sz10013 : Node := ⟨[73,211,12241,16381,31231,48767],[],1208948156234874651657007,81,48768⟩
def pz10013 : Plan := .jump 4898937726 [97927,131071,149503,391711,524287,783421,1048573,1566847,1728511,3121087,4194271,6267367,16777183,18238903,31545343,33548287,33554167,38273023,41159347,50138623,52717927,55312351,57189367,67108351,100278271,145911223,153064063,200555743,252361063,442498807,455678701,536866807,612366631,661209433,802224127,1009450423,1073733343,1224512503,1224734431,1317099103,1322419711,1396956031,1604445943,1604452351,1769996287,1830059743,2147477503,2147483647,2793912061,3016739161,3208880221,3645430783,4294148101,4898049901,4898908381] [(⟨[31231,48767,97927,131071,1728511,33548287,38273023,2147483647],[],23945242832130172107768811649041460624813267461488121,175,4898937727⟩,.tail 2),(⟨[211,31231,3121087,4194271,33548287,38273023,50138623,2147483647],[],3064991081796010154685242758651154615578973633630131469,182,4898937727⟩,.jump 1812461938686 [137437872127,194949336193,337177270783,906238099033,1033677805183] []),(⟨[211,31231,3121087,4194271,33548287,38273023,50138623],[],1427247693400484439025506003609234755480759027,151,4898937727⟩,.tail 2),(⟨[211,16381,31231,3121087,33554167,38273023,50138623,2147483647],[],11972621413328203496681551916675879118241082130433919,174,4898937727⟩,.tail 3)]
def sz10014 : Node := ⟨[73,127,211,12241,16381,31231],[1],9445101144739008802701,74,31232⟩
def pz10014 : Plan := .next [(48767,.exit),(53593,.next [(97927,.next [(131071,.next [(524287,.next [(3145721,.tail 7),(4194271,.next [(11992703,.jump 57189366 [16777183,33548287,33554167,38273023,50138623] []),(13679177,.jump 1073733342 [16777183,33548287,33554167,50138623,109758463] []),(16777183,.next [(18238903,.next [(20579711,.jump 1073733342 [33548287,33554167,50138623,82318843,145911223] []),(33548287,.tail 3),(33554167,.tail 2),(41159423,.tail 1),(50138623,.tail 1)]),(20579711,.jump 82318842 [33548287,33554167,38273023,50138623,57189367] []),(23473733,.tail 2),(33548287,.tail 4),(33554167,.tail 3),(38273023,.tail 1),(41159423,.tail 1),(50138623,.tail 1),(57189367,.tail 1)]),(18238903,.tail 3),(20579711,.wide),(23473733,.tail 1),(33548287,.tail 3),(33554167,.tail 1),(38273023,.tail 1),(41159423,.tail 1),(50138623,.tail 1),(57189367,.tail 1)]),(11992703,.tail 1),(13679177,.tail 1),(16777183,.tail 2),(18238903,.tail 1),(20579711,.tail 1),(23473733,.tail 1),(33548287,.tail 1)]),(749543,.tail 2),(786431,.tail 2),(1175123,.tail 2),(4194271,.tail 1)]),(149503,.next [(374771,.tail 1),(393143,.tail 1),(524287,.next [(749543,.jump 2147483646 [16777183,33548287,47970751,50138623,109758463] []),(786431,.tail 3),(1048573,.tail 2),(1175123,.tail 2),(3145721,.tail 1)]),(749543,.tail 1),(786431,.tail 1),(1175123,.tail 1)]),(374771,.tail 2),(393143,.tail 2),(524287,.tail 2),(749543,.tail 1),(786431,.tail 1),(1175123,.tail 1)]),(131071,.next [(146891,.jump 16777182 [524287,587563,1048573,4194271,9401023] []),(149503,.next [(374771,.tail 5),(391711,.next [(393143,.tail 2),(524287,.next [(749543,.jump 536866806 [16777183,33548287,47970751,67108351,109758463] []),(783421,.next [(4194271,.tail 4),(6267367,.next [(11992703,.tail 9),(16777183,.next [(20579711,.tail 3),(33548287,.tail 6),(37604201,.tail 3),(41159423,.jump 2147483646 [67108351,164637691,200555743,536866807,1604445943] []),(67108351,.tail 5),(100663097,.tail 3),(109758463,.tail 3),(114818303,.tail 1),(200555743,.tail 1),(229636607,.tail 1),(329275391,.tail 1),(383766527,.tail 1),(402650111,.tail 1)]),(20579711,.tail 6),(33548287,.tail 4),(37604201,.tail 2),(41159423,.tail 2),(67108351,.tail 1),(109758463,.tail 1),(114818303,.tail 1)]),(11992703,.jump 767532990 [16777183,33548287,67108351,109758463,536866807] []),(16777183,.tail 3),(20579711,.tail 1),(33548287,.tail 2),(37604207,.tail 1),(41159423,.tail 1),(67108351,.tail 1)]),(786431,.tail 6),(1048573,.tail 5),(3145721,.tail 2),(4194271,.tail 1),(11992703,.tail 1)]),(749543,.tail 4),(783421,.tail 4),(786431,.tail 1),(4194271,.tail 1)]),(393143,.jump 33554166 [524287,1048573,1566847,4194271,16777183] []),(524287,.tail 5),(749543,.tail 1),(786431,.tail 1),(1566847,.tail 1)]),(374771,.wide),(391711,.tail 5),(393143,.tail 2),(524287,.tail 2),(749543,.tail 1),(786431,.tail 1)]),(146891,.jump 16777182 [149503,524287,587563,1048573,9401023] []),(149503,.tail 5),(374771,.tail 2),(391711,.tail 2),(393143,.tail 1),(524287,.tail 1),(749543,.tail 1),(786431,.tail 1)]),(74167,.next [(81023,.tail 8),(97927,.next [(131071,.next [(374771,.tail 4),(393143,.tail 4),(445001,.jump 16777182 [524287,1048573,1728511,1780003,4194271] []),(524287,.tail 4),(648191,.tail 1),(749543,.tail 1),(786431,.tail 1),(890003,.tail 1),(1175123,.tail 1),(1728511,.tail 1),(1780007,.tail 1)]),(374771,.tail 2),(393143,.tail 2),(445001,.tail 2),(524287,.tail 2),(648191,.tail 1),(749543,.tail 1),(786431,.tail 1),(890003,.tail 1)]),(131071,.tail 5),(146891,.tail 1),(374771,.tail 1),(391711,.tail 2),(393143,.tail 1),(445001,.tail 1),(524287,.tail 1)]),(81023,.tail 11),(97927,.tail 6),(131071,.tail 5),(146891,.tail 2),(149503,.tail 2),(160781,.tail 1),(195071,.tail 1),(374771,.tail 1),(391711,.tail 1),(393143,.tail 1)]
def sz10015 : Node := ⟨[73,127,12241,16381,25741],[1],36894674398694398701,66,25742⟩
def pz10015 : Plan := .next [(48767,.tail 12),(51481,.next [(97927,.next [(524287,.next [(2471087,.jump 66572382 [16777183,33548287,38273023,50138623,57189367] []),(3145721,.jump 66572382 [6589567,33548287,38273023,50138623,57189367] []),(6589567,.tail 2),(12482321,.tail 1),(16777183,.tail 1),(19768703,.tail 1)]),(780287,.tail 1),(786431,.tail 1),(1175123,.tail 1),(2471087,.tail 1)]),(131071,.next [(391711,.next [(393143,.jump 58562361342 [802224127,2147483647,4261412863,8522760703,51342344191] []),(524287,.next [(2471087,.jump 67108350 [16777183,33292033,33548287,38273023,66572383] []),(3145721,.tail 10),(4194271,.tail 7),(6589567,.tail 2),(12482321,.tail 1),(16777183,.tail 1),(19768703,.tail 1)]),(780287,.tail 2),(783421,.tail 5),(786431,.tail 2),(2471087,.tail 1),(4194271,.tail 1),(6589567,.tail 1)]),(393143,.tail 7),(524287,.tail 12),(780287,.tail 1),(786431,.tail 2),(1566847,.tail 1),(2471087,.tail 1),(3109213,.tail 1)]),(146891,.tail 4),(149503,.next [(195071,.jump 105433086 [1566847,6589567,12484543,33548287,100278271] []),(391711,.next [(393143,.tail 1),(524287,.next [(780287,.tail 4),(783421,.next [(6267367,.next [(12482321,.tail 2),(16777183,.tail 6),(19768703,.jump 1604445942 [33548287,66572383,79074811,151895047,200555743] []),(33548287,.tail 2),(37604201,.tail 2),(49929287,.tail 1),(49938431,.tail 1),(66572383,.tail 1),(105433087,.tail 1),(114818303,.tail 1)]),(6589567,.tail 5),(12482321,.tail 2),(16777183,.tail 2),(19768703,.tail 1),(33548287,.tail 1),(37604207,.tail 1),(49929287,.tail 1),(49938431,.tail 1)]),(786431,.jump 151895046 [6589567,16777183,33548287,66572383,105433087] []),(1048573,.tail 3),(2471087,.tail 1),(3145721,.tail 1),(6589567,.tail 1)]),(780287,.tail 3),(783421,.tail 4),(786431,.tail 1),(2471087,.tail 1)]),(393143,.jump 16777182 [524287,1048573,1566847,3109213,6589567] []),(524287,.tail 4),(780287,.tail 1),(786431,.tail 1),(1566847,.tail 1),(2471087,.tail 1)]),(195071,.jump 6267366 [391711,524287,783421,1048573,1566847] []),(391711,.tail 5),(393143,.tail 2),(524287,.tail 2),(780287,.tail 1),(786431,.tail 1)]),(74167,.next [(97927,.tail 6),(131071,.next [(146891,.jump 16777182 [524287,587563,1048573,4194271,9401023] []),(391711,.next [(393143,.tail 4),(445001,.jump 6267366 [524287,783421,1048573,1780003,4194271] []),(524287,.tail 4),(783421,.tail 2),(786431,.tail 1),(890003,.tail 1),(1780007,.tail 1)]),(393143,.tail 2),(445001,.tail 3),(524287,.tail 2),(786431,.tail 1),(890003,.tail 1)]),(146891,.tail 2),(391711,.tail 2),(393143,.tail 1),(445001,.tail 1),(524287,.tail 1)]),(97927,.next [(131071,.next [(149503,.next [(195071,.jump 33548286 [524287,1048573,4194271,12484543,16777183] []),(393143,.tail 3),(524287,.tail 3),(780287,.tail 1),(786431,.tail 1),(1175123,.tail 1)]),(195071,.tail 2),(393143,.tail 2),(524287,.tail 2),(780287,.tail 1),(786431,.tail 1),(1175123,.tail 1)]),(149503,.tail 3),(195071,.tail 1),(393143,.tail 1),(524287,.tail 1)]),(131071,.tail 6),(146891,.tail 2),(149503,.tail 3),(195071,.tail 1),(391711,.tail 1),(393143,.tail 1)]
def sz10016 : Node := ⟨[61,73,127,211,12241,16381],[1],18448053851272118631,65,16382⟩
def pz10016 : Plan := .next [(18541,.exit),(24481,.exit),(25741,.exit),(26717,.tail 10),(28031,.jump 511701180 [31231,53593,97927,102967,131071,391711,499711,524287,783421,1048573,1566847,1728511,1793983,3109213,3810181,4194271,6267367,7995391,12561973,14239747,14351863,15990781,16777183,28703743,30481447,31975711,31981567,33292033,33548287,33554167,50138623,52717927,55312351,56958991,60962911,60964741,63463423,63963007,66572383,67108351,100278271,105439231,109758463,113917981,127926013,191154967,200555743,210878341,217801951,255850591,255852511,442498807,459259903,507707383,511611391] []),(31231,.exit),(48767,.jump 499710 [97927,102967,131071,149503,391711] []),(53593,.tail 5),(74167,.tail 4),(81023,.tail 4),(97927,.tail 5),(102967,.tail 3),(106871,.tail 2),(131071,.tail 3),(146891,.tail 1),(149503,.tail 1),(160781,.tail 1),(195071,.tail 1)]
def sz10017 : Node := ⟨[8191,12241,18541,51481,131071],[1],9671524649507295048546591,84,131072⟩
def pz10017 : Plan := .next [(146891,.jump 151887870 [262111,524221,524287,587563,1048447,1048573,2096893,2373247,4194271,4746493,6589567,9401023,9492991,16777183,33554167,67108351,105433087] []),(196583,.jump 2430205950 [391711,524287,783421,1048573,1566847,2373247,3145327,4194271,4746493,6267367,6589567,9492991,16777183,33554167,67108351,100278271,105433087,151887871,200555743,303775741,536866807,607551103,607551487,802224127,805203967,1073733343,1604445943,1604452351,1610407423,2147477503,2147483647,2430205927] []),(262111,.next [(391711,.next [(524221,.next [(524287,.next [(783421,.next [(2373247,.next [(3145721,.tail 3),(4194271,.tail 6),(4746493,.next [(16777183,.next [(19768703,.tail 2),(37604207,.jump 2406669246 [67108351,105433087,536866807,607551103,2147483647] []),(67108351,.tail 3),(100663097,.tail 2),(105433087,.tail 1),(150416831,.tail 1)]),(19768703,.tail 3),(37604207,.tail 2),(67108351,.tail 1),(105433087,.tail 1),(150416831,.tail 1)]),(6267367,.tail 8),(6589567,.tail 3),(16777183,.tail 2),(19768703,.tail 1),(37604207,.tail 1)]),(2471087,.tail 9),(3145721,.tail 9),(4194271,.next [(6267367,.next [(6589567,.tail 9),(7119743,.jump 113915880 [16777183,28478971,33554167,56957941,105433087] []),(9492991,.tail 4),(16777183,.tail 2),(19768703,.tail 1),(33554167,.tail 1),(37604201,.tail 1)]),(6589567,.next [(7119743,.jump 1073733342 [16777183,28478971,33554167,56957941,113915881] []),(9492991,.tail 4),(16777183,.tail 1),(33554167,.tail 1),(37604207,.tail 1)]),(7119743,.tail 2),(9492991,.tail 3),(16777183,.tail 1),(19768703,.tail 1),(33554167,.tail 1)]),(6267367,.tail 4),(6589567,.tail 2),(7119743,.tail 1),(9492991,.tail 1),(16777183,.tail 1),(19768703,.tail 1)]),(786431,.jump 105433086 [2373247,4194271,4746493,6589567,9492991,16777183,33554167,67108351] []),(1048573,.next [(2373247,.next [(2471087,.tail 3),(4194271,.next [(4746493,.next [(6291437,.jump 12884862972 [33554167,105433087,402651967,607551103,802224127,1073733343,2147483647,6442431487] []),(6589567,.tail 3),(19768703,.tail 2),(33554167,.tail 1)]),(6291437,.tail 3),(6589567,.tail 1),(19768703,.tail 1),(33554167,.tail 1)]),(4746493,.tail 3),(6291437,.tail 2),(6589567,.tail 1),(19768703,.tail 1)]),(2471087,.tail 3),(4194271,.tail 4),(6291437,.tail 2),(6589567,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(2373247,.tail 4),(2471087,.tail 1),(3145721,.tail 1),(4194271,.tail 1),(6589567,.tail 1),(7119743,.tail 1)]),(783421,.next [(786431,.jump 9492990 [2373247,4194271,4746493,6267367,6589567] []),(2373247,.tail 2),(2471087,.tail 1),(4194271,.tail 1)]),(786431,.tail 1),(2373247,.tail 1),(2471087,.tail 1)]),(524287,.next [(783421,.next [(786431,.tail 11),(1048573,.next [(2373247,.next [(2471087,.jump 200555742 [4194271,4746493,6267367,33554167,67108351] []),(4194271,.tail 5),(4746493,.tail 4),(6267367,.tail 2),(6291437,.tail 1),(6589567,.tail 1)]),(2471087,.tail 2),(4194271,.tail 3),(6267367,.tail 2),(6291437,.tail 1),(6589567,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(2373247,.tail 3),(2471087,.tail 1),(3145721,.tail 1),(4194271,.tail 1),(6267367,.tail 1),(6589567,.tail 1)]),(786431,.jump 9492990 [1048573,2373247,4194271,4746493,6589567] []),(1048573,.tail 3),(2373247,.tail 2),(2471087,.tail 1),(3145721,.tail 1),(4194271,.tail 1)]),(783421,.tail 2),(786431,.tail 1),(2373247,.tail 1),(2471087,.tail 1)]),(524221,.next [(524287,.next [(786431,.jump 6589566 [1048573,1566847,2373247,4194271,4746493] []),(1048573,.tail 4),(1566847,.tail 2),(2373247,.tail 1),(2471087,.tail 1),(3145721,.tail 1)]),(786431,.tail 1),(1566847,.tail 1),(2373247,.tail 1)]),(524287,.tail 4),(786431,.tail 1),(1566847,.tail 1)]),(391711,.next [(524287,.next [(783421,.next [(786431,.jump 4746492 [1048447,1048573,2096893,2373247,4194271] []),(1048447,.tail 3),(1048573,.tail 1),(2373247,.tail 1),(2471087,.tail 1)]),(786431,.tail 3),(1048447,.tail 1),(1048573,.tail 1)]),(783421,.tail 2),(786431,.tail 1),(1048447,.tail 1)]),(524287,.tail 3),(786431,.tail 1),(1048447,.tail 1)]
def sz10018 : Node := ⟨[8191,12241,18541,51481],[1],73788440230922897121,67,51482⟩
def pz10018 : Plan := .next [(97927,.next [(131071,.next [(524287,.next [(16777183,.next [(50138623,.next [(100663097,.tail 5),(105433087,.next [(607551487,.tail 6),(1610416127,.jump 155533180926 [2147483647,2430205951,4860411901,6441664507,68718952447] []),(1822431971,.tail 2),(2147205121,.tail 5),(2147483647,.tail 4),(2406653903,.tail 2),(2430205951,.tail 1)]),(151887871,.tail 6),(402650111,.tail 3),(607551487,.tail 2),(843361741,.tail 1)]),(67108351,.next [(100663097,.jump 2147483646 [151887871,303775741,536866807,607551487,843361741] []),(105433087,.tail 5),(151887871,.tail 5),(536866807,.tail 2),(607551487,.tail 1),(805300211,.tail 1),(843361741,.tail 1)]),(100663097,.tail 7),(105433087,.tail 4),(151887871,.tail 2),(402650111,.tail 1)]),(19768703,.tail 8),(50138623,.tail 3),(67108351,.tail 1),(105433087,.tail 1),(151887871,.tail 1)]),(786431,.tail 6),(1048447,.next [(1175123,.tail 4),(2096893,.next [(2373247,.tail 5),(2471087,.tail 4),(4194271,.next [(6589567,.tail 5),(7119743,.jump 113915880 [28478971,33554167,50138623,56957941,105433087] []),(9492991,.tail 3),(12581357,.tail 1),(19768703,.tail 1),(33554167,.tail 1)]),(6589567,.tail 3),(7119743,.tail 1),(9492991,.tail 2),(12581357,.tail 1),(19768703,.tail 1)]),(2373247,.tail 10),(2471087,.tail 3),(4194271,.tail 3),(6290681,.tail 2),(6589567,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(1175123,.jump 105433086 [2373247,4194271,4700491,4746493,6589567,9492991,33554167,67108351] []),(2373247,.tail 4),(2471087,.tail 1),(4194271,.tail 1),(6589567,.tail 1),(7119743,.tail 1)]),(196583,.jump 6589566 [524287,1048573,2373247,3145327,4746493] []),(262111,.next [(524221,.next [(524287,.next [(786431,.jump 303775740 [2373247,4746493,6589567,9492991,16777183,50138623,105433087,151887871] []),(1048573,.tail 5),(1175123,.jump 16777182 [2373247,4700491,4746493,6589567,9492991] []),(2373247,.tail 3),(2471087,.tail 1),(3145721,.tail 1),(6589567,.tail 1),(7119743,.tail 1)]),(786431,.tail 1),(1175123,.tail 1),(2373247,.tail 1),(2471087,.tail 1)]),(524287,.tail 5),(786431,.tail 1),(1175123,.tail 1),(2373247,.tail 1)]),(524287,.tail 4),(786431,.tail 1),(1048447,.tail 1),(1175123,.tail 1)]),(131071,.exit),(146891,.jump 1048572 [262111,524221,524287,587563,1048447] []),(196583,.tail 3),(262111,.tail 6),(391711,.tail 1),(524287,.tail 1)]
def sz10019 : Node := ⟨[8191,12241,18541,25741],[1],36894936772482785781,66,25742⟩
def pz10019 : Plan := .next [(51481,.exit),(97927,.tail 5),(131071,.tail 3),(146891,.tail 1),(196583,.tail 1),(262111,.tail 1)]
def sz10020 : Node := ⟨[61,211,8191,12241,18541],[1],18448185043262730111,65,18542⟩
def pz10020 : Plan := .next [(24481,.next [(31231,.next [(196583,.tail 3),(262111,.tail 7),(374771,.tail 10),(524287,.next [(648191,.jump 16777182 [1048447,1048573,2096893,2373247,2592763,4746493,9492991,12534271] []),(749543,.tail 9),(786431,.tail 10),(1048447,.next [(1048573,.next [(1728511,.next [(2096893,.next [(4700351,.tail 4),(6291437,.jump 303775740 [9492991,12534271,55312351,151887871,200548351] []),(7119743,.tail 4),(9492991,.tail 3),(11992703,.tail 2),(12534271,.tail 2),(12581357,.tail 1)]),(2373247,.tail 5),(4700351,.tail 1),(6290681,.tail 2),(6291437,.tail 2),(7119743,.tail 1),(9492991,.tail 1),(11992703,.tail 1),(12534271,.tail 1)]),(2096893,.tail 6),(2373247,.tail 3),(4700351,.tail 1),(6290681,.tail 1),(6291437,.tail 1),(7119743,.tail 1),(9492991,.tail 1),(11992703,.tail 1),(12534271,.tail 1)]),(1728511,.tail 6),(2096893,.tail 3),(2373247,.tail 2),(3145721,.tail 1),(4700351,.tail 1),(6290681,.tail 1),(7119743,.tail 1)]),(1048573,.tail 4),(1728511,.tail 3),(2373247,.tail 1),(3145721,.tail 1),(4700351,.tail 1)]),(648191,.wide),(749543,.jump 9492990 [1048447,1728511,2096893,2373247,4746493] []),(786431,.jump 9492990 [1048447,1728511,2096893,2373247,4746493] []),(1048447,.tail 2),(1728511,.tail 1),(2373247,.tail 1)]),(81023,.jump 1048446 [131071,262111,499711,524221,524287] []),(102967,.tail 6),(131071,.tail 3),(196583,.tail 1),(262111,.tail 1),(374783,.tail 1)]),(25741,.exit),(31231,.next [(81023,.jump 524286 [97927,131071,262111,391711,524221] []),(97927,.tail 4),(131071,.tail 2),(146891,.tail 1),(196583,.tail 1),(262111,.tail 1)]),(81023,.tail 3),(97927,.tail 3),(102967,.tail 2),(131071,.tail 1),(146891,.tail 1),(196583,.tail 1)]
def sz10021 : Node := ⟨[73,211,8191,12241,15493],[1],18447989306724460779,65,15494⟩
def pz10021 : Plan := .next [(16381,.next [(371831,.tail 6),(391711,.next [(393143,.tail 3),(524287,.next [(648191,.tail 7),(783421,.next [(1728511,.tail 7),(1983103,.tail 8),(3145721,.tail 8),(5914751,.tail 2),(5949311,.tail 3),(6267367,.tail 3),(9047911,.tail 1),(13571867,.tail 1),(16777183,.tail 1)]),(786431,.jump 229637850 [1728511,1983103,9047911,16777183,18095821,31545343,33548287,36191641,36191647,38273023,55312351,153064063] []),(1048573,.next [(1728511,.next [(5949311,.tail 1),(6291437,.jump 38273022 [9047911,18095821,33548287,36191641,36191647] []),(9047911,.tail 1),(13571867,.tail 1),(33548287,.tail 1),(36191647,.tail 1),(38273023,.tail 1)]),(1983103,.tail 2),(5914751,.tail 1),(5949311,.tail 1),(6291437,.tail 2),(9047911,.tail 1),(13571867,.tail 1)]),(1728511,.tail 3),(1983103,.tail 2),(3145721,.tail 1),(5914751,.tail 1),(5949311,.tail 1)]),(648191,.tail 10),(783421,.tail 8),(786431,.tail 3),(1728511,.tail 1),(1983103,.tail 1)]),(393143,.jump 31545342 [524287,1048573,1566847,1728511,1983103,9047911,16777183,18095821] []),(524287,.next [(648191,.jump 16777182 [1048573,1566847,1983103,2592763,9047911] []),(786431,.jump 16777182 [1048573,1566847,1728511,1983103,9047911] []),(1048573,.tail 4),(1566847,.tail 3),(1728511,.tail 1),(1983103,.tail 1),(3145721,.tail 1)]),(648191,.tail 1),(786431,.tail 2),(1566847,.tail 1),(1728511,.tail 1),(1983103,.tail 1)]),(24481,.next [(81023,.tail 14),(92957,.tail 12),(131071,.next [(149503,.next [(196583,.jump 4194270 [524287,1048573,1728511,1983103,3145327] []),(262111,.next [(371831,.jump 33554166 [524221,524287,1048573,1728511,4194271,12534271,16777183,23797183] []),(524221,.next [(524287,.next [(648191,.jump 16777182 [1048573,1983103,2592763,4194271,12534271] []),(786431,.jump 16777182 [1048573,1728511,1983103,4194271,12534271] []),(1048573,.tail 3),(1728511,.tail 2),(1983103,.tail 1),(3145721,.tail 1),(4194271,.tail 1)]),(648191,.tail 1),(786431,.tail 1),(1728511,.tail 1),(1983103,.tail 1)]),(524287,.tail 4),(648191,.tail 1),(786431,.tail 1),(1728511,.tail 1),(1983103,.tail 1)]),(371831,.wide),(524287,.next [(648191,.tail 1),(786431,.wide),(1048447,.tail 1),(1048573,.tail 1),(1728511,.tail 1)]),(648191,.tail 1),(786431,.tail 1),(1048447,.tail 1)]),(196583,.tail 2),(262111,.tail 4),(371831,.tail 1),(524287,.tail 1),(648191,.tail 1),(786431,.tail 1)]),(149503,.tail 5),(196583,.tail 1),(262111,.tail 2),(371831,.tail 1),(524287,.tail 1)]),(28031,.jump 524286 [97927,131071,262111,391711,524221] []),(81023,.jump 524220 [97927,131071,149503,262111,391711] []),(92957,.jump 524220 [97927,131071,149503,262111,391711] []),(97927,.tail 4),(131071,.tail 2),(146891,.tail 1),(149503,.tail 1),(196583,.tail 1)]
def sz10022 : Node := ⟨[61,73,127,211,8191,12241],[1],9224590018666132941,64,12242⟩
def pz10022 : Plan := .next [(15493,.exit),(16381,.exit),(18541,.exit),(24481,.next [(25741,.next [(28031,.tail 10),(48767,.jump 5300586720 [51481,131071,149503,262111,524221,524287,1048447,1048573,2096893,3121087,4194271,6589567,12534271,14296903,16777183,33554167,38273023,67108351,105433087,114375223,200548351,210870271,455678701,536866807,612366631,802193407,843361741,1073733343,1224734431,1396956031,2147205121,2147477503,2147483647,2449165183,2793912061,3645430783,3660007423,4898342047,4898908381,4898937727] [(⟨[24481,131071,2096893,3121087,6589567,38273023,2147477503],[],2923003275796494165968869313929902948087416802851,162,5300586721⟩,.tail 2),(⟨[24481,131071,1048573,2096893,3121087,6589567,38273023,2147483647],[],3064991082921588749975062348973705718859032043390725527,182,5300586721⟩,.tail 2)]),(51481,.tail 14),(74167,.tail 3),(131071,.tail 3),(149503,.tail 2),(195071,.tail 1),(196583,.tail 1),(262111,.tail 1)]),(26717,.jump 524286 [53593,106867,131071,262111,524221] []),(28031,.tail 8),(31231,.next [(48767,.jump 1048446 [131071,149503,262111,524221,524287] []),(53593,.tail 6),(74167,.tail 4),(81023,.tail 4),(131071,.tail 3),(149503,.tail 2),(160781,.tail 1),(195071,.tail 1),(196583,.tail 1),(262111,.tail 1)]),(48767,.tail 3),(53593,.tail 2),(74167,.tail 3),(81023,.tail 2),(102967,.tail 2),(106871,.tail 1),(131071,.tail 2),(149503,.tail 1),(160781,.tail 1),(195071,.tail 1),(196583,.tail 1)]),(25741,.next [(28031,.jump 524220 [51481,97927,131071,262111,391711] []),(48767,.jump 391710 [51481,97927,131071,149503,262111] []),(51481,.tail 5),(74167,.tail 2),(97927,.tail 2),(131071,.tail 1),(146891,.tail 1),(149503,.tail 1)]),(26717,.jump 391710 [53593,97927,106867,131071,262111] []),(28031,.jump 262110 [31231,53593,97927,102967,131071] []),(31231,.tail 5),(48767,.tail 3),(53593,.tail 3),(74167,.tail 3),(81023,.tail 1),(97927,.tail 2),(102967,.tail 1),(106871,.tail 1),(131071,.tail 1)]
def sz10023 : Node := ⟨[127,9343,97927,499711,1048573,2096893,33554167,55312351],[1],182687708337649392379615633261635614389641855291,158,55312352⟩
def pz10023 : Plan := .next [(63963007,.next [(306151423,.next [(1073733343,.tail 4),(2046816223,.tail 7),(2147477503,.tail 5),(2147483647,.tail 3),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 2),(8522758417,.tail 1),(12883310591,.tail 1)]),(383778041,.jump 29277822750 [1073733343,1829863921,2147477503,2147483647,4261412863,8522758417,9720307711,14638911367] []),(442498807,.next [(532610821,.next [(6391329851,.tail 2),(6442432511,.jump 7495122624510 [17043546271,25769730043,29277822751,205367803903,4363147845631] []),(10619971367,.tail 3),(10979183531,.tail 2),(17043546271,.tail 3),(21958367063,.tail 1),(24561794687,.tail 2),(25769730047,.tail 2),(29277822751,.tail 1),(42479885471,.tail 1),(51539607551,.tail 1)]),(596962991,.tail 2),(799014911,.tail 4),(805300007,.tail 7),(1073733343,.next [(1829863921,.tail 6),(2046816223,.next [(2147477503,.tail 6),(2147483647,.next [(3195664931,.tail 4),(3196050503,.tail 2),(3220827647,.tail 6),(4261412863,.next [(12280897337,.jump 402420443938782 [7495122624511,8796067856383,12575638873087,35184094183423,160511517711367] []),(12883310591,.tail 3),(21958367063,.tail 1),(25769730047,.tail 4),(29277822751,.tail 2),(42479885471,.tail 1),(51539200463,.tail 1),(51539607551,.tail 1),(205367803903,.tail 1),(206158430111,.tail 1)]),(6391329863,.tail 2),(6392101007,.tail 3),(6442432511,.jump 232392718092 [9720307711,25769730043,29277822751,155524923391,205367803903] []),(9720307711,.tail 2),(10619971367,.tail 2),(10979183531,.tail 1),(12280897337,.tail 2),(12883310591,.tail 2),(21958367063,.tail 1),(25769730047,.tail 2),(29277822751,.tail 2),(38205631487,.tail 1),(42479885471,.tail 1),(51136954367,.tail 1),(51539200463,.tail 1),(51539607551,.tail 1)]),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 3),(4261412863,.tail 3),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 2),(9720307711,.tail 2),(10619971367,.tail 1),(10979183531,.tail 1),(12280897337,.tail 1),(12883310591,.tail 1),(21958367063,.tail 1),(25769730047,.tail 1)]),(2147477503,.tail 5),(2147483647,.tail 4),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1),(9720307711,.tail 1),(10619971367,.tail 1),(10979183531,.tail 1),(12883310591,.tail 1)]),(1829863921,.next [(2046816223,.next [(2147477503,.next [(2147483647,.tail 5),(3195664931,.tail 1),(3220827647,.jump 4191879624702 [4261412863,8522758417,14638911367,51533242351,103066484701] []),(4261412863,.tail 3),(6391329863,.tail 1),(8522758417,.tail 2),(10619971367,.tail 1),(12280897337,.tail 1),(12883310591,.tail 1),(14638911367,.tail 1)]),(2147483647,.next [(3195664931,.tail 2),(3196050503,.tail 2),(3220827647,.jump 272729643006 [4261412863,8522758417,14638911367,51533242351,103066484701] []),(4261412863,.tail 4),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 3),(8522758417,.tail 2),(10619971367,.tail 1),(12280897337,.tail 1),(12883310591,.tail 1),(14638911367,.tail 1),(25769730047,.tail 1)]),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 2),(8522758417,.tail 1),(10619971367,.tail 1),(12280897337,.tail 1),(12883310591,.tail 1),(14638911367,.tail 1)]),(2147477503,.next [(2147483647,.next [(3195664931,.tail 1),(3220827647,.jump 7436566974942 [4261412863,8522758417,14638911367,51533242351,103066484701] []),(4261412863,.tail 3),(6391329863,.tail 1),(8522758417,.tail 2),(10619971367,.tail 1),(12883310591,.tail 1),(14638911367,.tail 1),(24561794687,.tail 1)]),(3195664931,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(8522758417,.tail 1),(10619971367,.tail 1),(12883310591,.tail 1),(14638911367,.tail 1)]),(2147483647,.tail 3),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 1),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1),(8522758417,.tail 1),(10619971367,.tail 1)]),(2046816223,.tail 6),(2147477503,.tail 4),(2147483647,.tail 3),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 1),(4261412863,.tail 1),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1),(8522758417,.tail 1),(9720307711,.tail 1)]),(532610821,.next [(805300007,.jump 17043546270 [1829863921,2046816223,2147477503,2147483647,14638911367] []),(1073733343,.tail 8),(1829863921,.tail 6),(2046816223,.tail 4),(2147477503,.tail 2),(2147483647,.tail 1),(6391329851,.tail 1),(6442432511,.tail 1)]),(596962991,.jump 611290102782 [1073733343,2046816223,2147477503,2147483647,313498161247] []),(799014911,.jump 14638911366 [1073733343,1829863921,2046816223,2147477503,2147483647] []),(805300007,.jump 9720307710 [1829863921,2046816223,2147477503,2147483647,4261412863] []),(1073733343,.tail 7),(1829863921,.tail 5),(2046816223,.tail 4),(2147477503,.tail 3),(2147483647,.tail 2),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 1),(4261412863,.tail 1)]),(201325001,.jump 2147477502 [306151423,442498807,532610821,805300003,1829863921] []),(306151423,.tail 3),(442498807,.tail 2),(532610821,.tail 1),(596962991,.tail 1),(799014911,.tail 1),(805300007,.tail 1),(1073733343,.tail 1)]
def sz10024 : Node := ⟨[127,9343,97927,499711,1048573,1728511,2096893,33554167],[1],5708990988765216088382896577017726790608741851,153,33554168⟩
def pz10024 : Plan := .next [(49938431,.tail 8),(50138623,.next [(55312351,.tail 4),(63963007,.next [(532610821,.tail 5),(799014911,.tail 3),(805300007,.jump 155524923390 [2046816223,2147477503,2147483647,4261412863,9720307711] []),(1073733343,.next [(1327496447,.jump 84959772606 [2046816223,2147477503,2147483647,4261412863,9720307711] []),(2046816223,.next [(2147477503,.next [(2147483647,.next [(4261412863,.next [(206158430111,.jump 70368542818302 [226559393791,906237575167,2507682726271,4191879624703,35184094183423] []),(226559393791,.tail 3),(339839090687,.tail 1),(824633720831,.tail 1),(906237575167,.tail 1),(940497174527,.tail 1)]),(6391329863,.tail 1),(9720307711,.tail 2),(12280897337,.tail 1),(12883310591,.tail 1),(21074006111,.tail 1),(51136954367,.tail 1),(51539200463,.tail 1),(51539607551,.tail 1),(77012924927,.tail 1)]),(2406653903,.tail 2),(3195664931,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(9720307711,.tail 2),(12280897337,.tail 1),(12883310591,.tail 1),(21074006111,.tail 1)]),(2147483647,.tail 3),(2406653903,.tail 2),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 2),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 2),(9720307711,.tail 1),(12280897337,.tail 1),(12883310591,.tail 1)]),(2147477503,.tail 4),(2147483647,.tail 3),(2406653903,.tail 2),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 2),(4261412863,.tail 1),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1),(9720307711,.tail 1),(12883310591,.tail 1)]),(1327496447,.jump 203763363870 [2046816223,2147477503,2147483647,4261412863,8522758417,9720307711,84959772607,155524923391] []),(2046816223,.tail 5),(2147477503,.tail 4),(2147483647,.tail 3),(2406653903,.tail 1),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 1),(4261412863,.tail 1),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1)]),(201325001,.jump 4261412862 [306151423,532610821,805300003,2147477503,2147483647] []),(306151423,.tail 2),(532610821,.tail 1),(799014911,.tail 1),(805300007,.tail 1),(1073733343,.tail 1)]),(55312351,.exit),(63963007,.next [(127926013,.next [(201325001,.jump 2147483646 [306151423,532610821,805300003,1829863921,2147477503] []),(306151423,.tail 3),(532610821,.tail 1),(596962991,.tail 1),(799014911,.tail 1),(805300007,.tail 1),(1073733343,.tail 1),(1327496447,.tail 1)]),(201325001,.tail 3),(306151423,.tail 3),(383778041,.tail 2),(532610821,.tail 1),(596962991,.tail 1),(799014911,.tail 1),(805300007,.tail 1)]),(201325001,.tail 1),(306151423,.tail 1),(532610821,.tail 1)]
def sz10025 : Node := ⟨[127,9343,97927,499711,1048573,1728511,2096893,4194271],[1],713623894863468720538877332552607190748419363,150,4194272⟩
def pz10025 : Plan := .next [(33554167,.exit),(49938431,.jump 29277822750 [50138623,55312351,63963007,127926013,306151423,442498807,1829863921,2046816223,2147477503,2147483647,14638911367,16374529663] []),(50138623,.next [(55312351,.next [(63963007,.next [(127926013,.next [(306151423,.next [(442498807,.tail 7),(532610821,.next [(1610600063,.jump 8796067856382 [2147477503,2147483647,16374529663,17043546271,4363147845631] []),(2147477503,.tail 4),(2147483647,.tail 3),(2406653903,.tail 1),(3221200127,.tail 1),(6140448623,.tail 1),(6391329851,.tail 1),(6442432511,.tail 1)]),(799014911,.tail 3),(1610600063,.tail 4),(2147477503,.tail 3),(2147483647,.tail 2),(2406653903,.tail 1),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 1),(3221200127,.tail 1),(4261412863,.tail 1),(6140448623,.tail 1),(6391329863,.tail 1),(6392101007,.tail 1),(6442432511,.tail 1)]),(442498807,.tail 5),(532610821,.tail 4),(799014911,.tail 2),(1610600063,.tail 2),(2147477503,.tail 2),(2147483647,.tail 1),(2406653903,.tail 1),(3195664931,.tail 1),(3196050503,.tail 1),(3220827647,.tail 1),(3221200127,.tail 1)]),(306151423,.next [(383778041,.jump 17043546270 [442498807,532610821,2147477503,2147483647,4261412863] []),(442498807,.tail 3),(532610821,.tail 1),(799014911,.tail 1),(1610600063,.tail 1)]),(383778041,.tail 3),(442498807,.tail 2),(532610821,.tail 1),(799014911,.tail 1)]),(306151423,.tail 2),(442498807,.tail 1),(532610821,.tail 1)]),(63963007,.tail 4),(306151423,.tail 1)]),(55312351,.tail 6),(63963007,.tail 2),(306151423,.tail 1)]
def sz10026 : Node := ⟨[127,9343,97927,131071,499711,1048573,1728511,2096893],[1],22300752031437574889593731748616810191469763,145,2096894⟩
def pz10026 : Plan := .next [(3587711,.jump 2046816222 [50138623,55312351,63963007,67108351,127926013,442498807,532610821,536866807] []),(4194271,.exit),(6291437,.jump 127926012 [33292033,50138623,55312351,63963007,67108351] []),(12581357,.tail 2),(33292033,.tail 1),(49938431,.tail 1),(50138623,.tail 1),(55312351,.tail 1),(63963007,.tail 1),(67108351,.tail 1)]
def sz10027 : Node := ⟨[127,9343,97927,131071,499711,1048447,1048573,1728511],[1],11150381333289123994533759839267930597706177,144,1728512⟩
def pz10027 : Plan := .next [(2096893,.exit),(3587711,.tail 3),(4194271,.tail 2),(6290681,.tail 1),(6291437,.tail 1)]
def sz10028 : Node := ⟨[127,211,9343,97927,131071,499711,1048447,1048573],[1],1361131321307185874343075239952498628077,131,1048574⟩
def pz10028 : Plan := .next [(1175123,.jump 63963006 [2096893,4194271,4700491,33292033,33554167] [(⟨[211,9343,499711,1048573,1175123,2096893,33292033],[],21778071568287209356958319115622292406321,135,63963007⟩,.jump 53984778750 [306151423,1769996287,2147477503,2147483647,3967215247,13496194687,15868860991,19253215231] []),(⟨[127,211,9343,131071,499711,1048573,1175123,2096893],[],10889036111219929039433766279460123236529,134,63963007⟩,.jump 253901775870 [63963007,67108351,127926013,306151423,532610821,536866807,1769996287,2002914967,2046816223,2147477503,2147483647,3967215247,4261412863,8522760703,9720307711,13496194687,15868860991,16374529663,17043546271,19253215231,53984778751,68718952447,113278896487,155524923391] []),(⟨[127,211,9343,499711,1048447,1048573,4700491,33554167],[],5575186466249401148183400109716280879598219,143,63963007⟩,.jump 4133760215460 [63963007,127926013,306151423,442444633,601662847,1073733343,1769996287,2002914967,2046816223,2147477503,2147483647,4260888607,4261412863,8522758417,8588877823,9626605567,9720307711,13496194687,16374529663,31737715231,53984778751,137422045183,155524923391,226557735583,251918114653,253901721847,272696870911,272729643007,313498161247,453117753343,616102756351,906238099033,1099376361463,1244199383071,1727512920031,1812461884663,2031213774847,2034961606471,2198746432261,2488092641533,3455025840127,3624942025063] [])]),(1728511,.exit),(2096893,.tail 3),(3587711,.tail 2),(4194271,.tail 2),(6290681,.tail 1),(6291437,.tail 1),(11828237,.tail 1)]
def sz10029 : Node := ⟨[127,211,9343,97927,131071,499711,524287,1048447],[1],680566309693441048455098394035489802063,130,1048448⟩
def pz10029 : Plan := .next [(1048573,.exit),(1175123,.jump 63963006 [1728511,2096893,4194271,4700491,16777183,33292033,33554167,55312351] []),(1728511,.tail 4),(2096893,.tail 3),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1),(6290681,.tail 1)]
def sz10030 : Node := ⟨[127,211,8191,9343,97927,131071,499711,524287],[1],5316929365718034033094387170304933839,123,524288⟩
def pz10030 : Plan := .next [(648191,.jump 24224194050 [1048447,1048573,2096893,2592763,4194271,16777183,20742103,33292033,33554167,50138623,63963007,67108351,127926013,306151423,532610821,536866807,612228103,1073733343,1829863921,2046816223,2147205121,2147477503,2147483647,4260888607,4261412863,8522758417,8522760703,8588877823,9720307711,14638911367,16374529663,17043546271] []),(780287,.jump 612228102 [1048447,1048573,1728511,2096893,4194271,16777183,33554167,50138623,55312351,63963007,67108351,127926013,199753471,306151423,442444633,442498807,536866807] []),(786431,.jump 536866806 [1048447,1048573,1728511,2096893,4194271,16777183,33292033,33554167,50138623,55312351,63963007,67108351,127926013,306151423,442444633,442498807,532610821] []),(896927,.jump 470247931902 [1048447,1048573,1728511,2096893,3587707,4194271,16777183,33292033,33554167,50138623,55312351,63963007,67108351,114806623,127926013,442444633,442498807,532610821,536866807,1073733343,1769996287,2046816223,2147205121,2147477503,2147483647,4260888607,4261412863,7079929447,8522758417,8522760703,8588877823,13496194687,16374529663,17043546271,23341812121,53984778751,68718952447,113278896487,136348565503,137422045183,137437872127,203763363871,205367803903,226557735583,226559393791,235123963903,272695050493,272696870911,272729643007,274810540063,274842255487,373468993951,407526735871,453117753343,466574115871] [(⟨[16777183,114806623,442498807,2046816223,8588877823,137437872127,407526735871],[],215679573337314773064020856640201043604551686812101494996873987146263,228,470247931903⟩,.tail 2)]),(1048447,.exit),(1048573,.tail 5),(1175123,.tail 3),(1728511,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]
def sz10031 : Node := ⟨[127,211,8191,9343,97927,131071,499711],[1],10141257299376169985321755394097,104,499712⟩
def pz10031 : Plan := .next [(524287,.exit),(648191,.wide),(780287,.wide),(786431,.wide),(896927,.jump 33292032 [1048447,1728511,2096893,3587707,4194271] []),(1048447,.tail 4),(1175123,.tail 1),(1728511,.tail 1),(3587711,.tail 1)]
def sz10032 : Node := ⟨[61,127,211,9343,97927,131071,262111,524287],[1],20769217659117163036155439377678669,115,524288⟩
def pz10032 : Plan := .next [(743711,.jump 1769773470 [16777183,50138623,67108351,306151423,536866807] []),(780287,.jump 523985940990 [7995391,15990781,16777183,31981567,50138623,67108351,105439231,199753471,255850591,255852511,306151423,511701181,511705021,536866807,658562227,1023408223,1023410041,1687027711,1769773471,1769996287,1829863921,1950875281,2046820351,2147483647,3046240447,8187218821,8187218911,8187265783,10536995647,13496195953,14638911367,15607003231,16374560767,29277822751,31214004511,32749121311,44495355481,51454344727,53984474911,68718952447,88990710961,113278896487,130996485247,160689183631,204547555327,205367803903,215937898381,261992970493,261992970751,274842779713,431875799287,431879094271,453062008831,466574172223,499424101471] []),(786431,.tail 9),(896927,.jump 8187218820 [3587707,4194271,7995391,15990781,16777183,31981567,33292033,33554167,50138623,63463423,67108351,105439231,114806623,255850591,255852511,507707383,511701181,511705021,536866807,1023408223,1023410041,1073733343,1687027711,1769773471,1769996287,1950875281,2046820351,2147483647,4061658373,4261412863,6069123751,7079929447] []),(1048573,.next [(3587711,.tail 6),(4194271,.next [(6291437,.jump 306151422 [31981567,33554167,50138623,63463423,105439231] []),(7995391,.next [(11828237,.jump 2147483646 [33554167,50138623,189251791,255852511,511705021,1023410041,1073733343,2147477503] []),(15990781,.next [(33554167,.next [(49938431,.jump 14638911366 [50138623,306151423,1073733343,1769773471,1769996287,1829863921,2147477503,2147483647] []),(50138623,.tail 3),(94625903,.tail 1),(100650623,.tail 1),(191889371,.tail 1),(201325001,.tail 1),(306151423,.tail 1),(383778743,.tail 1)]),(49938431,.tail 2),(50138623,.tail 2),(94625903,.tail 1),(100650623,.tail 1),(191889371,.tail 1)]),(33554167,.tail 3),(49938431,.tail 2),(50138623,.tail 2),(94625903,.tail 1),(95944691,.tail 1),(100650623,.tail 1)]),(11828237,.jump 507707382 [31981567,33554167,50138623,63463423,189251791] []),(31981567,.tail 3),(33554167,.tail 2),(49938431,.tail 1),(50138623,.tail 1),(63463423,.tail 1)]),(6291437,.jump 63463422 [7995391,15990781,31981567,33292033,50138623] []),(7995391,.tail 4),(11828237,.tail 1),(31981567,.tail 1),(33292033,.tail 1)]),(1175123,.tail 9),(1728511,.next [(3145721,.jump 63463422 [4194271,7995391,15990781,31981567,33292033,33554167,50138623,55312351] []),(3587711,.jump 55312350 [4194271,7995391,15990781,16777183,31981567,33292033,33554167,50138623] []),(4194271,.tail 4),(7995391,.tail 1),(16777183,.tail 1)]),(3145721,.tail 2),(3587711,.tail 2),(4194271,.tail 2),(7995391,.tail 1),(11828237,.tail 1)]
def sz10033 : Node := ⟨[61,127,211,9343,97927,131071,262111],[1],39614214464820152008643051187,96,262112⟩
def pz10033 : Plan := .next [(374783,.tail 10),(499711,.next [(780287,.jump 306151422 [50138623,63963007,67108351,127926013,199753471] []),(786431,.jump 306151422 [33292033,50138623,63963007,67108351,127926013] []),(896927,.tail 2),(1175123,.tail 12),(1728511,.tail 3),(3587711,.tail 2),(4194271,.tail 1),(11828237,.tail 1)]),(524221,.next [(743711,.tail 2),(780287,.tail 11),(786431,.tail 9),(896927,.tail 9),(1175123,.jump 55312350 [1728511,4194271,4700491,7995391,15990781,31981567,33292033,33554167] [(⟨[61,127,9343,131071,524221,1175123,1728511],[],2596148495551525110694293112145131,112,55312351⟩,.tail 9)]),(1728511,.next [(3587711,.jump 33554166 [4194271,7995391,15990781,31981567,33292033] []),(4194271,.tail 2),(7995391,.tail 1)]),(3587711,.tail 2),(4194271,.tail 1),(7995391,.tail 1),(11828237,.tail 1)]),(524287,.exit),(648191,.tail 3),(743711,.tail 2),(780287,.tail 3),(786431,.tail 3),(896927,.jump 31981566 [1728511,3587707,4194271,7995391,15990781] []),(1175123,.tail 3),(1728511,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]
def sz10034 : Node := ⟨[61,211,8191,9343,97927,131071,195071],[],633826600391525725321249902577,100,195072⟩
def pz10034 : Plan := .jump 13496194686 [499711,524287,1048447,1048573,1728511,2096893,4194271,7995391,12484543,15990781,16777183,31981567,33554167,50138623,55312351,60964741,63963007,67108351,105439231,127926013,210852721,210878341,255850591,255852511,306151423,442444633,442498807,511701181,511703623,511705021,536866807,612228103,1023408223,1023410041,1073733343,1687027711,1769996287,1829863921,1950871711,1950875281,2046816223,2046820351,2147205121,2147477503,2147483647,3373643551,4093140991,6092456983,7079929447,7290193411,8187218821,8187218911,8187265783,8588877823,10043035363] [(⟨[97927,195071,524287,7995391,536866807,612228103,1769996287],[],11972621414081997923458613955952172567968428264790471,174,13496194687⟩,.tail 3),(⟨[211,8191,9343,97927,12484543,16777183,255850591,2147483647],[],46768052396715820220887428334010593260064010613701,166,13496194687⟩,.tail 2)]
def sz10035 : Node := ⟨[61,127,211,8191,9343,97927,131071],[1],1237948925002544208761918547,91,131072⟩
def pz10035 : Plan := .next [(160781,.tail 10),(195071,.exit),(196583,.tail 10),(262111,.exit),(374783,.jump 17043546270 [524287,1048447,1048573,1728511,2096893,4194271,5996527,16777183,23986111,33292033,33554167,50138623,55312351,67108351,191888863,191888887,306151423,316316851,442444633,442498807,532610821,536866807,612228103,1073733343,1769996287,1829863921,2002914967,2147205121,2147477503,2147483647,3070221823,4260888607,4261412863,6092471431,6140444383,7079929447,8522758417,8522760703,8588877823,9720307711,10122139231,14638911367] []),(499711,.exit),(524287,.next [(648191,.jump 7995390 [1048447,1048573,2096893,2592763,4194271] []),(743711,.jump 16777182 [1048447,1048573,1728511,2096893,4194271] []),(780287,.jump 7995390 [1048447,1048573,1728511,2096893,4194271] []),(786431,.jump 7995390 [1048447,1048573,1728511,2096893,4194271] []),(896927,.jump 4194270 [1048447,1048573,1728511,2096893,3587707] []),(1048447,.next [(1048573,.next [(1175123,.jump 15990780 [1728511,2096893,4194271,4700491,7995391] []),(1728511,.tail 3),(2096893,.tail 2),(3587711,.tail 1),(4194271,.tail 1),(6290681,.tail 1),(6291437,.tail 1)]),(1175123,.tail 3),(1728511,.tail 3),(2096893,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(1048573,.tail 3),(1175123,.tail 1),(1728511,.tail 1),(3145721,.tail 1),(3587711,.tail 1)]),(648191,.tail 2),(743711,.tail 2),(780287,.tail 2),(786431,.tail 3),(896927,.tail 2),(1048447,.tail 2),(1175123,.tail 1),(1728511,.tail 1)]
def sz10036 : Node := ⟨[61,127,211,8191,9343,97927],[1],9444872817042245872557,74,97928⟩
def pz10036 : Plan := .next [(102967,.next [(196583,.tail 3),(262111,.tail 3),(524287,.next [(617801,.tail 5),(780287,.tail 3),(786431,.tail 4),(896927,.jump 50138622 [1048447,1048573,2096893,3587707,16777183] []),(1048447,.tail 5),(1048573,.tail 2),(1175123,.tail 1),(2471207,.tail 1),(3145721,.tail 1),(3587711,.tail 1)]),(617801,.tail 2),(780287,.tail 2),(786431,.tail 2),(896927,.tail 2),(1048447,.tail 2),(1175123,.tail 1),(2471207,.tail 1)]),(131071,.exit),(160781,.tail 9),(195071,.tail 11),(196583,.tail 4),(262111,.next [(374783,.jump 16777182 [524221,524287,1048573,1728511,5996527] []),(499711,.tail 6),(524221,.tail 4),(524287,.tail 2),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175123,.tail 1)]),(374783,.tail 2),(499711,.tail 4),(524287,.tail 2),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1),(1175123,.tail 1)]
def sz10037 : Node := ⟨[61,211,8191,9343,12241,131071,195071],[],79229134103900521854620483191,97,195072⟩
def pz10037 : Plan := .jump 1566846 [262111,391711,499711,524221,524287,783421,1048447,1048573] [(⟨[211,9343,131071,195071,391711,499711,524221,524287],[],696898342470617483309941929959477204638567,140,1566847⟩,.jump 16374529662 [16777183,63963007,67108351,127926013,306151423,536866807,802224127,1769996287,2046816223,2147483647,7290193411,13496194687] []),(⟨[211,9343,131071,195071,499711,524221,783421],[],2658457878657488229338432907181641451,122,1566847⟩,.tail 9),(⟨[211,9343,131071,195071,262111,499711,524287,783421],[],696898782310139978627917259574199135385767,140,1566847⟩,.tail 11),(⟨[211,9343,131071,195071,262111,391711,499711,1048573],[],696899007252019279460067162017524301389063,140,1566847⟩,.jump 63963006 [1728511,4194271,12484543,33554167,55312351] []),(⟨[61,211,9343,131071,195071,524221,524287,783421],[],170141320194051382517104281054569573887,128,1566847⟩,.jump 68718952446 [1728511,4194271,6267367,7995391,12484543,15990781,16777183,31981567,33554167,55312351,67108351,105439231,200555743,210878341,255850591,255852511,306151423,442498807,511701181,511705021,536866807,1023279391,1023408223,1023410041,1073733343,1604445943,1687027711,1769996287,1950875281,2046820351,2147483647,6092456983,7079929447,7290193411,8187218821,8187218911,8187265783,10043035363,13496195953,15607003231,16374560767,23341812121,24467804671,26992427647,31214004511,32748867967,32749121311,39182374423,42317261983,44495355481,48935609341,51454344727,53984474911,56632643071,65489881087] [(⟨[9343,131071,195071,524221,1728511,16777183,200555743,2046820351,2147483647],[],822752278671493605322450537028057372027871595898787941651952253,210,68718952447⟩,.jump 1636361666622 [226559393791,274842779647,818187075583,906237575167,1099503239167] []),(⟨[524221,783421,16777183,55312351,67108351,1023410041,2147483647,7290193411],[],105312291670142219445991042853106976647985388291553364811293645187,217,68718952447⟩,.jump 26287246671870 [130996485247,261992970493,274842779647,410738229247,523985940991,2199006445567,4191887527903,13143623335903] []),(⟨[195071,524221,783421,16777183,306151423,442498807,536866807,16374560767],[],411376139333502206892158853739257934984809508635055527890110969,209,68718952447⟩,.jump 13090967459970 [274842779647,410738229247,818187075583,6544660140223,8383775112703] [])]),(⟨[61,211,9343,131071,195071,391711,524221,1048573],[],170141375111507521997691110037673019743,128,1566847⟩,.tail 10),(⟨[61,211,9343,131071,195071,391711,524221,524287],[],85070768685715676624902108873985382517,127,1566847⟩,.tail 3),(⟨[61,211,9343,131071,195071,262111,783421,1048573],[],170141482494315924784821824181322768543,128,1566847⟩,.jump 15990780 [1728511,4194271,6267367,7995391,12484543] []),(⟨[211,9343,12241,131071,195071,499711,524221,1048573],[],43556216060446200442488351295283899853083,136,1566847⟩,.jump 55312350 [1566847,1728511,4194271,12484543,33554167] []),(⟨[211,9343,12241,131071,195071,499711,524221,524287],[],21778128799504809957333338008465323827977,135,1566847⟩,.tail 4),(⟨[211,9343,131071,195071,499711,783421,1048447,1048573],[],5575200894295494799472110990616257969416661,143,1566847⟩,.jump 33554166 [1728511,2096893,4194271,6267367,12484543] [])]
def sz10038 : Node := ⟨[61,127,211,8191,9343,12241,131071],[1],154745195818886963344681701,88,131072⟩
def pz10038 : Plan := .next [(146891,.jump 2096892 [262111,499711,524221,524287,587563,1048447,1048573,1728511] [(⟨[127,9343,131071,146891,499711,524221,524287,1728511],[],1393797093249060667134760332619336729311199,141,2096893⟩,.jump 274842779646 [4194271,9401023,16777183,33292033,33554167,55312351,63963007,67108351,127926013,306151423,442498807,536866807,1073733343,1203330943,2046816223,2130434143,2147483647,2406662143,4261412863,8522758417,8522760703,9551439367,9626647543,9720307711,16374529663,19253297143,21958441807,39182374423,68718952447,137437872127,155524923391,226559393791] []),(⟨[127,9343,131071,499711,524221,587563,1728511],[],10633830105166755424696676317551184961,124,2096893⟩,.tail 2),(⟨[127,9343,131071,262111,499711,524287,587563,1728511],[],2787594759758239382270095173994060749336437,142,2096893⟩,.tail 3),(⟨[61,127,211,9343,131071,524221,587563,1048573],[],166153548647597622760149668220237803,118,2096893⟩,.tail 9),(⟨[61,127,9343,131071,524221,524287,587563,1728511],[],680565190570552428868335350885806885757,130,2096893⟩,.jump 33292032 [4194271,7995391,15990781,16777183,31981567] [])]),(160781,.tail 11),(195071,.exit),(196583,.jump 1566846 [391711,499711,524287,783421,1048573] []),(262111,.next [(374783,.jump 4194270 [391711,524221,524287,783421,1048573,1566847,1728511,3109213] []),(391711,.next [(499711,.next [(524221,.next [(524287,.next [(648191,.jump 16777182 [783421,1048573,2592763,4194271,6267367] []),(780287,.jump 16777182 [783421,1048573,1728511,4194271,6267367] []),(783421,.next [(786431,.jump 33292032 [1048573,1728511,4194271,6267367,16777183] []),(896927,.jump 16777182 [1048573,1728511,3587707,4194271,6267367] []),(1048573,.tail 3),(1728511,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(786431,.tail 3),(896927,.jump 33292032 [1048573,1728511,3587707,4194271,16777183] []),(1048573,.tail 2),(1728511,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(648191,.tail 2),(780287,.tail 2),(783421,.tail 2),(786431,.tail 1),(896927,.tail 1),(1728511,.tail 1)]),(524287,.next [(648191,.tail 3),(780287,.jump 16777182 [783421,1048573,1728511,4194271,6267367] []),(783421,.tail 4),(786431,.tail 2),(896927,.tail 2),(1048573,.tail 1),(1728511,.tail 1)]),(648191,.tail 2),(780287,.tail 2),(783421,.tail 2),(786431,.tail 1),(896927,.tail 1),(1728511,.tail 1)]),(524221,.next [(524287,.next [(648191,.tail 3),(743711,.tail 4),(780287,.jump 7995390 [783421,1048573,1728511,4194271,6267367] []),(783421,.tail 4),(786431,.tail 2),(896927,.tail 2),(1048573,.tail 1),(1728511,.tail 1)]),(648191,.tail 2),(743711,.tail 1),(780287,.tail 2),(783421,.tail 2),(786431,.tail 1),(896927,.tail 1),(1728511,.tail 1)]),(524287,.tail 4),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(783421,.tail 2),(786431,.tail 1),(896927,.tail 1),(1728511,.tail 1)]),(499711,.tail 6),(524221,.tail 4),(524287,.tail 2),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1)]),(374783,.wide),(391711,.next [(499711,.next [(524287,.next [(648191,.wide),(780287,.wide),(783421,.tail 4),(786431,.tail 3),(896927,.tail 2),(1048447,.tail 1),(1048573,.tail 1),(1728511,.tail 1)]),(648191,.tail 1),(780287,.tail 1),(783421,.tail 2),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1)]),(524287,.tail 4),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(783421,.tail 1),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1)]),(499711,.tail 3),(524287,.tail 2),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1)]
def sz10039 : Node := ⟨[127,8191,9343,12241,102967],[1],9444877537910962547787,74,102968⟩
def pz10039 : Plan := .next [(131071,.next [(146891,.tail 2),(195071,.tail 6),(196583,.tail 7),(262111,.next [(391711,.next [(780287,.jump 2147483646 [67108351,199753471,306151423,536866807,802224127] []),(783421,.next [(33292033,.tail 2),(37604207,.jump 6695326206 [306151423,2147483647,2406669247,4261412863,4813338493] []),(39539327,.tail 3),(49938431,.tail 2),(67108351,.next [(100650623,.jump 6441639870 [306151423,536866807,1610409967,2147483647,4261412863] []),(150416831,.tail 3),(306151423,.tail 3),(316314623,.tail 1),(536866807,.tail 1),(798914327,.tail 1),(799014911,.tail 1),(805300211,.tail 1)]),(100650623,.tail 1),(150416831,.tail 1),(306151423,.tail 1),(316314623,.tail 1),(402650111,.tail 1)]),(786431,.jump 2147483646 [33292033,67108351,306151423,536866807,802224127] []),(896927,.tail 2),(2471207,.tail 2),(3587711,.tail 2),(4194271,.tail 1)]),(524221,.next [(524287,.next [(33292033,.tail 5),(37604351,.jump 9720307710 [67108351,306151423,536866807,2130434143,2147483647,4261412863,6695326207,8522760703] []),(39539327,.jump 3208880220 [67108351,100278271,306151423,536866807,1604452351,2130434143,2147483647,2530516927] []),(49938431,.tail 5),(67108351,.tail 4),(100278271,.tail 3),(306151423,.tail 1),(316314623,.tail 1),(399456401,.tail 1),(402650111,.tail 1)]),(617801,.tail 3),(780287,.tail 6),(786431,.jump 67108350 [1566847,3109213,4194271,33292033,33554167] []),(896927,.jump 33554166 [1566847,3109213,3587707,4194271,33292033] []),(1566847,.tail 3),(2471207,.tail 2),(3109213,.tail 2),(3587711,.tail 1),(4194271,.tail 1)]),(524287,.next [(617801,.jump 536866806 [3109213,4194271,16777183,33292033,33554167,67108351,100278271,306151423] []),(780287,.tail 6),(786431,.tail 5),(896927,.jump 33292032 [1566847,3109213,3587707,4194271,16777183] []),(1048573,.tail 11),(1566847,.tail 4),(2471207,.tail 3),(3109213,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(617801,.tail 2),(780287,.tail 2),(786431,.tail 2),(896927,.tail 2),(1566847,.tail 2),(2471207,.tail 1),(3109213,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(391711,.next [(524287,.next [(617801,.jump 33554166 [783421,1048447,1048573,2096893,4194271,6267367,16777183,33292033] []),(780287,.tail 10),(783421,.next [(786431,.jump 67108350 [4194271,6267367,16777183,33292033,33554167] []),(896927,.jump 33554166 [3587707,4194271,6267367,16777183,33292033] []),(1048447,.next [(1048573,.next [(33292033,.tail 6),(37604207,.jump 4261412862 [306151423,2147477503,2147483647,2406669247,4260888607] []),(39539327,.jump 4261412862 [306151423,2147477503,2147483647,2530516927,4260888607] []),(49938431,.tail 2),(67108351,.tail 4),(150416831,.tail 1),(306151423,.tail 2),(316314623,.tail 1),(402603647,.tail 1),(402650111,.tail 1)]),(2096893,.next [(2471207,.tail 5),(3145721,.jump 8522760702 [6267367,33292033,67108351,200555743,201326143,306151423,532610821,536866807,1604445943,2147483647,4261412863,6695326207] []),(3587711,.tail 6),(4194271,.next [(6267367,.next [(12581357,.jump 2147483646 [33554167,200555743,306151423,1073733343,1604445943] []),(16777183,.next [(33554167,.next [(49938431,.tail 3),(100663097,.jump 2147483646 [200555743,306151423,532610821,1073733343,1604445943] []),(200555743,.next [(201325001,.jump 4261412862 [306151423,532610821,805300003,1604445943,2147483647] []),(306151423,.tail 3),(316314623,.tail 2),(532610821,.tail 1),(799014911,.tail 1),(805300007,.tail 1),(1073733343,.tail 1)]),(201325001,.tail 3),(306151423,.tail 3),(316314623,.tail 1),(532610821,.tail 1),(799014911,.tail 1),(805300007,.tail 1)]),(37604201,.tail 2),(39539327,.tail 3),(49938431,.tail 2),(100663097,.tail 1),(200555743,.tail 1),(306151423,.tail 1),(316314623,.tail 1)]),(33554167,.tail 2),(37604201,.tail 1),(39539327,.tail 1),(49938431,.tail 1)]),(12581357,.tail 3),(16777183,.tail 3),(33554167,.tail 2),(37604207,.tail 1),(39539327,.tail 1),(49938431,.tail 1)]),(6267367,.tail 4),(12581357,.tail 2),(16777183,.tail 1),(33292033,.tail 1),(37604207,.tail 1)]),(2471207,.tail 9),(3145721,.tail 3),(3587711,.jump 67108350 [4194271,6267367,16777183,33292033,33554167] []),(4194271,.tail 3),(6267367,.tail 2),(6290681,.tail 1),(16777183,.tail 1)]),(1048573,.tail 11),(2471207,.tail 2),(3145721,.tail 2),(3587711,.tail 2),(4194271,.tail 1),(6267367,.tail 1)]),(786431,.tail 8),(896927,.jump 67108350 [1048447,1048573,2096893,3587707,4194271,16777183,33292033,33554167] []),(1048447,.tail 15),(1048573,.tail 2),(2471207,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(617801,.jump 33292032 [783421,1048447,2096893,4194271,6267367] []),(780287,.jump 33554166 [783421,1048447,2096893,4194271,6267367] []),(783421,.next [(786431,.jump 33554166 [1048447,2096893,4194271,6267367,33292033] []),(896927,.jump 33292032 [1048447,2096893,3587707,4194271,6267367] []),(1048447,.tail 3),(2471207,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(786431,.tail 3),(896927,.tail 3),(1048447,.tail 2),(2471207,.tail 1)]),(524287,.next [(617801,.jump 4194270 [1048447,1048573,1566847,2096893,3109213] []),(780287,.jump 16777182 [1048447,1048573,1566847,2096893,4194271] []),(786431,.jump 4194270 [1048447,1048573,1566847,2096893,3109213] []),(896927,.jump 3587706 [1048447,1048573,1566847,2096893,3109213] []),(1048447,.tail 5),(1048573,.tail 2),(1566847,.tail 1),(2471207,.tail 1),(3109213,.tail 1),(3145721,.tail 1)]),(617801,.tail 2),(780287,.tail 1),(786431,.tail 2),(896927,.tail 1),(1048447,.tail 1),(1566847,.tail 1)]),(146891,.jump 16777182 [262111,524221,524287,587563,1048447,1048573,2096893,9401023] []),(195071,.jump 2096892 [262111,391711,524221,524287,783421,1048447,1048573,1566847] []),(196583,.jump 3109212 [391711,524287,783421,1048573,1566847] []),(262111,.tail 7),(391711,.tail 5),(524287,.tail 2),(617801,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1)]
def sz10040 : Node := ⟨[61,211,8191,9343,12241,48767],[],151116409499034324375817,78,48768⟩
def pz10040 : Plan := .jump 3373643550 [262111,391711,499711,524221,524287,783421,1048447,1048573,1566847,1728511,2096893,3121087,6267367,7995391,15990781,16777183,31981567,41159347,55312351,60964741,63963007,100278271,105439231,127926013,190386367,191154967,200555743,210852721,210878341,255852511,306151423,442444633,442498807,511703623,511705021,612228103,661209433,761545471,802224127,1023279391,1023408223,1023410041,1317099103,1322419711,1604445943,1604452351,1687027711,1769773471,1769996287,1950871711,1950875281,2046816223,2046820351,2147477503,2147483647] [(⟨[8191,9343,48767,524287,1728511,100278271,2046816223],[],178405961635914204584586281311978108844208607,148,3373643551⟩,.tail 2),(⟨[8191,9343,48767,524287,1728511,63963007,100278271,2147483647],[],11972621416487985158455183091823786817904899433938561,174,3373643551⟩,.tail 2),(⟨[1048447,1566847,3121087,16777183,31981567,306151423,442498807,2147483647],[],205688069697307245838806860907430499902308728267317030802984297,208,3373643551⟩,.tail 2)]
def sz10041 : Node := ⟨[61,127,211,8191,9343,12241],[1],1180621158142433973531,71,12242⟩
def pz10041 : Plan := .next [(48767,.exit),(53593,.next [(196583,.jump 100278270 [1566847,3145327,7995391,15990781,31981567] []),(262111,.tail 6),(374783,.tail 10),(391711,.next [(499711,.tail 4),(524287,.next [(783421,.next [(3145721,.tail 12),(3587711,.jump 109758462 [6267367,7995391,15990781,16777183,31981567] []),(6267367,.tail 5),(7995391,.tail 3),(16777183,.tail 1),(20579711,.tail 1),(23983247,.tail 1)]),(786431,.tail 3),(896927,.jump 109758462 [3587707,7995391,15990781,16777183,31981567] []),(1048447,.tail 13),(1048573,.tail 3),(3145721,.tail 1),(3587711,.tail 1),(7995391,.tail 1)]),(783421,.tail 11),(786431,.tail 3),(896927,.tail 4),(1048447,.tail 2),(3587711,.tail 1)]),(499711,.next [(524287,.next [(786431,.tail 3),(896927,.tail 10),(1048447,.next [(1048573,.next [(2096893,.next [(20579711,.jump 2147483646 [63963007,82318843,100278271,127926013,306151423,1604452351,2046816223,2147477503] []),(37604351,.jump 2147477502 [63963007,109758463,127926013,306151423,2046816223] []),(41159423,.jump 1604452350 [63963007,100278271,127926013,164637691,306151423] []),(63963007,.tail 4),(100278271,.tail 2),(109758463,.tail 1)]),(3587711,.tail 1),(6290681,.tail 1),(6291437,.tail 1),(20579711,.tail 1)]),(1566847,.next [(2096893,.next [(3145721,.jump 2046816222 [63963007,109758463,127926013,201326143,306151423] []),(3587711,.jump 2147483646 [16777183,63963007,109758463,127926013,2046816223] []),(12581357,.tail 2),(16777183,.tail 2),(20579711,.tail 1),(37604327,.tail 1),(41159423,.tail 1)]),(3145721,.tail 1),(3587711,.tail 1),(6290681,.tail 1),(16777183,.tail 1),(20579711,.tail 1)]),(2096893,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(6290681,.tail 1)]),(1048573,.tail 3),(1566847,.tail 2),(3145721,.tail 1),(3587711,.tail 1)]),(786431,.tail 4),(896927,.jump 100278270 [1048447,1566847,2096893,3587707,63963007] []),(1048447,.tail 3),(1566847,.tail 1),(3587711,.tail 1)]),(524287,.tail 10),(786431,.tail 3),(896927,.tail 2),(1048447,.tail 1),(1566847,.tail 1)]),(81023,.jump 658554942 [97927,131071,262111,391711,499711,524221,524287,783421,1048447,1048573,1566847,2096893,3109213,4194271,6267367,7995391,15990781,16777183,31981567,33292033,33554167,50138623,60964741,63463423,63963007,67108351,82967551,100278271,127926013,165935101,191154967,200555743,255850591,255852511,306151423,507707383,511701181,511703623,511705021,532610821,536866807,612228103] [(⟨[127,81023,262111,499711,1048573,200555743,306151423],[],22300745248673418846281710608516724415651389,145,658554943⟩,.jump 168590065662 [658554943,1604445943,2147477503,2147483647,4261412863] []),(⟨[127,9343,81023,262111,499711,1048573,200555743],[],680564737595081347313580908018094549949,130,658554943⟩,.jump 9720307710 [658554943,1604445943,2147477503,2147483647,4261412863] []),(⟨[127,81023,262111,499711,1048573,6267367,306151423],[],696898292495880205506576123184703005741141,140,658554943⟩,.tail 2)]),(97927,.exit),(102967,.exit),(131071,.exit),(146891,.jump 1048446 [262111,499711,524221,524287,587563] []),(160781,.jump 783420 [262111,391711,499711,524221,524287] []),(195071,.jump 783420 [262111,391711,499711,524221,524287] []),(196583,.wide),(262111,.next [(374783,.wide),(391711,.tail 6),(499711,.tail 4),(524221,.tail 3),(524287,.tail 1),(648191,.tail 1),(743711,.tail 1),(780287,.tail 1),(786431,.tail 1)]),(374783,.tail 2),(391711,.tail 4),(499711,.tail 1),(524287,.tail 1),(648191,.tail 1)]
def sz10042 : Node := ⟨[61,127,211,6121,8191,9343],[1],590358803119829944611,70,9344⟩
def pz10042 : Plan := .next [(12241,.exit),(15493,.next [(81023,.jump 1048446 [131071,262111,524221,524287,783487] []),(92957,.tail 4),(131071,.tail 2),(196583,.tail 1),(262111,.tail 1),(371831,.tail 1)]),(16381,.next [(25741,.next [(195071,.tail 2),(393143,.jump 16777182 [524287,783487,1048573,1554733,12535807] []),(524287,.tail 4),(780287,.tail 2),(783487,.tail 2),(786431,.tail 1),(896927,.tail 1),(1554733,.tail 1)]),(31231,.next [(81023,.tail 6),(131071,.next [(195071,.jump 67108350 [1728511,4194271,12484543,12535807,33548287,33554167,52717927,55312351] []),(374771,.tail 7),(393143,.tail 10),(524287,.next [(648191,.tail 6),(749543,.jump 12535806 [783487,1048573,1554733,1728511,4194271] []),(780287,.tail 10),(783487,.next [(786431,.tail 9),(896927,.jump 52717926 [1048573,1728511,3587707,4194271,16777183,33292033,33548287,33554167] []),(1048573,.tail 4),(1728511,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(786431,.jump 16777182 [1048573,1554733,1728511,4194271,12535807] []),(896927,.jump 12535806 [1048573,1554733,1728511,3587707,4194271] []),(1048573,.tail 4),(1554733,.tail 3),(1728511,.tail 2),(2350463,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1)]),(648191,.tail 2),(749543,.tail 3),(780287,.tail 3),(783487,.tail 3),(786431,.tail 2),(896927,.tail 2),(1554733,.tail 1),(1728511,.tail 1),(2350463,.tail 1)]),(160781,.tail 4),(195071,.wide),(374771,.tail 3),(393143,.tail 3),(524287,.tail 3),(648191,.tail 1),(749543,.tail 1),(780287,.tail 1),(783487,.tail 1),(786431,.tail 1),(896927,.tail 1)]),(48767,.jump 1048572 [102967,131071,499711,524287,783487] []),(53593,.tail 5),(81023,.tail 2),(102967,.tail 3),(131071,.tail 2),(160781,.tail 1),(195071,.tail 1),(374783,.tail 1),(393143,.tail 1)]),(25741,.next [(48767,.jump 783486 [51481,131071,262111,524221,524287] []),(51481,.tail 3),(131071,.tail 1),(195071,.tail 1),(196583,.tail 1)]),(31231,.tail 3),(48767,.tail 2),(53593,.tail 1),(81023,.tail 1),(102967,.tail 1),(131071,.tail 1),(160781,.tail 1)]
def sz10043 : Node := ⟨[61,73,127,211,6121,8191],[1],4612671800037202821,63,8192⟩
def pz10043 : Plan := .next [(9343,.exit),(12241,.exit),(15493,.tail 4),(16381,.tail 5),(18541,.tail 3),(25741,.tail 2),(26717,.tail 1),(28031,.tail 3),(31231,.tail 2),(48767,.tail 1),(53593,.tail 1),(74167,.tail 1),(81023,.tail 1)]
def sz10044 : Node := ⟨[73,127,6121,8191,24571,131071,524287,1728511,7995391],[],2787593213572664563238900361081763652939339,142,47962591⟩
def pz10044 : Plan := .jump 401096886 [55312351,67108351,255852511,303792127,398011903] [(⟨[73,127,6121,8191,24571,131071,524287,55312351,255852511],[],2854495387934772649958286176557765130567847179,152,401096887⟩,.tail 6),(⟨[6121,8191,24571,131071,524287,7995391,55312351,303792127],[],2923003279048049137703500494255318001228604369363,162,401096887⟩,.jump 68718952446 [2147205121,2147483647,3209166847,6418333693,16374560767] []),(⟨[73,8191,24571,131071,524287,7995391,55312351,398011903],[],45671926270715016470377828387847033885346568691,156,401096887⟩,.tail 10),(⟨[73,127,6121,8191,24571,131071,524287,7995391,55312351],[],89202981221611656695926004304387562977859499,147,401096887⟩,.jump 3272092992756 [401096887,442498807,1224734431,1822381927,2147205121,2147483647,3209166847,3644763853,3673462783,4261412863,4898937727,6418333693,7289527711,8522760703,12734826193,14641823743,16374560767,32493269023,38201369113,38880645631,68718952447,77004334591,102680803327,102693339103,103057457311,116632443391,136348565503,206116487167,233264886781,272695050493,274842255487,308017338367,313532612461,407514437191,410723213311,410770222591,616034676727,622161531391,626983895623,627065224921,815028874381,815126824657,821546712703,824459658487,1099503239167,1254128058367,1405329106303,1642892853247,1880798595943,1880809358041,2181560403943,2372008638751,2718159552841,2788699945321,3260115505663] []),(⟨[6121,8191,24571,524287,1728511,67108351,255852511,303792127],[],1496577677779153312874899236246601206672037849100243,171,401096887⟩,.tail 3),(⟨[73,8191,24571,524287,1728511,67108351,255852511,398011903],[],23384026233520965831562387354955639569687982628851,165,401096887⟩,.jump 58109737836 [1009450423,1224734431,2147483647,3673462783,4898937727] []),(⟨[73,127,6121,8191,24571,524287,1728511,67108351,255852511],[],45671926352095788063866417510030599927484173739,156,401096887⟩,.jump 116632443390 [401096887,511705021,536866807,1009450423,1023410041,1224734431,1822381927,2147483647,3209166847,3644763853,3673462783,4261412863,4898937727,6418333693,7289527711,12734826193,14641823743,32050050961,32749121311,38201369113,38880645631,77004334591,102680803327,102693339103] [(⟨[73,6121,8191,24571,524287,1728511,511705021,536866807,4261412863],[],24519928654102187153524554267207938403764279374962306857,185,116632443391⟩,.tail 9),(⟨[8191,1728511,511705021,536866807,4898937727,38201369113],[],187072209581063221154898421288319717773953145257629,168,116632443391⟩,.tail 3),(⟨[127,8191,1728511,511705021,536866807,4898937727,77004334591],[],47890485653383897970339623646277193078656310727714981,176,116632443391⟩,.jump 1812253900926 [136348565503,226559393791,261992970751,616034676727,906237575167] []),(⟨[127,6121,8191,24571,1728511,511705021,536866807,4898937727],[],93536104792980111952199705979304608222342097984481,167,116632443391⟩,.jump 338566906590 [136348565503,206116487167,226559393791,261992970751,308017338367] []),(⟨[127,8191,24571,1728511,67108351,1023410041,1224734431,3209166847],[],3064991081738520103986019606533244164002076474955299203,182,116632443391⟩,.jump 52168216264830 [523985940991,906237575167,1812253900927,2199006445567,3297838584841,4159138406623,26379689787391,26382708678727] [])]),(⟨[6121,8191,24571,524287,1728511,7995391,67108351,303792127],[],46768052613391558175405804320571819865448775565683,166,401096887⟩,.jump 16374560766 [401096887,536866807,2147483647,3209166847,6418333693] []),(⟨[73,8191,24571,524287,1728511,7995391,67108351,398011903],[],730750822653671077400453684804078885959134358931,160,401096887⟩,.jump 4898937726 [536866807,1009450423,1224734431,2147483647,3673462783] []),(⟨[73,127,6121,8191,24571,524287,1728511,7995391,67108351],[],1427247704081393576878926858614809797136630859,151,401096887⟩,.jump 2147483646 [401096887,536866807,1009450423,1224734431,1822381927] []),(⟨[6121,8191,24571,131071,524287,1728511,255852511,303792127],[],2923003320468884772207052409827180327523033205203,162,401096887⟩,.tail 3),(⟨[73,127,6121,8191,24571,131071,524287,1728511,255852511],[],89202982485675248335621228563002848380155819,147,401096887⟩,.tail 3)]
def sz10045 : Node := ⟨[61,73,127,6121,8191,24571,131071,524287,1728511],[],21267651078969438562488428899348084769,125,2096893⟩
def pz10045 : Plan := .jump 47962590 [7995391,12535807,14349463,15990781,16777183,31981567,33292033,38273023] [(⟨[73,127,6121,8191,24571,131071,524287,1728511,7995391],[],2787593213572664563238900361081763652939339,142,47962591⟩,.exit),(⟨[61,73,127,8191,24571,131071,1728511,12535807,16777183],[],1393796586849190456799551883181310337000807,141,47962591⟩,.tail 7),(⟨[73,8191,24571,524287,1728511,12535807,31981567,33292033],[],45671926480210687997620808157852240756104853869,156,47962591⟩,.tail 2),(⟨[73,127,8191,24571,131071,524287,1728511,12535807,31981567],[],22835963926034113807050832015856378705205964781,155,47962591⟩,.tail 8),(⟨[61,8191,24571,524287,1728511,12535807,33292033,38273023],[],45671926714961972759635185459083246769374288177,156,47962591⟩,.tail 2),(⟨[61,73,8191,24571,524287,1728511,12535807,33292033],[],87112289253770835176865139148090732581127,137,47962591⟩,.tail 4),(⟨[61,127,8191,24571,131071,524287,1728511,12535807,38273023],[],22835964043409759713695592304322554592511652273,155,47962591⟩,.tail 8),(⟨[61,73,127,8191,24571,131071,524287,1728511,12535807],[],43556145935190759797044990102181018866823,136,47962591⟩,.jump 536866806 [47962591,55312351,63463423,67108351,191850367,210878341,255850591,303792127,380703073,442498807,507707383,511701181] []),(⟨[61,127,6121,8191,131071,1728511,14349463,16777183],[],5444517972273839082213607507815216215981,133,47962591⟩,.jump 1047964007262 [55312351,63463423,67108351,210878341,255850591,398011903,401096887,442498807,507707383,511701181,536866807,764684287,2046820351,2147205121,2147483647,3209166847,3644763601,4093140991,4261412863,6418333693,8187218821,8187218911,8522760703,12734826193,26992427647,64986545023,65490255871,68718952447,97867640671,102680803327,102693339103,136348565503,195759177727,215939422207,226559393791,247761202903,272695050493,274842255487,338566906591,407514437191,410723213311,410770222591,411634521631,428504790943,466529740927,782941123423,815028874381,821545097143,821546712703,863757688831,906237575167,933059482111,983302275961,998840705311,998848331287] [(⟨[61,8191,14349463,16777183,55312351,4261412863,68718952447,102693339103],[],51422017416289266204099771776244766909326432489074276689724699,206,1047964007263⟩,.tail 5)]),(⟨[127,6121,8191,131071,524287,1728511,14349463,31981567],[],89202984985457172832295832298618611027043823,147,47962591⟩,.jump 536866806 [55312351,67108351,398011903,401096887,442498807] []),(⟨[61,6121,8191,524287,1728511,14349463,33292033],[],340282383328429230123800807018631622541,129,47962591⟩,.tail 2),(⟨[61,127,6121,8191,131071,524287,1728511,14349463],[],170141196774782409591438898857449207309,128,47962591⟩,.jump 398011902 [55312351,63463423,67108351,210878341,255850591] []),(⟨[6121,8191,24571,1728511,16777183,31981567,33292033,38273023],[],374144419495484812084521321680795274614230482061613,169,47962591⟩,.tail 3),(⟨[73,6121,8191,24571,1728511,16777183,31981567,33292033],[],713623865644749077755631074208537304378565163,150,47962591⟩,.jump 3209166846 [55312351,401096887,442498807,1009450423,2147483647] []),(⟨[127,6121,8191,24571,131071,1728511,16777183,31981567,38273023],[],187072215366870854813845323220753347046969136619437,168,47962591⟩,.jump 536866806 [55312351,67108351,398011903,401096887,442498807] []),(⟨[73,127,6121,8191,24571,131071,1728511,16777183,31981567],[],356811943540011783271227584900074246406633387,149,47962591⟩,.jump 442498806 [55312351,67108351,303792127,398011903,401096887] []),(⟨[61,6121,8191,24571,1728511,16777183,33292033,38273023],[],713623869312737976133433381251409968481783879,150,47962591⟩,.jump 442498806 [47962591,55312351,191850367,210878341,401096887] []),(⟨[61,73,6121,8191,24571,1728511,16777183,33292033],[],1361129547039696139438492664437636078529,131,47962591⟩,.jump 442498806 [47962591,55312351,191850367,210878341,401096887] []),(⟨[61,127,6121,8191,24571,131071,1728511,16777183,38273023],[],356811945374006287548216906209315952838243271,149,47962591⟩,.tail 10),(⟨[61,73,127,6121,8191,24571,131071,1728511,16777183],[],680564793962119453982504443228329901121,130,47962591⟩,.jump 210878340 [47962591,55312351,63463423,67108351,191850367] []),(⟨[61,6121,8191,24571,524287,1728511,33292033,38273023],[],22300747245253714839557355198197336116880231,145,47962591⟩,.tail 3),(⟨[61,73,6121,8191,24571,524287,1728511,33292033],[],42535300880296839454978169074034354081,126,47962591⟩,.tail 3),(⟨[61,127,6121,8191,24571,131071,524287,1728511,38273023],[],11150373957553042991769953102720738813286119,144,47962591⟩,.jump 210878340 [47962591,55312351,63463423,67108351,191850367] []),(⟨[61,73,127,6121,8191,24571,131071,524287,1728511],[],21267651078969438562488428899348084769,125,47962591⟩,.jump 210878340 [47962591,55312351,63463423,67108351,191850367] [])]
def sz10046 : Node := ⟨[61,73,127,211,6121,131071,786271,1048447],[],20282417883133774846490094884279,105,2096893⟩
def pz10046 : Plan := .jump 16246512102 [4194271,7995391,12535807,15990781,31545343,31981567,33292033,33554167,38273023,63463423,67108351,105439231,120266623,238654081,255850591,255852511,303792127,328048873,398011903,442444633,459182263,507707383,511701181,511705021,536866807,764684287,1001564671,1023410041,1073733343,1610283007,1687027711,1769996287,1950875281,2003129341,2046820351,2147483647,2645055487,3209166847,3818465311,4061658373,4260888607,4261412863,4898908381,6418333183,6418333693,7079929447,8187218821,8187218911,8522758417,8522760703,8588877823,13390782463,14641823743,15607003231,16244637817] [(⟨[303792127,442444633,1023410041,1073733343,1610283007,2147483647,6418333693],[],842498333380206337480483657814506274970095817218273936678852808557,220,16246512103⟩,.tail 3)]
def sz10047 : Node := ⟨[61,73,127,211,6121,8191,24571,131071],[],4951773199235419059761390387,93,524221⟩
def pz10047 : Plan := .jump 2096892 [524287,569983,783487,786271,1048447,1048573,1554733,1728511] [(⟨[61,73,211,8191,24571,131071,524287,1554733],[],5192297290943708472380640675745631,113,2096893⟩,.jump 4898937726 [14349463,16777183,31545343,31981567,38273023,47962591,67108351,105439231,120266623,191850367,199005823,210852721,255850591,511701181,536866807,632506681,758709703,1009327783,1023408223,1224734431,1265013361,1534802911,1687027711,1769996287,2046820351,2147205121,2147483647,3027736903,3373643551,3673462783,4093140991,4669300021] []),(⟨[61,73,127,6121,8191,24571,131071,524287,1728511],[],21267651078969438562488428899348084769,125,2096893⟩,.exit),(⟨[61,73,127,211,6121,8191,24571,131071,524287],[],2596150315307540152585120081829069,112,2096893⟩,.jump 120266622 [4194271,6241033,7995391,10368961,12535807,14349463,15990781,16777183,31545343,31981567,33292033,33554167,38273023,47962591,63463423,67108351,105439231] [(⟨[73,211,8191,4194271,6241033,12535807,15990781,16777183],[],2854495387813526194579568674244470738180949303,152,120266623⟩,.jump 29283645150 [1769996287,2147483647,6418333183,7079929447,14579053087] []),(⟨[8191,6241033,7995391,12535807,16777183,31545343,33554167],[],23384026241125822927988555556317620461237852657521,165,120266623⟩,.jump 8383775112702 [1073733343,2147483647,6418333183,16374560767,4191887556607] []),(⟨[211,8191,6241033,7995391,12535807,16777183,33554167,38273023],[],5986310751085945307310553977641814183445267500243491,173,120266623⟩,.tail 6)]),(⟨[211,8191,24571,131071,569983,1554733],[],1267650899637979093309560185843,101,2096893⟩,.tail 2),(⟨[127,6121,8191,24571,131071,569983,1728511],[],5192298420675028322334195970985357,113,2096893⟩,.tail 6),(⟨[127,211,6121,8191,24571,131071,569983],[],633825857493779892643156653257,100,2096893⟩,.tail 3),(⟨[61,73,127,211,8191,131071,783487,786271],[],20282411340973027850609904021089,105,2096893⟩,.tail 6),(⟨[61,73,127,211,24571,131071,783487,1048447],[],81129671165891302636858370150213,107,2096893⟩,.jump 238654080 [4194271,6241033,7995391,10368961,14349463,15990781,31545343,31981567,33292033,33554167,38273023,47962591,63463423,67108351,105439231,120266623,191850367] [(⟨[61,73,211,783487,1048447,4194271,6241033],[],5192296884705926700157112346108137,113,238654081⟩,.jump 7079929446 [442444633,1687027711,1769996287,2046820351,2147483647] []),(⟨[127,24571,783487,1048447,4194271,7995391,31545343],[],696898293376179677326791095520015788263643,140,238654081⟩,.jump 4260888606 [255852511,511705021,1023410041,2147483647,3184091167] []),(⟨[73,127,211,24571,783487,1048447,7995391,33554167],[],2722258963667120515061930841972100630031,132,238654081⟩,.jump 206116487166 [255852511,303792127,442444633,511705021,1001564671,1023410041,1073733343,1769996287,1822381927,2003129341,2147483647,3027736903,3184091167,3644763853,3673462783,4260888607,4261412863,4898908381,7289527711,8522758417,8588877823,14527415953,16374560767,32493269023,32749121311,39186755071,64100138911,64100139007,116632443391,130996485247,137422045183,156765068191] []),(⟨[127,211,24571,783487,1048447,4194271,7995391,38273023],[],178405964098439965777491790730312002579457153,148,238654081⟩,.jump 2147483646 [255852511,442444633,511705021,1023410041,1769996287] []),(⟨[73,127,783487,1048447,10368961,31981567,33554167],[],21778071651894358019956017878250827689007,135,238654081⟩,.tail 4)]),(⟨[61,73,127,8191,24571,131071,783487,1728511],[],5192300903073007259510929348682489,113,2096893⟩,.jump 31981566 [4194271,6241033,7995391,14349463,15990781] []),(⟨[61,73,127,211,8191,24571,131071,783487],[],633826160521052241933552110789,100,2096893⟩,.jump 15990780 [4194271,6241033,7995391,10368961,14349463] []),(⟨[61,73,127,211,6121,131071,786271,1048447],[],20282417883133774846490094884279,105,2096893⟩,.exit),(⟨[61,73,8191,131071,786271,1554733,1728511],[],2596148793433328443679828587791713,112,2096893⟩,.tail 10),(⟨[61,73,211,8191,131071,786271,1554733],[],316912877855236270765094252813,99,2096893⟩,.jump 33554166 [4194271,7995391,15990781,31545343,31981567] []),(⟨[61,73,127,6121,8191,131071,786271,1728511],[],1298075231634554764244444100566387,111,2096893⟩,.jump 33292032 [4194271,7995391,12535807,15990781,31981567] []),(⟨[61,73,24571,131071,1048447,1554733,1728511],[],10384598476389390627432244194878021,114,2096893⟩,.tail 12),(⟨[61,73,211,24571,131071,1048447,1554733],[],1267651914577437703542646546721,101,2096893⟩,.tail 11),(⟨[61,73,127,6121,24571,131071,1048447,1728511],[],5192302577867319612997936863139679,113,2096893⟩,.jump 255850590 [2096893,4194271,6241033,7995391,12535807,14349463,15990781,31981567,33292033,33554167,38273023,47962591,55312351,63463423,67108351,191850367,210878341] [(⟨[73,2096893,4194271,6241033,7995391,12535807,55312351],[],5708990788144023594006982172820374380697918093,153,255850591⟩,.jump 233264849406 [442498807,2147483647,4898342047,6418333183,14579053087,16374560767,29283645151,137437872127] []),(⟨[127,2096893,12535807,14349463,15990781,33554167,55312351],[],365375409784370351870137408226346596177262310439,159,255850591⟩,.tail 4)]),(⟨[61,73,127,211,6121,24571,131071,1048447],[],633826364963835600897283660979,100,2096893⟩,.jump 12535806 [2096893,4194271,6241033,7995391,10368961] [])]
def sz10048 : Node := ⟨[61,127,211,6121,8191,24571,149503],[],77371529014996144585811867,87,524221⟩
def pz10048 : Plan := .jump 1554732 [524287,783487,786271,1048447,1048573] [(⟨[61,127,211,8191,24571,149503,524287,783487],[],5192298887417104204566261646264163,113,1554733⟩,.jump 31981566 [6241033,7995391,10368961,15990781,16777183] []),(⟨[61,127,211,6121,8191,149503,524287,786271],[],1298074727720576723204170627232129,111,1554733⟩,.jump 63463422 [7995391,12535807,15990781,16777183,31981567] []),(⟨[61,127,211,6121,24571,149503,524287,1048447],[],5192300562210766401387637510449893,113,1554733⟩,.jump 8187265782 [1554733,1728511,2096893,6241033,7995391,10368961,12535807,15990781,16777183,31981567,47962591,55312351,63463423,72957463,105439231,151895047,191850367,199005823,210878341,252361063,255852511,328048873,380703073,394902181,398011903,442444633,442498807,507707383,511705021,532610821,632506681,758709703,764684287,1023408223,1023410041,1167319423,1265013241,1265013361,1534802911,1579608727,1585222381,1687027711,1769996287,1950875281,2046820351,2147483647,2645055487,3045624583,3209166847,4061658373,4260888607,4261412863,5060052967,6418333183,6418333693] [(⟨[61,127,149503,2096893,10368961,12535807,16777183,2147483647],[],2923003275019177661869546951479158908032547934807,162,8187265783⟩,.tail 2),(⟨[61,149503,2096893,10368961,16777183,4261412863,6418333183],[],23384026201911751356638116685155828396347894144041,165,8187265783⟩,.tail 2),(⟨[61,149503,2096893,10368961,12535807,16777183,4261412863],[],45671926182724744041821363889234733998965211689,156,8187265783⟩,.tail 2)]),(⟨[61,127,211,6121,8191,24571,149503,1048573],[],81129696293841552316778506815791,107,1554733⟩,.jump 12535806 [1554733,1728511,6241033,7995391,10368961] [(⟨[61,211,8191,24571,149503,1048573,1554733],[],162259288222954097817532771827509,108,12535807⟩,.jump 199005822 [31981567,47962591,72957463,105439231,191850367] []),(⟨[127,6121,8191,24571,149503,1048573,1728511,7995391],[],87112286786496621270982025817622554959321,137,12535807⟩,.jump 12734826192 [151895047,255852511,398011903,401096887,511705021,1023410041,2147477503,2147483647,3209166847,4261412863,6418333693,9796632583] [(⟨[127,24571,149503,1728511,401096887,1023410041,2147477503],[],182687704668772216698264775740687053062623343877,158,12734826193⟩,.tail 7),(⟨[127,24571,149503,1048573,1728511,401096887,1023410041,2147483647],[],191561942610762751109105167234434753654481933635340529,178,12734826193⟩,.jump 67070200446462 [130996485247,206116487167,226559393791,261992970493,272729643007,407514437191,523985940991,815028874381,906237575167,1254122061823,4159138406623,4191887527903,6544179744481,8796067856383,13040461990111,19710703220953,52161847960447] [])]),(⟨[61,127,6121,8191,24571,149503,1048573,1728511],[],664614087538219694012450870116918091,120,12535807⟩,.tail 7)]),(⟨[61,127,211,6121,8191,24571,149503,524287],[],40564886832685283656461546313829,106,1554733⟩,.jump 12535806 [1554733,1728511,6241033,7995391,10368961] []),(⟨[61,127,211,149503,783487,786271,1048447],[],40564822147537695787280386191833,106,1554733⟩,.tail 3),(⟨[61,127,211,8191,149503,783487,786271],[],316912975296301354473438946649,99,1554733⟩,.tail 4),(⟨[61,127,211,24571,149503,783487,1048447],[],1267652304341821996727930152733,101,1554733⟩,.jump 55312350 [1728511,2096893,6241033,7995391,10368961,15990781,31981567,47962591] []),(⟨[61,127,211,6121,149503,786271,1048447],[],316913077517659177387682557439,99,1554733⟩,.tail 11),(⟨[61,127,211,6121,8191,149503,786271],[],2475885779583656896326192767,92,1554733⟩,.tail 3),(⟨[61,127,211,6121,24571,149503,1048447],[],9903546267999714662747002139,94,1554733⟩,.jump 10368960 [1554733,1728511,2096893,6241033,7995391] []),(⟨[61,127,211,6121,8191,24571,149503],[],77371529014996144585811867,87,1554733⟩,.tail 3)]
def sz10049 : Node := ⟨[73,127,211,6121,8191,24571,131071,499711],[],40564844871526729406105313961937,106,524221⟩
def pz10049 : Plan := .jump 33554166 [1728511,4194271,6241033,10368961,12535807,14349463,31545343,33292033] [(⟨[73,6121,8191,24571,499711,1728511,33292033],[],664614013911039712446527171035273013,120,33554167⟩,.tail 8),(⟨[73,127,6121,8191,24571,131071,499711,1728511],[],332307016937097339206049774131098037,119,33554167⟩,.jump 783035131692 [38273023,55312351,63963007,67108351,127926013,303792127,398011903,401096887,442498807,536866807,1009450423,1822381927,2046816223,2147205121,2147483647,3209166847,3644763853,3673462783,4261412863,6117462061,6418333693,7289527711,8522760703,12734826193,14641823743,16374529663,32050050961,38201369113,38880645631,58109737837,68718952447,74708793343,77004334591,102680803327,102693339103,103057457311,116632443391,136348565503,206116487167,226559393791,232438951351,233264886781,272695050493,274842255487,308017338367,313532612461,338566906591,357623126911,407514437191,410723213311,410770222591,616034676727,622161531391,626983895623,627065224921] [])]
def sz10050 : Node := ⟨[61,73,127,211,6121,8191,24571],[],37779319599571370171597,76,25741⟩
def pz10050 : Plan := .jump 524220 [102967,131071,149503,262111,499711] [(⟨[73,127,6121,8191,24571,102967],[],302231621568570062346269,79,524221⟩,.tail 3),(⟨[73,127,211,6121,8191,24571,131071,499711],[],40564844871526729406105313961937,106,524221⟩,.exit),(⟨[61,73,127,211,6121,8191,24571,131071],[],4951773199235419059761390387,93,524221⟩,.exit),(⟨[127,211,6121,8191,24571,149503,499711],[],633826297305126859133125145417,100,524221⟩,.tail 9),(⟨[61,127,211,6121,8191,24571,149503],[],77371529014996144585811867,87,524221⟩,.exit),(⟨[73,127,211,6121,24571,262111,499711],[],9903564354594290662616694287,94,524221⟩,.jump 3184091166 [524221,524287,783487,786271,1048573,1554733,1728511,6241033,10368961,12535807,14349463,16777183,31545343,38273023,55312351,63963007,127926013,199005823,303792127,328048873,394902181,398011903,442498807,459182263,612366631,1001564671,1009450423,1224734431,1579608727,1585222381,1610283007,1769773471,1769996287,1822381927,2003129341,2046816223,2130434143,2147477503,2147483647,2449165183,2645055487,3027736903] []),(⟨[61,73,127,211,6121,24571,262111],[],1208933614889909828720237,81,524221⟩,.jump 1769773470 [524221,524287,569983,783487,786271,1048573,1554733,1728511,6241033,7995391,10368961,12535807,14349463,15990781,16777183,31545343,31981567,38273023,47962591,55312351,63463423,105439231,120266623,191850367,199005823,210878341,238654081,255852511,303792127,328048873,380703073,394902181,398011903,442498807,459182263,507707383,511703623,511705021,612366631,632506681,758709703,764684287,1001564671,1009450423,1023279391,1023408223,1023410041,1224734431,1265013241,1265013361,1534802911,1579608727,1585222381,1610283007,1687027711] [(⟨[524221,569983,1728511,6241033,12535807,16777183],[],174224571961683411890528439211065751962053,138,1769773471⟩,.tail 2),(⟨[524221,524287,1728511,199005823,459182263,1023410041],[],11417981547005457401290695277414043143520579261,154,1769773471⟩,.tail 4)]),(⟨[73,127,211,6121,8191,24571,499711],[],309487566826580474751129647,89,524221⟩,.jump 6241032 [524287,783487,786271,1048447,1048573,1554733,1728511,2096893] []),(⟨[61,73,127,211,6121,8191,24571],[],37779319599571370171597,76,524221⟩,.jump 2096892 [524287,569983,783487,786271,1048447,1048573,1554733,1728511] [])]
def sz10051 : Node := ⟨[73,127,6121,6143,8191,25741],[],18889694741554040584771,75,102967⟩
def pz10051 : Plan := .jump 783486 [131071,149503,262111,524221,524287] [(⟨[73,127,6121,6143,25741,131071,262111],[],79228215473339197253693709661,97,783487⟩,.tail 10),(⟨[73,127,6121,6143,8191,25741,131071,524287],[],1298077558810908294337486975449667,111,783487⟩,.jump 2096892 [783487,1048447,1048573,1554733,1572607] [(⟨[73,127,6143,25741,131071,524287,783487,1048447],[],21267655293746644569010075238022154933,125,2096893⟩,.tail 9),(⟨[73,127,6143,8191,25741,131071,783487,1048573],[],332307114002877256007085246638682271,119,2096893⟩,.tail 7),(⟨[73,127,8191,25741,131071,524287,783487,1572607],[],42535324109667352797248164464668245301,126,2096893⟩,.tail 3),(⟨[73,127,6143,8191,25741,131071,524287,783487],[],166153715458271868453781189010640949,118,2096893⟩,.tail 3),(⟨[73,6143,25741,131071,1048447,1048573,1554733],[],664614014901422796087037395184245619,120,2096893⟩,.jump 51530825766 [67108351,100646911,199005823,210870271,536866807,612366631,1836806143,2147477503,2147483647,3220676611,6441353221,6747848671,8588877823,12882804607,13495697407,29388898303,39186755071] []),(⟨[73,127,6121,25741,131071,1048447,1048573,1572607],[],85070594529288367292673389486426346569,127,2096893⟩,.jump 68718952446 [33292033,38273023,67108351,210870271,229600621,303792127,398011903,459201241,536866807,612366631,1909158487,2147477503,2147483647,3209166847,3818316973,4260888607,4261412863,6391074847,6418333693,6747848671,7347219871,8522760703,8588877823,12882796543,13495697407,14641823743,14694439741,19251854893,39186755071,40020407893,58109737837,61574119423] []),(⟨[73,127,6121,6143,25741,131071,1048447,1048573],[],332307221189666865452648138800804681,119,2096893⟩,.jump 227807010 [2096893,3120643,4194271,12535807,25161727,33292033,33554167,38273023,49930303,67108351,100646911,210870271] [(⟨[73,25741,1048447,1048573,3120643,12535807,33554167],[],696898287696669674749619415765888416369477,140,227807011⟩,.tail 5)]),(⟨[73,25741,131071,524287,1048447,1554733,1572607],[],85070620941971577483611111127185710289,127,2096893⟩,.tail 12),(⟨[73,6143,25741,131071,524287,1048447,1554733],[],332307324364276262589332907493290961,119,2096893⟩,.jump 38273022 [2096893,4194271,16777183,25161727,33554167] []),(⟨[73,127,6121,25741,131071,524287,1048447,1572607],[],42535337829580782857057976272200419011,126,2096893⟩,.jump 210870270 [2096893,4194271,12535807,16777183,33292033,33554167,38273023,67108351] []),(⟨[73,127,6121,6143,25741,131071,524287,1048447],[],166153769051717783966946063600204739,118,2096893⟩,.jump 25161726 [2096893,3120643,4194271,12535807,16777183] []),(⟨[73,8191,25741,131071,1048573,1554733,1572607],[],1329228452370649636229353631469747443,121,2096893⟩,.jump 210870270 [4194271,33554167,38273023,67108351,199005823] []),(⟨[73,127,6121,6143,8191,25741,131071,1048573],[],2596152641730637118445320464379593,112,2096893⟩,.tail 3)]),(⟨[73,127,6121,6143,8191,25741,131071],[],2475891179470229653486519741,92,783487⟩,.jump 25161726 [783487,1048447,1554733,1572607,2096893,3120643,4194271,12535807] []),(⟨[127,6121,6143,25741,149503,262111],[],1237942031199719947561514101,91,783487⟩,.jump 25161726 [783487,1554733,1572607,3120643,12535807] []),(⟨[127,6121,6143,8191,25741,149503,524287],[],20282480934458216646602318882347,105,783487⟩,.jump 16777182 [783487,1048447,1048573,1554733,1572607,2096893,3120643,12535807] []),(⟨[127,6121,6143,8191,25741,149503],[],38685836067761009993767381,86,783487⟩,.jump 3120642 [783487,1048447,1554733,1572607,2096893] []),(⟨[73,127,6121,6143,25741,524221,524287],[],633828141508515977697906925687,100,783487⟩,.jump 12535806 [783487,1048573,1554733,1572607,3120643] []),(⟨[73,127,6121,6143,25741,262111,524287],[],316914675297133520844025863517,99,783487⟩,.jump 12535806 [783487,1048573,1554733,1572607,3120643] [])]
def sz10052 : Node := ⟨[61,73,127,211,6121,6143,8191],[],9445214289209512309801,74,25741⟩
def pz10052 : Plan := .jump 102966 [25741,31231,51481,53593,74167] [(⟨[73,127,6121,6143,8191,25741],[],18889694741554040584771,75,102967⟩,.exit),(⟨[73,6121,6143,8191,31231,53593],[],9671409292685404615042999,84,102967⟩,.jump 109758462 [12535807,18238903,25161727,38273023,100646911] []),(⟨[211,6121,6143,8191,31231,74167],[],38685837407521853130405667,86,102967⟩,.jump 52717926 [262111,524221,524287,783487,1048447,1048573,1572607,1728511,2096893,12535807,16777183,25161727] []),(⟨[73,127,211,6121,6143,8191,31231],[],4835794876496758671268771,83,102967⟩,.jump 1769773470 [131071,149503,262111,524221,524287,783487,1048447,1048573,1554733,1572607,1728511,2096893,3120643,4194271,12535807,16777183,18238903,25161727,31545343,33292033,33554167,38273023,49930303,52717927,55312351,67108351,100646911,145911223,151895047,199005823,227807011,229600621,252361063,303792127,328048873,394902181,398011903,401096887,442444633,442498807,455614021,459201241,532610821,536866807,612366631,792643321,911228047,1001564671,1009327783,1009450423,1073733343,1224734431,1396956031,1513930063,1579608727] [(⟨[211,6143,31231,131071,524287,783487,2096893,151895047],[],178405962061923361615116109139315879377829839,148,1769773471⟩,.jump 8186956800 [1769996287,2147483647,3220676611,5309124607,6441353221] []),(⟨[211,31231,149503,1048573,4194271,12535807,100646911,532610821],[],748288839736166309991174855176028871266814552922621,170,1769773471⟩,.jump 137437872126 [1769996287,2147477503,2147483647,6418333183,7079929447,12882804607,17043546271,37353025543] []),(⟨[127,211,31231,149503,1048573,2096893,4194271,12535807,100646911],[],374144420570555589118519291557010716292929279739211,169,1769773471⟩,.jump 6418333182 [1769996287,2030764543,2147477503,2147483647,4261412863] []),(⟨[149503,1048573,2096893,25161727,52717927,398011903,1073733343],[],47890485725232404801696848605850088950374322082513279,176,1769773471⟩,.tail 3),(⟨[6121,149503,1048573,25161727,52717927,532610821,1073733343],[],187072209982969485350399555915740853593753658351441,168,1769773471⟩,.jump 102693339102 [2147477503,2147483647,3209166847,6418333693,17043546271] []),(⟨[211,31231,131071,149503,524287,1572607,2096893,199005823],[],11417981558483452159945132853309120743902317831,154,1769773471⟩,.jump 68718952446 [1769996287,2147483647,8186956801,12882796543,37353025543] []),(⟨[31231,131071,149503,524287,2096893,25161727,55312351,199005823],[],47890485700264415171607324892025310945198315944508131,176,1769773471⟩,.tail 3)]),(⟨[61,73,6121,6143,8191,53593],[],18890076105594111028069,75,102967⟩,.jump 524286 [131071,149503,262111,499711,524221] []),(⟨[61,211,6121,6143,8191,74167],[],75560695522360252343977,77,102967⟩,.jump 524286 [102967,131071,262111,499711,524221] []),(⟨[61,73,127,211,6121,6143,8191],[],9445214289209512309801,74,102967⟩,.jump 524220 [102967,131071,149503,262111,499711] [])]
def sz10053 : Node := ⟨[61,73,127,211,24481,131071,786271],[],77371322341645479687208577,87,1728511⟩
def pz10053 : Plan := .jump 8187218910 [1728511,4194271,7995391,12534271,14296903,15990781,31545343,31981567,33292033,33554167,38273023,47786911,55312351,63463423,67108351,105439231,114375223,120266623,191147647,200548351,210878341,238654081,255850591,255852511,303792127,442498807,459182263,507707383,511701181,511705021,536866807,802193407,872111143,1001564671,1009450423,1023410041,1073733343,1610283007,1687027711,1769996287,1950875281,2003129341,2046820351,2147483647,3058362367,3660007423,3818465311,4061658373,4261412863,4898908381,6116724247,6417498301,7079929447,7320014263,8187218821] []
def sz10054 : Node := ⟨[61,73,127,211,24481,24571],[],18446924935844562587,65,25741⟩
def pz10054 : Plan := .jump 1728510 [102967,131071,149503,499711,524287,569983,786271,1048573] [(⟨[73,127,24481,24571,102967],[],147573966270616663499,68,1728511⟩,.tail 3),(⟨[73,127,211,24481,24571,131071,499711],[],19807044073597416943127500727,95,1728511⟩,.tail 8),(⟨[61,73,127,211,24481,24571,131071,524287],[],1267650939621229681052750022299,101,1728511⟩,.jump 536866806 [4194271,6241033,7995391,10368961,12534271,14296903,14349463,15990781,16777183,31545343,31981567,33292033,33554167,38273023,47786911,47962591,63463423,67108351,105439231,114375223,120266623,191147647,191850367,200548351,238654081,255850591,255852511,303792127,380703073,507707383,511701181,511705021] [(⟨[211,24481,524287,4194271,38273023,380703073],[],42535295888878555471534554071018339021,126,536866807⟩,.tail 3),(⟨[61,127,211,24481,24571,524287,4194271,38273023],[],21267648000303412944466466431774633949,125,536866807⟩,.jump 13390782462 [632506681,802193407,1023408223,1265013361,1687027711,1769996287,2046820351,2147483647,3058362367,4261412863,7079929447,8187265783] []),(⟨[73,127,211,24571,524287,4194271,47786911],[],1298074225520882537839014723468329,111,536866807⟩,.tail 2),(⟨[211,524287,4194271,47962591,200548351,303792127],[],348449143791772907179498040189865645324653,139,536866807⟩,.tail 2),(⟨[73,127,211,524287,4194271,47962591,200548351],[],10633824003258407754790585243179275669,124,536866807⟩,.jump 2147483646 [1001564671,1224734431,1534802911,1769996287,2003129341] []),(⟨[211,24481,524287,4194271,47962591,303792127],[],42535296085114120637478048981255901043,126,536866807⟩,.jump 137437872126 [802193407,1534802911,1769996287,2147483647,7079929447] []),(⟨[73,127,211,24481,524287,4194271,47962591],[],1298074225620379597362175854232139,111,536866807⟩,.jump 2003129340 [802193407,1001564671,1224734431,1534802911,1769996287] []),(⟨[61,211,131071,524287,6241033,12534271,38273023],[],680564734927129598214786842041029681791,130,536866807⟩,.tail 7),(⟨[73,524287,6241033,12534271,67108351,105439231],[],5444517888904941768778851065071549236881,133,536866807⟩,.jump 14579053086 [536866807,1224734431,2147483647,4898937727,7320014263] []),(⟨[524287,6241033,12534271,67108351,120266623],[],85070592113610804601255684217792293001,127,536866807⟩,.tail 3),(⟨[524287,6241033,67108351,105439231,114375223],[],680564736856902868577356125492212242961,130,536866807⟩,.tail 3),(⟨[61,24481,6241033,16777183,31545343,67108351],[],85070591840615954142071875491207126299,127,536866807⟩,.jump 97867595742 [802193407,2046820351,2147483647,3058362367,8187218821] []),(⟨[73,211,24481,6241033,16777183,31981567,67108351],[],21778071520614280919631199305978185143613,135,536866807⟩,.tail 6),(⟨[211,131071,6241033,16777183,38273023,47786911],[],1361129468833779338488763882135925090539,131,536866807⟩,.tail 2),(⟨[211,6241033,16777183,38273023,67108351,191147647],[],2787593154383253988782210434851202886580043,142,536866807⟩,.tail 3),(⟨[61,211,6241033,16777183,38273023,67108351,200548351],[],178405961924278621004061498342736606250110559,148,536866807⟩,.jump 8187218820 [536866807,1687027711,1769996287,2046820351,2147483647] []),(⟨[61,211,24481,6241033,16777183,38273023,67108351],[],21778071632552415855069431814617786897729,135,536866807⟩,.jump 2147483646 [536866807,802193407,1687027711,1769996287,2046820351] []),(⟨[73,524287,10368961,33292033,200548351,511705021],[],348449145585603692998473215651763406973861,139,536866807⟩,.tail 3),(⟨[127,24481,524287,10368961,38273023,67108351,255852511],[],2854495389072153936785319328898191823080727039,152,536866807⟩,.tail 3),(⟨[127,24481,524287,7995391,10368961,38273023,67108351],[],89202981257154822048191315559918983240048159,147,536866807⟩,.jump 32493269022 [536866807,802193407,2147483647,4261412863,16374560767] []),(⟨[73,127,211,24571,131071,524287,12534271,15990781],[],170141183519081444550073472319177072389,128,536866807⟩,.tail 5),(⟨[73,127,211,24571,131071,7995391,12534271,16777183],[],2722258944284979855363000283608440755511,132,536866807⟩,.jump 4261412862 [1001564671,1769996287,1822381927,2003129341,2147483647,3027736903,3644763853,3673462783] []),(⟨[211,24571,524287,12534271,33292033,38273023,511705021],[],5708990775690695296338832432760988412297070051,153,536866807⟩,.tail 2),(⟨[127,211,24571,131071,524287,15990781,114375223],[],21267647963128466357946745184528459909,125,536866807⟩,.jump 68718952446 [1769996287,2147483647,4061658373,4261412863,8522760703] []),(⟨[127,211,24571,131071,16777183,114375223,255852511],[],10889035746480665955568334237870924969111,134,536866807⟩,.tail 2),(⟨[127,211,131071,14349463,16777183,200548351,511705021],[],22300745254704551037108762079586545981089281,145,536866807⟩,.jump 130996485246 [1023410041,1769996287,2147483647,3644763601,4261412863,8522760703,32749121311,68718952447] []),(⟨[127,211,24481,131071,14349463,16777183,511705021],[],2722258955798754555401253857581497801311,132,536866807⟩,.jump 4261412862 [802193407,1023410041,1769996287,2147483647,3644763601] []),(⟨[73,127,211,24571,15990781,16777183,67108351,200548351],[],44601490425311376086437098466245916578788261,146,536866807⟩,.tail 4),(⟨[211,24481,24571,15990781,16777183,67108351,303792127],[],178405962003572989413956958752193989630365667,148,536866807⟩,.jump 206116487166 [536866807,802193407,1769996287,2147483647,113278896487] []),(⟨[73,127,211,24481,24571,15990781,16777183,67108351],[],5444517901331673367745948744062055557691,133,536866807⟩,.jump 4261412862 [536866807,802193407,1001564671,1769996287,1822381927,2003129341,2147483647,3027736903,3644763853,3660007423,3673462783,4061658373] []),(⟨[73,127,131071,10368961,12534271,16777183,31981567],[],21778071496837233151348687766333353940567,135,536866807⟩,.jump 102680748030 [2147483647,4261412863,7320014263,8522760703,68718952447] []),(⟨[61,73,10368961,12534271,16777183,33292033],[],83076749891821184352588820629883589,117,536866807⟩,.jump 7320014262 [1265013241,2046820351,2147483647,5060052967,6116724247] []),(⟨[73,10368961,12534271,16777183,63463423,67108351],[],174224572080910069797285401017726492028969,138,536866807⟩,.tail 3),(⟨[61,10368961,16777183,33292033,114375223],[],10384593747826908700626495923287109,114,536866807⟩,.tail 3),(⟨[10368961,16777183,63463423,67108351,114375223],[],21778071533914883394287421335054266750889,135,536866807⟩,.tail 3)]),(⟨[127,211,24481,24571,131071,569983],[],309485140005478687270136447,89,1728511⟩,.jump 33554166 [4194271,6241033,10368961,12534271,33292033] []),(⟨[61,73,127,211,24481,131071,786271],[],77371322341645479687208577,87,1728511⟩,.exit),(⟨[61,73,127,211,24481,24571,131071],[],2417856898266082662840677,82,1728511⟩,.jump 12534270 [1728511,4194271,6241033,7995391,10368961] []),(⟨[127,211,24481,24571,149503,499711],[],309485354757014432651255807,89,1728511⟩,.tail 3),(⟨[61,127,211,24481,24571,149503,1048573],[],39614091345820365323144658761,96,1728511⟩,.tail 7),(⟨[61,127,211,24481,24571,149503,524287],[],19807064562434968165473976259,95,1728511⟩,.jump 47786910 [1728511,6241033,7995391,10368961,12534271,15990781,16777183,31981567] [])]
def sz10055 : Node := ⟨[61,73,127,211,12241,24571],[],9223839227959368107,64,25741⟩
def pz10055 : Plan := .jump 131070 [25741,31231,49141,51481,53593,74167,97927,102967] [(⟨[73,127,24571,25741,97927],[],147574187567010135359,68,131071⟩,.tail 2),(⟨[73,127,12241,24571,25741],[],18446961818576807897,65,131071⟩,.jump 1604445942 [131071,149503,391711,524287,783421,786271,1048573,1566847,3109213,4194271,6241033,6267367,14349463,16777183,33292033,33554167,38273023,67108351,100278271,151895047,200555743,210870271,226972621,303792127,459182263,536866807,612366631,802224127,1073733343,1224734431,1396956031,1585222381] [(⟨[127,783421,14349463,210870271,1073733343],[],83076749864718285971004146278933541,117,1604445943⟩,.tail 3),(⟨[127,783421,14349463,33554167,210870271],[],2596148435690317177218208340518829,112,1604445943⟩,.tail 3),(⟨[73,6241033,67108351,200555743,210870271],[],332306999182863677327121481976681039,119,1604445943⟩,.jump 233264849406 [1604445943,2147483647,6747848671,14579053087,117124553911] []),(⟨[73,25741,786271,1048573,33292033,100278271],[],1329227997935313614840445227011667969,121,1604445943⟩,.tail 6),(⟨[127,12241,25741,786271,1048573,38273023,67108351],[],21778071495961316227191270450245978804681,135,1604445943⟩,.tail 4),(⟨[127,131071,786271,1048573,38273023,100278271,210870271],[],2854495387651783636155335866298180432101756061,152,1604445943⟩,.tail 8),(⟨[127,25741,786271,1566847,16777183,38273023,1073733343],[],713623847917595120626855776067927960495161581,150,1604445943⟩,.tail 4)]),(⟨[211,12241,24571,31231,74167],[],37779126414697992706169,76,131071⟩,.tail 6),(⟨[73,127,211,24571,31231,97927],[],37779250003963207971359,76,131071⟩,.tail 10),(⟨[73,127,211,12241,24571,31231],[],4722454474236049595897,73,131071⟩,.jump 459182262 [131071,149503,391711,524287,783421,786271,1048573,1566847,1728511,3109213,4194271,6241033,6267367,10368961,14349463,16777183,18238903,31545343,33292033,33554167,38273023,52717927,55312351,67108351,100278271,145911223,151895047,200555743,226972621,252361063,303792127,442498807] []),(⟨[61,73,49141,53593,97927],[],295148327732205129671,69,131071⟩,.composite),(⟨[61,73,12241,49141,53593],[],36893917711866216593,66,131071⟩,.composite),(⟨[61,211,49141,74167,97927],[],1180599421677424803443,71,131071⟩,.composite),(⟨[12241,49141,74167,102967],[],1180600011781175768213,71,131071⟩,.composite),(⟨[61,211,12241,49141,74167],[],147576434698840534469,68,131071⟩,.composite),(⟨[73,127,49141,97927,102967],[],1180603873953274919843,71,131071⟩,.composite),(⟨[61,73,127,211,49141,97927],[],147576917475041532659,68,131071⟩,.composite),(⟨[73,127,12241,49141,102967],[],147576991239004955669,68,131071⟩,.composite),(⟨[61,73,127,211,12241,49141],[],18447303060565353797,65,131071⟩,.composite),(⟨[61,73,24571,53593,97927],[],147577166942227717001,68,131071⟩,.jump 7995390 [131071,149503,499711,524287,569983,786271,1048573,4194271] []),(⟨[61,73,12241,24571,53593],[],18447334244282061983,65,131071⟩,.jump 569982 [131071,149503,391711,499711,524287] []),(⟨[24571,74167,97927,102967],[],4722447921939962367341,73,131071⟩,.tail 4),(⟨[73,127,24571,97927,102967],[],590313949388614762733,70,131071⟩,.tail 4),(⟨[61,73,127,211,24571,97927],[],73789960303600771229,67,131071⟩,.tail 3)]
def sz10056 : Node := ⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,6144⟩
def pz10056 : Plan := .jump 25740 [8191,9343,12241,15493,16381,18541,24481,24571] [(⟨[61,73,127,211,6121,8191,24571],[],37779319599571370171597,76,25741⟩,.exit),(⟨[61,73,127,211,6121,6143,8191],[],9445214289209512309801,74,25741⟩,.exit),(⟨[211,6121,6143,9343,15493],[],295148338781237451319,69,25741⟩,.jump 25161726 [783487,1572607,1728511,1983103,12535807] []),(⟨[61,127,211,6121,9343,24571],[],590310753732036852197,70,25741⟩,.jump 105439230 [49141,53593,102967,131071,499711,524287,783487,786271,1048573,1554733,1572511,1728511,4194271,6241033,6290047,7995391,10368961,12535807,12561973,12580093,15990781,16777183,31981567,33292033,33554167,47962591,50320351,55312351,60964741,63463423,63963007,67108351] [(⟨[127,211,9343,49141,1048573,12535807,63963007],[],2658456012178907136161302052244172979,122,105439231⟩,.composite),(⟨[127,211,9343,783487,1048573,1572511,15990781],[],1329228001679292162506220429562588427,121,105439231⟩,.tail 7),(⟨[61,127,9343,783487,1048573,1728511,12580093],[],332307002589470842012457522743817381,119,105439231⟩,.jump 2147483646 [210878341,306151423,511703623,2046820351,2147477503] []),(⟨[9343,1048573,1554733,15990781,50320351,55312351],[],174224575539251608602229059357473331147179,138,105439231⟩,.tail 4)]),(⟨[61,127,211,6121,6143,9343],[],147583694606483349601,68,25741⟩,.tail 13),(⟨[73,211,6143,12241,15493],[],4611809641118640889,63,25741⟩,.jump 6267366 [97927,131071,149503,391711,524287,783421,1048573,1566847,1572607,1728511,1983103,4194271] [(⟨[211,6143,15493,97927,149503,524287,4194271],[],166153521139783167278614941525963001,118,6267367⟩,.tail 7)]),(⟨[61,211,6143,12241,18541],[],4611858573261830101,63,25741⟩,.tail 10),(⟨[61,73,127,211,24481,24571],[],18446924935844562587,65,25741⟩,.exit),(⟨[61,73,127,211,6143,24481],[],4611918923971069471,63,25741⟩,.tail 12),(⟨[61,73,127,211,12241,24571],[],9223839227959368107,64,25741⟩,.exit),(⟨[61,73,127,211,6143,12241],[],2306053655828187631,62,25741⟩,.jump 1728510 [25741,31231,51481,53593,74167,97927,102967,131071,149503,391711,499711,524287,569983,783421,1048573,1566847,1572607] []),(⟨[73,211,6121,15493,24571],[],9223997382553482773,64,25741⟩,.tail 4),(⟨[61,211,6121,18541,24571],[],9224095250851574657,64,25741⟩,.jump 783486 [25741,31231,49141,51481,102967,131071,499711,524287] []),(⟨[61,211,6121,6143,18541],[],2306117664156168781,62,25741⟩,.tail 3),(⟨[61,73,127,211,6121,24571],[],4612296374016770867,63,25741⟩,.jump 149502 [25741,31231,49141,51481,53593,74167,102967,131071] []),(⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,25741⟩,.jump 102966 [25741,31231,51481,53593,74167] [])]
def sz10057 : Node := ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩
def pz10057 : Plan := .next [(6143,.exit),(8191,.exit),(9343,.tail 7),(12241,.tail 5),(15493,.tail 1),(18541,.tail 2),(25741,.tail 1),(26717,.tail 1),(28031,.tail 1),(31231,.tail 1)]
def sz10058 : Node := ⟨[61,73,127,211,3061],[1],281615515898271,49,3062⟩
def pz10058 : Plan := .next [(6121,.exit),(6143,.jump 24570 [8191,9343,15493,16381,18541] [(⟨[211,3061,6143,8191,9343,15493],[],1208977502285857207163989,81,24571⟩,.tail 10),(⟨[61,127,211,3061,6143,9343,16381],[],1208981732172633275311321,81,24571⟩,.tail 12),(⟨[61,127,211,3061,6143,8191,9343],[],604527768037729024972531,80,24571⟩,.jump 262110 [24571,25741,31231,49141,51481,53593,102967,131071] [(⟨[127,3061,8191,9343,25741,49141],[],9671478110648952959140187,84,262111⟩,.composite),(⟨[127,3061,8191,9343,24571,51481,131071],[],1267651479949162386448018947167,101,262111⟩,.jump 50145300 [4194271,6241033,6589567,33292033,33554167] []),(⟨[127,3061,8191,9343,24571,51481],[],9671487056245564514255777,84,262111⟩,.jump 6589566 [262111,524221,524287,786271,1048447,1048573,2096893,6241033] []),(⟨[127,211,3061,8191,9343,31231,49141,131071],[],324520694790633578868250553758277,109,262111⟩,.composite),(⟨[3061,8191,9343,24571,31231,53593,131071],[],324521243367375613737265192012703,109,262111⟩,.jump 16777182 [262111,524221,524287,786271,1048447,1048573,2096893,4194271] [])]),(⟨[73,211,3061,6143,15493,16381],[],18891142102041859410889,75,24571⟩,.jump 786270 [24571,49141,131071,149503,524287] []),(⟨[61,211,3061,6143,16381,18541],[],18891342540512281760101,75,24571⟩,.tail 9),(⟨[61,73,127,211,3061,6143,16381],[],9446180718035131017631,74,24571⟩,.jump 569982 [24571,25741,31231,49141,51481,53593,74167,102967,131071,149503,499711,524287] []),(⟨[61,211,3061,6143,8191,18541],[],9446247893860942549111,74,24571⟩,.jump 102966 [24571,25741,31231,49141,51481] []),(⟨[61,73,127,211,3061,6143,8191],[],4723378686369926021941,73,24571⟩,.jump 131070 [24571,25741,31231,49141,51481,53593,74167,102967] []),(⟨[61,127,211,3061,6143,9343],[],73803902824774633741,67,24571⟩,.jump 53592 [24571,25741,31231,49141,51481] [])]),(8191,.tail 5),(9343,.tail 2),(15493,.tail 1),(18541,.tail 1),(25741,.tail 1),(26717,.tail 1),(28031,.tail 1),(31231,.tail 1)]
def sz10059 : Node := ⟨[211,1531,16381,18541,131071,499423,524287],[1],2596150287235964603781445865580501,112,524288⟩
def pz10059 : Plan := .next [(1728511,.next [(9492991,.next [(33548287,.tail 4),(55312351,.tail 3),(63926143,.next [(67108351,.next [(805300211,.tail 3),(805304831,.tail 4),(1327496447,.tail 6),(2147483647,.next [(2408054783,.tail 2),(3210739711,.next [(3221219327,.jump 906237575166 [8182546303,12884877307,25685917687,56629477381,102743670751,206158036927,226559393791,311066329087] []),(8182546303,.tail 1),(24547638911,.tail 1),(25685917687,.tail 1),(38528876531,.tail 1)]),(3221219327,.tail 3),(8182546303,.tail 1),(24547638911,.tail 1)]),(2408054783,.tail 1),(3210739711,.tail 4),(3221219327,.tail 1),(8182546303,.tail 1)]),(75251711,.tail 2),(402650111,.tail 1),(805304831,.tail 1)]),(67108351,.tail 4),(75251711,.tail 1),(402650111,.tail 1)]),(16777183,.next [(33548287,.next [(55312351,.next [(63926143,.next [(75251711,.tail 3),(100663097,.tail 9),(151887871,.next [(303775741,.next [(402650111,.jump 38883294846 [2147483647,2430205927,3210739711,8182546303,25685917687] []),(442498807,.tail 6),(2147483647,.tail 2),(2408054783,.tail 1),(2430205927,.tail 1),(3210739711,.tail 1)]),(402650111,.tail 3),(442498807,.tail 2),(2147483647,.tail 1),(2408054783,.tail 1)]),(402650111,.tail 3),(442498807,.tail 2),(607551487,.tail 1)]),(67108351,.next [(75251711,.tail 4),(100663097,.jump 102743670780 [442498807,536866807,607551487,2147483647,2430205951,3210739711,4860411901,25685917687,25769752831,51371835391,58135083007,102743670751] []),(151887871,.next [(303775741,.next [(442498807,.next [(536866807,.tail 5),(805300211,.jump 51371835390 [2147483647,2430205927,3210739711,25685917687,38883294847] []),(2147483647,.tail 3),(2408054783,.tail 2),(2430205927,.tail 2),(3210739711,.tail 1),(6441271103,.tail 1)]),(536866807,.tail 4),(805300211,.tail 3),(2147483647,.tail 2),(2408054783,.tail 1),(2430205927,.tail 1),(3210739711,.tail 1)]),(442498807,.tail 3),(536866807,.tail 1),(805300211,.tail 1),(2147483647,.tail 1),(2408054783,.tail 1)]),(442498807,.tail 3),(536866807,.tail 2),(607551487,.tail 1),(805300211,.tail 1)]),(75251711,.jump 2430205926 [151887871,303775741,442498807,607551487,2147483647] []),(100663097,.tail 4),(151887871,.tail 3),(402650111,.tail 1),(442498807,.tail 1),(607551487,.tail 1)]),(63926143,.next [(67108351,.next [(75251711,.jump 8182546302 [536866807,607551487,2147483647,2430205951,4860411901] []),(100663097,.tail 9),(151887871,.tail 5),(536866807,.tail 1),(607551487,.tail 1),(805300211,.tail 1)]),(75251711,.tail 3),(100663097,.tail 3),(151887871,.tail 2),(402650111,.tail 1),(607551487,.tail 1)]),(67108351,.tail 5),(75251711,.tail 2),(100663097,.tail 2),(151887871,.tail 1),(402650111,.tail 1)]),(55312351,.next [(63926143,.next [(67108351,.next [(75251711,.jump 4860411900 [151887871,303775741,442498807,536866807,607551487,2147483647,2430205927,2430205951] []),(100663097,.jump 2147483646 [151887871,303775741,442498807,536866807,607551487] []),(151887871,.tail 3),(442498807,.tail 1),(536866807,.tail 1),(607551487,.tail 1)]),(75251711,.tail 3),(100663097,.tail 2),(151887871,.tail 1),(402650111,.tail 1),(442498807,.tail 1)]),(67108351,.tail 4),(75251711,.tail 1),(100663097,.tail 1),(151887871,.tail 1)]),(63926143,.tail 4),(67108351,.tail 2),(75251711,.tail 1),(100663097,.tail 1),(151887871,.tail 1)]),(33548287,.tail 5),(55312351,.tail 4),(63926143,.tail 2),(67108351,.tail 1),(75251711,.tail 1)]),(2373247,.next [(3876491,.tail 4),(4194271,.next [(33548287,.tail 4),(33554167,.next [(63926143,.next [(124047743,.tail 3),(201325001,.jump 8182546302 [661587967,805300003,1769996287,2147483647,3210739711] []),(455663423,.tail 3),(661587967,.tail 2),(663627071,.tail 1),(663747341,.tail 1),(805300007,.tail 1),(805304831,.tail 1),(1073733343,.tail 1),(1769996287,.tail 1)]),(75251711,.tail 1),(124047743,.tail 1),(201325001,.tail 1),(455663423,.tail 1),(661587967,.tail 1),(663627071,.tail 1),(663747341,.tail 1)]),(63926143,.tail 2),(75251711,.tail 1),(124047743,.tail 1)]),(4746493,.next [(16777183,.next [(63926143,.next [(124047743,.tail 2),(402650111,.jump 8182546302 [607551103,661587967,1769996287,2147483647,3210739711] []),(607551103,.tail 2),(661587967,.tail 1),(663627071,.tail 1),(1769996287,.tail 1),(2147483647,.tail 1)]),(67108351,.tail 5),(75251711,.tail 2),(100663097,.tail 3),(124047743,.tail 1),(402650111,.tail 1),(607551103,.tail 1),(661587967,.tail 1),(663627071,.tail 1)]),(33548287,.tail 6),(63926143,.tail 3),(67108351,.tail 2),(75251711,.tail 1),(124047743,.tail 1)]),(16777183,.tail 2),(33548287,.tail 1),(63926143,.tail 1),(67108351,.tail 1)]),(2996537,.jump 33548286 [3135487,4194271,9492991,11986147,16777183] [(⟨[211,16381,18541,131071,2996537,3135487,16777183],[],340282368081391542222937685136380387389,129,33548287⟩,.jump 68718952446 [607551487,767113471,1769996287,2147483647,2430205951,2529077227,4294148101,4860411901,6136907767,10116308911,28314755071,49095262207] []),(⟨[211,16381,18541,131071,524287,2996537,3135487],[],10633824636370034677301745479386942621,124,33548287⟩,.tail 9),(⟨[211,1531,16381,524287,2996537,4194271,9492991],[],85070594978519032407120511705924798123,127,33548287⟩,.jump 1769996286 [33548287,33554167,661587967,767113471,1073733343] []),(⟨[211,1531,16381,18541,4194271,11986147,16777183],[],21267647942976997471316669159547049067,125,33548287⟩,.tail 7),(⟨[211,1531,16381,18541,524287,4194271,11986147],[],664614037832190366716760645911261963,120,33548287⟩,.jump 661587966 [33548287,33554167,151887871,303775741,607551487] [(⟨[211,1531,18541,524287,11986147,33548287,33554167],[],10889035746743485041688100089635302181377,134,661587967⟩,.tail 8)]),(⟨[211,1531,16381,18541,2996537,4194271,16777183],[],5316912429332333657488669032120299857,123,33548287⟩,.jump 661587966 [33548287,33554167,151887871,303775741,607551487] [])]),(3135487,.next [(3145721,.jump 38883294846 [33548287,63926143,67108351,100335583,151887871,201326143,303775741,536866807,607551487,1769996287,2147483647,2430205927,2430205951,4294148101,4860411901,8182546303,28314755071] []),(4194271,.next [(7119743,.tail 4),(9492991,.next [(33548287,.tail 3),(33554167,.next [(63926143,.next [(201325001,.jump 311066329086 [805300003,1769996287,2147483647,8182546303,28314755071] []),(663627071,.tail 2),(663747341,.tail 2),(805300007,.tail 1),(805304831,.tail 3),(1073733343,.tail 3),(1204027007,.tail 1),(1769996287,.tail 1),(2147483647,.tail 1)]),(100335583,.tail 3),(201325001,.tail 1),(663627071,.tail 1),(663747341,.tail 1),(805300007,.tail 1),(805304831,.tail 1)]),(37625843,.tail 3),(63926143,.tail 2),(100335583,.tail 1)]),(16777183,.next [(18812921,.tail 7),(33548287,.next [(33554167,.next [(37625843,.tail 8),(63926143,.next [(100335583,.next [(100663097,.jump 4860411900 [607551487,1073733343,1769996287,2147483647,2430205951] []),(151887871,.next [(201325001,.jump 906238099032 [805300003,1769996287,2147483647,8182546303,205487273983] []),(303775741,.next [(805300007,.jump 128193362700 [1769996287,2147483647,2430205927,8182546303,38883294847] []),(1073733343,.tail 5),(1769996287,.tail 3),(2147483647,.tail 2),(2430205927,.tail 1),(4816107983,.tail 1)]),(805300007,.tail 2),(1073733343,.tail 2),(1769996287,.tail 1),(2147483647,.tail 1)]),(201325001,.wide),(607551487,.tail 1),(805300007,.tail 1),(1073733343,.tail 1)]),(100663097,.jump 2147483646 [151887871,303775741,607551487,1073733343,1769996287] []),(151887871,.tail 4),(201325001,.tail 1),(607551487,.tail 1),(805300007,.tail 1)]),(100335583,.tail 4),(100663097,.tail 2),(151887871,.tail 2),(201325001,.tail 1)]),(37625843,.tail 4),(63926143,.tail 4),(100335583,.tail 2),(100663097,.tail 1),(151887871,.tail 1)]),(33554167,.tail 5),(37625843,.tail 2),(63926143,.tail 3),(100335583,.tail 1),(100663097,.tail 1),(151887871,.tail 1)]),(18812921,.jump 607551486 [33548287,33554167,63926143,151887871,303775741] []),(33548287,.tail 4),(33554167,.tail 3),(37625843,.tail 1),(63926143,.tail 1),(100335583,.tail 1)]),(7119743,.jump 67108350 [16777183,28478971,33548287,56957941,63926143] []),(9492991,.tail 4),(16777183,.tail 2),(18812921,.tail 1),(33548287,.tail 1),(37625843,.tail 1)]),(3145721,.tail 10),(3876491,.jump 303775740 [4194271,9492991,16777183,33548287,33554167,63926143,67108351,151887871] []),(4194271,.next [(7119743,.jump 63926142 [16777183,28478971,33548287,33554167,56957941] []),(9492991,.tail 2),(16777183,.tail 1),(33548287,.tail 1),(33554167,.tail 1)]),(7119743,.tail 1),(9492991,.tail 1),(16777183,.tail 1)]
def sz10060 : Node := ⟨[211,1531,16381,18541,131071,499423],[1],4951773145693035691866183723,93,499424⟩
def pz10060 : Plan := .next [(524287,.exit),(648191,.tail 12),(786431,.tail 13),(1175807,.jump 33548286 [1728511,2373247,4194271,4746493,9492991] []),(1728511,.next [(2373247,.next [(2996537,.jump 33554166 [3135487,4194271,4746493,11986147,33548287] []),(3135487,.tail 3),(4194271,.tail 1),(4746493,.tail 1)]),(2996537,.tail 2),(3135487,.tail 1),(4194271,.tail 1),(7119743,.tail 1)]),(2373247,.tail 4),(2996537,.tail 1),(3135487,.tail 1),(3876491,.tail 1),(4194271,.tail 1)]
def sz10061 : Node := ⟨[211,1531,15607,16381,18541,131071],[1],154743220646288232706454307,88,131072⟩
def pz10061 : Plan := .next [(393143,.tail 6),(499423,.exit),(524287,.next [(648191,.jump 38883294846 [1048573,2373247,2592763,3135487,4194271,4746493,9492991,16777183,20742103,33548287,33554167,47788633,67108351,100335583,151887871,303775741,536866807,578738773,607551103,607551487,1073733343,2147477503,2147483647,2430205927,2430205951,3210739711,4294148101,4629910183,4860411901,12842857801,25685917687,31756161223] []),(786431,.jump 2147477502 [1048573,1728511,2373247,3135487,4194271,4746493,9492991,16777183,33548287,33554167,47788633,55312351,67108351,100335583,151887871,303775741,442498807,536866807,578738773,607551103,607551487,661587967,1073733343,1769996287] []),(1048573,.next [(1175807,.tail 10),(1728511,.next [(2373247,.next [(3135487,.next [(4194271,.tail 6),(4746493,.next [(6291437,.jump 56629477380 [33548287,55312351,67108351,100335583,402651967,442498807,536866807,607551103,2147483647,4294148101,6442431487,12884862973] []),(18812921,.tail 2),(33548287,.tail 2),(37625843,.tail 1),(55312351,.tail 1),(67108351,.tail 1)]),(6291437,.tail 1),(18812921,.tail 1),(33548287,.tail 1),(37625843,.tail 1)]),(4194271,.next [(4746493,.next [(6291437,.jump 442498806 [33548287,33554167,47788633,55312351,402651967] []),(33548287,.tail 2),(33554167,.tail 1),(47788633,.tail 1),(55312351,.tail 1)]),(6291437,.tail 1),(33548287,.tail 1),(33554167,.tail 1)]),(4746493,.tail 2),(6291437,.tail 1)]),(3135487,.tail 4),(4194271,.tail 2),(6291437,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(2373247,.tail 5),(3135487,.tail 3),(3876491,.tail 1),(4194271,.tail 1),(6291437,.tail 1),(7119743,.tail 1),(9492991,.tail 1)]),(1175807,.jump 16777182 [1728511,2373247,4194271,4746493,9492991] []),(1728511,.tail 6),(2373247,.tail 4),(3135487,.tail 2),(3145721,.tail 1),(3876491,.tail 1),(4194271,.tail 1),(7119743,.tail 1)]),(648191,.wide),(786431,.wide),(1175807,.tail 2),(1728511,.tail 1),(2373247,.tail 1),(3135487,.tail 1),(3876491,.tail 1)]
def sz10062 : Node := ⟨[211,1531,15607,16381,18541],[1],1180606088656439889117,71,18542⟩
def pz10062 : Plan := .next [(131071,.exit),(195967,.next [(393143,.tail 9),(499423,.next [(524287,.next [(648191,.jump 16777182 [1048573,2373247,2592763,4746493,9492991] []),(786431,.tail 8),(1048573,.tail 5),(1728511,.tail 3),(2351603,.tail 1),(2373247,.tail 2),(2996537,.tail 1),(3145721,.tail 1),(4703207,.tail 1)]),(648191,.tail 1),(786431,.tail 2),(1728511,.tail 1),(2351603,.tail 1),(2373247,.tail 1),(2996537,.tail 1)]),(524287,.tail 5),(648191,.tail 1),(786431,.tail 1),(1728511,.tail 1)]),(393143,.tail 4),(499423,.tail 3),(524287,.tail 2),(648191,.tail 1),(786431,.tail 1),(1175807,.tail 1)]
def sz10063 : Node := ⟨[73,127,211,15607,16381,18371],[],2361210998908507986469,72,18372⟩
def pz10063 : Plan := .jump 4815847422 [131071,149503,499423,524287,1048573,1175743,1728511,4194271,9114487,15505123,16777183,31545343,33292033,33548287,33554167,36457951,37329871,38273023,55312351,63926143,66572383,67108351,151895047,153064063,171658477,252361063,291663583,298638721,300990463,303792127,442498807,480789241,536866807,597277951,612366631,961578481,1001564671,1009450423,1073733343,1166654431,1194555871,1224512503,1224734431,1396956031,1769996287,2003129341,2147477503,2147483647,2793912061,3969311743,4261412863,4294148101,4666617343,4666617727,4778223487] []
def sz10064 : Node := ⟨[73,127,211,1531,15607,16381],[1],590334882041629589127,70,16382⟩
def pz10064 : Plan := .next [(18371,.exit),(18541,.exit),(28031,.jump 4800236160 [48991,53593,131071,195967,499423,524287,1048573,1728511,1793983,3135487,4194271,14239747,14351863,16777183,20674201,25083391,28703743,33292033,33548287,33554167,47788633,55312351,56958991,63926143,66572383,67108351,99551743,100335583,109758463,113917981,171661843,199102471,217801951,398204941,442498807,459259903,536866807,600050953,661587967,796413697,802668511,871207807,911343847,1073733343,1749919267,1769996287,2147477503,2147483647,2625623653,3210739711,4261412863,4294148101] [(⟨[28031,53593,524287,33548287,63926143,1073733343,2147483647,3210739711],[],3213876089220355558154109134336500986638964463215092898852487,202,4800236161⟩,.jump 1538319752190 [8182546303,25685917687,28098166783,102743670751,384579938047] [])]),(48767,.jump 524286 [48991,131071,149503,195967,499423] []),(48991,.next [(53593,.tail 6),(74167,.tail 5),(81023,.jump 4194270 [131071,149503,499423,524287,1048573] []),(131071,.tail 3),(149503,.tail 2),(160781,.tail 1),(195071,.tail 1),(393143,.tail 1)]),(53593,.tail 5),(74167,.tail 4),(81023,.tail 4),(131071,.tail 3),(149503,.tail 2),(160781,.tail 1),(195071,.tail 1),(195967,.tail 1)]
def sz10065 : Node := ⟨[73,127,211,1531,8191,15607],[1],295185459911054756397,69,15608⟩
def pz10065 : Plan := .next [(16381,.exit),(18371,.jump 149502 [18541,53593,73483,74167,131071] [(⟨[211,8191,15607,18541,73483],[],9444782631781802709797,74,149503⟩,.jump 130904524062 [262111,499423,524221,524287,587863,1048447,1048573,1728511,2096893,2373247,4702903,4746493,9492991,16777183,55312351,63926143,151887871,303775741,442444633,442498807,578738773,607551103,607551487,1769773471,1769996287,2147477503,2147483647,2407890943,2430205927,2430205951,4629910183,4860411901,8182546303,8588877823,15877003903,23341812121,38878532353,38883294847,56632643071,73398222727,77766541183,128193362701] []),(⟨[211,8191,15607,18371,18541,131071],[],309488487727112925323251219,89,149503⟩,.jump 77053558782 [262111,499423,524221,524287,1048447,1048573,1175743,1728511,2096893,2373247,4194271,4746493,9492991,15505123,16777183,33554167,55312351,63926143,67108351,151887871,300990463,303775741,442444633,442498807,536866807,578738773,601907443,607551103,607551487,1073733343,1769773471,1769996287,2147205121,2147477503,2147483647,2430205927,2430205951,3969311743,4629910183,4815847423,4860411901,7079929447,8182546303,8588877823,23341812121,31754466943,31754491903,31754493943,38526705907,38878532353,38883294847,56632643071,68718952447,77044079347,77044087303] []),(⟨[211,8191,15607,18371,18541],[],2361227790488459882989,72,149503⟩,.jump 1048572 [262111,499423,524221,524287,1048447] [])]),(18541,.tail 4),(28031,.tail 4),(48767,.tail 3),(48991,.tail 3),(53593,.tail 1),(74167,.tail 2),(81023,.tail 1),(131071,.tail 1)]
def sz10066 : Node := ⟨[127,211,1531,9343,15607,131071,262111],[1],158457713336548295356628784357,98,262112⟩
def pz10066 : Plan := .next [(499423,.next [(524221,.next [(524287,.next [(648191,.tail 8),(780287,.jump 33554166 [1048573,1728511,3135487,4194271,16777183] []),(786431,.jump 63926142 [1048573,1728511,3135487,4194271,16777183,33292033,33554167,55312351] []),(896927,.jump 466574115870 [1048573,1728511,3135487,3587707,4194271,16777183,33292033,33554167,55312351,63926143,67108351,99551743,100335583,114806623,442498807,536866807,661587967,796413697,1073733343,1769996287,2130434143,2147477503,2147483647,3210739711,4261412863,6420658807,7079929447,8182546303,8522758417,8522760703,12842857801,21971123791,23341812121,25485238081,25685917687,51371835391,56632643071,68718952447,102743670751,102743670781,113278896487,137437872127,169366418761,175768941343,205487273983,215814662143,226557735583,226559393791,235123963903,272729643007,274842779647,338732931583,373468993951,449521604383,453117753343] []),(1048573,.tail 6),(1175807,.tail 3),(1728511,.tail 3),(2996537,.tail 2),(3135487,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(3876491,.tail 1),(4194271,.tail 1)]),(648191,.tail 2),(780287,.tail 2),(786431,.tail 2),(896927,.tail 2),(1175807,.tail 1),(1728511,.tail 1),(2996537,.tail 1),(3135487,.tail 1),(3587711,.tail 1),(3876491,.tail 1)]),(524287,.next [(648191,.jump 20742102 [1048573,2592763,3135487,4194271,16777183] []),(780287,.jump 33554166 [1048573,1728511,3135487,4194271,16777183] []),(786431,.jump 33292032 [1048573,1728511,3135487,4194271,16777183] []),(896927,.jump 16777182 [1048573,1728511,3135487,3587707,4194271] []),(1048573,.tail 3),(1175807,.tail 2),(1728511,.tail 2),(2996537,.tail 1),(3135487,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(3876491,.tail 1),(4194271,.tail 1)]),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175807,.tail 1),(1728511,.tail 1)]),(524221,.next [(524287,.next [(648191,.jump 20742102 [1048573,2592763,3135487,4194271,16777183] []),(780287,.jump 33554166 [1048573,1728511,3135487,4194271,16777183] []),(786431,.jump 33292032 [1048573,1728511,3135487,4194271,16777183] []),(896927,.jump 16777182 [1048573,1728511,3135487,3587707,4194271] []),(1048573,.tail 3),(1175807,.tail 1),(1728511,.tail 1),(3135487,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(3876491,.tail 1),(4194271,.tail 1)]),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175807,.tail 1),(1728511,.tail 1)]),(524287,.tail 4),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175807,.tail 1),(1728511,.tail 1)]
def sz10067 : Node := ⟨[127,211,8191,9343,15607,131071,195967],[1],633830037152145898913740971969,100,195968⟩
def pz10067 : Plan := .next [(196583,.tail 6),(262111,.next [(499423,.tail 10),(524221,.tail 8),(524287,.next [(648191,.tail 3),(780287,.tail 4),(786431,.tail 4),(896927,.tail 8),(1048573,.next [(1728511,.next [(4703207,.jump 8522760702 [306151423,1166529607,2147477503,2147483647,4261412863] []),(6291437,.jump 536866806 [33292033,55312351,67108351,199102471,306151423,398204941,402651967,442498807] []),(33292033,.tail 1),(49938431,.tail 1),(55312351,.tail 1),(67108351,.tail 1),(75251327,.tail 1)]),(2351603,.tail 3),(3587711,.tail 2),(4194271,.tail 2),(4703207,.tail 1),(6291437,.tail 1),(11828237,.tail 1)]),(1728511,.tail 3),(2351603,.tail 2),(3145721,.tail 2),(3587711,.tail 2),(4194271,.tail 2),(4703207,.tail 1),(11828237,.tail 1)]),(648191,.tail 2),(780287,.tail 2),(786431,.tail 2),(896927,.tail 3),(1728511,.tail 2),(2351603,.tail 1),(3587711,.tail 1),(4194271,.tail 1),(4703207,.tail 1)]),(499423,.next [(524287,.next [(648191,.jump 33554166 [1048447,1048573,2096893,2592763,4194271,16777183,20742103,33292033] []),(780287,.tail 9),(786431,.tail 12),(896927,.jump 114806622 [1048447,1048573,1728511,2096893,3587707,4194271,16777183,33292033,33554167,55312351,63926143,67108351] [(⟨[127,211,195967,1048447,1048573,3587707,4194271,63926143],[],1427247705355755102480103019135140754788941443,151,114806623⟩,.tail 8),(⟨[127,211,195967,499423,1048447,1048573,3587707,4194271],[],11150372872517700317785799936741520619802723,144,114806623⟩,.jump 2147477502 [114806623,199102471,398204941,442444633,1769996287] [])]),(1048447,.next [(1048573,.next [(1728511,.next [(2096893,.next [(2351603,.tail 3),(2996537,.jump 6088963182 [4194271,11986147,33292033,33554167,55312351,67108351,199102471,306151423,398204941,442498807,532610821,536866807,767113471,1073733343,2147477503,2147483647,4261412863] []),(3587711,.jump 442498806 [4194271,33292033,33554167,55312351,63926143,67108351,199102471,398204941] []),(4194271,.tail 5),(4703207,.tail 1),(6291437,.tail 1),(12581357,.tail 1),(33292033,.tail 1)]),(2351603,.tail 2),(2996537,.tail 3),(3587711,.tail 2),(4194271,.tail 2),(4703207,.tail 1),(6290681,.tail 1),(6291437,.tail 1)]),(2096893,.tail 3),(2351603,.tail 2),(2996537,.tail 2),(3587711,.tail 2),(4194271,.tail 2),(4703207,.tail 1),(6290681,.tail 1),(6291437,.tail 1),(11828237,.tail 1)]),(1728511,.tail 4),(2096893,.tail 2),(2351603,.tail 1),(2996537,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1),(4703207,.tail 1),(6290681,.tail 1)]),(1048573,.tail 4),(1728511,.tail 2),(2351603,.tail 1),(2996537,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1),(4703207,.tail 1)]),(648191,.wide),(780287,.wide),(786431,.wide),(896927,.wide),(1048447,.tail 4),(1728511,.tail 1),(2351603,.tail 1),(2996537,.tail 1),(3587711,.tail 1)]),(524287,.next [(648191,.jump 16777182 [1048447,1048573,2096893,2592763,4194271] []),(780287,.jump 16777182 [1048447,1048573,1728511,2096893,4194271] []),(786431,.jump 16777182 [1048447,1048573,1728511,2096893,4194271] []),(896927,.jump 4194270 [1048447,1048573,1728511,2096893,3587707] []),(1048447,.tail 5),(1048573,.tail 3),(1728511,.tail 1),(2351603,.tail 1),(3145721,.tail 1),(3587711,.tail 1)]),(648191,.tail 2),(780287,.tail 2),(786431,.tail 3),(896927,.tail 2),(1048447,.tail 1),(1728511,.tail 1),(2351603,.tail 1)]
def sz10068 : Node := ⟨[127,211,1531,8191,9343,15607,131071],[1],4951822433776785740644789317,93,131072⟩
def pz10068 : Plan := .next [(160781,.tail 8),(195071,.jump 21170706942 [195967,262111,499423,524221,524287,1048447,1048573,1728511,2096893,3135487,4194271,12484543,16777183,33554167,47788633,55312351,63926143,67108351,100323367,100335583,306151423,442444633,442498807,536866807,600050953,612228103,661587967,1073733343,1166529607,1769773471,1769996287,2147205121,2147477503,2147483647,3210331393,3210739711,6420658807,7079929447,7290193411,8182546303,8588877823,12842857801] [(⟨[9343,195071,499423,1048573,2096893,3135487,4194271,442498807],[],2993155353305580979672508293913245733688294281854993,172,21170706943⟩,.tail 4)]),(195967,.exit),(196583,.jump 3145326 [499423,524287,1048573,1728511,3135487] []),(262111,.exit),(499423,.next [(524287,.next [(648191,.tail 3),(780287,.wide),(786431,.wide),(896927,.tail 3),(1048447,.tail 3),(1048573,.tail 2),(1175807,.tail 1),(1728511,.tail 1)]),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1),(1175807,.tail 1),(1728511,.tail 1)]),(524287,.tail 4),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1048447,.tail 1),(1175807,.tail 1)]
def sz10069 : Node := ⟨[127,211,1531,8191,9343,15607],[1],37779695232177871082427,76,15608⟩
def pz10069 : Plan := .next [(53593,.tail 7),(81023,.tail 8),(131071,.exit),(160781,.jump 3135486 [195967,262111,499423,524221,524287,1048447,1048573,2096893] []),(195071,.jump 2096892 [195967,262111,499423,524221,524287,1048447,1048573,1728511] []),(195967,.tail 8),(196583,.tail 3),(262111,.tail 5),(499423,.tail 3),(524287,.tail 1),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1)]
def sz10070 : Node := ⟨[127,1531,1951,9343,16381,81023],[],1208938986341732545578031,81,81024⟩
def pz10070 : Plan := .jump 16366174206 [131071,195967,249727,524287,1048573,3135487,3995647,4194271,7928863,16777183,23895847,33292033,33548287,33554167,47791693,63918661,66572383,67108351,82967551,99551743,100335583,127860223,165935101,199102471,255721471,306151423,398204941,496184851,511442941,536866807,600050953,658554943,764663233,796413697,974434753,992369701,1022698591,1073733343,1529334271,1984739401,2045763583,2147477503,2147483647,3210739711,4059577351,4091543551,4261412863,4294148101,5309923231,8522758417,8522760703,9720307711,12842857801,14532999127,16366108543] [(⟨[127,1048573,33548287,100335583,165935101,255721471,306151423,536866807],[],803469022151384568991763531381943892590529916802084987552497,200,16366174207⟩,.tail 3)]
def sz10071 : Node := ⟨[127,211,1531,1951,9343,16381],[1],9444952400606206896201,74,16382⟩
def pz10071 : Plan := .next [(48767,.jump 55312350 [524287,1048573,1728511,3121087,3135487,3293287,3995647,16777183,23895847,33548287,41159347,47791693] []),(48991,.next [(393143,.tail 3),(524287,.next [(1728511,.next [(3145721,.jump 4091543550 [63918661,66572383,201326143,255721471,306151423,511442941,1022698591,2147483647] []),(3587711,.tail 8),(3995647,.next [(12482321,.tail 3),(16777183,.next [(47947763,.jump 9720307710 [306151423,767164207,2147483647,4261412863,6420172567] []),(49929287,.tail 3),(49938431,.tail 3),(55312351,.tail 6),(66572383,.tail 4),(100663097,.tail 2),(306151423,.tail 1),(597298271,.tail 1)]),(25083391,.next [(33548287,.tail 4),(47947763,.jump 38874111480 [55312351,66572383,306151423,442498807,767164207,802668511,2147483647,4261412863,9720307711,17042530303,24549254623,25685392351] []),(49929287,.jump 226559393790 [55312351,306151423,442498807,802668511,2147483647,3195474367,25685392351,102255179743] []),(49938431,.jump 25685392350 [55312351,306151423,442498807,802668511,2147483647] []),(55312351,.next [(66572383,.next [(306151423,.next [(399434297,.jump 52603683534846 [442498807,802668511,1597737187,2147483647,25685392351] []),(442498807,.tail 3),(802668511,.tail 2),(805304831,.tail 1)]),(399434297,.tail 3),(442498807,.tail 3),(802668511,.tail 1),(805304831,.tail 1)]),(306151423,.tail 1),(442498807,.tail 1)]),(66572383,.tail 1),(306151423,.tail 1)]),(33548287,.next [(37625087,.jump 77056177662 [55312351,150500347,306151423,442498807,2147483647,4059577351,4261412863,9720307711] []),(47947763,.tail 4),(49938431,.tail 4),(55312351,.tail 1),(306151423,.tail 1)]),(37625087,.jump 2147483646 [55312351,66572383,150500347,306151423,442498807] []),(47947763,.tail 3),(49929287,.tail 2),(49938431,.tail 2),(55312351,.tail 2),(66572383,.tail 1)]),(7928863,.tail 6),(12482321,.tail 3),(16777183,.tail 3),(25083391,.tail 1),(33548287,.tail 1),(37625087,.tail 1),(49929287,.tail 1),(49938431,.tail 1),(55312351,.tail 1)]),(3145721,.jump 33548286 [3293287,3995647,7928863,20674201,25083391] []),(3293287,.tail 4),(3587711,.jump 33548286 [3995647,7928863,16777183,20674201,25083391] []),(3995647,.tail 2),(7928863,.tail 2),(11828237,.tail 1),(12482321,.tail 1),(16777183,.tail 1),(20674201,.tail 1)]),(587891,.tail 3),(648191,.tail 3),(749183,.tail 2),(780287,.tail 3),(786431,.tail 3),(896927,.jump 20674200 [1728511,3293287,3587707,3995647,7928863] []),(1728511,.tail 2),(3293287,.tail 1),(3587711,.tail 1),(3995647,.tail 1)]),(53593,.next [(249727,.tail 3),(393143,.tail 7),(524287,.next [(749183,.jump 2147477502 [1048573,3135487,16777183,33548287,100335583,109758463,191790847,306151423] []),(786431,.tail 4),(896927,.tail 8),(1048573,.tail 4),(1175807,.tail 1),(3135487,.tail 2),(3145721,.tail 1),(3587711,.tail 1),(3995647,.tail 1)]),(749183,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175807,.tail 1),(3135487,.tail 1)]),(81023,.exit),(131071,.next [(160781,.jump 3995646 [195967,249727,524287,1048573,3135487] [(⟨[9343,16381,131071,160781,195967,249727],[],40564830443920940050151000426329,106,3995647⟩,.tail 7)]),(195071,.jump 3135486 [195967,249727,524287,1048573,1728511] []),(195967,.next [(249727,.next [(393143,.jump 33292032 [524287,1048573,1728511,4194271,16777183] []),(524287,.next [(648191,.tail 3),(780287,.tail 3),(786431,.tail 3),(896927,.jump 33292032 [1048573,1728511,3587707,4194271,16777183] []),(1048573,.tail 3),(1498361,.tail 2),(1728511,.tail 2),(2351603,.tail 1),(3145721,.tail 1),(3587711,.tail 1),(4194271,.tail 1),(4703207,.tail 1)]),(648191,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1498361,.tail 1),(1728511,.tail 1),(2351603,.tail 1)]),(393143,.tail 3),(524287,.tail 3),(648191,.tail 1),(749183,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1728511,.tail 1)]),(249727,.tail 4),(393143,.tail 2),(524287,.tail 2),(648191,.tail 1),(749183,.tail 1),(780287,.tail 1),(786431,.tail 1),(896927,.tail 1),(1175807,.tail 1)]),(160781,.tail 4),(195071,.jump 3135486 [195967,249727,524287,1048573,1728511] []),(195967,.tail 4),(249727,.tail 3),(393143,.tail 1),(524287,.tail 1),(648191,.tail 1),(749183,.tail 1)]
def sz10072 : Node := ⟨[127,211,1531,1951,8191,9343],[1],4722764490163325846211,73,9344⟩
def pz10072 : Plan := .next [(15607,.exit),(16381,.exit),(18371,.jump 524220 [53593,73483,131071,249727,262111] [(⟨[1951,8191,9343,18371,53593,131071],[],4951777771731189276434629483,93,524221⟩,.jump 33554166 [524287,1048447,1048573,1175743,2096893,3995647,4194271,16777183] []),(⟨[9343,18371,53593,249727,262111],[],154743025948186060005814741,88,524221⟩,.tail 3),(⟨[8191,9343,18371,53593,249727],[],4835738010009469337447221,83,524221⟩,.jump 16777182 [524287,1048447,1048573,1175743,2096893] []),(⟨[1951,9343,18371,53593,262111],[],1208934731226142960398133,81,524221⟩,.jump 16777182 [524221,524287,1048573,1175743,3995647] []),(⟨[127,211,9343,73483,131071,249727,262111],[],40564851179643646116395913380687,106,524221⟩,.tail 3),(⟨[127,211,8191,9343,73483,131071,249727],[],1267656435679773475128472008047,101,524221⟩,.tail 11),(⟨[127,211,1951,9343,73483,131071,262111],[],316914168878354177053696344431,99,524221⟩,.jump 155524923390 [524221,524287,587863,1048573,1728511,3293287,3995647,4194271,4702903,7928863,16777183,33292033,33554167,55312351,67108351,255721471,306151423,442498807,511442941,536866807,1022757121,1073733343,1686163033,1769773471,1769996287,2002914967,2130434143,2147477503,2147483647,2407890943,4059577351,4091543551,4261412863,7079929447,8522758417,8522760703,9720307711,10984808017,13383920743,15752991607,15877003903,16366174207,18350762623,23341812121,32732348413,39182374423,56632643071,65456455807,68718952447,73402910023,107914398751,113278896487,130929393631,137437872127,146805851263] [(⟨[127,1951,9343,4702903,536866807,1769773471,2147477503],[],5708990770892584163677564054729620690731812271,153,155524923391⟩,.tail 3),(⟨[127,1951,9343,1048573,4702903,536866807,1769773471,2147483647],[],5986310706579470307403161701710490358256247818970867,173,155524923391⟩,.jump 1047435149310 [155524923391,261858787327,272729643007,313498161247,597301428223] []),(⟨[127,1951,9343,262111,4702903,536866807,1769996287,2147477503],[],1496577676644972035438121357319863972684254895421457,171,155524923391⟩,.tail 6),(⟨[127,1951,9343,262111,1048573,4702903,536866807,1769996287,2147483647],[],1569275433865680287732408444598373229527909951944534794189,191,155524923391⟩,.jump 4189728610302 [155524923391,261858787327,272729643007,313498161247,549686607871,597301428223,1047435149311,4189213171711] []),(⟨[211,1951,262111,4702903,536866807,2147477503,2147483647,9720307711],[],3138550867720165098191941763526304329796753865064468151037,192,155524923391⟩,.jump 1047435149310 [261858787327,453062008831,549686607871,906124017661,906238099033] []),(⟨[127,211,9343,262111,4702903,536866807,2147477503,2147483647,32732348413],[],6427752177163049313663663589471147126205084250958423195904681,203,155524923391⟩,.jump 906238099032 [155524923391,252047383381,453062008831,549686607871,906124017661] [])]),(⟨[127,211,1951,8191,9343,73483,131071],[],9903605561317911359106740111,94,524221⟩,.jump 4194270 [524287,587863,1048447,1048573,1728511,2096893,3293287,3995647] []),(⟨[127,211,9343,73483,249727,262111],[],309487614954060365118110897,89,524221⟩,.jump 4702902 [524221,524287,587863,1048573,1728511] []),(⟨[127,211,1951,9343,73483,262111],[],2417881673889374286102161,82,524221⟩,.jump 3293286 [524221,524287,587863,1048573,1728511] [])]),(48767,.jump 524220 [48991,131071,195967,249727,262111] []),(48991,.tail 5),(53593,.tail 2),(81023,.tail 2),(131071,.tail 2),(160781,.tail 1),(195071,.tail 1),(195967,.tail 1),(196583,.tail 1)]
def sz10073 : Node := ⟨[73,127,211,1531,1951,8191],[1],36900546696127880421,66,8192⟩
def pz10073 : Plan := .next [(9343,.exit),(15607,.exit),(16381,.next [(18371,.jump 149502 [18541,53593,73483,74167,131071] [(⟨[211,1951,16381,18541,73483,131071],[],309485212982478744435930281,89,149503⟩,.jump 53947350726 [1728511,2373247,3293287,3995647,4194271,4746493,9492991,33548287,33554167,55312351,63918661,67108351,151887871,255721471,303775741,442498807,511442941,536866807,607551103,607551487,1022698591,1073733343,1686163033,1769996287,2147483647,2407890943,2430205927,2430205951,4091543551,4294148101,4860411901,7079929447,16366174207,18350762623,23341812121,26973674941,28314755071,32726354431,32732348413,37041650881,38883294847,53947349881] [(⟨[73483,33548287,442498807,536866807,2147483647,2430205927,4091543551],[],3213876088544794242537836171260932551943515794724367813653507,202,53947350727⟩,.tail 2)]),(⟨[211,1951,16381,18541,73483],[],2361202805979039943511,72,149503⟩,.tail 12),(⟨[211,1951,16381,18371,18541,131071],[],77372356159943347631866897,87,149503⟩,.tail 4)]),(18541,.tail 4),(28031,.tail 4),(48767,.tail 2),(48991,.tail 3),(53593,.tail 1),(74167,.tail 1),(81023,.tail 1),(131071,.tail 1)]),(18371,.tail 3),(18541,.tail 2),(28031,.tail 3),(48767,.tail 1),(48991,.tail 2),(53593,.tail 1),(74167,.tail 1),(81023,.tail 1)]
def sz10074 : Node := ⟨[73,1531,1951,6143,8191,53593,4194271,16777183],[],10633824355523101852737100758688282117,124,25161727⟩
def pz10074 : Plan := .jump 597365342982 [33554167,37619731,38273023,100323367,100646911,109758463,125193247,150478927,255721471,511442941,1073733343,1529334271,1836806143,2147483647,3210739711,4006183903,4091543551,4898908381,8182088191,12272632831,12842857801,12882804607,16366174207,18278214061,21969923341,25685917687,28098166783,29388898303,32732348413,43939846681,51371835391,58777796023,64098942463,102731128831,102743670751,102743670781,130913411071,130929393631,137437872127,156765068191,175759386727,234355385311,261858787261,261858787327,268173696877,298682677543,308180836351,313532612461,357623126911,391461778033,392724246721,410924515327,412249747423,460766474473,523653644287] [(⟨[73,1531,6143,8191,53593,16777183,511442941,1073733343],[],713623846356308141120762944999398484708253551,150,597365342983⟩,.tail 3),(⟨[8191,16777183,38273023,2147483647,28098166783,102743670781,137437872127,392724246721],[],452312848583378353699400747656915263897968894911152994385459801429790990941,249,597365342983⟩,.tail 3),(⟨[1951,8191,16777183,38273023,100646911,2147483647,28098166783,102743670781,137437872127],[],226156424292265042552365673503456611533642414693511152413647149819274432381,248,597365342983⟩,.tail 2)]
def sz10075 : Node := ⟨[73,1531,1951,6143,8191,53593,131071,524287],[],10384597192061585630039310466543813,114,3135487⟩
def pz10075 : Plan := .jump 25161726 [3135487,3995647,4194271,16777183,23895847] [(⟨[73,1951,6143,8191,53593,131071,524287,3135487],[],21267648266456959465953669142267838401,125,25161727⟩,.jump 149340200262 [67108351,100335583,100646911,109758463,125193247,255721471,457781101,511442941,536866807,1224734431,1836806143,2147205121,2147483647,3220676611,4006183903,4091543551,4898937727,6441353221,8182088191,12272632831,12882804607,16366174207,18278214061,28098166783,29388898303,32732348413,51530825767,58777796023,64098942463,68718952447,130913411071,130929393631] [(⟨[8191,53593,524287,3135487,67108351,1836806143,130929393631],[],2993155353259915684443459545679530944280783361032057,172,149340200263⟩,.tail 3),(⟨[6143,8191,3135487,67108351,2147483647,4898937727,28098166783,32732348413],[],26328072917179279103827015516506479198659598424216107339921409667,215,149340200263⟩,.tail 3)]),(⟨[73,1531,6143,8191,53593,131071,3995647,16777183],[],680564750687492387882150163607448553349,130,25161727⟩,.tail 6),(⟨[73,1531,6143,8191,53593,131071,524287,3995647],[],21267649726637262141419621090576313061,125,25161727⟩,.jump 2147205120 [25161727,37619731,38273023,67108351,100323367,100646911,109758463,125193247,150478927,536866807,1224734431,1836806143] []),(⟨[73,1531,1951,6143,8191,53593,4194271,16777183],[],10633824355523101852737100758688282117,124,25161727⟩,.exit),(⟨[73,6143,8191,53593,524287,4194271,23895847],[],2658456136085611908618324122680427431,122,25161727⟩,.jump 4898908380 [25161727,33554167,38273023,47791693,100646911,109758463,125193247,1073733343,1224734431,1836806143,2147483647,4006183903] []),(⟨[73,1531,1951,6143,8191,53593,524287,4194271],[],332307030917177246088689403070253413,119,25161727⟩,.jump 392724246720 [25161727,33554167,37619731,38273023,100323367,100646911,109758463,125193247,150478927,255721471,511442941,1073733343,1224734431,1529334271,1836806143,2147483647,3210739711,4006183903,4091543551,4898908381,4898937727,8182088191,12272632831,12842857801,12882804607,16366174207,18278214061,21969923341,25685917687,28098166783,29388898303,32732348413,43939846681,51371835391,58777796023,64098942463,102731128831,102743670751,102743670781,130913411071,130929393631,137437872127,149341054801,156765068191,175759386727,234355385311,261858787261,261858787327,268173696877,298682109601,298682677543,308180836351,313532612461,357623126911,391461778033] [(⟨[1531,8191,53593,524287,25161727,33554167,38273023,2147483647,16366174207],[],102844034833478861945321416862680900316001741469088009532348581,207,392724246721⟩,.tail 2),(⟨[1951,8191,524287,25161727,33554167,38273023,2147483647,28098166783,102743670781],[],431359146676609409298693497172853891716235136076459805053837311352773,229,392724246721⟩,.tail 2)])]
def sz10076 : Node := ⟨[73,1531,1951,6143,8191,53593,131071],[],19807085035603754489505386299,95,249727⟩
def pz10076 : Plan := .jump 3135486 [524287,1048447,1048573,1572607,2096893] [(⟨[73,1531,1951,6143,8191,53593,131071,524287],[],10384597192061585630039310466543813,114,3135487⟩,.exit),(⟨[73,1531,1951,53593,131071,1572607,2096893],[],1298074442324027648587775700029873,111,3135487⟩,.jump 125193246 [23895847,38273023,47791693,67108351,109758463] []),(⟨[73,1531,1951,53593,131071,1048447,1572607],[],649037530685304312656348068007867,110,3135487⟩,.jump 255721470 [3135487,3995647,4194271,23895847,33554167,38273023,47791693,67108351,100335583,109758463,125193247,229600621] []),(⟨[73,1531,1951,6143,53593,131071,2096893],[],5070606514657827318125066291377,103,3135487⟩,.tail 6),(⟨[73,1531,1951,6143,53593,131071,1048447],[],2535304466405035964260585245883,102,3135487⟩,.tail 4),(⟨[73,1531,1951,8191,53593,131071,1572607],[],5070610544780353823291160187451,103,3135487⟩,.tail 4)]
def sz10077 : Node := ⟨[127,211,1951,6143,8191,131071,149503,195967],[],2596172078380548743866612384706317,112,249727⟩
def pz10077 : Plan := .jump 6391074846 [249727,262111,524221,524287,1048447,1048573,1572607,1728511,2096893,3120643,3293287,3995647,4194271,7928863,16777183,25161727,33292033,33554167,49930303,55312351,67108351,100646911,105384793,127860223,151895047,199102471,252361063,255721471,398204941,442444633,442498807,511442941,532610821,536866807,764663233,792643321,974434753,1022757121,1073733343,1686163033,1769773471,1769996287,2045763583,2130434143,2147205121,2147477503,2147483647,3210331393,3220676611,4059577351,4091543551,4260888607,4261412863,5309124607,6136312513] [(⟨[211,6143,149503,524221,3995647,199102471,1073733343,2147477503,2147483647],[],102844034842565882805420147544282173119324284503954126391442833,207,6391074847⟩,.jump 407761860606 [14694350863,21236498431,42472996861,56632643071,274842779647] []),(⟨[1951,149503,524221,524287,1572607,4194271,55312351,398204941,2147483647],[],6427752178553968718468482052755816141486691148260724632430023,203,6391074847⟩,.tail 4),(⟨[127,149503,195967,524221,524287,1572607,4194271,442498807,511442941],[],392318858504816696810758170220380001610715560342899093967,189,6391074847⟩,.jump 815523725310 [12882796543,58595308801,117190617601,137437872127,274842779647] [])]
def sz10078 : Node := ⟨[73,127,211,1531,1951,6143,8191],[],75560019451437856475401,77,53593⟩
def pz10078 : Plan := .jump 249726 [53593,74167,131071,149503,195967] [(⟨[73,1531,1951,6143,8191,53593,131071],[],19807085035603754489505386299,95,249727⟩,.exit),(⟨[1531,1951,6143,8191,53593,149503],[],309485994788965481475900259,89,249727⟩,.tail 13),(⟨[73,1951,6143,8191,53593,195967],[],19342905350579861361556033,85,249727⟩,.jump 100646910 [249727,262111,524221,524287,1048447,1048573,1572607,2096893,3995647,16777183,25161727,38273023] []),(⟨[73,1531,1951,6143,8191,53593],[],151117219183524612534469,78,249727⟩,.tail 11),(⟨[211,1951,6143,8191,74167,131071,195967],[],10141228279528910445394114006219,104,249727⟩,.jump 5309124606 [524287,1048447,1048573,1572607,1728511,2096893,3293287,3995647,4194271,16777183,25161727,33554167,55312351,67108351,100646911,255721471,442444633,442498807,511442941,536866807,607576063,764663233,1073733343,1686163033,1769996287,2147205121,2147477503,2147483647,3210331393,3220676611,4091543551,4860608503] [(⟨[74167,195967,2096893,100646911,442498807,511442941,1073733343,2147483647],[],411376139370407387261695038975119778826933998932627624242511033,209,5309124607⟩,.jump 3287374644246 [12882804607,116274275911,155539472383,412249747423,821843661061] [])]),(⟨[211,1531,1951,6143,8191,74167,131071],[],79228750228144340077147624567,97,249727⟩,.jump 607576062 [249727,262111,524221,524287,1048447,1048573,1572607,1728511,2096893,3135487,3293287,3995647,4194271,16777183,23895847,25161727,33554167,37619731,47791693,55312351,67108351,100323367,100335583,100646911,105384793,127860223,150478927,255721471,442444633,442498807,511442941,536866807] [(⟨[211,1531,6143,74167,249727,2096893,16777183,67108351],[],22300745222083646590936125723537281817630811,145,607576063⟩,.tail 8),(⟨[211,1531,74167,131071,249727,2096893,16777183,100646911],[],713623850650211834895829980997835622023850587,150,607576063⟩,.jump 3210739710 [607576063,661587967,1769996287,2045763583,2147483647] []),(⟨[211,74167,131071,2096893,16777183,127860223,150478927],[],356811923708475046046145279527130222808993361,149,607576063⟩,.tail 3),(⟨[211,1531,6143,74167,131071,2096893,16777183,127860223],[],22300745379978150297655373780136878752422619,145,607576063⟩,.tail 3),(⟨[1531,8191,74167,249727,524287,1572607,33554167,442498807],[],730750821053749137239417381549755728795099547133,160,607576063⟩,.tail 10),(⟨[1531,8191,74167,249727,524287,1572607,33554167,55312351],[],91343852838145984300775358347533381791412046069,157,607576063⟩,.jump 4860608502 [607576063,1073733343,2045763583,2147483647,3210739711] []),(⟨[74167,524287,1572607,1728511,33554167,100323367,127860223],[],11692013166677304132366881361885535417873640419607,164,607576063⟩,.tail 4)]),(⟨[211,1951,6143,8191,74167,195967],[],77372021877676300977287989,87,249727⟩,.jump 25161726 [249727,262111,524221,524287,1048447,1048573,1572607,1728511,2096893,3293287,3995647,16777183] []),(⟨[211,1531,1951,6143,8191,74167],[],604472005463789397175177,80,249727⟩,.jump 2096892 [249727,262111,524221,524287,1048447,1048573,1572607,1728511] []),(⟨[127,211,1951,6143,8191,131071,149503,195967],[],2596172078380548743866612384706317,112,249727⟩,.exit),(⟨[127,211,1531,1951,6143,8191,131071,149503],[],20282697862398363637039825894081,105,249727⟩,.jump 151895046 [249727,262111,524221,524287,1048447,1048573,1572607,1728511,2096893,3120643,3135487,3293287,3995647,4194271,7928863,16777183,23895847,25161727,33292033,33554167,37619731,47791693,49930303,55312351,67108351,99551743,100323367,100335583,100646911,105384793,127860223,150478927] []),(⟨[73,127,211,1951,6143,8191,131071,195967],[],1267670626822070850098410761547,101,249727⟩,.jump 2096892 [249727,262111,524221,524287,1048447,1048573,1572607,1728511] []),(⟨[73,127,211,1531,1951,6143,8191,131071],[],9903727309519411286087284471,94,249727⟩,.jump 1048572 [249727,262111,524221,524287,1048447] []),(⟨[127,211,1951,6143,8191,149503,195967],[],19807372175237457132902109427,95,249727⟩,.jump 1048572 [249727,262111,524221,524287,1048447] []),(⟨[127,211,1531,1951,6143,8191,149503],[],154745884767785121323861311,88,249727⟩,.jump 1048572 [249727,262111,524221,524287,1048447] [])]
def sz10079 : Node := ⟨[73,127,211,6143,8191,48991,3995647,4194271],[],20769187445817584537214484274748907,115,1224734431⟩
def pz10079 : Plan := .jump 13048179851262 [1836806143,2147483647,2625623653,4059577351,4261412863,5309124607,7079929447,19260909631,21236498431,25561195003,29388898303,38880645631,42472996861,50969452543,51364515967,64100139007,74087286673,77043638527,102741573631,128184628567,136348565503,137437872127,258387912703,268173696877,313532612461,516834849703,616349108191,627065224921,677369554327,679484994751,769076472511,815511240703,906238099033,940329945343,1047307026463,1358969989501,1812461938687,1875033718783,2067355664383,2370793172983,2389460836351,2465396432767,2697035300863,2987730226633,3100528769383,3596604159583,3624923876863,5419618009087,5436543598207,7193208318151,7464780165151,8378456211703,8961802337881,10754554486783,10839236018173] []
def sz10080 : Node := ⟨[73,127,211,1951,6143,8191,48991],[],2417871269069491852767061,82,53593⟩
def pz10080 : Plan := .jump 1224734430 [131071,149503,249727,262111,524221,524287,1048447,1048573,1572607,1728511,2096893,3120643,3293287,3995647,4194271,7928863,16777183,20674201,25083391,25161727,31545343,33292033,33554167,38273023,49930303,55312351,67108351,100646911,105384793,127860223,151895047,227807011,229600621,252361063,255721471,303792127,442444633,442498807,455614021,459201241,480819901,511442941,532610821,536866807,612366631,792643321,802668511,911228047,961639801,974434753,1001564671,1009327783,1009450423,1022757121,1073733343] [(⟨[73,127,211,6143,8191,48991,3995647,4194271],[],20769187445817584537214484274748907,115,1224734431⟩,.exit),(⟨[127,1572607,2096893,16777183,31545343,127860223,802668511],[],5846006550204528882983463565838809744658731683773,163,1224734431⟩,.jump 34905182830590 [12882796543,16366108543,25685392351,203877801793,26383967320063] []),(⟨[127,1572607,2096893,16777183,25083391,31545343,127860223],[],182687704921491965619998593860609423857023747613,158,1224734431⟩,.jump 25973328178206 [2147483647,4261412863,6391074847,12882796543,16366108543] []),(⟨[16777183,25161727,38273023,127860223,442498807,532610821,802668511],[],100433627878438082021316274813792485635865667511500119020141,197,1224734431⟩,.tail 2)]
def sz10081 : Node := ⟨[73,127,211,1531,1951,6143],[],9224761256432408311,64,6144⟩
def pz10081 : Plan := .jump 53592 [8191,9343,15607,16381,18541,24571,48991,49141] [(⟨[73,127,211,1951,6143,8191,48991],[],2417871269069491852767061,82,53593⟩,.exit),(⟨[73,127,211,1531,1951,6143,8191],[],75560019451437856475401,77,53593⟩,.exit),(⟨[127,211,1531,1951,9343,24571],[],4722380103683029315397,73,53593⟩,.tail 11),(⟨[127,211,1951,6143,9343,48991],[],37779807217270312354861,76,53593⟩,.tail 6),(⟨[127,211,1531,1951,6143,9343],[],1180643074230794395201,71,53593⟩,.jump 1048572 [53593,131071,195967,249727,524287] []),(⟨[211,6143,15607,18541,48991],[],4722424056484718328337,73,53593⟩,.jump 1728510 [131071,499423,524287,1048573,1572607] [(⟨[211,18541,48991,131071,499423,524287,1572607],[],2658456035816033212900712640845274089,122,1728511⟩,.tail 8),(⟨[211,6143,18541,48991,131071,499423,524287],[],10384600493332340519181892076477161,114,1728511⟩,.jump 42472996860 [1728511,2373247,4194271,4746493,9492991,16777183,20674201,25083391,25161727,33554167,55312351,63926143,67108351,100646911,151887871,303775741,442498807,536866807,607551103,607551487,802668511,1073733343,1769996287,2147483647,2430205927,2430205951,3220676611,4860411901,5309124607,6441353221,7079929447,8182546303,10585190911,12842598721,12882804607,19260909631,21170381821,21236498431,23341812121,25685392351,29157724927,38883294847] [(⟨[6143,18541,524287,1728511,63926143,536866807,802668511,2147483647],[],1569275433865790994835662901319540298951455075938504851979,191,42472996861⟩,.jump 1025546318430 [155533180927,226559393791,311065768543,466523598847,906237575167] []),(⟨[131071,524287,1728511,151887871,2147483647,8182546303,12882804607,25685392351],[],26959946667631152802643445685331094045225367862712643884304496576033,225,42472996861⟩,.jump 35184036545022 [68718952447,226559393791,412249747423,906237575167,1099503239167] []),(⟨[18541,48991,131071,524287,25161727,55312351,63926143,2147483647],[],3064991081936937693782597994132042666621512469976235603,182,42472996861⟩,.jump 2051092599780 [68718952447,102741573631,155533180927,311065768543,1099503239167] [])]),(⟨[211,18541,48991,131071,499423,1572607],[],5070612156731014144735064269847,103,1728511⟩,.jump 20674200 [1728511,2373247,4194271,4746493,9492991] []),(⟨[211,6143,18541,48991,131071,499423],[],19807091332290025347151258903,95,1728511⟩,.tail 4),(⟨[211,15607,18541,48991,131071,1048573,1572607],[],166153676472484708566776234757302579,118,1728511⟩,.tail 9),(⟨[211,6143,15607,18541,48991,131071,1048573],[],649038211435198727161780667461171,110,1728511⟩,.jump 33554166 [1728511,2373247,4194271,4746493,9492991,20674201,25083391,25161727] []),(⟨[211,15607,18541,48991,131071,524287,1572607],[],83076917464715942905595902042301201,117,1728511⟩,.jump 16777182 [1728511,2373247,4194271,4746493,9492991] []),(⟨[211,6143,15607,18541,48991,131071,524287],[],324519415204021117335148340460049,109,1728511⟩,.tail 4)]),(⟨[211,1531,6143,15607,18541],[],147578764068463672117,68,53593⟩,.tail 4),(⟨[73,127,211,15607,48991,49141],[],18889561847267024106689,75,53593⟩,.composite),(⟨[73,127,211,15607,24571,48991],[],9444973121206284962159,74,53593⟩,.tail 10),(⟨[73,127,211,1531,15607,49141],[],590310856854642973349,70,53593⟩,.composite),(⟨[73,127,211,1531,15607,24571],[],295161434724068140619,69,53593⟩,.jump 1048572 [53593,74167,131071,149503,195967,499423,524287,786271] []),(⟨[73,127,211,6143,15607,48991],[],2361339379087957694947,72,53593⟩,.jump 524286 [53593,74167,131071,149503,499423] []),(⟨[73,127,211,1531,6143,15607],[],73793361829390362127,67,53593⟩,.tail 3),(⟨[211,1951,18541,48991,49141],[],4722438340918652272067,73,53593⟩,.composite),(⟨[211,1531,1951,18541,49141],[],147579210466135752047,68,53593⟩,.composite),(⟨[73,127,211,1951,48991,49141],[],2361346521690136735577,72,53593⟩,.composite),(⟨[73,127,211,1951,24571,48991],[],1180697287081018899287,71,53593⟩,.tail 3),(⟨[73,127,211,1531,1951,49141],[],73793585040264524957,67,53593⟩,.composite),(⟨[73,127,211,1531,1951,24571],[],36897543355331386067,66,53593⟩,.tail 2),(⟨[73,127,211,1951,6143,48991],[],295186334888229990571,69,53593⟩,.tail 2)]
def sz10082 : Node := ⟨[73,127,211,1531,1951],[1],4505011194741531,53,1952⟩
def pz10082 : Plan := .next [(6143,.exit),(8191,.exit),(9343,.tail 6),(15607,.tail 3),(18371,.tail 2),(18541,.tail 1),(28031,.tail 1),(48767,.tail 1),(48991,.tail 1)]
def sz10083 : Node := ⟨[61,73,127,211,1531],[1],140853758523441,48,1532⟩
def pz10083 : Plan := .next [(1951,.exit),(2531,.tail 11),(2927,.jump 46830 [3061,6121,8191,9343,12241,16381,18541,24481] [(⟨[73,127,211,2927,3061,8191],[],36894798064182805609,66,46831⟩,.jump 108544866 [46831,53593,74167,131071,149503,262111,524221,524287,854683,1048447,1048573,1728511,2096893,2470387,4194271,5947663,9881551,10828381,13674943,16777183,28601983,31545343,33292033,33554167,38273023,50145301,55312351,67108351,75353671,79052383,82671487,95900227] []),(⟨[127,211,2927,3061,9343],[],576489896718683809,60,46831⟩,.tail 8),(⟨[73,127,211,2927,3061],[],4504309371771799,53,46831⟩,.tail 3)]),(3061,.exit),(6143,.jump 24570 [8191,9343,15493,16381,18541] []),(8191,.tail 3),(9343,.tail 1),(15493,.tail 1),(18371,.tail 1),(18541,.tail 1)]
def sz10084 : Node := ⟨[73,211,1523,1531,8191,31231],[],2361219434140497915883,72,48991⟩
def pz10084 : Plan := .jump 524286 [131071,149503,195967,262111,524221] [(⟨[211,1523,1531,8191,31231,131071,149503],[],633825940188844142963640434323,100,524287⟩,.tail 12),(⟨[73,211,1523,8191,31231,131071,195967],[],39614184086666231282516235601,96,524287⟩,.tail 10),(⟨[73,211,1523,1531,31231,131071,524221],[],19807079765437680951782528383,95,524287⟩,.jump 4194270 [524287,1048573,1285411,1728511,3135487] [(⟨[73,211,1523,1531,31231,131071,524221,524287],[],10384594428982025433167206458337921,114,4194271⟩,.jump 25551699966 [16777183,18238903,20566591,24952831,31545343,37307407,38273023,52717927,67108351,82266367,95629321,145911223,164532733,382517287,536866807,661587967,761037007,765034573,1193837023,1224734431,1769996287,2147483647,3210739711,4898937727,6420658807,8186956801,8679101401,10530094591,12240553183,12774217327,12775752511,21303038557] [(⟨[73,524221,524287,20566591,536866807,2147483647,12240553183],[],1496577676636675573286492799127893770022729567617939,171,25551699967⟩,.jump 40127045828460 [274842779647,313532612461,627065224921,1254128058367,2695704215551] [])])]),(⟨[73,211,1523,1531,31231,131071,262111],[],9903558774636338475476316853,94,524287⟩,.jump 3210739710 [524287,1048573,1285411,1728511,3135487,4194271,9326851,16777183,18238903,20566591,24952831,31545343,33554167,37307407,38273023,41133151,52717927,55312351,67108351,74614807,82266367,95629321,100335583,145911223,164532733,382517287,442498807,457781101,536866807,612366631,661587967,761037007,765034573,1009450423,1073733343,1193837023,1224734431,1769773471,1769996287,2147477503,2147483647,2449165183] []),(⟨[73,211,1523,1531,8191,31231,131071],[],309487392452229202332700693,89,524287⟩,.jump 2096892 [524287,1048447,1048573,1285411,1728511] []),(⟨[211,1523,8191,31231,149503,195967],[],618972208569679486212797641,90,524287⟩,.tail 7),(⟨[211,1523,1531,31231,149503,524221],[],309485912442543126039117703,89,524287⟩,.tail 8),(⟨[211,1523,1531,31231,149503,262111],[],154743251407760126567304973,88,524287⟩,.jump 9326850 [524287,1048573,1285411,1728511,3135487] []),(⟨[211,1523,1531,8191,31231,149503],[],4835745055648039176962413,83,524287⟩,.jump 2096892 [524287,1048447,1048573,1285411,1728511] []),(⟨[73,211,1523,31231,195967,524221],[],19342900203920301964659661,85,524287⟩,.jump 18238902 [524287,1048573,1285411,1728511,16777183] []),(⟨[73,211,1523,31231,195967,262111],[],9671468551144945105707151,84,524287⟩,.jump 18238902 [524287,1048573,1285411,1728511,16777183] [])]
def sz10085 : Node := ⟨[61,73,211,1523,1531],[],563045339189503,50,8191⟩
def pz10085 : Plan := .jump 48990 [8191,9343,16381,25741,31231] [(⟨[73,1523,1531,8191,25741],[],9223450429115583883,64,48991⟩,.tail 8),(⟨[73,211,1523,1531,8191,31231],[],2361219434140497915883,72,48991⟩,.exit),(⟨[61,73,211,1523,1531,8191],[],4611904373301219073,63,48991⟩,.jump 55312350 [48991,102967,131071,149503,195967,262111,499711,524221,524287,569983,1048447,1048573,1285411,1728511,2096893,3135487,4194271,7995391,9326851,12561973,15990781,16777183,20566591,20674201,24952831,25083391,31545343,31981567,33554167,37307407,38273023,41133151] [(⟨[1523,8191,102967,131071,149503,1048573,25083391],[],170141184211502452016136509856962470753,128,55312351⟩,.jump 12775752510 [802668511,2147205121,2147477503,2147483647,9796632583] [])]),(⟨[1523,1531,9343,25741],[],144118582137807283,58,48991⟩,.tail 5),(⟨[211,1523,1531,9343,31231],[],36894608973053739283,66,48991⟩,.tail 13),(⟨[61,211,1523,1531,9343],[],72062090466404473,57,48991⟩,.jump 524286 [48991,102967,131071,195967,499711] [])]
def sz10086 : Node := ⟨[73,211,383,1951,6091],[],18017025018705913,55,8191⟩
def pz10086 : Plan := .jump 131070 [8191,9343,15607,16381,98047] [(⟨[73,211,1951,6091,8191,98047],[],37779442373906525895047,76,131071⟩,.jump 536866806 [131071,149503,194911,249727,262111,524221,524287,1048447,1048573,1728511,2096893,2570401,3293287,3995647,4194271,12474367,16777183,24948607,31545343,33554167,38273023,55312351,67108351,82252441,105384793,127860223,252361063,255721471,442444633,442498807,480819901,511442941] [(⟨[73,98047,1048447,4194271,12474367,127860223,442498807],[],5708990771760542434684651603995133308067316273,153,536866807⟩,.tail 3),(⟨[73,98047,1048447,4194271,12474367,55312351,127860223],[],713623848082781409843828175186225566089742089,150,536866807⟩,.jump 39186755070 [916151167,1832302333,2147483647,8588877823,16366108543] []),(⟨[73,211,98047,262111,12474367,16777183,67108351,511442941],[],730750819060412641711435403868223105711144305857,160,536866807⟩,.tail 4),(⟨[73,211,98047,262111,12474367,16777183,67108351,255721471],[],365375410244607440198190591506592135658476754667,159,536866807⟩,.tail 4),(⟨[73,211,1951,98047,262111,12474367,16777183,67108351],[],2787593167674329215111819234096933755983627,142,536866807⟩,.jump 3020435880 [536866807,916151167,1022757121,1769773471,1769996287,1832302333,2147483647,2449165183] []),(⟨[98047,149503,2096893,3995647,82252441],[],2596148430730683936965501722044107,112,536866807⟩,.tail 5)]),(⟨[73,211,383,1951,6091,8191],[],147577451928220133383,68,131071⟩,.jump 1073733342 [131071,149503,194911,249727,262111,323251,524221,524287,1048447,1048573,1568767,1728511,2096893,2570401,3293287,3995647,4194271,7157503,12474367,16777183,24948607,25100287,31545343,33554167,37325647,38273023,50200543,50200573,55312351,57260023,67108351,82252441,105384793,127860223,200777791,200800771,252361063,255721471,331010047,401554051,442444633,442498807,480819901,511442941,536866807,612366631,662018047,798355423,916159927,961639801,974434753,1009327783,1009450423,1022757121,1044995437] [(⟨[383,8191,149503,4194271,82252441,127860223],[],5316911986496836305381116060829527239,123,1073733343⟩,.tail 7),(⟨[211,149503,194911,524287,2096893,3995647,50200543,536866807],[],187072209757624090278687495096155570441203422782207,168,1073733343⟩,.tail 2),(⟨[211,149503,194911,524287,2096893,3995647,50200543,67108351],[],23384026263259487332167749831148690799529172900551,165,1073733343⟩,.tail 3),(⟨[524287,1568767,2096893,4194271,252361063,255721471,798355423],[],95780971331527716334142357714663036176308382367500661,177,1073733343⟩,.tail 2),(⟨[211,149503,524287,1568767,2096893,4194271,511442941,798355423],[],23945242880947792095561590601958118700758966640920021,175,1073733343⟩,.jump 137437872126 [1769996287,2147483647,6386843383,7079929447,10592314783] []),(⟨[149503,524287,1568767,2096893,33554167,82252441,511442941],[],93536104945216168660905732135814373862588115507049,167,1073733343⟩,.tail 4),(⟨[149503,524287,1728511,2096893,3995647,25100287,67108351,798355423],[],392318858648618601580860781454957673557064076897869797987,189,1073733343⟩,.tail 4),(⟨[383,149503,1728511,2096893,4194271,16777183,511442941,798355423],[],1532495543316913639775353519601459983266558523054032361,181,1073733343⟩,.tail 4),(⟨[383,1951,149503,194911,2096893,16777183,33554167,55312351],[],365375409668284930071992643195873170782948274779,159,1073733343⟩,.jump 32732348412 [2147483647,4091543551,16366174207,19110633727,32728305943] []),(⟨[149503,524287,2096893,4194271,25100287,442498807,511442941,798355423],[],803469022952978365426595795982558416454389236230185130218897,200,1073733343⟩,.tail 3),(⟨[1951,149503,194911,524287,2096893,33554167,50200573,55312351],[],1496577677768559245920917308240990520041392235586161,171,1073733343⟩,.tail 4),(⟨[149503,262111,1568767,1728511,12474367,33554167,127860223],[],1461501640560767069976499764866055771115958751959,161,1073733343⟩,.tail 3),(⟨[149503,249727,262111,4194271,12474367,50200543,55312351],[],365375410002938597105796157104316393552266597887,159,1073733343⟩,.tail 3),(⟨[8191,149503,4194271,12474367,16777183,127860223,662018047],[],23384026223627538533440251909386529967413943111871,165,1073733343⟩,.tail 3),(⟨[149503,1048447,1048573,1568767,1728511,12474367,33554167,127860223],[],6129982179168456310724929808710664609743829095614845339,183,1073733343⟩,.jump 137422045182 [1073733343,2147477503,2147483647,8588877823,16366108543] []),(⟨[149503,249727,1048447,1048573,4194271,12474367,50200543,55312351],[],1532495544216432555906132782283356507898342463169256227,181,1073733343⟩,.jump 137437872126 [2045763583,2147477503,2147483647,8588877823,137422045183] []),(⟨[131071,194911,524221,1728511,127860223,916159927],[],696898287585269948523883148143395998678267,140,1073733343⟩,.tail 3),(⟨[383,194911,249727,262111,1048573,4194271,31545343],[],174224572128178386555363058415964998475613,138,1073733343⟩,.jump 411239883006 [2045763583,2147477503,2147483647,19110633727,137437872127] []),(⟨[73,194911,249727,262111,1048573,33554167,331010047],[],2787593150919790893359957712732174073226099,142,1073733343⟩,.tail 3),(⟨[73,211,194911,249727,1048573,33554167,401554051],[],2722258937889897038955949072519338489467,132,1073733343⟩,.jump 26978507262 [1769996287,2045763583,2147477503,2147483647,4898908381] []),(⟨[211,383,194911,249727,262111,33554167,612366631],[],5444517880447467062863864463524543884019,133,1073733343⟩,.jump 19110633726 [1073733343,1769773471,1769996287,2045763583,2147483647] []),(⟨[73,211,383,194911,249727,262111,1048573,33554167],[],680564736167301476094162974572869032521,130,1073733343⟩,.jump 32302339836 [1073733343,1510233343,1769773471,1769996287,2045763583,2147477503,2147483647,2449165183,4898908381,19110633727,21184643071,26978507263] []),(⟨[131071,194911,262111,524287,1568767,127860223,1009450423],[],182687704763051654534294327509396863213721842167,158,1073733343⟩,.tail 6),(⟨[73,131071,194911,262111,524287,1568767,1728511,127860223],[],22835963118003630798858079660881415019645981687,155,1073733343⟩,.jump 51094359360 [1224734431,2147483647,2449165183,4898937727,16366108543] [])]),(⟨[211,1951,6091,9343,98047],[],590312672109897885647,70,131071⟩,.jump 1728510 [131071,194911,249727,524287,1048573] []),(⟨[211,383,1951,6091,9343],[],2305932393832456783,62,131071⟩,.jump 1048572 [131071,194911,249727,323251,524287] [])]
def sz10087 : Node := ⟨[61,73,211,383,1523],[],140853275577779,48,1524⟩
def pz10087 : Plan := .jump 8190 [1531,1951,3061,6091,6121] [(⟨[61,73,211,1531,6091],[],2251811661853751,52,8191⟩,.tail 10),(⟨[61,73,211,1523,1531],[],563045339189503,50,8191⟩,.exit),(⟨[73,211,383,1951,6091],[],18017025018705913,55,8191⟩,.exit),(⟨[73,211,383,1523,1951],[],4504995748397489,53,8191⟩,.jump 131070 [8191,9343,15607,16381,98047] [(⟨[211,1523,8191,9343,15607,98047],[],9671470177226026073100817,84,131071⟩,.jump 41133150 [262111,499423,524221,524287,1048447,1048573,1285411,1728511,2096893,16777183,20566591,24952831] []),(⟨[211,383,1523,8191,9343,15607],[],37779565696834864768913,76,131071⟩,.jump 7079929446 [131071,262111,323251,499423,524221,524287,1048447,1048573,1166617,1285411,1568767,1728511,2096893,4194271,4666471,9332941,16777183,20566591,24952831,25100287,33554167,37331743,41133151,50200543,50200573,55312351,63926143,67108351,74663551,82266367,164532733,200777791,200800771,306151423,331010047,382558783,401554051,442444633,442498807,536866807,612228103,662018047,1073733343,1166529607,1606222327,1769773471,1769996287,2147205121,2147477503,2147483647,3212444671,3642723583,3938502367,5295497881,6425624671] [(⟨[1523,15607,262111,323251,16777183,33554167,306151423,2147483647],[],191561942652626994017421479921679766700969801377827577,178,7079929447⟩,.tail 3),(⟨[211,9343,262111,4194271,4666471,63926143,2147477503],[],356811923372340051001271013394322901701888219,149,7079929447⟩,.tail 3),(⟨[211,9343,262111,1048573,4194271,4666471,63926143,2147483647],[],374144419362075339780633790205081637253461180906863,169,7079929447⟩,.tail 3),(⟨[211,15607,524221,4194271,9332941,306151423,2147477503,2147483647],[],24519928654605503085400779902740492556301377455190365037,185,7079929447⟩,.jump 1812461938686 [56632643071,137437872127,274842779647,431630188543,906238099033] []),(⟨[211,15607,524221,4194271,9332941,306151423,2147477503],[],11417981547314433675592399005933148582575156371,154,7079929447⟩,.tail 2),(⟨[211,15607,524221,1048573,4194271,9332941,306151423,2147483647],[],11972621418956795556599575695278567256421966001066567,174,7079929447⟩,.tail 2),(⟨[1523,15607,524221,1568767,1728511,4194271,16777183,306151423,2147483647],[],401734511078656260942471028522349016123190188647660749028257,199,7079929447⟩,.jump 1812243529860 [137437872127,205621428223,226559393791,274842779647,906237575167] [])]),(⟨[211,1523,1951,9343,16381,98047],[],2417874863902560721435771,82,131071⟩,.jump 4194270 [131071,249727,524287,1048573,1285411,1728511,3293287,3995647] [(⟨[211,1523,1951,9343,16381,98047,131071,524287],[],166153510884458255349241002327276667,118,4194271⟩,.jump 25551699966 [16777183,20566591,24952831,33548287,63918661,67108351,82266367,99793051,164532733,190167871,255721471,306151423,380335741,511442941,536866807,597302323,1022698591,1769996287,2147483647,3042685951,3642723583,4091543551,4294148101,8679101401,9556837183,10530094591,10592213503,12170743807,12775752511,16366174207,24341487487,24341487607] [(⟨[211,16381,98047,131071,16777183,306151423,2147483647,24341487487],[],3064991081864037521914619866574992617556343133668511719,182,25551699967⟩,.tail 6),(⟨[211,16381,98047,131071,16777183,190167871,306151423,2147483647],[],23945242828046514567822685165915407391528857567356327,175,25551699967⟩,.tail 3),(⟨[1951,16381,98047,524287,20566591,306151423,536866807],[],1427247692744051507684993383802601844957895813,151,25551699967⟩,.tail 4),(⟨[98047,524287,33548287,164532733,306151423,536866807,2147483647,16366174207],[],421249166708449099768681139554433922067459583328981730825148288027,219,25551699967⟩,.tail 3)])]),(⟨[211,383,1523,1951,9343,16381],[],9444920016672419924219,74,131071⟩,.jump 1728510 [131071,249727,323251,524287,1048573,1166617,1285411,1568767] [])]),(⟨[61,73,211,383,6091],[],563320618216843,50,8191⟩,.jump 51480 [8191,9343,16381,25741,31231] [])]
def sz10088 : Node := ⟨[61,73,127,211,383],[1],35236439918013,46,384⟩
def pz10088 : Plan := .next [(761,.jump 51480 [8191,9343,16381,25741,31231] [(⟨[73,383,761,8191,25741],[],1152926853528421133,61,51481⟩,.jump 16777182 [262111,524221,524287,1048447,1048573,1568767,2096893,7157503] []),(⟨[73,211,383,761,8191,31231],[],295151290031359753133,69,51481⟩,.jump 524220 [98047,131071,149503,262111,323251] [(⟨[73,211,761,8191,31231,98047],[],75557959618028014922797,77,524221⟩,.tail 3),(⟨[73,211,383,761,31231,131071,262111],[],1237940068581266700094631603,91,524221⟩,.jump 2449165182 [52717927,67108351,95067163,200800771,331010047,401554051,536866807,765534271,1510233343,1769773471,1769996287,2147483647] []),(⟨[73,211,383,761,8191,31231,131071],[],38685774735700354202895443,86,524221⟩,.jump 2096892 [524287,1048447,1048573,1568767,1728511] [(⟨[73,211,383,761,31231,131071,1048447,1048573],[],5192296983238467208247225745725063,113,2096893⟩,.tail 8),(⟨[73,211,761,31231,131071,524287,1048447,1568767],[],10633827584444384380875194298840270253,124,2096893⟩,.tail 9),(⟨[73,383,761,31231,131071,524287,1048447,1728511],[],21267656421779859709391895862410493697,125,2096893⟩,.jump 51063562662 [4194271,7157503,16777183,18238903,25100287,33554167,38273023,50200573,55312351,57260023,67108351,95067163,145911223,200800771,442498807,536866807,765534271,1009450423,1044995437,1073733343,1224734431,1595929627,2147483647,3191472667,3191865343,3664641901,4898908381,4898937727,6382945333,6425624671,8186956801,8588877823,10592315407,10893721087,12767360923,12851249407,21303038557,21787439131,25699532863,29317134631,29317135207,39186755071] [(⟨[73,1728511,16777183,50200573,95067163,1073733343,8588877823],[],23945242826185830749954277596197858587131335674157223,175,51063562663⟩,.tail 3)]),(⟨[73,211,383,761,31231,131071,524287,1048447],[],2596150967506455208373964659159597,112,2096893⟩,.jump 442444632 [2096893,4194271,7157503,16777183,18238903,25100287,31545343,33554167,38273023,50200573,52717927,57260023,67108351,95067163,145911223,200800771,331010047] []),(⟨[73,211,761,8191,31231,131071,1048573,1568767],[],166153556025986473147529115105439111,118,2096893⟩,.tail 7),(⟨[73,383,761,8191,31231,131071,1048573,1728511],[],332307131628396244595623396658289539,119,2096893⟩,.tail 8),(⟨[73,211,383,761,8191,31231,131071,1048573],[],40564858871937527507592683352839,106,2096893⟩,.tail 3),(⟨[73,761,8191,31231,131071,524287,1568767,1728511],[],680565220792444497618505449923679940609,130,2096893⟩,.jump 50200542 [4194271,16777183,18238903,33554167,38273023] []),(⟨[73,761,31231,131071,1048447,1568767,1728511],[],166153776794925807391671299281973119,118,2096893⟩,.tail 3)]),(⟨[211,383,761,31231,149503,262111],[],19342831765770482803709723,85,524221⟩,.tail 2),(⟨[761,8191,31231,149503,323251],[],2417855715454545743849701,82,524221⟩,.tail 3),(⟨[211,383,761,8191,31231,149503],[],604465798815868180447163,80,524221⟩,.jump 50200542 [524287,1048447,1048573,1568767,1728511,2096893,16777183,25100287] []),(⟨[73,761,31231,262111,323251],[],37779104117228345025811,76,524221⟩,.tail 3),(⟨[73,211,383,761,31231,262111],[],9444805247394669302093,74,524221⟩,.jump 7157502 [524221,524287,1048573,1568767,1728511] [])]),(⟨[61,73,211,383,761,8191],[],576485821520698823,60,51481⟩,.jump 2970942 [98047,102967,131071,149503,185683,262111,323251,499711,524221,524287,569983,1048447,1048573,1495231,1568767,1728511,2096893] []),(⟨[383,761,9343,25741],[],18014753233194533,55,51481⟩,.tail 5),(⟨[211,383,761,9343,31231],[],4611808320798126533,63,51481⟩,.jump 1568766 [98047,131071,323251,524287,1048573] []),(⟨[61,211,383,761,9343],[],9007726539934223,54,51481⟩,.jump 499710 [98047,102967,131071,185683,323251] [])]),(1523,.exit),(1531,.exit),(1951,.next [(2297,.jump 131070 [8191,9187,9343,15607,16381,18541,53593,74167] []),(2531,.jump 74166 [8191,9343,15607,16381,18541] []),(6143,.jump 24570 [8191,9343,15607,16381,18541] []),(8191,.tail 2),(9343,.tail 1),(15607,.tail 1)]),(2297,.wide),(2531,.tail 2),(2927,.tail 1),(6143,.tail 1),(8191,.tail 1),(9343,.tail 1)]
def sz10089 : Node := ⟨[73,421,761,16381,131071,499711,786271,1048573],[],5316913531139272754174682743150264083,123,1724413⟩
def pz10089 : Plan := .jump 33554166 [3448831,3933823,4194271,20504383,33548287] [(⟨[73,761,16381,131071,499711,786271,1048573,3448831],[],43556143017844629909864668075395887001513,136,33554167⟩,.jump 26147686076526 [1610283007,2147477503,2147483647,3191865343,3640054771,4294148101,7280109541,14560219087,68718952447,74708793343,103058112511,116502196207,137412739231,167971865023,206114652481,274825478461,313532612461,389406792703,452045176831,466012340077,612712684543,627065224921,817115190271,817117528063,824464900087,1099500093463,1099503239167,1343774920183,1648627872127,1807849619551,1864035139327,2508253724671,3065486536687,3616333824007,4397207655391,6535693411243,7456197441247,8796067856383,9803402952703,10031206498303,11182006492927,13073843044351] [(⟨[499711,2147477503,103058112511,274825478461,452045176831,627065224921,817117528063],[],1809251394333080275680145444211636981466175824622487920792542580371110617163,251,26147686076527⟩,.jump 34339878439223262 [211063014422527,321057395159551,1073121201225727,3377008230760447,4292484804902911] []),(⟨[761,499711,2147477503,274825478461,452045176831,627065224921,824464900087],[],13479973333575576602093021022382646426761456866930432301101122341237,224,26147686076527⟩,.jump 4292484804902910 [67070075076607,70368542818303,209182087184383,321057395159551,1073121201225727] [])]),(⟨[761,16381,131071,499711,786271,1048573,3933823],[],680564758982425645516080857472671112673,130,33554167⟩,.jump 2046816222 [63963007,67108351,127926013,536866807,1610283007] []),(⟨[73,16381,499711,786271,1048573,4194271,20504383],[],10889035784545303972232237034205204484369,134,33554167⟩,.jump 41992976382 [459182263,612366631,1610283007,2147477503,2147483647] []),(⟨[73,421,761,499711,786271,1048573,4194271,33548287],[],348449151712839536004343122723080239615441,139,33554167⟩,.jump 357622112502 [55181311,62941183,63963007,127926013,220725247,328070143,459182263,612366631,1610283007,2046816223,2147477503,2147483647,3191865343,4898049901,5987280127,7063207903,9796099801,12767360923,16374529663,36757650871,74708793343,78368798407,103058112511,107713705471,113011324927,128903542783,137437872127,147030603487,194703393307,215427410941,257807089663,313532612461] []),(⟨[73,421,761,16381,499711,786271,1048573,4194271],[],170141192431316223069366990133558157683,128,33554167⟩,.jump 116503082010 [33554167,38273023,55181311,62941183,63963007,127926013,153064063,220725247,328070143,459182263,612366631,1073733343,1224512503,1610283007,2046816223,2147477503,2147483647,3191865343,3640054771,4898908381,5987280127,7063207903,7280109541,12767360923,14560219087,16374529663,19592200063,36757650871,74708793343,103058112511,107713705471,113011324927] [])]
def sz10090 : Node := ⟨[73,421,761,16381,24571,131071,499711],[],158457026040652746251720128171,98,524287⟩
def pz10090 : Plan := .jump 1724412 [524287,786271,862207,1048573,1281523] [(⟨[73,761,16381,131071,499711,524287,786271,862207],[],5444518333569672522506240853752092735459,133,1724413⟩,.jump 389406792702 [16777183,33548287,38273023,63963007,67108351,125882221,127926013,153064063,459182263,536866807,1224512503,1224734431,1595929627,1610283007,2046816223,2147483647,3191865343,3640054771,4028231071,4294148101,4898049901,4898937727,7280109541,9796099801,14560219087,16374529663,19592200063,68718952447,74708793343,78368798407,103058112511,113011195903,116502196207,116503082011,137412739231,194703393307,206114652481,233006164021,274825478461,313475201023,313532612461,357623126911] [(⟨[761,16381,131071,16777183,1610283007,2046816223,2147483647,4028231071],[],200867255532993472732228483486718280378440451372268584867637,198,389406792703⟩,.jump 6535693411242 [817117528063,1099503239167,2062454308351,3268463683327,4191879624703] [])]),(⟨[73,421,761,16381,131071,499711,786271,1048573],[],5316913531139272754174682743150264083,123,1724413⟩,.exit),(⟨[73,16381,131071,499711,524287,786271,1281523],[],10633828905709573933441393323683947391,124,1724413⟩,.jump 536866806 [4194271,10252183,16777183,33548287,33554167,38273023,63963007,67108351,127926013,153064063,164034943,459182263] []),(⟨[73,421,761,16381,131071,499711,524287,786271],[],2658459300878828555062911110011436977,122,1724413⟩,.tail 3),(⟨[73,761,16381,24571,131071,499711,862207,1048573],[],340282504108532877668082656634520930861,129,1724413⟩,.tail 7),(⟨[73,761,16381,24571,131071,499711,524287,862207],[],170141414314072913220124923871721926159,128,1724413⟩,.jump 33554166 [1724413,4194271,14349463,16777183,33548287] []),(⟨[73,16381,24571,131071,499711,1048573,1281523],[],664614518053077724408812045823054289,120,1724413⟩,.jump 38273022 [4194271,10252183,14349463,33548287,33554167] []),(⟨[73,421,761,16381,24571,131071,499711,1048573],[],166153759166525372095404929956649983,118,1724413⟩,.tail 3)]
def sz10091 : Node := ⟨[61,73,421,761,16381,24571],[],147576026693729461951,68,49141⟩
def pz10091 : Plan := .jump 524286 [131071,149503,185683,245863,499711] [(⟨[73,421,16381,24571,131071,185683],[],77371332894030420758646983,87,524287⟩,.jump 33554166 [3448831,3933823,4194271,14349463,33548287] []),(⟨[761,16381,24571,131071,245863,499711],[],1267651052400774612035488428481,101,524287⟩,.jump 127926012 [4194271,33548287,33554167,63963007,67108351] []),(⟨[61,761,16381,24571,131071,245863],[],154742869771622500473603331,88,524287⟩,.tail 7),(⟨[73,421,761,16381,24571,131071,499711],[],158457026040652746251720128171,98,524287⟩,.exit),(⟨[61,73,421,761,16381,24571,131071],[],19342937394773814307379521,85,524287⟩,.jump 1950875280 [524287,569983,786271,862207,1048573,1281523,1724413,2970943,3448831,3933823,4194271,7995391,10252183,14349463,15990781,16777183,20504383,23767543,31975711,31981567,33548287,33554167,38273023,47962591,52594687,54219727,55181311,62941183,67108351,125882221,153064063,164034943,191850367,220725247,251764297,255850591,255852511,328070143,459182263,511611391,511701181,511703623,511705021,536866807,612366631,625383223,1023408223,1023410041,1073733343,1224512503,1224734431,1250767423,1534802911,1595929627,1610283007] []),(⟨[421,16381,24571,149503,185683],[],1208928213607142546780303,81,524287⟩,.tail 5),(⟨[421,761,16381,24571,149503,499711],[],2475893360751535325241053011,92,524287⟩,.tail 8),(⟨[61,421,761,16381,24571,149503],[],302233681079351174658361,79,524287⟩,.jump 7995390 [524287,786271,862207,1048573,1281523,1724413,2970943,3448831] []),(⟨[16381,24571,185683,245863],[],4722388214170407943403,73,524287⟩,.tail 4),(⟨[73,421,16381,24571,185683],[],590300927695908482873,70,524287⟩,.jump 3448830 [524287,786271,862207,1048573,1724413] []),(⟨[61,73,421,761,16381,24571],[],147576026693729461951,68,524287⟩,.jump 1281522 [524287,569983,786271,862207,1048573] [])]
def sz10092 : Node := ⟨[61,421,761,6143,8191,9343],[],2361203949879409779383,72,49141⟩
def pz10092 : Plan := .jump 524286 [131071,185683,262111,499711,524221] [(⟨[61,421,761,6143,8191,9343,131071],[],309485362914644119193509193,89,524287⟩,.jump 10252182 [1048447,1281523,1572607,2096893,2970943,3448831,4194271,7995391] [(⟨[421,761,6143,9343,131071,1048447,7995391],[],5192297180675740257296844364327811,113,10252183⟩,.jump 817017002742 [20504383,25161727,55181311,67108351,100646911,220725247,255852511,306151423,328070143,511705021,536866807,598377343,1023410041,1820165887,2147483647,3191472667,3191865343,3220676611,6382945333,6441353221,7063207903,8588877823,10593087487,11973278731,12882804607,16374560767,21186174973,32749121311,41992976383,42372349951,51063562663,51063562687,51530825767,68718952447,69058761943,84744699901,87353742577,102127125343,113011324927,128889749503,130996485247,137422045183,191572459711,226020926167,261992970493,261992970751,412199034943,412249747423,430855630207,452041852333,523985940991,552470095543,671887622143,743402621791,778815043483] [(⟨[131071,20504383,100646911,306151423,16374560767,137422045183],[],47890485652135286558664419183043778260061408262007233,176,817017002743⟩,.tail 4),(⟨[421,1048447,25161727,67108351,1820165887,130996485247],[],45671926166636134753110313964679477828761038427,156,817017002743⟩,.tail 3),(⟨[421,25161727,67108351,1023410041,1820165887,137422045183],[],46768052394652095364608949071423243854086441958909,166,817017002743⟩,.tail 3),(⟨[1048447,25161727,67108351,2147483647,11973278731,130996485247],[],1532495540867749808258765065368692444223365469234611957,181,817017002743⟩,.tail 3),(⟨[25161727,67108351,1023410041,2147483647,11973278731,137422045183],[],1569275433849135940454599076236876660169867909828129562419,191,817017002743⟩,.tail 4)]),(⟨[61,421,761,6143,9343,131071,1048447],[],39614088669487227790999527881,96,10252183⟩,.jump 52594686 [20504383,23982271,25161727,31981567,47964541] []),(⟨[61,6143,8191,9343,1281523,4194271],[],39614086096534007187218632519,96,10252183⟩,.jump 306151422 [10252183,23982271,25161727,31981567,33554167,47964541,100646911,164034943] []),(⟨[6143,8191,9343,131071,1281523,7995391],[],162259315043232298385458490395789,108,10252183⟩,.jump 164034942 [10252183,15990781,25161727,67108351,100646911] []),(⟨[61,6143,8191,9343,131071,1281523],[],1237940485666951147418927719,91,10252183⟩,.tail 3),(⟨[761,8191,9343,131071,1572607,3448831,7995391],[],85070599386029011288019626657036809337,127,10252183⟩,.jump 536866806 [15990781,67108351,255852511,306151423,511705021] []),(⟨[421,761,8191,9343,1572607,4194271,7995391],[],332307045976405153612086941167629667,119,10252183⟩,.jump 255852510 [15990781,20504383,33554167,55181311,220725247] []),(⟨[61,421,761,8191,9343,1572607,4194271],[],2535301876363609280688999876457,102,10252183⟩,.tail 3)]),(⟨[421,6143,8191,9343,185683],[],9444764934522273239809,74,524287⟩,.tail 8),(⟨[421,761,6143,9343,499711,524221],[],1237941334683164896761127223,91,524287⟩,.jump 25161726 [1281523,1572607,3448831,10252183,20504383] []),(⟨[421,761,6143,9343,262111,499711],[],618971848085328581371131293,90,524287⟩,.tail 8),(⟨[61,421,761,6143,9343,524221],[],151116187988003183244773,78,524287⟩,.tail 11),(⟨[61,421,761,6143,9343,262111],[],75558238128048098728343,77,524287⟩,.tail 9),(⟨[421,761,6143,8191,9343,499711],[],19342944049150651479758333,85,524287⟩,.jump 3448830 [524287,862207,1048447,1048573,1281523,1572607,1724413,2096893] []),(⟨[61,421,761,6143,8191,9343],[],2361203949879409779383,72,524287⟩,.jump 2970942 [524287,862207,1048447,1048573,1281523,1572607,1724413,2096893] [])]
def sz10093 : Node := ⟨[61,73,421,761,6143],[],2252335522855343,52,6144⟩
def pz10093 : Plan := .jump 49140 [8191,9343,16381,24571,31231] [(⟨[61,421,761,6143,8191,9343],[],2361203949879409779383,72,49141⟩,.exit),(⟨[61,73,421,761,16381,24571],[],147576026693729461951,68,49141⟩,.exit),(⟨[73,421,761,6143,16381,31231],[],18889895353948687762193,75,49141⟩,.tail 8),(⟨[61,73,421,761,6143,16381],[],36895508199893373683,66,49141⟩,.jump 524286 [51361,53887,107773,131071,149503,185683,245863,499711] []),(⟨[73,421,761,8191,24571,31231],[],37780559417900431218631,76,49141⟩,.jump 459182262 [49141,53887,107773,131071,149503,245863,262111,524221,524287,786271,862207,1048447,1048573,1281523,1572511,1724413,2096893,3448831,3933823,4194271,6290047,10252183,12580093,14349463,16777183,18238903,20504383,33554167,38273023,50320351,55181311,62941183,67108351,95067163,125882221,145911223,149585203,164034943,201281407,220725247,251764297,328070143] [(⟨[31231,49141,131071,149503,524221,524287,1281523],[],2722258940895609033636811498915635402131,132,459182263⟩,.composite),(⟨[31231,149503,524221,16777183,20504383,50320351,67108351],[],730750821060685860708068991264662981724028647869,160,459182263⟩,.jump 37353025542 [536866807,1610251231,2147483647,25764019711,32743892101] []),(⟨[149503,262111,1724413,4194271,16777183,95067163,201281407],[],23384026215626695491034575868224697987014091325489,165,459182263⟩,.tail 3)]),(⟨[61,73,421,761,8191,24571],[],73792517834585069461,67,49141⟩,.jump 52594686 [49141,51361,53887,107773,131071,149503,185683,245863,262111,499711,524221,524287,569983,786271,862207,1048447,1048573,1281523,1572511,1724413,2096893,2970943,3448831,3933823,4194271,6290047,6574207,7995391,10252183,12580093,14349463,15990781,16777183,20504383,23767543,25064167,29994823,31981567,33554167,38273023,47962591,50320351] []),(⟨[61,73,421,761,6143,8191],[],18448880267708114513,65,49141⟩,.tail 3),(⟨[421,761,9343,24571,31231],[],590330126185010492431,70,49141⟩,.tail 11),(⟨[61,421,761,9343,24571],[],1153025445784177261,61,49141⟩,.jump 185682 [49141,51361,53887,107773,131071] [])]
def sz10094 : Node := ⟨[61,73,421,761],[1],1099952233203,41,762⟩
def pz10094 : Plan := .next [(2927,.tail 12),(5051,.tail 15),(6143,.exit),(8191,.tail 9),(9343,.tail 2),(10103,.tail 1),(26717,.tail 1),(28031,.tail 1),(31231,.tail 1)]
def sz10095 : Node := ⟨[73,421,1951,6091,6143,16381],[],9445063320679629947443,74,49141⟩
def pz10095 : Plan := .jump 2147483646 [53887,107773,131071,149503,194911,245863,249727,524287,862207,1048573,1572607,1642741,1724413,3448831,3933823,3995647,4194271,12474367,16777183,24948607,25161727,33548287,33554167,38273023,55181311,62941183,63918661,67108351,100646911,125882221,127860223,153064063,210270847,220725247,229600621,251764297,255721471,420541951,459201241,511442941,536866807,612366631,798355423,841083391,974434753,1022698591,1073733343,1224512503,1224734431,1396956031,1682166781,1836806143,2014080511,2045763583,2147477503] [(⟨[107773,16777183,798355423,1022698591,1836806143],[],696898288035310126701520331339766979603037,140,2147483647⟩,.tail 3),(⟨[73,6143,107773,16777183,798355423,1022698591],[],170141183694999455316990997163533421701,128,2147483647⟩,.tail 3),(⟨[73,16381,107773,194911,16777183,25161727,255721471],[],696898287480437581979696364090932581475153,140,2147483647⟩,.tail 3),(⟨[73,107773,194911,16777183,33548287,100646911,255721471],[],5708990771036283633449945205106553383538637083,153,2147483647⟩,.tail 3),(⟨[6143,107773,524287,33548287,38273023,511442941,798355423],[],46768052402044124863968297595984591855757530109143,166,2147483647⟩,.tail 3)]
def sz10096 : Node := ⟨[73,421,1951,6091,6143],[],576586491708664303,60,6144⟩
def pz10096 : Plan := .jump 49140 [8191,9343,15607,16381,24571] [(⟨[73,421,6091,6143,8191,15607],[],37780138911128416635961,76,49141⟩,.jump 882789846 [53887,107773,131071,149503,194911,245863,262111,499423,524221,524287,862207,1048447,1048573,1572607,1724413,2096893,3448831,3933823,4194271,9114487,12474367,16777183,24948607,25161727,33554167,36457951,38273023,55181311,62941183,63926143,67108351,100646911,125882221,210257503,220725247,229600621,251764297,291663583,459201241,536866807,612366631,798355423] [(⟨[73,15607,107773,1572607,2096893,12474367,16777183],[],21778071487235602823622841525534361287481,135,882789847⟩,.jump 128899956726 [12882796543,16112494591,37332942847,56504090623,64449978367] []),(⟨[73,6091,15607,53887,131071,524221,25161727],[],166153499586425769183056045390733263,118,882789847⟩,.tail 5),(⟨[6091,53887,131071,524221,36457951,100646911],[],21267647997643682958240515333865472319,125,882789847⟩,.jump 9333235446 [1166654431,2147483647,3193438207,4666617727,6386876413] []),(⟨[73,6091,15607,53887,131071,262111,524287,25161727],[],43556143006043450934044689572376237559771,136,882789847⟩,.tail 6),(⟨[6091,53887,131071,262111,524287,36457951,100646911],[],5575186318033115753046285647594647269645323,143,882789847⟩,.jump 9333235446 [1166654431,2147483647,3193438207,4666617727,6386876413] []),(⟨[73,53887,499423,2096893,12474367,16777183,33554167,100646911],[],748288841988723338401034970307969256745516903662861,170,882789847⟩,.tail 4)]),(⟨[73,421,1951,6091,6143,16381],[],9445063320679629947443,74,49141⟩,.exit),(⟨[73,421,1951,6091,8191,24571],[],18890511001066820855381,75,49141⟩,.jump 194910 [49141,53887,107773,131071,149503] [(⟨[1951,6091,8191,49141,107773,149503],[],19807049539538440706096423093,95,194911⟩,.composite),(⟨[73,1951,6091,8191,49141,107773],[],9671475598391377909105763,84,194911⟩,.composite),(⟨[1951,6091,8191,49141,53887,131071,149503],[],1298076939533438585563277818037657,111,194911⟩,.composite),(⟨[73,1951,6091,8191,49141,53887,131071],[],633830870189501326034389147487,100,194911⟩,.composite),(⟨[1951,6091,8191,49141,53887,149503],[],9903616662216955585623652967,94,194911⟩,.composite),(⟨[73,1951,6091,8191,49141,53887],[],4835782668855058144321697,83,194911⟩,.composite),(⟨[421,1951,6091,8191,49141,131071,149503],[],10141414284402131210164602991331,104,194911⟩,.composite),(⟨[73,421,1951,6091,8191,49141,131071],[],4951895565716778782646609221,93,194911⟩,.composite),(⟨[421,1951,6091,8191,49141,149503],[],77373440993065828521676061,87,194911⟩,.composite),(⟨[73,421,1951,6091,8191,49141],[],37780253188857785342651,76,194911⟩,.composite),(⟨[1951,6091,8191,24571,107773,131071,149503],[],1298091310207904365277705518980293,111,194911⟩,.jump 127860222 [194911,249727,262111,524221,524287,786271,1048447,1048573,2096893,3995647,4194271,12474367,16777183,24948607,33554167,67108351,95876041] []),(⟨[73,1951,6091,8191,24571,107773,131071],[],633837887167327870780335530963,100,194911⟩,.jump 2096892 [194911,249727,262111,524221,524287,786271,1048447,1048573] []),(⟨[1951,6091,8191,24571,107773,149503],[],9903726302598624907704263483,94,194911⟩,.jump 2096892 [194911,249727,262111,524221,524287,786271,1048447,1048573] []),(⟨[73,1951,6091,8191,24571,107773],[],4835836204555758869470253,83,194911⟩,.jump 786270 [194911,249727,262111,524221,524287] []),(⟨[1951,6091,8191,24571,53887,131071,149503],[],649051677444010489934582105919767,110,194911⟩,.jump 786270 [194911,249727,262111,524221,524287] []),(⟨[73,1951,6091,8191,24571,53887,131071],[],316921884199064672717099280497,99,194911⟩,.jump 786270 [194911,249727,262111,524221,524287] []),(⟨[1951,6091,8191,24571,53887,149503],[],4951909098458167633836486377,93,194911⟩,.jump 786270 [194911,249727,262111,524221,524287] []),(⟨[73,421,1951,6091,8191,24571,131071],[],2475998167420829276335643051,92,194911⟩,.tail 3)]),(⟨[73,421,1951,6091,6143,8191],[],4722819953585669305873,73,49141⟩,.jump 245862 [53887,107773,131071,149503,194911] []),(⟨[421,6091,9343,15607,24571],[],2361198125722541729717,72,49141⟩,.tail 8),(⟨[421,6091,6143,9343,15607],[],590323555667802443761,70,49141⟩,.tail 10),(⟨[421,1951,6091,9343,24571],[],295168677086222779181,69,49141⟩,.jump 1724412 [49141,53887,107773,131071,194911,249727,524287,786271,862207,1048573,1572511,1642741] []),(⟨[73,421,6091,15607,24571],[],18448834761612495587,65,49141⟩,.jump 194910 [49141,53887,107773,131071,149503] [])]
def sz10097 : Node := ⟨[73,421,1951,6091],[1],281582203341363,49,6092⟩
def pz10097 : Plan := .next [(6143,.exit),(8191,.next [(9343,.next [(10103,.tail 3),(15607,.next [(16381,.next [(53887,.tail 6),(73091,.tail 9),(80831,.jump 4194270 [131071,194911,499423,524287,1048573] []),(131071,.next [(194911,.next [(393143,.wide),(499423,.tail 5),(524287,.tail 2),(786431,.tail 1),(862207,.tail 1),(896927,.tail 1)]),(292367,.tail 3),(393143,.tail 3),(499423,.tail 2),(524287,.tail 1),(786431,.tail 1),(862207,.tail 1),(896927,.tail 1)]),(194911,.tail 2),(292367,.tail 1),(393143,.tail 1),(499423,.tail 1),(524287,.tail 1)]),(53887,.tail 4),(73091,.tail 1),(80831,.tail 1),(131071,.tail 1)]),(16381,.tail 5),(53887,.tail 1),(73091,.tail 1),(80831,.tail 1)]),(10103,.jump 249726 [15607,16381,131071,149503,194911] []),(15607,.tail 5),(16381,.tail 2),(28031,.tail 1),(53887,.tail 1)]),(9343,.tail 3),(10103,.tail 2),(15607,.tail 1),(28031,.tail 1)]
def sz10098 : Node := ⟨[73,421,1523,1951],[1],70407108141339,47,1952⟩
def pz10098 : Plan := .next [(5051,.jump 131070 [6091,8191,9343,15607,16381] [(⟨[5051,6091,9343,15607],[],1152935125231109137,61,131071⟩,.tail 12)]),(6091,.exit),(6143,.jump 62941182 [8191,9343,15607,16381,24571,49141,53887,107773,131071,149503,245863,249727,262111,499423,524221,524287,786271,862207,1048447,1048573,1572511,1572607,1642741,1724413,2096893,3448831,3933823,3995647,4194271,6290047,9114487,12580093,14349463,16777183,24952831,25161727,33548287,33554167,36457951,38273023,50320351,55181311] [(⟨[8191,9343,15607,107773,6290047,24952831],[],5192296883363599092019181018247707,113,62941183⟩,.tail 3),(⟨[1523,9343,15607,53887,1048447,4194271,50320351],[],680564737329247734756438012980698797259,130,62941183⟩,.jump 8588877822 [306151423,1166529607,1610251231,2147483647,3642723583] []),(⟨[1523,9343,16381,53887,249727,1572511,4194271],[],5316911992246612592747861742438939097,123,62941183⟩,.jump 137437872126 [2045763583,2147483647,3642723583,25551699967,74662379551] [])]),(8191,.next [(9137,.jump 131070 [9343,15607,16381,53887,107773] []),(9343,.tail 4),(10103,.tail 3),(15607,.tail 2),(16381,.tail 1),(28031,.tail 1),(36551,.tail 1)]),(9137,.tail 2),(9343,.tail 2),(10103,.tail 1),(15607,.tail 1)]
def sz10099 : Node := ⟨[61,73,421,1523],[1],2201349870129,42,1524⟩
def pz10099 : Plan := .next [(1951,.exit),(2927,.jump 53886 [6091,8191,9343,16381,46831] []),(5051,.tail 4),(6091,.tail 4),(6143,.tail 2),(8191,.tail 2),(9137,.tail 1),(9343,.tail 1),(10103,.tail 1)]
def sz10100 : Node := ⟨[61,73,127,421],[1,1],550698818463,40,422⟩
def pz10100 : Plan := .next [(761,.exit),(1523,.exit),(1951,.tail 5),(2927,.tail 2),(5051,.tail 1),(6143,.tail 1),(8191,.tail 1),(9343,.tail 1)]
def sz10101 : Node := ⟨[61,73,127,211],[1,1],276003445833,39,212⟩
def pz10101 : Plan := .next [(383,.exit),(421,.exit),(487,.next [(761,.next [(2531,.jump 149502 [8191,9343,15583,16381,131071] []),(5843,.tail 4),(6143,.jump 49140 [8191,9343,15583,16381,24571] []),(8191,.tail 3),(9343,.tail 1),(15583,.tail 1)]),(1523,.tail 4),(2531,.tail 1),(5843,.tail 1),(6143,.tail 1)]),(761,.tail 3),(1523,.tail 2),(1951,.tail 1),(2531,.tail 1),(2927,.tail 1)]
def sz10102 : Node := ⟨[73,127,191,383,1951,8191,27127,131071],[],9903630330449554982085086927,94,262111⟩
def pz10102 : Plan := .jump 892350 [262111,388111,524221,524287,776221] [(⟨[73,383,1951,27127,131071,388111,524221,524287],[],5316916779218620529913992067656705437,123,892351⟩,.jump 68718952446 [1568767,3104887,3995647,4194271,6209773,7157503,16777183,25100287,33554167,38273023,50200543,50200573,57260023,63368671,67108351,105849553,198712831,200800771,226656823,255721471,397425661,511442941,536866807,794851327,916159927,1044995437,1073733343,1224734431,1813254007,2147483647,3664641901,4055595007,4091543551,4898908381,4898937727,6425624671,7329279277,12115269073,12717621247,12851249407,13964290303,14658558553,15454034737,16366174207,25435242493,27097485823,29012064127,29317134631,29317135207,32732348413,38453616703,48540402751,51404997367,58024128223,58634270413] [(⟨[388111,524221,524287,1568767,4194271,38273023,27097485823],[],187072209580844750185392187835206499260571534391437,168,68718952447⟩,.tail 4),(⟨[1951,27127,388111,524221,524287,1568767,4194271,38273023],[],365375409351071141076415065561649642580437169963,159,68718952447⟩,.jump 597365342982 [96922183807,137437872127,205621428223,261858787327,274842779647] [])]),(⟨[73,383,1951,27127,131071,524221,776221],[],20282440455251913114223703247961,105,892351⟩,.jump 33554166 [1568767,3995647,4194271,7157503,25100287] []),(⟨[73,383,1951,27127,131071,388111,524221],[],10141233292487932239239180196451,104,892351⟩,.jump 7157502 [1568767,3104887,3995647,4194271,6209773] []),(⟨[73,383,1951,27127,131071,262111,524287,776221],[],5316920071978348282908976359108707437,123,892351⟩,.tail 11),(⟨[73,383,1951,27127,131071,262111,388111,524287],[],2658463460864352717110314876446320767,122,892351⟩,.jump 25100286 [1048573,1568767,3104887,3995647,4194271,6209773,7157503,16777183] []),(⟨[73,127,191,383,1951,27127,131071,524221,524287],[],332308154918325113676560843637899219,119,892351⟩,.jump 16777182 [892351,1048573,1568767,3995647,4194271,7157503,7928863,14203171] []),(⟨[73,127,191,383,1951,27127,131071,524221],[],633828713888242725218364833837,100,892351⟩,.tail 2),(⟨[73,127,191,383,1951,27127,131071,262111,524287],[],166154394413419366776373016889390929,118,892351⟩,.jump 7157502 [892351,1048573,1568767,3995647,4194271] []),(⟨[73,383,1951,8191,27127,131071,524287,776221],[],166154386155387033681560199142574797,118,892351⟩,.jump 4194270 [1048447,1048573,1568767,2096893,3995647] []),(⟨[73,383,1951,8191,27127,131071,388111,524287],[],83077300105451175669279767552570527,117,892351⟩,.jump 3995646 [1048447,1048573,1568767,2096893,3104887] []),(⟨[73,127,191,383,1951,8191,27127,131071,524287],[],5192344635060405832892443969696049,113,892351⟩,.jump 3995646 [892351,1048447,1048573,1568767,2096893] [])]
def sz10103 : Node := ⟨[127,191,383,1951,8191,27127,131071,149503],[],20282499250591778335433791107497,105,262111⟩
def pz10103 : Plan := .jump 6073509822 [262111,388111,524221,524287,776221,1048447,1048573,1568767,2096893,3104887,3995647,4194271,6209773,7928863,16777183,25100287,33292033,33554167,50200543,50200573,67108351,99356287,99356671,105849553,151895047,189301627,198712831,200777791,200800771,255721471,381584383,397425151,397425661,400504843,401554051,511442941,532610821,536866807,794851327,1022757121,1073733343,1189175167,1606222327,2130434143,2147205121,2147477503,2147483647,3179401207,3204439087,3212444671,4059577351,4091543551,4260888607,4261412863,4793569783] [(⟨[191,27127,149503,2096893,4194271,7928863,16777183,50200543],[],11692013103068850583781395379903006504841957481627,164,6073509823⟩,.tail 2)]
def sz10104 : Node := ⟨[73,127,191,383,1951,8191,27127],[],75559279554207681196337,77,98047⟩
def pz10104 : Plan := .jump 262110 [98047,131071,149503,223087,249727] [(⟨[73,127,191,1951,8191,27127,98047,131071],[],2535303506552447825922967409743,102,262111⟩,.tail 3),(⟨[127,191,1951,8191,27127,98047,149503],[],39614154551612422893558933463,96,262111⟩,.jump 99356670 [1048447,2096893,3995647,7928863,74907907] []),(⟨[127,8191,27127,98047,223087,249727],[],39614083321297707137610175769,96,262111⟩,.tail 4),(⟨[127,1951,8191,27127,98047,223087],[],309486265241050533684693497,89,262111⟩,.tail 5),(⟨[73,127,191,8191,27127,98047,249727],[],2475891305853115289639013841,92,262111⟩,.tail 9),(⟨[73,127,191,1951,8191,27127,98047],[],19342978283162925635136433,85,262111⟩,.jump 7928862 [262111,388111,524221,524287,776221,892351,1048447,1048573,2096893,3104887,3995647,6209773] []),(⟨[127,191,383,8191,27127,131071,149503,249727],[],2596149508125337277484815147053769,112,262111⟩,.jump 67108350 [4194271,25100287,33292033,33554167,50200573] []),(⟨[127,191,383,1951,8191,27127,131071,149503],[],20282499250591778335433791107497,105,262111⟩,.exit),(⟨[127,383,8191,27127,131071,223087,249727],[],20282462780576926461447146596711,105,262111⟩,.tail 10),(⟨[127,383,1951,8191,27127,131071,223087],[],158457374993114815483641668743,98,262111⟩,.tail 11),(⟨[73,127,191,383,8191,27127,131071,249727],[],1267659606115928250646418504879,101,262111⟩,.jump 612366630 [262111,388111,524221,524287,776221,892351,1048447,1048573,1568767,2096893,3104887,4194271,6209773,7157503,14203171,16777183,25100287,33292033,33554167,38273023,50200543,50200573,57110527,57260023,63368671,67108351,99356287,99356671,114220927,127860223,198712831,200777791,200800771,226656823,303792127,397425151,397425661,400504843,401554051,454501471,532610821,536866807] [(⟨[127,191,27127,249727,262111,1048573,33554167,57260023],[],22300745260292291610712057992513108334227883,145,612366631⟩,.jump 227557118166 [1073733343,2045763583,2147477503,2147483647,3204439087,4261412863,8522758417,43746657571] []),(⟨[27127,262111,1048573,7157503,33554167,99356671,127860223],[],5846006563049393242549566656610521913011066527661,163,612366631⟩,.jump 25435307772 [1073733343,2147477503,2147483647,12717653887,16366108543] []),(⟨[27127,249727,524287,776221,1048447,4194271,7157503],[],22300745203451709006438928999190694819954341,145,612366631⟩,.tail 2),(⟨[73,27127,249727,1048447,16777183,25100287,33554167,99356287],[],187072209694695964678594192254071414796797060380487,168,612366631⟩,.tail 4),(⟨[73,27127,1048447,16777183,25100287,33554167,127860223,397425151],[],383123885350355473645143204920581853448016574237622599,179,612366631⟩,.tail 5),(⟨[73,27127,776221,1048447,16777183,25100287,33554167,127860223],[],748288840457755216675521131441072200448815765239029,170,612366631⟩,.jump 8588877822 [1073733343,2147483647,3664641901,4055595007,4898908381] []),(⟨[249727,1048447,4194271,16777183,50200573,63368671,397425151],[],5986310720110011432024648188025308147226549322054877,173,612366631⟩,.jump 137422045182 [2045763583,2147483647,3179401207,8588877823,12717604831] []),(⟨[27127,1048447,1048573,38273023,50200543,67108351,127860223,198712831],[],25108406984836932133575914639100238216335132082603051859963,195,612366631⟩,.tail 4),(⟨[73,27127,131071,1568767,2096893,6209773,16777183,127860223],[],2923003279842886498092707859136034018640923177879,162,612366631⟩,.jump 68718952446 [916159927,2147483647,4055595007,4898342047,16366108543] [])]),(⟨[73,127,191,383,1951,8191,27127,131071],[],9903630330449554982085086927,94,262111⟩,.exit),(⟨[127,191,383,8191,27127,149503,249727],[],19807199976542006069113802039,95,262111⟩,.tail 11),(⟨[127,191,383,1951,8191,27127,149503],[],154744369468393300847890007,88,262111⟩,.jump 7928862 [262111,388111,524221,524287,776221,1048447,1048573,1568767,2096893,3104887,3995647,6209773] [(⟨[27127,149503,388111,524221,1048573,1568767,3995647],[],1393796576673826845666043029447257282830079,141,7928863⟩,.tail 7)]),(⟨[127,383,8191,27127,223087,249727],[],154744091222138584900146841,88,262111⟩,.jump 1568766 [262111,524221,524287,1048447,1048573] []),(⟨[73,127,191,383,8191,27127,249727],[],9671549054450856792474449,84,262111⟩,.jump 1568766 [262111,388111,524221,524287,776221,892351,1048447,1048573] []),(⟨[73,127,191,383,1951,8191,27127],[],75559279554207681196337,77,262111⟩,.jump 892350 [262111,388111,524221,524287,776221] [])]
def sz10105 : Node := ⟨[73,127,191,383,1951,6781],[],2305912690259188421,62,98047⟩
def pz10105 : Plan := .jump 226656822 [98047,131071,149503,216991,223087,249727,388111,433981,524287,776221,892351,1048573,1568767,1722373,3104887,3471847,3995647,4194271,6209773,6943711,7157503,7928863,10388491,13778983,13887421,14203171,16777183,25100287,27557983,32570701,33292033,33554167,38273023,50200543,50200573,55549951,57110527,57260023,63361663,67108351,74907907,82890943,99356287,99356671,99615751,111099103,114220543,114220927,125733301,127860223,151895047,189301627,198712831,200800771,222198271] [(⟨[1951,98047,149503,1048573,4194271,55549951,198712831],[],356811924050863867990085145919171592835595901,149,226656823⟩,.jump 32732348412 [2147477503,2147483647,4091543551,7110393727,16366174207] []),(⟨[1951,98047,149503,388111,1048573,4194271,55549951],[],696898292668905847702909210064223814852781,140,226656823⟩,.jump 4091543550 [255721471,511442941,794851327,2147477503,2147483647] []),(⟨[1048573,3995647,6943711,67108351,99615751,114220543],[],5708990829552319097646569133651677880420770891,153,226656823⟩,.jump 14220720126 [536866807,796926007,913764343,2147477503,2147483647] []),(⟨[1951,1048573,6943711,33554167,99615751,114220543],[],1393796584995954446754363899032173029882051,141,226656823⟩,.jump 130929393630 [255721471,511442941,796926007,913764343,1073733343,2147477503,2147483647,4091543551,14220720127,16366174207,32732348413,108377441287] []),(⟨[1951,98047,131071,1048573,38273023,198712831,222198271],[],11417981591084030012394605730328222341957949661,154,226656823⟩,.jump 4091543550 [255721471,397425661,511442941,2147477503,2147483647] []),(⟨[1951,98047,131071,433981,1048573,38273023,198712831],[],22300745395450167246391504952140569357469271,145,226656823⟩,.jump 16366174206 [255721471,397425661,511442941,2147477503,2147483647,3555172351,4091543551,14220689407] []),(⟨[1951,98047,131071,388111,1048573,38273023,222198271],[],22300745407311991705963279364699991121155341,145,226656823⟩,.jump 4091543550 [255721471,511442941,794851327,2147477503,2147483647] []),(⟨[73,1951,98047,1048573,67108351,198712831,222198271],[],11150372772725877650144899449580327202250491,144,226656823⟩,.jump 2147483646 [255721471,397425661,511442941,536866807,612366631,916151167,1832302333,2147477503] []),(⟨[73,1951,98047,433981,1048573,67108351,198712831],[],21778071919742116753408641996266118468401,135,226656823⟩,.jump 916151166 [255721471,397425661,511442941,536866807,612366631] []),(⟨[73,1951,98047,388111,1048573,67108351,222198271],[],21778071931325929832258225289317479306571,135,226656823⟩,.jump 794851326 [226656823,255721471,511442941,536866807,612366631] []),(⟨[73,1951,98047,388111,433981,1048573,67108351],[],42535296932300424401291839346865525281,126,226656823⟩,.jump 794851326 [226656823,255721471,511442941,536866807,612366631] []),(⟨[98047,149503,524287,13887421,127860223,198712831],[],696898291139929851706785520959312737989187,140,226656823⟩,.tail 3),(⟨[383,149503,249727,433981,524287,6209773,67108351],[],348449144292717772652801914270267899705991,139,226656823⟩,.jump 203481841662 [2045763583,2147483647,3555172351,14220689407,102809993731] [])]
def sz10106 : Node := ⟨[191,383,1951,6781,74167],[],18447052798883963717,65,98047⟩
def pz10106 : Plan := .jump 15915168210 [98047,131071,216991,249727,433981,524287,1048573,1568767,3471847,3995647,4194271,6943711,10388491,13887421,16777183,25100287,33554167,50200543,50200573,55549951,56663587,67108351,74907907,82890943,111099103,113327173,127860223,200800771,222198271,255721471,381584383,444397567,511442941,536866807,607576063,906617407,974434753,1073733343,2045763583,2147477503,2147483647,3204439087,3555172351,4091543551,4860608503,5304995203,5318883391,5885650321,6425624671,7110393727,12851249407,13547182111,14220685183,14220689407,14220720127] [(⟨[383,1951,433981,524287,33554167,56663587,2147483647],[],178405961597755660396549545277413189202169041,148,15915168211⟩,.tail 2)]
def sz10107 : Node := ⟨[73,127,191,383,1951,3391],[],1153126372610073431,61,6781⟩
def pz10107 : Plan := .jump 98046 [6781,8191,9343,15607,16381,18541,27127,74167] [(⟨[191,383,1951,6781,74167],[],18447052798883963717,65,98047⟩,.exit),(⟨[73,127,191,383,1951,6781],[],2305912690259188421,62,98047⟩,.exit),(⟨[191,383,1951,3391,8191,18541],[],18889497440054856631091,75,98047⟩,.tail 12),(⟨[191,383,1951,8191,27127,74167],[],604466086365755699632049,80,98047⟩,.tail 10),(⟨[73,127,191,383,1951,8191,27127],[],75559279554207681196337,77,98047⟩,.exit),(⟨[191,383,1951,3391,8191,74167],[],75561046148349525471017,77,98047⟩,.jump 524286 [98047,131071,249727,262111,524221] []),(⟨[73,127,191,383,1951,3391,8191],[],9445258118049111473321,74,98047⟩,.jump 262110 [98047,131071,149503,223087,249727] []),(⟨[127,191,383,3391,9343,15607],[],1180599390034694972297,71,98047⟩,.jump 18977066286 [388111,499423,524287,776221,1048573,1568767,1736191,2590723,3104887,6209773,16777183,20780047,25100287,47694991,50200543,50200573,63926143,99356287,99356671,111116287,198712831,222232447,222232573,306151423,382558783,397425151,397425661,794851327,1166529607,1189175167,1316087791,1326449923,1526239711,1777860607,2147477503,2147483647,3052479487,3179401207,3204439087,3555714433,4261412863,5264351167,6104946751,7111438303,8182546303,9133590967,9720307711,10528675207,10611605503,12146241391,12717604831,12717621247,12717653887,12750937921,13442527597] []),(⟨[127,191,383,1951,9343,27127],[],1180631513162562928937,71,98047⟩,.jump 776220 [98047,131071,249727,388111,524287] []),(⟨[191,383,15607,18541,27127],[],147577318950800128829,68,98047⟩,.tail 12)]
def sz10108 : Node := ⟨[61,127,191,8191,9343,13567,48991,131071],[],2535304127873889898187688924259,102,499711⟩
def pz10108 : Plan := .jump 25083390 [1048447,2096893,4194271,7995391,15990781] [(⟨[127,191,9343,13567,48991,131071,1048447,15990781],[],85070592858494836045574256603123465763,127,25083391⟩,.tail 4),(⟨[127,191,9343,13567,48991,131071,1048447,7995391],[],42535299089236097077763744064552189793,126,25083391⟩,.jump 1099376361462 [25083391,33292033,37429123,41460751,67108351,99356671,255852511,306151423,511705021,536866807,802668511,1023410041,2147483647,3556480513,4056207391,4260888607,4261412863,8522760703,8588877823,9720307711,12717556987,12717653887,12842598721,16374560767,25435307773,25685392351,32493269023,32749121311,50969452543,68718952447,84911618047,96841951483,97735659583,102741573631,130996485247,137422045183,153309691903,155524923391,195471318403,203877801793,261992970493,261992970751,272696870911,340306379263,349700305531,390942636043,406961811391,455232978943,467799375871,515138338783,523985940991,699400592377,813923622781,815511240703,903346023421] [(⟨[1048447,67108351,306151423,802668511,2147483647,25435307773,261992970751,455232978943],[],28948022309359396535131821153541776450974360740777582639900357438063196147171,255,1099376361463⟩,.tail 3)]),(⟨[61,127,191,9343,13567,48991,131071,1048447],[],324518618844707147123084835743203,109,25083391⟩,.jump 99356670 [25083391,26482783,31981567,33292033,37429123,41460751,63463423,67108351] [])]
def sz10109 : Node := ⟨[61,127,191,1531,8191,9343,13567],[],604480557836886906373489,80,18541⟩
def pz10109 : Plan := .jump 499710 [48991,131071,195967,262111,388111] [(⟨[61,127,191,8191,9343,13567,48991,131071],[],2535304127873889898187688924259,102,499711⟩,.exit),(⟨[61,9343,13567,48991,262111,388111],[],9903544006860906540216858707,94,499711⟩,.tail 11),(⟨[61,127,191,9343,13567,48991,262111],[],618973095259925665456635709,90,499711⟩,.jump 7742522232 [499711,524221,524287,1048573,7995391,15990781,16777183,25083391,26482783,31981567,37429123,41460751,60964741,63463423,63963007,99356671,127926013,255852511,306151423,400504843,435421171,507707383,511703623,511705021,632276467,802668511,870842341,1023279391,1023408223,1023410041,1950871711,1950875281,2046816223,2046820351,2130434143,2147477503,2147483647,2283176563,3204439087,4056207391,4061658373,4261412863] []),(⟨[61,8191,9343,13567,48991,388111],[],309486930957486276695431667,89,499711⟩,.tail 14),(⟨[61,127,191,8191,9343,13567,48991],[],19342983023505503873379229,85,499711⟩,.jump 7995390 [499711,524287,1048447,1048573,2096893] []),(⟨[61,9343,13567,131071,195967,262111,388111],[],5192349154208218752994312031973389,113,499711⟩,.jump 3104886 [499711,524221,524287,776221,1048573] []),(⟨[61,1531,9343,13567,131071,262111,388111],[],40565434767551592415224459837377,106,499711⟩,.jump 3104886 [499711,524221,524287,776221,1048573] [])]
def sz10110 : Node := ⟨[53,61,127,191,1531,9343,16381],[],4722564150463232754641,73,18541⟩
def pz10110 : Plan := .jump 4194270 [31231,48991,131071,195967,206911,388111,430783,499711,524287,776221,1048573,1169683,1642363,3104887,3135487,3472771,3810181] [(⟨[127,191,1531,9343,31231,131071,524287,3472771],[],664614006652949977496083686007589809,120,4194271⟩,.tail 10),(⟨[53,127,191,1531,9343,16381,31231,131071,524287],[],166153549507884222660307110260361947,118,4194271⟩,.jump 21063614250 [4194271,16777183,20772607,26483887,33292033,33548287,33554167,41139871,41220643,41545213,66572383,67108351,95629321,99356671,99551743,126765823,148549867,306151423,329765143,382517287,536866807,756633511,765034573,847484383,1073733343,1316475871,1778381503,2030764543,2147483647,2529211303,3210739711,3528955603,4261412863,4294148101,5317787263,5614584043,6357662671,7112236843,7113485311,8186956801,8522758417,8522760703,9720307711,12121125871,12240553183,12717556987,12717653887,12842857801,14226970621,14227051183,14532999127,15746286007,16099259647,17042530303,21063613951] [(⟨[53,127,191,9343,16381,4194271,16777183,382517287,2147483647],[],2923003274751431656274525313467186064251623904327,162,21063614251⟩,.tail 6),(⟨[53,127,191,9343,524287,33548287,33554167,382517287,2147483647],[],1496577676664385287091293738152512078087543964428437,171,21063614251⟩,.jump 467799375870 [96092456023,97159390897,155524923391,225854451007,410168594431] []),(⟨[524287,33548287,756633511,1073733343,2030764543,3210739711],[],23945242827182542707610553236736219773895028362580857,175,21063614251⟩,.tail 3),(⟨[127,31231,524287,33548287,756633511,1073733343,2147483647,3210739711],[],100433627773711062420857336869673100903094754553796845543161,197,21063614251⟩,.tail 2)]),(⟨[53,9343,16381,31231,195967,388111,524287],[],2596149081142959029123807683767727,112,4194271⟩,.tail 4)]
def sz10111 : Node := ⟨[53,61,73,127,191,1531],[],2252547547445171,52,6781⟩
def pz10111 : Plan := .jump 18540 [8191,9343,13567,15493,16381] [(⟨[61,127,191,1531,8191,9343,13567],[],604480557836886906373489,80,18541⟩,.exit),(⟨[53,191,1531,8191,9343,15493],[],4722547627540580085869,73,18541⟩,.jump 1169682 [48991,131071,195967,262111,524221,524287,1048447,1048573] []),(⟨[53,61,127,191,1531,9343,16381],[],4722564150463232754641,73,18541⟩,.exit),(⟨[53,61,127,191,1531,8191,9343],[],2361426222846245009051,72,18541⟩,.jump 262110 [31231,48991,131071,195967,206911] []),(⟨[73,191,1531,13567,15493,16381],[],18889666810649258339491,75,18541⟩,.jump 4632499956 [131071,149503,195967,223087,524287,892351,1048573,1169683,1983103,3135487,4194271,9047911,16777183,18095821,32570701,33548287,33554167,36191641,36191647,38273023,41460751,41542153,57110527,67108351,100335583,114220543,114220927,153064063,260565607,332337223,457781101,507080191,536866807,600050953,612366631,664674463,913764343,1073733343,1158132607,1224512503,1224734431,1396956031,1831115647,2147477503,2147483647,2316265087,2395500607,2793912061,3204439087,3210739711,3456302383,3556480513,3655073791,4056641527,4294148101] []),(⟨[73,191,1531,8191,13567,15493],[],9445409977780848242401,74,18541⟩,.jump 262110 [48991,131071,149503,195967,223087] []),(⟨[61,73,127,191,1531,13567,16381],[],9445443024727283570389,74,18541⟩,.jump 3104886 [18541,31231,48991,74167,131071,149503,195967,223087,388111,499711,524287,569983,776221,892351,1048573,1169683,2373247] [(⟨[61,191,13567,16381,48991,2373247],[],77371284290290856718192553,87,3104887⟩,.tail 11)]),(⟨[61,73,127,191,1531,8191,13567],[],4723009817199266206279,73,18541⟩,.jump 149502 [18541,31231,48991,74167,131071] []),(⟨[53,73,191,1531,15493,16381],[],73793199746768680769,67,18541⟩,.jump 524286 [48991,131071,149503,195967,223087] []),(⟨[53,61,73,127,191,1531,16381],[],36898981374699346151,66,18541⟩,.jump 149502 [18541,31231,48991,74167,131071] []),(⟨[53,61,73,127,191,1531,8191],[],18450616961123395661,65,18541⟩,.jump 149502 [18541,31231,48991,74167,131071] []),(⟨[61,73,127,191,1531,13567],[],576609671248842169,60,18541⟩,.tail 3),(⟨[53,61,73,127,191,1531],[],2252547547445171,52,18541⟩,.tail 2)]
def sz10112 : Node := ⟨[61,73,127,191,1531,3391],[],144120542139369337,58,6781⟩
def pz10112 : Plan := .jump 149502 [27127,31231,48991,74167,131071] [(⟨[61,73,127,191,1531,27127],[],1152921836217833089,61,149503⟩,.tail 5),(⟨[73,127,191,1531,3391,31231],[],73787354943518750227,67,149503⟩,.jump 892350 [195967,223087,388111,524287,776221] [(⟨[73,127,191,3391,31231,195967],[],9444733237241370950839,74,892351⟩,.tail 6),(⟨[127,1531,3391,31231,223087],[],1180592387024655198443,71,892351⟩,.tail 3),(⟨[73,1531,3391,31231,388111,524287],[],618970420552025224898673827,90,892351⟩,.tail 10),(⟨[73,1531,3391,31231,776221],[],2361186232494251878631,72,892351⟩,.tail 4),(⟨[73,1531,3391,31231,388111],[],1180594637196850627421,71,892351⟩,.jump 18238902 [1736191,1980343,3104887,3135487,6209773] []),(⟨[73,127,191,1531,3391,31231,524287],[],38685750961272615000263149,86,892351⟩,.jump 18238902 [892351,1048573,1169683,1736191,1980343,2590723,3135487,16777183] []),(⟨[73,127,191,1531,3391,31231],[],73787354943518750227,67,892351⟩,.tail 2)]),(⟨[61,191,3391,48991,74167],[],36893608268751488389,66,149503⟩,.tail 6),(⟨[61,73,127,191,3391,48991,131071],[],604468416163622401450747,80,149503⟩,.jump 3104886 [149503,223087,388111,499711,524287,569983,776221,892351,1048573,1736191,1980343,2590723] [(⟨[127,48991,131071,149503,499711,2590723],[],40564820566510043790248560098461,106,3104887⟩,.jump 4261412862 [33292033,63963007,67108351,127926013,151895047,536866807,2046816223,2147483647] []),(⟨[127,191,3391,48991,131071,149503,499711],[],10141209056058016110603865273567,104,3104887⟩,.jump 63963006 [4194271,25083391,33292033,33554167,37429123] []),(⟨[61,127,48991,131071,149503,524287,2590723],[],2596148759786326358731628594385257,112,3104887⟩,.tail 9),(⟨[61,127,191,3391,48991,131071,149503,524287],[],649037440470157420283704564185379,110,3104887⟩,.jump 6725139456 [4194271,6619231,7995391,15990781,16777183,25083391,26476927,31981567,33292033,33554167,37429123,52540153,52953847,63463423,67108351,72957463,99356671,111116287,151895047,222232573,255850591,255852511,507707383,511701181,511705021,536866807,802668511,847261663,1023408223,1023410041,1073733343,1167319423,1316087791,1777860607,1950875281,2046820351,2147483647,2283176563,3555714433,4061658373,4261412863,5264351167] [(⟨[149503,7995391,16777183,33554167,99356671,111116287,802668511],[],1532495541213493446168265601200351653335433058791106487,181,6725139457⟩,.jump 1254122061822 [12717653887,16374560767,25435307773,25685392351,56891538943] []),(⟨[149503,7995391,16777183,25083391,99356671,111116287,1073733343,2147483647],[],3291009114891461410207439460805417303054694122496236682216042561,212,6725139457⟩,.tail 2),(⟨[127,191,149503,16777183,25083391,33554167,222232573,1023410041],[],2993155353845578902302185431305223867662691778577821,172,6725139457⟩,.jump 467846316030 [8522758417,28445769343,29240394751,32749121311,56447073541,130996485247,261992970493,455132309503] []),(⟨[191,149503,16777183,25083391,222232573,511705021,1073733343,4261412863],[],1606938044273258781156980644045472587948097440897300074851401,201,6725139457⟩,.jump 3281329096206 [261992970751,390942636043,455132309503,467846316031,1254122061823] []),(⟨[127,191,149503,16777183,25083391,222232573,511705021,1073733343],[],47890485663722432239473094628844700765012069893392329,176,6725139457⟩,.tail 3),(⟨[191,149503,16777183,222232573,255852511,802668511,1073733343,2147483647,4261412863],[],55213970788217704446287293118949168339780162697355697357748837510179517,236,6725139457⟩,.tail 4)]),(⟨[127,48991,131071,223087,499711,524287,1736191],[],21267650961844836473279532877641052751,125,3104887⟩,.tail 12),(⟨[127,3391,48991,131071,223087,499711,524287],[],41538404709859595217859611061271951,116,3104887⟩,.tail 2),(⟨[73,3391,48991,131071,499711,776221,1048573],[],166153563011545507541805069846101393,118,3104887⟩,.tail 14),(⟨[73,48991,131071,499711,524287,776221,1736191],[],42535328196684741696061671965784237467,126,3104887⟩,.tail 2),(⟨[73,48991,131071,388111,499711,1048573,1736191],[],42535342429666213032418366673751313163,126,3104887⟩,.tail 4),(⟨[48991,131071,388111,499711,1048573,1980343],[],664614772658112692143740336328887563,120,3104887⟩,.tail 4),(⟨[48991,131071,569983,776221,1048573,1736191],[],1329228066436753196224018253265827273,121,3104887⟩,.jump 2147483646 [25083391,67108351,99356287,222232447,397425151,536866807,802668511,2147477503] [])]),(⟨[61,73,127,191,3391,48991],[],4611763213553130757,63,149503⟩,.jump 3104886 [149503,223087,388111,499711,524287,569983,776221,892351,1048573,1736191,1980343,2590723] []),(⟨[61,191,1531,3391,74167,131071],[],151118151091047106985479,78,149503⟩,.jump 1736190 [195967,499711,524287,1048573,1169683] []),(⟨[61,73,127,191,1531,3391,131071],[],18890023578749278369927,75,149503⟩,.jump 524286 [149503,195967,223087,388111,499711] []),(⟨[61,73,127,191,1531,3391],[],144120542139369337,58,149503⟩,.jump 524286 [149503,195967,223087,388111,499711] [])]
def sz10113 : Node := ⟨[53,61,73,127,191,383],[],563504709778903,50,384⟩
def pz10113 : Plan := .jump 6780 [1531,1951,3061,3391,6121] [(⟨[53,61,73,127,191,3061],[],4503623803219901,53,6781⟩,.jump 226656822 [206911,223087,388111,430783,499711,524287,569983,648931,776221,892351,990463,1048573,1642363,1965451,2338603,3104887,5191447,5975071,6209773,6621151,7861807,7995391,10382893,13242367,15723613,15990781,16777183,28601983,31981567,32570701,38273023,39584851,41139871,47800567,52969471,57110527,60964741,62894317,63463423,63963007,82414363,99356287,99356671,100972567,105938431,105938941,109045063,114220543,114220927,119892571,125788903,127926013,156845761,166126591,198712831] [(⟨[430783,1048573,5975071,57110527],[],39614081290878707896117878371,96,226656823⟩,.tail 2),(⟨[191,1048573,5975071,62894317],[],19342813161458033537466457,85,226656823⟩,.jump 1640672812290 [2147477503,2147483647,3204439087,4564954243,515230244863] [])]),(⟨[61,73,127,191,1531,3391],[],144120542139369337,58,6781⟩,.exit),(⟨[53,61,73,127,191,1531],[],2252547547445171,52,6781⟩,.exit),(⟨[73,127,191,383,1951,3391],[],1153126372610073431,61,6781⟩,.exit),(⟨[53,73,127,191,383,1951],[],18022912930797373,55,6781⟩,.jump 223086 [8191,9343,13567,15607,16381,18541,40597,74167,98047,131071,149503,162391] []),(⟨[61,73,127,191,383,3391],[],36053669261514341,56,6781⟩,.jump 18540 [6781,8191,9343,15493,16381] [])]
def sz10114 : Node := ⟨[53,61,73,127,191],[1],4413875011323,43,192⟩
def pz10114 : Plan := .next [(317,.jump 77346 [8191,9343,15493,16381,18541,20287,31231,74167] []),(383,.exit),(487,.next [(761,.jump 524220 [8191,9343,13567,15583,16381,131071,149503,223087,262111,284407,290701,372067] []),(1523,.jump 3472770 [3391,6091,6781,8191,9343,13567,15583,16381,27127,131071,149503,194911,216991,223087,262111,284407,372067,433981,524221,524287,645751,892351,990463,1048447,1048573,1291501,1736191,1980343,1994623,2096893,2590723,3471847] []),(2543,.tail 1),(3391,.next [(4583,.jump 18540 [6781,8191,9343,15583,16381] []),(5843,.tail 3),(6143,.jump 18540 [6781,8191,9343,15583,16381] []),(6781,.tail 2),(8191,.tail 1),(9343,.tail 1)]),(4583,.tail 1),(5087,.tail 1),(5843,.tail 1),(6143,.tail 1),(8191,.tail 1),(9343,.tail 1)]),(761,.tail 3),(1523,.tail 2),(1951,.tail 1),(2543,.tail 1),(2927,.tail 1),(3391,.tail 1)]
def sz10115 : Node := ⟨[61,73,127,317],[1],138219735117,38,318⟩
def pz10115 : Plan := .next [(383,.jump 8190 [487,1531,1951,3061,6121] [(⟨[73,127,317,487,3061],[],1125929653972993,51,8191⟩,.jump 4194270 [74167,131071,149503,284407,524287,644143,1048573,2470063] []),(⟨[73,127,317,487,1531],[],563148742317103,50,8191⟩,.jump 131070 [8191,9343,15583,16381,18541,20287,48991,74167] [(⟨[127,1531,8191,9343,15583,20287],[],1208938503454471736729957,81,131071⟩,.jump 100323366 [131071,195967,262111,524221,524287,649183,1048447,1048573,1994623,2096893,3135487,4194271,16777183,33292033,33554167,67108351,99551743] [(⟨[127,1531,9343,15583,20287,131071,524287,1048447],[],10633823979104610203870342001174410213,124,100323367⟩,.jump 8141972448372 [1516331527,2147483647,3053769343,3210739711,4260888607,4261412863,5276567551,8522760703,8588877823,9720307711,14532999127,18635772031,25685917687,29065998253,29294864383,37271544061,51365515423,51371835391,68718952447,85089196063,96957176671,102743670751,102743670781,137422045183,147921440503,155524923391,272696870911,387828706687,390882475903,465055972063,468717830143,518789765821,680713568503,821848246783,967997166901,1037579531641,1045755433087,1099374264577,1099376361463,1099503239167,1361427137023,1551314826751,2019606230527,2091257548927,2488092641533,2589755973631,3691381778257,3720447776503,3720447776767,4149839198653,5179511947261,6205259307007,6575582388223,7440895553023,7743977335207] []),(⟨[127,1531,8191,9343,15583,20287,131071,1048573],[],166153499692552495175416765403587631,118,100323367⟩,.jump 1361427137022 [1516331527,2147205121,2147477503,2147483647,3053769343,3210739711,4261412863,5276567551,8522760703,9720307711,14532999127,18635772031,25685917687,29065998253,29294864383,37271544061,51371835391,68718952447,85089196063,96957176671,102731128831,102743670751,102743670781,136348565503,147921440503,155524923391,272695050493,272729643007,274842255487,313498161247,387828706687,390882475903,410924515327,465055972063,468717830143,518789765821,680713568503,967997166901,1037579531641,1099500093463,1099503239167,1244047507327] []),(⟨[9343,15583,649183,1048447,3135487,33292033],[],2658456042593934829038811180868631743,122,100323367⟩,.tail 3),(⟨[127,9343,195967,524287,649183,1994623,2096893],[],85070592504594586063168030001590315421,127,100323367⟩,.tail 6)]),(⟨[127,487,1531,9343,16381,20287],[],75558892660048586985143,77,131071⟩,.jump 3135486 [131071,195967,524287,649183,1048573] []),(⟨[1531,15583,16381,18541,20287],[],37779027840698543615747,76,131071⟩,.tail 8),(⟨[15583,16381,20287,48991,74167],[],4835812464440031786251429,83,131071⟩,.tail 3),(⟨[73,127,15583,16381,20287,48991],[],604484708264100404362277,80,131071⟩,.tail 3)])]),(487,.tail 2),(761,.tail 1),(1523,.tail 1),(1901,.tail 1),(1951,.tail 1)]
def sz10116 : Node := ⟨[53,61,73,127],[1,1],69327879759,37,128⟩
def pz10116 : Plan := .next [(191,.exit),(211,.exit),(317,.exit),(383,.tail 6),(487,.tail 2),(761,.tail 1),(1523,.tail 1)]
def sz10117 : Node := ⟨[53,61,73],[1,1],545888817,30,74⟩
def pz10117 : Plan := .next [(127,.exit),(191,.next [(211,.next [(383,.jump 6120 [421,487,1531,1951,3061] [(⟨[73,191,421,1951,3061],[],9009320678910481,54,6121⟩,.jump 16380 [6121,8191,9343,12241,15607] [(⟨[73,191,421,6121,15607],[],144116350693704637,58,16381⟩,.jump 659696052 [131071,149503,223087,245863,499423,524287,783487,862207,892351,1048573,1724413,3448831,3933823,4194271,9114487,12535807,16777183,23480011,32570701,33554167,36457951,38273023,47694991,55181311,57110527,62941183,63926143,67108351,114220543,114220927,125882221,187839331,187840087,191060893,210257503,220725247,251764297,260565607,291663583,329848447,536866807,612366631] []),(⟨[73,191,421,1951,6121],[],18015698097226741,55,16381⟩,.jump 245862 [53887,107773,131071,149503,223087] []),(⟨[191,421,1951,3061,8191,9343],[],9444793352016021521161,74,16381⟩,.tail 8),(⟨[73,191,421,3061,8191,15607],[],590324941077742895047,70,16381⟩,.jump 23480010 [53887,107773,131071,149503,223087,245863,262111,499423,524221,524287,862207,892351,1048447,1048573,1724413,2096893,2338603,3448831,3933823,4194271,9114487,10309447,16777183,20618893] []),(⟨[73,191,421,1951,3061,8191],[],73795345680955749871,67,16381⟩,.jump 262110 [16381,53887,107773,131071,149503,223087,245863,249727] [])]),(⟨[73,191,421,1531,1951],[],4506131969752351,53,6121⟩,.jump 53886 [8191,9343,15607,16381,48991] []),(⟨[61,73,191,421,3061],[],281685577351891,49,6121⟩,.jump 24480 [6121,8191,9343,12241,16381] [])]),(421,.tail 2),(487,.tail 1),(1951,.tail 1)]),(317,.tail 2),(383,.tail 2),(487,.tail 1)]),(211,.tail 4),(317,.tail 2),(383,.tail 1),(487,.tail 1)]
def sz10118 : Node := ⟨[37,53,61],[1,1],276683373,29,62⟩
def pz10118 : Plan := .next [(73,.exit),(127,.tail 6),(191,.tail 3),(211,.tail 1),(317,.tail 1),(383,.tail 1),(443,.tail 1)]
def sz10119 : Node := ⟨[37,31,53],[1,1],140609583,28,54⟩
def pz10119 : Plan := .next [(61,.exit),(73,.tail 6),(127,.tail 2),(191,.tail 1),(211,.tail 1)]
theorem cz00000 : validate [] 2 sz00000 pz00000=true := by decide +kernel
theorem cz00001 : validate [] 2 sz00001 pz00001=true := by decide +kernel
theorem cz00002 : validate [sz00000,sz00001] 2 sz00002 pz00002=true := by decide +kernel
theorem cz00003 : validate [sz00002] 3 sz00003 pz00003=true := by decide +kernel
theorem cz00004 : validate [sz00003] 2 sz00004 pz00004=true := by decide +kernel
theorem cz00005 : validate [sz00004] 2 sz00005 pz00005=true := by decide +kernel
theorem cz00006 : validate [sz00005] 8 sz00006 pz00006=true := by decide +kernel
theorem cz00007 : validate [] 2 sz00007 pz00007=true := by decide +kernel
theorem cz00008 : validate [] 2 sz00008 pz00008=true := by decide +kernel
theorem cz00009 : validate [sz00007,sz00008] 3 sz00009 pz00009=true := by decide +kernel
theorem cz00010 : validate [sz00009] 4 sz00010 pz00010=true := by decide +kernel
theorem cz00011 : validate [sz00006,sz00010] 3 sz00011 pz00011=true := by decide +kernel
theorem cz10000 : validate [] 9 sz10000 pz10000=true := by decide +kernel
theorem cz10001 : validate [sz10000] 13 sz10001 pz10001=true := by decide +kernel
theorem cz10002 : validate [sz10001] 2 sz10002 pz10002=true := by decide +kernel
theorem cz10003 : validate [sz10002] 3 sz10003 pz10003=true := by decide +kernel
theorem cz10004 : validate [] 3 sz10004 pz10004=true := by decide +kernel
theorem cz10005 : validate [sz10003,sz10004] 3 sz10005 pz10005=true := by decide +kernel
theorem cz10006 : validate [] 2 sz10006 pz10006=true := by decide +kernel
theorem cz10007 : validate [sz10006] 2 sz10007 pz10007=true := by decide +kernel
theorem cz10008 : validate [sz10005,sz10007] 4 sz10008 pz10008=true := by decide +kernel
theorem cz10009 : validate [sz10008] 7 sz10009 pz10009=true := by decide +kernel
theorem cz10010 : validate [] 2 sz10010 pz10010=true := by decide +kernel
theorem cz10011 : validate [sz10010] 2 sz10011 pz10011=true := by decide +kernel
theorem cz10012 : validate [sz10011] 7 sz10012 pz10012=true := by decide +kernel
theorem cz10013 : validate [] 2 sz10013 pz10013=true := by decide +kernel
theorem cz10014 : validate [sz10013] 10 sz10014 pz10014=true := by decide +kernel
theorem cz10015 : validate [] 8 sz10015 pz10015=true := by decide +kernel
theorem cz10016 : validate [sz10009,sz10012,sz10014,sz10015] 2 sz10016 pz10016=true := by decide +kernel
theorem cz10017 : validate [] 10 sz10017 pz10017=true := by decide +kernel
theorem cz10018 : validate [sz10017] 8 sz10018 pz10018=true := by decide +kernel
theorem cz10019 : validate [sz10018] 2 sz10019 pz10019=true := by decide +kernel
theorem cz10020 : validate [sz10019] 9 sz10020 pz10020=true := by decide +kernel
theorem cz10021 : validate [] 8 sz10021 pz10021=true := by decide +kernel
theorem cz10022 : validate [sz10016,sz10020,sz10021] 5 sz10022 pz10022=true := by decide +kernel
theorem cz10023 : validate [] 8 sz10023 pz10023=true := by decide +kernel
theorem cz10024 : validate [sz10023] 9 sz10024 pz10024=true := by decide +kernel
theorem cz10025 : validate [sz10024] 8 sz10025 pz10025=true := by decide +kernel
theorem cz10026 : validate [sz10025] 2 sz10026 pz10026=true := by decide +kernel
theorem cz10027 : validate [sz10026] 2 sz10027 pz10027=true := by decide +kernel
theorem cz10028 : validate [sz10027] 3 sz10028 pz10028=true := by decide +kernel
theorem cz10029 : validate [sz10028] 2 sz10029 pz10029=true := by decide +kernel
theorem cz10030 : validate [sz10029] 3 sz10030 pz10030=true := by decide +kernel
theorem cz10031 : validate [sz10030] 2 sz10031 pz10031=true := by decide +kernel
theorem cz10032 : validate [] 7 sz10032 pz10032=true := by decide +kernel
theorem cz10033 : validate [sz10032] 4 sz10033 pz10033=true := by decide +kernel
theorem cz10034 : validate [] 2 sz10034 pz10034=true := by decide +kernel
theorem cz10035 : validate [sz10031,sz10033,sz10034] 5 sz10035 pz10035=true := by decide +kernel
theorem cz10036 : validate [sz10035] 4 sz10036 pz10036=true := by decide +kernel
theorem cz10037 : validate [] 3 sz10037 pz10037=true := by decide +kernel
theorem cz10038 : validate [sz10037] 8 sz10038 pz10038=true := by decide +kernel
theorem cz10039 : validate [] 13 sz10039 pz10039=true := by decide +kernel
theorem cz10040 : validate [] 2 sz10040 pz10040=true := by decide +kernel
theorem cz10041 : validate [sz10036,sz10038,sz10039,sz10040] 8 sz10041 pz10041=true := by decide +kernel
theorem cz10042 : validate [sz10041] 7 sz10042 pz10042=true := by decide +kernel
theorem cz10043 : validate [sz10022,sz10042] 2 sz10043 pz10043=true := by decide +kernel
theorem cz10044 : validate [] 3 sz10044 pz10044=true := by decide +kernel
theorem cz10045 : validate [sz10044] 3 sz10045 pz10045=true := by decide +kernel
theorem cz10046 : validate [] 2 sz10046 pz10046=true := by decide +kernel
theorem cz10047 : validate [sz10045,sz10046] 3 sz10047 pz10047=true := by decide +kernel
theorem cz10048 : validate [] 4 sz10048 pz10048=true := by decide +kernel
theorem cz10049 : validate [] 2 sz10049 pz10049=true := by decide +kernel
theorem cz10050 : validate [sz10047,sz10048,sz10049] 3 sz10050 pz10050=true := by decide +kernel
theorem cz10051 : validate [] 4 sz10051 pz10051=true := by decide +kernel
theorem cz10052 : validate [sz10051] 3 sz10052 pz10052=true := by decide +kernel
theorem cz10053 : validate [] 1 sz10053 pz10053=true := by decide +kernel
theorem cz10054 : validate [sz10053] 3 sz10054 pz10054=true := by decide +kernel
theorem cz10055 : validate [] 3 sz10055 pz10055=true := by decide +kernel
theorem cz10056 : validate [sz10050,sz10052,sz10054,sz10055] 3 sz10056 pz10056=true := by decide +kernel
theorem cz10057 : validate [sz10043,sz10056] 2 sz10057 pz10057=true := by decide +kernel
theorem cz10058 : validate [sz10057] 4 sz10058 pz10058=true := by decide +kernel
theorem cz10059 : validate [] 11 sz10059 pz10059=true := by decide +kernel
theorem cz10060 : validate [sz10059] 4 sz10060 pz10060=true := by decide +kernel
theorem cz10061 : validate [sz10060] 8 sz10061 pz10061=true := by decide +kernel
theorem cz10062 : validate [sz10061] 5 sz10062 pz10062=true := by decide +kernel
theorem cz10063 : validate [] 1 sz10063 pz10063=true := by decide +kernel
theorem cz10064 : validate [sz10062,sz10063] 3 sz10064 pz10064=true := by decide +kernel
theorem cz10065 : validate [sz10064] 3 sz10065 pz10065=true := by decide +kernel
theorem cz10066 : validate [] 5 sz10066 pz10066=true := by decide +kernel
theorem cz10067 : validate [] 8 sz10067 pz10067=true := by decide +kernel
theorem cz10068 : validate [sz10066,sz10067] 4 sz10068 pz10068=true := by decide +kernel
theorem cz10069 : validate [sz10068] 2 sz10069 pz10069=true := by decide +kernel
theorem cz10070 : validate [] 2 sz10070 pz10070=true := by decide +kernel
theorem cz10071 : validate [sz10070] 10 sz10071 pz10071=true := by decide +kernel
theorem cz10072 : validate [sz10069,sz10071] 4 sz10072 pz10072=true := by decide +kernel
theorem cz10073 : validate [sz10065,sz10072] 5 sz10073 pz10073=true := by decide +kernel
theorem cz10074 : validate [] 2 sz10074 pz10074=true := by decide +kernel
theorem cz10075 : validate [sz10074] 3 sz10075 pz10075=true := by decide +kernel
theorem cz10076 : validate [sz10075] 2 sz10076 pz10076=true := by decide +kernel
theorem cz10077 : validate [] 2 sz10077 pz10077=true := by decide +kernel
theorem cz10078 : validate [sz10076,sz10077] 3 sz10078 pz10078=true := by decide +kernel
theorem cz10079 : validate [] 1 sz10079 pz10079=true := by decide +kernel
theorem cz10080 : validate [sz10079] 2 sz10080 pz10080=true := by decide +kernel
theorem cz10081 : validate [sz10078,sz10080] 4 sz10081 pz10081=true := by decide +kernel
theorem cz10082 : validate [sz10073,sz10081] 2 sz10082 pz10082=true := by decide +kernel
theorem cz10083 : validate [sz10058,sz10082] 3 sz10083 pz10083=true := by decide +kernel
theorem cz10084 : validate [] 4 sz10084 pz10084=true := by decide +kernel
theorem cz10085 : validate [sz10084] 3 sz10085 pz10085=true := by decide +kernel
theorem cz10086 : validate [] 3 sz10086 pz10086=true := by decide +kernel
theorem cz10087 : validate [sz10085,sz10086] 5 sz10087 pz10087=true := by decide +kernel
theorem cz10088 : validate [sz10083,sz10087] 6 sz10088 pz10088=true := by decide +kernel
theorem cz10089 : validate [] 3 sz10089 pz10089=true := by decide +kernel
theorem cz10090 : validate [sz10089] 3 sz10090 pz10090=true := by decide +kernel
theorem cz10091 : validate [sz10090] 2 sz10091 pz10091=true := by decide +kernel
theorem cz10092 : validate [] 4 sz10092 pz10092=true := by decide +kernel
theorem cz10093 : validate [sz10091,sz10092] 3 sz10093 pz10093=true := by decide +kernel
theorem cz10094 : validate [sz10093] 2 sz10094 pz10094=true := by decide +kernel
theorem cz10095 : validate [] 2 sz10095 pz10095=true := by decide +kernel
theorem cz10096 : validate [sz10095] 3 sz10096 pz10096=true := by decide +kernel
theorem cz10097 : validate [sz10096] 8 sz10097 pz10097=true := by decide +kernel
theorem cz10098 : validate [sz10097] 3 sz10098 pz10098=true := by decide +kernel
theorem cz10099 : validate [sz10098] 2 sz10099 pz10099=true := by decide +kernel
theorem cz10100 : validate [sz10094,sz10099] 2 sz10100 pz10100=true := by decide +kernel
theorem cz10101 : validate [sz10088,sz10100] 4 sz10101 pz10101=true := by decide +kernel
theorem cz10102 : validate [] 3 sz10102 pz10102=true := by decide +kernel
theorem cz10103 : validate [] 2 sz10103 pz10103=true := by decide +kernel
theorem cz10104 : validate [sz10102,sz10103] 3 sz10104 pz10104=true := by decide +kernel
theorem cz10105 : validate [] 2 sz10105 pz10105=true := by decide +kernel
theorem cz10106 : validate [] 2 sz10106 pz10106=true := by decide +kernel
theorem cz10107 : validate [sz10104,sz10105,sz10106] 2 sz10107 pz10107=true := by decide +kernel
theorem cz10108 : validate [] 3 sz10108 pz10108=true := by decide +kernel
theorem cz10109 : validate [sz10108] 2 sz10109 pz10109=true := by decide +kernel
theorem cz10110 : validate [] 3 sz10110 pz10110=true := by decide +kernel
theorem cz10111 : validate [sz10109,sz10110] 3 sz10111 pz10111=true := by decide +kernel
theorem cz10112 : validate [] 4 sz10112 pz10112=true := by decide +kernel
theorem cz10113 : validate [sz10107,sz10111,sz10112] 3 sz10113 pz10113=true := by decide +kernel
theorem cz10114 : validate [sz10113] 4 sz10114 pz10114=true := by decide +kernel
theorem cz10115 : validate [] 5 sz10115 pz10115=true := by decide +kernel
theorem cz10116 : validate [sz10101,sz10114,sz10115] 2 sz10116 pz10116=true := by decide +kernel
theorem cz10117 : validate [sz10116] 6 sz10117 pz10117=true := by decide +kernel
theorem cz10118 : validate [sz10117] 2 sz10118 pz10118=true := by decide +kernel
theorem cz10119 : validate [sz10118] 2 sz10119 pz10119=true := by decide +kernel
theorem xz00000 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00000 U) : False := by
  apply validate_sound ha [] _ 2 cz00000 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz00001 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00001 U) : False := by
  apply validate_sound ha [] _ 2 cz00001 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz00002 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00002 U) : False := by
  apply validate_sound ha [sz00000,sz00001] _ 2 cz00002 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz00000 ha
  · exact xz00001 ha
theorem xz00003 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00003 U) : False := by
  apply validate_sound ha [sz00002] _ 3 cz00003 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz00002 ha
theorem xz00004 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00004 U) : False := by
  apply validate_sound ha [sz00003] _ 2 cz00004 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz00003 ha
theorem xz00005 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00005 U) : False := by
  apply validate_sound ha [sz00004] _ 2 cz00005 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz00004 ha
theorem xz00006 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00006 U) : False := by
  apply validate_sound ha [sz00005] _ 8 cz00006 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz00005 ha
theorem xz00007 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00007 U) : False := by
  apply validate_sound ha [] _ 2 cz00007 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz00008 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00008 U) : False := by
  apply validate_sound ha [] _ 2 cz00008 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz00009 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00009 U) : False := by
  apply validate_sound ha [sz00007,sz00008] _ 3 cz00009 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz00007 ha
  · exact xz00008 ha
theorem xz00010 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00010 U) : False := by
  apply validate_sound ha [sz00009] _ 4 cz00010 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz00009 ha
theorem xz00011 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz00011 U) : False := by
  apply validate_sound ha [sz00006,sz00010] _ 3 cz00011 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz00006 ha
  · exact xz00010 ha
theorem xz10000 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10000 U) : False := by
  apply validate_sound ha [] _ 9 cz10000 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10001 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10001 U) : False := by
  apply validate_sound ha [sz10000] _ 13 cz10001 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10000 ha
theorem xz10002 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10002 U) : False := by
  apply validate_sound ha [sz10001] _ 2 cz10002 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10001 ha
theorem xz10003 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10003 U) : False := by
  apply validate_sound ha [sz10002] _ 3 cz10003 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10002 ha
theorem xz10004 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10004 U) : False := by
  apply validate_sound ha [] _ 3 cz10004 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10005 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10005 U) : False := by
  apply validate_sound ha [sz10003,sz10004] _ 3 cz10005 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10003 ha
  · exact xz10004 ha
theorem xz10006 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10006 U) : False := by
  apply validate_sound ha [] _ 2 cz10006 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10007 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10007 U) : False := by
  apply validate_sound ha [sz10006] _ 2 cz10007 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10006 ha
theorem xz10008 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10008 U) : False := by
  apply validate_sound ha [sz10005,sz10007] _ 4 cz10008 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10005 ha
  · exact xz10007 ha
theorem xz10009 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10009 U) : False := by
  apply validate_sound ha [sz10008] _ 7 cz10009 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10008 ha
theorem xz10010 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10010 U) : False := by
  apply validate_sound ha [] _ 2 cz10010 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10011 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10011 U) : False := by
  apply validate_sound ha [sz10010] _ 2 cz10011 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10010 ha
theorem xz10012 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10012 U) : False := by
  apply validate_sound ha [sz10011] _ 7 cz10012 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10011 ha
theorem xz10013 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10013 U) : False := by
  apply validate_sound ha [] _ 2 cz10013 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10014 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10014 U) : False := by
  apply validate_sound ha [sz10013] _ 10 cz10014 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10013 ha
theorem xz10015 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10015 U) : False := by
  apply validate_sound ha [] _ 8 cz10015 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10016 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10016 U) : False := by
  apply validate_sound ha [sz10009,sz10012,sz10014,sz10015] _ 2 cz10016 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact xz10009 ha
  · exact xz10012 ha
  · exact xz10014 ha
  · exact xz10015 ha
theorem xz10017 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10017 U) : False := by
  apply validate_sound ha [] _ 10 cz10017 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10018 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10018 U) : False := by
  apply validate_sound ha [sz10017] _ 8 cz10018 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10017 ha
theorem xz10019 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10019 U) : False := by
  apply validate_sound ha [sz10018] _ 2 cz10019 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10018 ha
theorem xz10020 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10020 U) : False := by
  apply validate_sound ha [sz10019] _ 9 cz10020 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10019 ha
theorem xz10021 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10021 U) : False := by
  apply validate_sound ha [] _ 8 cz10021 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10022 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10022 U) : False := by
  apply validate_sound ha [sz10016,sz10020,sz10021] _ 5 cz10022 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10016 ha
  · exact xz10020 ha
  · exact xz10021 ha
theorem xz10023 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10023 U) : False := by
  apply validate_sound ha [] _ 8 cz10023 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10024 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10024 U) : False := by
  apply validate_sound ha [sz10023] _ 9 cz10024 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10023 ha
theorem xz10025 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10025 U) : False := by
  apply validate_sound ha [sz10024] _ 8 cz10025 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10024 ha
theorem xz10026 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10026 U) : False := by
  apply validate_sound ha [sz10025] _ 2 cz10026 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10025 ha
theorem xz10027 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10027 U) : False := by
  apply validate_sound ha [sz10026] _ 2 cz10027 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10026 ha
theorem xz10028 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10028 U) : False := by
  apply validate_sound ha [sz10027] _ 3 cz10028 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10027 ha
theorem xz10029 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10029 U) : False := by
  apply validate_sound ha [sz10028] _ 2 cz10029 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10028 ha
theorem xz10030 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10030 U) : False := by
  apply validate_sound ha [sz10029] _ 3 cz10030 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10029 ha
theorem xz10031 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10031 U) : False := by
  apply validate_sound ha [sz10030] _ 2 cz10031 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10030 ha
theorem xz10032 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10032 U) : False := by
  apply validate_sound ha [] _ 7 cz10032 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10033 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10033 U) : False := by
  apply validate_sound ha [sz10032] _ 4 cz10033 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10032 ha
theorem xz10034 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10034 U) : False := by
  apply validate_sound ha [] _ 2 cz10034 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10035 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10035 U) : False := by
  apply validate_sound ha [sz10031,sz10033,sz10034] _ 5 cz10035 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10031 ha
  · exact xz10033 ha
  · exact xz10034 ha
theorem xz10036 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10036 U) : False := by
  apply validate_sound ha [sz10035] _ 4 cz10036 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10035 ha
theorem xz10037 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10037 U) : False := by
  apply validate_sound ha [] _ 3 cz10037 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10038 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10038 U) : False := by
  apply validate_sound ha [sz10037] _ 8 cz10038 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10037 ha
theorem xz10039 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10039 U) : False := by
  apply validate_sound ha [] _ 13 cz10039 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10040 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10040 U) : False := by
  apply validate_sound ha [] _ 2 cz10040 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10041 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10041 U) : False := by
  apply validate_sound ha [sz10036,sz10038,sz10039,sz10040] _ 8 cz10041 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact xz10036 ha
  · exact xz10038 ha
  · exact xz10039 ha
  · exact xz10040 ha
theorem xz10042 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10042 U) : False := by
  apply validate_sound ha [sz10041] _ 7 cz10042 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10041 ha
theorem xz10043 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10043 U) : False := by
  apply validate_sound ha [sz10022,sz10042] _ 2 cz10043 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10022 ha
  · exact xz10042 ha
theorem xz10044 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10044 U) : False := by
  apply validate_sound ha [] _ 3 cz10044 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10045 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10045 U) : False := by
  apply validate_sound ha [sz10044] _ 3 cz10045 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10044 ha
theorem xz10046 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10046 U) : False := by
  apply validate_sound ha [] _ 2 cz10046 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10047 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10047 U) : False := by
  apply validate_sound ha [sz10045,sz10046] _ 3 cz10047 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10045 ha
  · exact xz10046 ha
theorem xz10048 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10048 U) : False := by
  apply validate_sound ha [] _ 4 cz10048 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10049 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10049 U) : False := by
  apply validate_sound ha [] _ 2 cz10049 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10050 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10050 U) : False := by
  apply validate_sound ha [sz10047,sz10048,sz10049] _ 3 cz10050 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10047 ha
  · exact xz10048 ha
  · exact xz10049 ha
theorem xz10051 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10051 U) : False := by
  apply validate_sound ha [] _ 4 cz10051 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10052 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10052 U) : False := by
  apply validate_sound ha [sz10051] _ 3 cz10052 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10051 ha
theorem xz10053 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10053 U) : False := by
  apply validate_sound ha [] _ 1 cz10053 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10054 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10054 U) : False := by
  apply validate_sound ha [sz10053] _ 3 cz10054 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10053 ha
theorem xz10055 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10055 U) : False := by
  apply validate_sound ha [] _ 3 cz10055 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10056 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10056 U) : False := by
  apply validate_sound ha [sz10050,sz10052,sz10054,sz10055] _ 3 cz10056 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact xz10050 ha
  · exact xz10052 ha
  · exact xz10054 ha
  · exact xz10055 ha
theorem xz10057 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10057 U) : False := by
  apply validate_sound ha [sz10043,sz10056] _ 2 cz10057 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10043 ha
  · exact xz10056 ha
theorem xz10058 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10058 U) : False := by
  apply validate_sound ha [sz10057] _ 4 cz10058 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10057 ha
theorem xz10059 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10059 U) : False := by
  apply validate_sound ha [] _ 11 cz10059 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10060 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10060 U) : False := by
  apply validate_sound ha [sz10059] _ 4 cz10060 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10059 ha
theorem xz10061 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10061 U) : False := by
  apply validate_sound ha [sz10060] _ 8 cz10061 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10060 ha
theorem xz10062 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10062 U) : False := by
  apply validate_sound ha [sz10061] _ 5 cz10062 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10061 ha
theorem xz10063 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10063 U) : False := by
  apply validate_sound ha [] _ 1 cz10063 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10064 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10064 U) : False := by
  apply validate_sound ha [sz10062,sz10063] _ 3 cz10064 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10062 ha
  · exact xz10063 ha
theorem xz10065 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10065 U) : False := by
  apply validate_sound ha [sz10064] _ 3 cz10065 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10064 ha
theorem xz10066 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10066 U) : False := by
  apply validate_sound ha [] _ 5 cz10066 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10067 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10067 U) : False := by
  apply validate_sound ha [] _ 8 cz10067 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10068 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10068 U) : False := by
  apply validate_sound ha [sz10066,sz10067] _ 4 cz10068 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10066 ha
  · exact xz10067 ha
theorem xz10069 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10069 U) : False := by
  apply validate_sound ha [sz10068] _ 2 cz10069 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10068 ha
theorem xz10070 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10070 U) : False := by
  apply validate_sound ha [] _ 2 cz10070 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10071 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10071 U) : False := by
  apply validate_sound ha [sz10070] _ 10 cz10071 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10070 ha
theorem xz10072 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10072 U) : False := by
  apply validate_sound ha [sz10069,sz10071] _ 4 cz10072 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10069 ha
  · exact xz10071 ha
theorem xz10073 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10073 U) : False := by
  apply validate_sound ha [sz10065,sz10072] _ 5 cz10073 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10065 ha
  · exact xz10072 ha
theorem xz10074 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10074 U) : False := by
  apply validate_sound ha [] _ 2 cz10074 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10075 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10075 U) : False := by
  apply validate_sound ha [sz10074] _ 3 cz10075 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10074 ha
theorem xz10076 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10076 U) : False := by
  apply validate_sound ha [sz10075] _ 2 cz10076 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10075 ha
theorem xz10077 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10077 U) : False := by
  apply validate_sound ha [] _ 2 cz10077 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10078 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10078 U) : False := by
  apply validate_sound ha [sz10076,sz10077] _ 3 cz10078 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10076 ha
  · exact xz10077 ha
theorem xz10079 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10079 U) : False := by
  apply validate_sound ha [] _ 1 cz10079 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10080 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10080 U) : False := by
  apply validate_sound ha [sz10079] _ 2 cz10080 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10079 ha
theorem xz10081 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10081 U) : False := by
  apply validate_sound ha [sz10078,sz10080] _ 4 cz10081 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10078 ha
  · exact xz10080 ha
theorem xz10082 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10082 U) : False := by
  apply validate_sound ha [sz10073,sz10081] _ 2 cz10082 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10073 ha
  · exact xz10081 ha
theorem xz10083 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10083 U) : False := by
  apply validate_sound ha [sz10058,sz10082] _ 3 cz10083 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10058 ha
  · exact xz10082 ha
theorem xz10084 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10084 U) : False := by
  apply validate_sound ha [] _ 4 cz10084 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10085 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10085 U) : False := by
  apply validate_sound ha [sz10084] _ 3 cz10085 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10084 ha
theorem xz10086 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10086 U) : False := by
  apply validate_sound ha [] _ 3 cz10086 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10087 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10087 U) : False := by
  apply validate_sound ha [sz10085,sz10086] _ 5 cz10087 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10085 ha
  · exact xz10086 ha
theorem xz10088 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10088 U) : False := by
  apply validate_sound ha [sz10083,sz10087] _ 6 cz10088 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10083 ha
  · exact xz10087 ha
theorem xz10089 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10089 U) : False := by
  apply validate_sound ha [] _ 3 cz10089 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10090 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10090 U) : False := by
  apply validate_sound ha [sz10089] _ 3 cz10090 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10089 ha
theorem xz10091 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10091 U) : False := by
  apply validate_sound ha [sz10090] _ 2 cz10091 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10090 ha
theorem xz10092 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10092 U) : False := by
  apply validate_sound ha [] _ 4 cz10092 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10093 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10093 U) : False := by
  apply validate_sound ha [sz10091,sz10092] _ 3 cz10093 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10091 ha
  · exact xz10092 ha
theorem xz10094 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10094 U) : False := by
  apply validate_sound ha [sz10093] _ 2 cz10094 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10093 ha
theorem xz10095 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10095 U) : False := by
  apply validate_sound ha [] _ 2 cz10095 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10096 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10096 U) : False := by
  apply validate_sound ha [sz10095] _ 3 cz10096 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10095 ha
theorem xz10097 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10097 U) : False := by
  apply validate_sound ha [sz10096] _ 8 cz10097 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10096 ha
theorem xz10098 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10098 U) : False := by
  apply validate_sound ha [sz10097] _ 3 cz10098 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10097 ha
theorem xz10099 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10099 U) : False := by
  apply validate_sound ha [sz10098] _ 2 cz10099 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10098 ha
theorem xz10100 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10100 U) : False := by
  apply validate_sound ha [sz10094,sz10099] _ 2 cz10100 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10094 ha
  · exact xz10099 ha
theorem xz10101 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10101 U) : False := by
  apply validate_sound ha [sz10088,sz10100] _ 4 cz10101 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10088 ha
  · exact xz10100 ha
theorem xz10102 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10102 U) : False := by
  apply validate_sound ha [] _ 3 cz10102 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10103 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10103 U) : False := by
  apply validate_sound ha [] _ 2 cz10103 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10104 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10104 U) : False := by
  apply validate_sound ha [sz10102,sz10103] _ 3 cz10104 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10102 ha
  · exact xz10103 ha
theorem xz10105 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10105 U) : False := by
  apply validate_sound ha [] _ 2 cz10105 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10106 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10106 U) : False := by
  apply validate_sound ha [] _ 2 cz10106 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10107 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10107 U) : False := by
  apply validate_sound ha [sz10104,sz10105,sz10106] _ 2 cz10107 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10104 ha
  · exact xz10105 ha
  · exact xz10106 ha
theorem xz10108 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10108 U) : False := by
  apply validate_sound ha [] _ 3 cz10108 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10109 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10109 U) : False := by
  apply validate_sound ha [sz10108] _ 2 cz10109 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10108 ha
theorem xz10110 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10110 U) : False := by
  apply validate_sound ha [] _ 3 cz10110 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10111 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10111 U) : False := by
  apply validate_sound ha [sz10109,sz10110] _ 3 cz10111 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl
  · exact xz10109 ha
  · exact xz10110 ha
theorem xz10112 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10112 U) : False := by
  apply validate_sound ha [] _ 4 cz10112 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10113 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10113 U) : False := by
  apply validate_sound ha [sz10107,sz10111,sz10112] _ 3 cz10113 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10107 ha
  · exact xz10111 ha
  · exact xz10112 ha
theorem xz10114 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10114 U) : False := by
  apply validate_sound ha [sz10113] _ 4 cz10114 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10113 ha
theorem xz10115 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10115 U) : False := by
  apply validate_sound ha [] _ 5 cz10115 r
  intro n hn
  exact (List.not_mem_nil hn).elim
theorem xz10116 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10116 U) : False := by
  apply validate_sound ha [sz10101,sz10114,sz10115] _ 2 cz10116 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact xz10101 ha
  · exact xz10114 ha
  · exact xz10115 ha
theorem xz10117 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10117 U) : False := by
  apply validate_sound ha [sz10116] _ 6 cz10117 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10116 ha
theorem xz10118 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10118 U) : False := by
  apply validate_sound ha [sz10117] _ 2 cz10118 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10117 ha
theorem xz10119 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a sz10119 U) : False := by
  apply validate_sound ha [sz10118] _ 2 cz10119 r
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  subst n
  exact xz10118 ha
theorem impossible_2 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[2],140609583,28,54⟩ U) : False := xz00011 ha U r
theorem impossible_11 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,31,53],[1,1],140609583,28,54⟩ U) : False := xz10119 ha U r
end OMA.ElevenQ53Window

/- The q=53 branch of the original H4 equation. -/
namespace OMA.ElevenQ53
open Finset ElevenQ53Window

theorem impossible_q53
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5) :
    False := by
  obtain r | r := q53_realizes ha prime bal unused budget
  · exact impossible_2 ha R r
  · exact impossible_11 ha R r

#print axioms impossible_q53
/-- H4 on its q=53 branch, with the original residue and index conditions. -/
theorem h4_at_53 : ∃ A : ℕ, ∀ (a q : ℕ) (R : Finset ℕ), q=53 →
    q ∈ ({47,53,61} : Finset ℕ) → a%16=8 → 262≤a →
    (∀ d, 1≤d → d≤400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a%(2*d)≠d) →
    (∀ r∈R, q<r ∧ r.Prime ∧ r≠2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1)) = 2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r) →
    (∀r∈R,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈R,(r+1).factorization 3)+(q+1).factorization 3=5 → a≤A := by
  refine ⟨0,?_⟩
  rintro a _ R rfl _ _ ha _ prime bal unused budget
  exact (impossible_q53 ha prime bal unused budget).elim

#print axioms h4_at_53


end OMA.ElevenQ53
