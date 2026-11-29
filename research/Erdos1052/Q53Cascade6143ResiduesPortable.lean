import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1

/-!
# Two compulsory edges beyond the exceptional three-adic source

With 6121 and 6143 present in the q = 53 residual balance, the unique consumer
of 6143 is 24571. The unique consumer of 24571 is either 786271 or at least
6241033. The exact three prefix alternatives and the known state valuation
and residue arguments are retained in this standalone certificate.

The underlying arithmetic census and original state are due to @kaleidoKurt
at d2b15779c116fcfd970663586039ca67860f14ee. The modulo-32 source calculation
is Eleven37.seed_order_class from the earlier ElevenThirtySevenSupplier module.
The q = 53 normalization, finite windows, suppliers and explicit chain bounds
are by @RGerhardt-Pressmind with Codex.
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
private theorem small_product_coprime {p B : ℕ} (hp : p.Prime) (h : B < p) (xs : List ℕ)
    (bound : xs.all (fun n => decide (0 < n ∧ n ≤ B)) = true) : Nat.Coprime p xs.prod := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have lo : 0 < n ∧ n ≤ B := of_decide_eq_true (List.all_eq_true.mp bound n hn)
  exact Nat.coprime_of_lt_prime lo.1.ne' (lo.2.trans_lt h) hp

def wheel127 : ℕ := 4014476939333036189094441199026045136645885247730
set_option maxRecDepth 100000 in
private def factors127 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 100000 in
private theorem wheel127_coprime {p : ℕ} (hp : p.Prime) (h : 127 < p) : Nat.Coprime p wheel127 := by
  have e : factors127.prod = wheel127 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors127 (by decide +kernel)
def wheel1021 : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
set_option maxRecDepth 100000 in
private def factors1021 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
set_option maxRecDepth 100000 in
private theorem wheel1021_coprime {p : ℕ} (hp : p.Prime) (h : 1021 < p) : Nat.Coprime p wheel1021 := by
  have e : factors1021.prod = wheel1021 := by decide +kernel
  rw [←e]
  exact small_product_coprime hp h factors1021 (by decide +kernel)
def wheel8191 : ℕ := 16255178265053877384476057227203628360596426037712774238424901128382017272219718481680189944001603471361614497372026729071330276912666363905596937518451126264972166011215972518559136741738897083235675474633868732995335758866861881163272621901774166694814870499590268768968879145866618265294908328048113038869956550810611564107105605254604030808978555419838586876734612530993245604520077477858923073371640650665958734995577575314691979535074165021966765788768541058686364449086549124285976623209800850818847019225689360302265339395286248947605587045759434740073815282762189528414642504325605258289017326737679479990447260662939568930356828898799801647788083107178503742043976388972409835326468665417347658330163101456059365867331563801537462941685419893087707841254162921593613458604254612933964356300319288272776886587522371491308172906302038530486868082642950736829404992163662386988338568594329153458366132216390288298553213377389661351859584498644023931367739939674166403623325502067183846343629783651668929439887137020271570745611693110128996936952901897797159691665592631415531720210670582235794632053040945388096911228491550318039769504381975888755388432712659174066991213500517981813858989891897157745845267754190409169624829943727380155411917553612104019794378090124209597839277942193194598065201765781835968137879748000120393702721235572023796950662531803202935629184807053110378168317417682544516947721446491933324718474306684593011184736424097521846845138717107687104317495106765982941270054059761630950806097626439061696535501990066206453115955157514128671355118122714667438226942214955830541816620531067132522842907031465554017639496189289065899219793121626770457387105917377982731476348097083815709107484265710980565777236399104537865740351479267529615464505935271771997054365397019968177584200153592841649549373019524975351033560635001313054382445406358946736336819539068781450641914321187111958007863012829683076030767536938852214813317547870487964376903074285610560893230570665753348322493277432676481958657366185328074024907316968260695405502183553266811407879635266685429868894808136357932080246516714012606646316036916104315572111849176810796651720756120619468564791066810993618401839920064015042687995052187760241651508318572750675783064422411292927360618268844539118675316874865174360542447454584126237161412776127380324165951338325247226202212446423012582191528575321784117520230880388631228840165858563091023244864638851277814112751018782589055988345739237020951050218598888227833540010861599458893312578411457219026794056059197902656042194910219620637249105638327388342489041686681179980011859025368822604399806811534335486244738477024671776834662085994389150996627532935296047233514106131891076500508563985803602955458864466773912863370462608437306709273873707446148287830072103827576762937763360669584655797918069727017050331462505290184616306726894376828381198026409151185939162154691298356758070101783073039865184250604512019248733601709724912114448481184011039949291166425404786230718331247891911805125193879073101221707971734501593011162285929335931904039292661800813826651321625084468171508501867827160832607679511473282258856724826178724246868776920970482596550443277328522413635502598663652248369343022592222713629659282806128273654229865485861315089469126983291209348314202417004645676220196954138466343596836847312709608667801185237001319385724657760263230183318266553836195685030467438807572622451027429885228383543608531294475879343639676125007180695485871042482210
set_option maxRecDepth 100000 in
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

/- An ordinary finite replay at a terminal window position can discharge that
position directly. Only exceptional continuations need to occur in the list. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

private theorem match_fallback {s t : Node} (h : lightMatch s t=true) : s=t := by
  cases s
  cases t
  simp only [lightMatch,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def ordinaryFallback (s : Node) (k : ℕ) : Bool :=
  lightReject (fun _ => true) true s (ceiling s) || run true k s

theorem ordinaryFallback_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a)
    (ok : ordinaryFallback s k=true) : False := by
  simp only [ordinaryFallback,Bool.or_eq_true] at ok
  exact ok.elim (fun h => light_sound r ha _ _ h) (fun h => ElevenReplayCap.closed_of_replay ha k _ _ h r)

def fallbackExit (quick : Bool) (k : ℕ) (named : List Node) (s : Node) : Bool :=
  named.any (lightMatch s) ||
    (quick && (lightReject (fun _ => true) true s (ceiling s) ||
               lightReject (fun _ => true) true s (ceiling s*64))) ||
    run true 1 s || wideReject true s (ceiling s*64) || (decide (1<k) && run true k s)

theorem fallbackExit_sound {a s U k} (r : Realizes true a s U) (ha : 262≤a) (quick : Bool)
    (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackExit quick k named s=true) : False := by
  simp only [fallbackExit,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true] at ok
  rcases ok with (((⟨n,hn,eq⟩ | ⟨_,quick1|quick2⟩) | one) | wide) | ⟨_,many⟩
  · exact dead n hn U (match_fallback eq ▸ r)
  · exact light_sound r ha _ _ quick1
  · exact light_sound r ha _ _ quick2
  · exact ElevenReplayCap.closed_of_replay ha 1 _ _ one r
  · exact wide_sound r ha _ wide
  · exact ElevenReplayCap.closed_of_replay ha k _ _ many r

def fallbackWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (rootCountCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem fallbackWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : fallbackWindow s w fuel catalog named=true) : False := by
  simp only [fallbackWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => rootCountCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The full-window geometric cutoff counts the remaining ternary supply
budget as additional possible long paths. The finite interval needs no
hypothesis that all remaining primes have zero ternary cost. -/
namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem charged_window_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) := by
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
  let charged := far.filter (fun p => 3∣p+1)
  have inc : charged⊆S := fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1
  have count : charged.card ≤ s.parts.sum := calc
    _ = ∑ p∈charged, (1:ℕ) := by simp
    _ ≤ ∑ p∈charged, cost p := by
      apply sum_le_sum
      intro p hp
      exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp hp).2
    _ ≤ ∑ p∈S, cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
    _ = _ := r.state.total
  obtain ⟨edges,unique,_⟩ := graph r.state
  have ht := geometric_far_weight O far W s.parts.sum hw hpos
    (fun p hp => r.state.future p (mem_sdiff.mp hp).1) dis
    (by
      intro p hp c pc c2 c3 dvd
      rcases mem_union.mp (edges p (mem_sdiff.mp hp).1 c pc c2 c3 dvd) with old|future
      · exact mem_union_left _ (mem_union_left _ old)
      · by_cases sm : c∈small
        · exact mem_union_left _ (mem_union_right _ sm)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨future,sm⟩))
    (fun p hp q hq c pc c2 c3 hd he => unique p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1 c pc c2 c3 hd he)
    count tail
  have cards : O.card ≤ s.openPrimes.toFinset.card+K.card :=
    (card_union_le ..).trans (Nat.add_le_add_left (card_le_card subK) _)
  have wpos : 0 < (W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ) ≤ ((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0 ≤ ((W:ℚ)+1)/(W-3) := by
    have : (4:ℚ)≤W := by exact_mod_cast hw
    apply div_nonneg <;> linarith
  have farCap := ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ base (Nat.add_le_add_right cards s.parts.sum)) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have fpos : (0:ℚ)≤∏p∈far,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have spos : 0≤∏p∈K,AW p := Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p))
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le subK (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) subS,mul_comm]
  exact mul_le_mul smallCap farCap fpos spos

/-- A state with a finite residual three-adic budget can be rejected before
splitting further when even all catalog entries and the far tail fall short. -/
theorem excludes_charged {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+K.card+s.parts.sum) * (((W:ℚ)+1)/(W-3))) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := charged_window_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)

private theorem chargedCross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem chargedProd (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

def chargedIntegerCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(W+1)*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(W-3)))

theorem chargedIntegerCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : chargedIntegerCut W s K=true) : False := by
  simp only [chargedIntegerCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+V.card+s.parts.sum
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
  apply excludes_charged r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [chargedProd V pos,div_pow]
  exact chargedCross c e h (by positivity) low
def chargedWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (chargedIntegerCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem chargedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : chargedWindow s w fuel catalog named=true) : False := by
  simp only [chargedWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => chargedIntegerCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- The window horizon uses the certified numerical Mersenne tail of
@kaleidoKurt and the number of new binary roots plus unused ternary charges.
Bonds for both are applied to the very same residual set. -/
namespace ElevenForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem mersenne_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (Core243Large.mtDynamic C).val := by
  classical
  let X := C+1
  let M := (Core243Large.mtDynamic C).val
  have x2 : 2≤X := by dsimp [X]; omega
  have geBW {p : ℕ} (two : 2≤p) : (1:ℚ)≤BW p := by
    have twoQ : (2:ℚ)≤p := by exact_mod_cast two
    unfold BW
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (geBW x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨zero_le_one.trans (geBW (x2.trans hle)),B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      exact Core243Large.mersenne_dynamic C R (fun p hp => (hT p (hr hp)).1)
        mers (fun p hp => far p (hr hp)))
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

namespace OMA.SixtyOneWindow
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound

theorem sharp_root_bound {side a s S} (r : Realizes side a s S)
    {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K) :
    (∏p∈S,AW p) ≤ (∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) *
        (Core243Large.mtDynamic W).val) := by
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
  let smallCharge := small.filter (fun p => 3∣p+1)
  let farCharge := far.filter (fun p => 3∣p+1)
  have chargeSum : smallCharge.card+farCharge.card ≤ s.parts.sum := by
    have sep : Disjoint smallCharge farCharge := by
      apply disjoint_left.mpr
      intro p h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have inc : smallCharge∪farCharge ⊆ S := by
      intro p hp
      rcases mem_union.mp hp with h | h
      · exact ss (mem_filter.mp h).1
      · exact farS (mem_filter.mp h).1
    rw [← Finset.card_union_of_disjoint sep]
    calc
      _ = ∑ p∈smallCharge∪farCharge,(1:ℕ) := by simp
      _ ≤ ∑ p∈smallCharge∪farCharge,cost p := by
        apply sum_le_sum
        intro p hp
        obtain h|h := mem_union.mp hp
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
        · exact Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
      _ ≤ ∑ p∈S,cost p := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
      _ = _ := r.state.total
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
  have cap := ElevenForest.mersenne_far_weight O far W farCharge.card hw oldPrime (fun p hp => r.state.future _ (farS hp))
    dis futureEdges (fun p hp q hq => unique p (farS hp) q (farS hq)) le_rfl tail
  let roots := small.filter (fun p => binaryRoot p=true ∨ 3∣p+1)
  have rootsCount : roots.card ≤ (K.filter (fun p => binaryRoot p=true)).card+smallCharge.card := by
    apply le_trans _ (card_union_le (K.filter (fun p => binaryRoot p=true)) smallCharge)
    apply card_le_card
    intro p hp
    obtain ⟨hs,h|h⟩ := mem_filter.mp hp
    · exact mem_union_left _ (mem_filter.mpr ⟨sk hs,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)
  have consumes (p : ℕ) (hp : p∈small\roots) : (used p).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro em
    have hs := (mem_sdiff.mp hp).1
    have shape := candidate_shape (square p (ss hs))
    have no3 : ¬ 3∣p+1 := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hs,Or.inr h⟩)
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd no3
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
  have cardO : O.card+farCharge.card ≤ s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum := by
    have c1 := card_sdiff_add_card_eq_card spentPool
    have c2 := card_sdiff_add_card_eq_card (show roots⊆small from filter_subset _ _)
    have c3 : pool.card ≤ s.openPrimes.toFinset.card+small.card := card_union_le _ _
    change (pool\spent).card+farCharge.card ≤ _
    omega
  have wpos : 0<(W:ℚ) := by exact_mod_cast (by omega : 0<W)
  have base : (1:ℚ)≤((W:ℚ)+2)/W := (le_div_iff₀ wpos).mpr (by linarith)
  have tailpos : 0≤(Core243Large.mtDynamic W).val := by
    unfold Core243Large.Frac.val
    positivity
  have farCap := cap.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base
    cardO) tailpos)
  have one (p : ℕ) : 1≤AW p := by unfold AW; exact le_add_of_nonneg_right (by positivity)
  have smallCap : (∏p∈small,AW p) ≤ (∏p∈K,AW p) :=
    Finset.prod_le_prod_of_subset_of_one_le sk (fun p _ => zero_le_one.trans (one p)) (fun p _ _ => one p)
  rw [← prod_sdiff (f:=AW) ss,mul_comm]
  exact mul_le_mul smallCap farCap
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
    (Finset.prod_nonneg (fun p _ => zero_le_one.trans (one p)))
theorem excludes_sharp_roots {side a s S} (r : Realizes side a s S)
    (ha : 262≤a) {W : ℕ} (hw : 4≤W) (K : Finset ℕ)
    (complete : ∀ p∈S,p≤W → p∈K)
    (low : (2^s.twos:ℕ)*(∏p∈K,AW p) *
      ((((W:ℚ)+2)/W)^(s.openPrimes.toFinset.card+(K.filter (fun p => binaryRoot p=true)).card+s.parts.sum) * (Core243Large.mtDynamic W).val) <
      2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1)) : False := by
  have v := sharp_root_bound r hw K complete
  have cap := mul_le_mul_of_nonneg_left v (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity)
  exact (not_lt_of_ge ((weight_bounds r ha).1.trans cap)) (by simpa only [mul_assoc] using low)


private theorem sharp_cross {A B C D E F G H I : ℚ} (c : 0<C) (e : 0<E)
    (h : 0<H) (i : 0<I) (low : A*B*D*F*I < G*C*E*H) :
    A*(B/C)*((D/E)*(F/H)) < G/I := by
  apply (lt_div_iff₀ i).2
  calc
    _ = (A*B*D*F*I)/(C*E*H) := by field_simp
    _ < G := (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_assoc] using low)

private theorem sharp_ratio_prod (K : Finset ℕ) (pos : ∀p∈K,0<p) :
    (∏p∈K,AW p) = ((∏p∈K,(p+1) : ℕ):ℚ)/((∏p∈K,p : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold AW
  field_simp

private theorem positiveTailDen (W : ℕ) : 0<(Core243Large.mtDynamic W).d := by
  have atLeast := Core243Large.mersenne_dynamic W ∅ (by simp) (by simp) (by simp)
  by_contra! zero
  have z : (Core243Large.mtDynamic W).d = 0 := by omega
  simp [Core243Large.Frac.val,z] at atLeast
  norm_num at atLeast

def sharpRootCut (W : ℕ) (s : Node) (K : List ℕ) : Bool :=
  decide (2^s.twos≥2*s.denominator) ||
  (!(K.contains 0) &&
    let V := K.toFinset
    let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
    decide (2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d))

theorem sharpRootCut_sound {side a s S W} (r : Realizes side a s S) (ha : 262≤a)
    (hw : 4≤W) {K : List ℕ} (complete : ∀ p∈S,p≤W→p∈K) (cut : sharpRootCut W s K=true) : False := by
  simp only [sharpRootCut,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true'] at cut
  rcases cut with big|⟨nz,small⟩
  · exact (Nat.not_le_of_lt (below_two r ha)) big
  let V := K.toFinset
  let k := s.openPrimes.toFinset.card+(V.filter (fun p => binaryRoot p=true)).card+s.parts.sum
  have pos (p : ℕ) (hp : p∈V) : 0<p := by
    by_contra! hp0
    have : p=0 := by omega
    have impossible : K.contains 0=true := List.contains_iff_mem.mpr (this ▸ List.mem_toFinset.mp hp)
    rw [nz] at impossible
    cases impossible
  have c : 0<((∏p∈V,p : ℕ):ℚ) := by exact_mod_cast Finset.prod_pos pos
  have e : 0<((W:ℚ)^k) := pow_pos (by exact_mod_cast (by omega : 0<W)) k
  have h : (0:ℚ)<(Core243Large.mtDynamic W).d := by exact_mod_cast positiveTailDen W
  have low : ((2^s.twos:ℕ):ℚ)*(∏p∈V,(p+1):ℕ)*((W:ℚ)+2)^k*(Core243Large.mtDynamic W).n*(threshold+1) <
      (2*(s.denominator:ℚ)*threshold)*(∏p∈V,p:ℕ)*(W:ℚ)^k*(Core243Large.mtDynamic W).d := by
    have q := (show ((2^s.twos*(∏p∈V,(p+1))*(W+2)^k*(Core243Large.mtDynamic W).n*(threshold+1):ℕ):ℚ) <
      (((2*s.denominator*threshold)*(∏p∈V,p)*W^k*(Core243Large.mtDynamic W).d:ℕ):ℚ) by exact_mod_cast small)
    push_cast at q
    push_cast
    exact q
  apply excludes_sharp_roots r ha hw V (fun p hp top => List.mem_toFinset.mpr (complete p hp top))
  rw [sharp_ratio_prod V pos,div_pow,Core243Large.Frac.val]
  exact sharp_cross c e h (by positivity) low

end OMA.SixtyOneWindow

/- Finite catalog scan with the dynamic Mersenne tail at every suffix. -/
namespace OMA.SixtyOneWindow
open ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound
def sharpWindow (s : Node) (w fuel : ℕ) (catalog : List ℕ) (named : List Node) : Bool :=
  hasWindow s && decide (4≤w ∧ w+1<2^128 ∧ (s.openPrimes++catalog).Nodup ∧
    (∀ p∈catalog,0<p) ∧ catalog.Pairwise (·≤·) ∧ ∀p∈catalog,p≤w) &&
    wheelCatalog true s w catalog &&
    scan w (sharpRootCut w) (fallbackExit (decide (catalog.length≤16)) fuel named) catalog s

theorem sharpWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w fuel : ℕ) (catalog : List ℕ) (named : List Node)
    (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : sharpWindow s w fuel catalog named=true) : False := by
  simp only [sharpWindow,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨window,hw,limit,nd,pos,ord,below⟩,covered⟩,scanOK⟩ := ok
  have lower := (window_data r ha window).1
  have allS := wheel_complete r catalog lower limit nd pos covered
  exact scan_sound limit (fun _ _ _ real complete hc => sharpRootCut_sound real ha hw complete hc)
    (fun _ _ real => fallbackExit_sound real ha _ named dead) catalog s U r ord below allS scanOK

end OMA.SixtyOneWindow

/- Kernel verification of a finite plan mixing original census steps, adaptive windows
and previously certified continuations. Numerical search only supplies candidates. -/
namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def mixedWindow (s : Node) (w k : ℕ) (cat : List ℕ) (named : List Node) : Bool :=
  sharpWindow s w k cat named ||
    (if s.parts.isEmpty then fallbackWindow s w k cat named else chargedWindow s w k cat named)

theorem mixedWindow_sound {a s U} (r : Realizes true a s U) (ha : 262≤a)
    (w k : ℕ) (cat : List ℕ) (named : List Node) (dead : ∀ n∈named, ∀V, ¬Realizes true a n V)
    (ok : mixedWindow s w k cat named=true) : False := by
  unfold mixedWindow at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with strong | old
  · exact sharpWindow_sound r ha w k cat named dead strong
  · split at old
    · exact fallbackWindow_sound r ha w k cat named dead old
    · exact chargedWindow_sound r ha w k cat named dead old

inductive Plan where
  | tail (fuel : ℕ)
  | wide
  | composite
  | exit
  | next (defaultFuel : ℕ) (children : List (ℕ × Plan))
  | jump (w defaultFuel : ℕ) (catalog : List ℕ) (children : List (Node × Plan))

def nodesMatch (a b : Node) : Bool :=
  a.first == b.first && a.twos == b.twos && a.denominator == b.denominator &&
    a.openPrimes == b.openPrimes && a.parts == b.parts

theorem equal_of_match {s t : Node} (eq : nodesMatch s t = true) : s = t := by
  cases s
  cases t
  simp only [nodesMatch,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def validate (exits : List Node) : ℕ → Node → Plan → Bool
  | 0, _, _ => false
  | fuel+1, s, cert =>
      match cert with
      | .tail k => lightReject (fun _ => true) true s (ceiling s) || run true k s
      | .wide => lightReject (fun _ => true) true s (ceiling s * 64) || wideReject true s (ceiling s * 64)
      | .composite => s.openPrimes.contains 49141
      | .exit => exits.any (nodesMatch s)
      | .next k children =>
          hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
            match children.lookup q with
            | some child => validate exits fuel (after s q) child
            | none => ordinaryFallback (after s q) k)
      | .jump w k catalog children =>
          mixedWindow s w k catalog (children.map Prod.fst) &&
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
    | next k cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply children_sound r ha ok.1 rfl
      intro q hq V v
      have step := ok.2 q hq
      cases found : cs.lookup q with
      | none =>
        rw [found] at step
        exact ordinaryFallback_sound v ha step
      | some c =>
        rw [found] at step
        exact ih step v
    | jump w k cat cs =>
      simp only [validate,Bool.and_eq_true,List.all_eq_true] at ok
      apply mixedWindow_sound r ha w k cat (cs.map Prod.fst) _ ok.1
      intro n hn V v
      obtain ⟨⟨t,c⟩,ht,rfl⟩ := List.mem_map.mp hn
      exact ih (ok.2 (t,c) ht) v

end OMA.ElevenQ53Window

/- The finite inputs and the kernel computations that check them are
independent at the declared cut points. The last group composes the cuts. -/

/- Decide prime-membership commitments while traversing only the initial
ordinary prime steps. Each terminal state may use an unconditional certified
subtree from the adaptive census. -/

namespace OMA.ElevenQ53Quarter
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow ElevenQ53Window

def Honors (rules : List (ℕ × Bool)) (S : Finset ℕ) : Prop :=
  ∀ t∈rules, (t.1 ∈ S ↔ t.2 = true)

def permits (q : ℕ) (rules : List (ℕ × Bool)) : Bool :=
  rules.all (fun t => if t.2 then decide (q ≤ t.1) else q != t.1)

def afterRules (q : ℕ) (rules : List (ℕ × Bool)) : List (ℕ × Bool) :=
  rules.filter (fun t => t.1 != q)

def missed (s : Node) (rules : List (ℕ × Bool)) : Bool :=
  rules.any (fun t => t.2 && decide (t.1 < s.first))

theorem permitted {S : Finset ℕ} {rules : List (ℕ × Bool)} {q : ℕ}
    (sat : Honors rules S) (mem : q ∈ S) (least : ∀ n∈S, q ≤ n) :
    permits q rules = true := by
  apply List.all_eq_true.mpr
  intro t ht
  cases val : t.2 with
  | false =>
    have neq : q ≠ t.1 := by
      intro eq
      have impossible := (sat t ht).mp (eq ▸ mem)
      simp [val] at impossible
    simp [neq]
  | true =>
    have h := least _ ((sat t ht).mpr val)
    simp [h]

theorem after_honors {S : Finset ℕ} {rules : List (ℕ × Bool)} (q : ℕ)
    (sat : Honors rules S) : Honors (afterRules q rules) (S.erase q) := by
  intro t ht
  obtain ⟨present,comp⟩ := List.mem_filter.mp ht
  have neq : t.1 ≠ q := bne_iff_ne.mp comp
  constructor
  · intro h
    exact (sat t present).mp (Finset.mem_of_mem_erase h)
  · intro yes
    exact Finset.mem_erase.mpr ⟨neq,(sat t present).mpr yes⟩

theorem missed_impossible {a s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (hit : missed s rules = true) : False := by
  obtain ⟨t,ht,yes⟩ := List.any_eq_true.mp hit
  have pair : t.2=true ∧ t.1 < s.first := by
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using yes
  exact (Nat.not_lt_of_ge (r.lower _ ((sat t ht).mpr pair.1))) pair.2

def route (ends : List Node) : ℕ → Node → List (ℕ × Bool) → Bool
  | 0, _, _ => false
  | k+1, s, rules =>
    if missed s rules then true else
    if ends.any (nodesMatch s) then true else
    if run true 1 s then true else
    hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
      !permits q rules || route ends k (after s q) (afterRules q rules))

theorem route_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (closed : ∀ n∈ends, ∀ U, ¬Realizes true a n U) (k : ℕ)
    {s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (ok : route ends k s rules = true) : False := by
  induction k generalizing s S rules with
  | zero => simp [route] at ok
  | succ k ih =>
    simp only [route] at ok
    split at ok
    next stale => exact missed_impossible r sat stale
    next _ =>
      split at ok
      next found =>
        obtain ⟨n,hn,same⟩ := List.any_eq_true.mp found
        exact closed n hn S (equal_of_match same ▸ r)
      next _ =>
        split at ok
        next fast => exact ElevenReplayCap.closed_of_replay ha 1 _ _ fast r
        next _ =>
          simp only [Bool.and_eq_true,List.all_eq_true] at ok
          obtain ⟨up,gap,lim⟩ : 2^s.twos < 2*s.denominator ∧
              2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 :=
            of_decide_eq_true ok.1
          obtain ⟨q,hq,mem,least,small⟩ := next_live r ha up gap lim
          have step := ok.2 q hq
          simp only [permitted sat mem least,Bool.not_true,Bool.false_or] at step
          exact ih (after_realizes r mem least small) (after_honors q sat) step

end OMA.ElevenQ53Quarter




/- Recover the actual ordered primes in an initial segment while closing
only branches that disagree with that segment. -/

namespace OMA.ElevenQ53Quarter
open ElevenCensusReplay ElevenReplaySound SixtyOneWindow ElevenQ53Window

def PrefixAt (bound : ℕ) : List ℕ → Finset ℕ → Prop
  | [], S => ∀ q ∈ S, bound < q
  | p :: ps, S => p ∈ S ∧ (∀ q ∈ S, p ≤ q) ∧ PrefixAt bound ps (S.erase p)

def tracePrefix (ends : List Node) (bound fuel : ℕ) :
    List ℕ → Node → List (ℕ × Bool) → Bool
  | [], s, _ => decide (bound < s.first)
  | p :: ps, s, rules =>
      route ends 1 s rules ||
      (hasWindow s && (choices true s (floor s) (ceiling s)).all (fun q =>
        !permits q rules ||
        (if q = p then tracePrefix ends bound fuel ps (after s q) (afterRules q rules)
         else route ends fuel (after s q) (afterRules q rules))))

theorem tracePrefix_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (closed : ∀ n∈ends, ∀ U, ¬Realizes true a n U) (bound fuel : ℕ)
    (xs : List ℕ) {s S rules} (r : Realizes true a s S) (sat : Honors rules S)
    (ok : tracePrefix ends bound fuel xs s rules = true) : PrefixAt bound xs S := by
  induction xs generalizing s S rules with
  | nil =>
    have beyond : bound < s.first := of_decide_eq_true ok
    exact fun q h => lt_of_lt_of_le beyond (r.lower q h)
  | cons p ps ih =>
    simp only [tracePrefix,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true] at ok
    obtain closedNow | ⟨win, checked⟩ := ok
    · exact (route_sound ha ends closed 1 r sat closedNow).elim
    obtain ⟨up,gap,lim⟩ : 2^s.twos < 2*s.denominator ∧
        2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 :=
      of_decide_eq_true win
    obtain ⟨q,hq,mem,least,small⟩ := next_live r ha up gap lim
    have step := checked q hq
    simp only [permitted sat mem least,Bool.not_true,Bool.false_or] at step
    have child := after_realizes r mem least small
    have more := after_honors q sat
    by_cases eq : q = p
    · subst p
      exact ⟨mem,least,ih child more (by simpa using step)⟩
    · exact (route_sound ha ends closed fuel child more (by simpa [eq] using step)).elim

theorem prefix_membership {bound q : ℕ} (xs : List ℕ) {S : Finset ℕ}
    (h : PrefixAt bound xs S) (small : q ≤ bound) : q ∈ S ↔ q ∈ xs := by
  induction xs generalizing S with
  | nil =>
    exact ⟨fun hp => (Nat.not_lt_of_ge small (h q hp)).elim, fun hp => (List.not_mem_nil hp).elim⟩
  | cons p ps ih =>
    obtain ⟨hp, _, rest⟩ := h
    by_cases same : q = p
    · subst q
      simp [hp]
    · simpa [same] using ih rest

end OMA.ElevenQ53Quarter


namespace OMA.ElevenQ53Window
open ElevenCensusReplay ElevenReplaySound
def Dead (s : Node) : Prop := ∀ {a : ℕ}, 262≤a → ∀ U, ¬Realizes true a s U

def Known (ss : List Node) : Prop := ∀ s∈ss, Dead s

theorem knownNil : Known [] := fun _ h => (List.not_mem_nil h).elim

theorem prepend {s : Node} {ss : List Node} (first : Dead s) (rest : Known ss) :
    Known (s::ss) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|mem
  · exact first
  · exact rest n mem

theorem closePlan {s : Node} {ss : List Node} (k : ℕ) (p : Plan) (previous : Known ss)
    (ok : validate ss k s p=true) : Dead s := by
  intro a ha U real
  exact validate_sound ha ss (fun n hn => previous n hn ha) k ok real



end OMA.ElevenQ53Window

namespace OMA.ElevenQ53Positive
open ElevenQ53Quarter ElevenQ53Window ElevenCensusReplay ElevenReplaySound
def sz10000 : Node := ⟨[73,191,421,6121,15607,4194271],[],604463030340435241534627,80,4194272⟩
def pz10000 : Plan := .next 5 [(9114487,.tail 5),(12535807,.next 4 [(23480011,.tail 2),(33554167,.tail 4),(38273023,.tail 3),(47694991,.tail 2),(55181311,.tail 2)]),(33554167,.tail 3),(38273023,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10000 : validate [] 3 sz10000 pz10000=true := by decide +kernel
def sz10001 : Node := ⟨[73,191,421,6121,15607,131071],[],18889474201774560476227,75,131072⟩
def pz10001 : Plan := .next 7 [(3448831,.tail 7),(3933823,.tail 3),(4194271,.exit),(9114487,.tail 2),(12535807,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10001 : validate [sz10000] 2 sz10001 pz10001=true := by decide +kernel
def sz10002 : Node := ⟨[73,191,421,6121,499423],[],4611713988114439093,63,499424⟩
def pz10002 : Plan := .next 3 [(524287,.next 5 [(783487,.tail 5),(862207,.tail 5),(892351,.tail 2)]),(783487,.tail 3),(862207,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10002 : validate [] 3 sz10002 pz10002=true := by decide +kernel
def sz10003 : Node := ⟨[73,191,421,6121,15607],[],144116350693704637,58,15608⟩
def pz10003 : Plan := .next 6 [(131071,.exit),(149503,.tail 4),(223087,.tail 6),(245863,.tail 6),(499423,.exit),(524287,.tail 6),(783487,.tail 3),(862207,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10003 : validate [sz10001,sz10002] 2 sz10003 pz10003=true := by decide +kernel
def sz10004 : Node := ⟨[73,191,421,1951,6121],[],18015698097226741,55,6122⟩
def pz10004 : Plan := .next 5 [(15607,.exit),(53887,.tail 5)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10004 : validate [sz10003] 2 sz10004 pz10004=true := by decide +kernel
def sz10005 : Node := ⟨[61,73,191,421,6121],[],563279130666751,50,6122⟩
def pz10005 : Plan := .tail 8
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10005 : validate [] 1 sz10005 pz10005=true := by decide +kernel
def sz10006 : Node := ⟨[73,191,211,487,6121],[],2253840334485547,52,6122⟩
def pz10006 : Plan := .tail 4
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10006 : validate [] 1 sz10006 pz10006=true := by decide +kernel
theorem xz10000 : Dead sz10000 := closePlan 3 pz10000 knownNil cz10000
theorem xz10001 : Dead sz10001 := closePlan 2 pz10001 (prepend xz10000 knownNil) cz10001
theorem xz10002 : Dead sz10002 := closePlan 3 pz10002 knownNil cz10002
theorem xz10003 : Dead sz10003 := closePlan 2 pz10003 (prepend xz10001 (prepend xz10002 knownNil)) cz10003
theorem xz10004 : Dead sz10004 := closePlan 2 pz10004 (prepend xz10003 knownNil) cz10004
theorem xz10005 : Dead sz10005 := closePlan 1 pz10005 knownNil cz10005
theorem xz10006 : Dead sz10006 := closePlan 1 pz10006 knownNil cz10006

theorem alternatives : Known [sz10004,sz10005,sz10006] := prepend xz10004 (prepend xz10005 (prepend xz10006 knownNil))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem trace_eight : tracePrefix [sz10004,sz10005,sz10006] 6121 48 [61,73,127,211,383,1531,3061,6121]
    ⟨[37,31,53],[1,1],140609583,28,54⟩ [(6121,true)] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem no_single : route [] 48 ⟨[37,31,53],[2],140609583,28,54⟩ [(6121,true)] = true := by decide +kernel

theorem first_eight_if_6121
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (supplier : 6121 ∈ R) : PrefixAt 6121 [61,73,127,211,383,1531,3061,6121] R := by
  have sat : Honors [(6121,true)] R := by
    intro t h
    have eq : t = (6121,true) := by simpa only [List.mem_singleton] using h
    subst t
    simp [supplier]
  obtain single | pair := q53_realizes ha prime bal unused budget
  · exact (route_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 48 single sat no_single).elim
  · exact tracePrefix_sound ha [sz10004,sz10005,sz10006] (fun n hn U => alternatives n hn ha U) 6121 48 [61,73,127,211,383,1531,3061,6121] pair sat trace_eight

theorem support_through_6121
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (supplier : 6121 ∈ R) :
    R.filter (fun q => q ≤ 6121) = ([61,73,127,211,383,1531,3061,6121] : List ℕ).toFinset := by
  let xs : List ℕ := [61,73,127,211,383,1531,3061,6121]
  have segment : PrefixAt 6121 xs R := first_eight_if_6121 ha prime bal unused budget supplier
  have every : xs.all (fun p => decide (p ≤ 6121)) = true := by rfl
  change R.filter (fun q => q ≤ 6121) = xs.toFinset
  ext q
  simp only [Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨mem,small⟩
    exact (prefix_membership xs segment small).mp mem
  · intro mem
    have small : q ≤ 6121 := of_decide_eq_true (List.all_eq_true.mp every q mem)
    exact ⟨(prefix_membership xs segment small).mpr mem,small⟩

end OMA.ElevenQ53Positive

namespace OMA.ElevenQ53Chain
open Finset

theorem successor_mem {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    {q r : ℕ} (hq : Nat.Prime q) (odd : q ≠ 2)
    (new : ¬ q ∣ 3^5*257*37*31*53) (mem : r ∈ R) (edge : q ∣ r+1) : q ∈ R := by
  have all : q ∣ ∏ p ∈ R, (p+1) :=
    dvd_trans edge (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) mem)
  have rhs : q ∣ 2^(a+1)*(3^5*257*37*31*53)*(∏ p ∈ R, p) :=
    bal ▸ (dvd_mul_of_dvd_right all _)
  rcases hq.dvd_mul.mp rhs with early | factor
  · rcases hq.dvd_mul.mp early with pow | fixed
    · have small : q ∣ 2 := hq.dvd_of_dvd_pow pow
      exact ((Nat.dvd_prime Nat.prime_two).mp small).elim
        (fun one => (hq.ne_one one).elim) (fun two => (odd two).elim)
    · exact (new fixed).elim
  · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp factor
    rcases (Nat.dvd_prime (prime p hp)).mp dv with one | eq
    · exact (hq.ne_one one).elim
    · exact eq ▸ hp

set_option maxRecDepth 50000 in
theorem both_chains {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r)) :
    (6121 ∈ R → 3061 ∈ R ∧ 1531 ∈ R ∧ 383 ∈ R) ∧
    (1531 ∈ R → 383 ∈ R) ∧ (16381 ∈ R → 8191 ∈ R) := by
  have e1 (h : 6121 ∈ R) : 3061 ∈ R := successor_mem (q := 3061) (r := 6121) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e2 (h : 3061 ∈ R) : 1531 ∈ R := successor_mem (q := 1531) (r := 3061) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e3 (h : 1531 ∈ R) : 383 ∈ R := successor_mem (q := 383) (r := 1531) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  have e4 (h : 16381 ∈ R) : 8191 ∈ R := successor_mem (q := 8191) (r := 16381) prime bal (by norm_num1)
      (by decide) (by norm_num1) h (by norm_num1)
  exact ⟨fun h => ⟨e1 h,e2 (e1 h),e3 (e2 (e1 h))⟩,e3,e4⟩

theorem sum_one_indicator {T : Finset ℕ} {f : ℕ → ℕ} (one : ∑ p ∈ T, f p = 1) :
    ∃ q ∈ T, f q = 1 ∧ ∀ r ∈ T, r ≠ q → f r = 0 := by
  have nonzero : ∃ q ∈ T, f q ≠ 0 := by
    by_contra! neg
    have zero : ∑ p ∈ T, f p = 0 := Finset.sum_eq_zero (fun p hp => neg p hp)
    omega
  obtain ⟨q,hq,nz⟩ := nonzero
  have total := Finset.sum_erase_add T f hq
  have head : f q = 1 := by omega
  have rem : ∑ p ∈ T.erase q, f p = 0 := by omega
  refine ⟨q,hq,head,?_⟩
  intro r hr ne
  have le : f r ≤ ∑ p ∈ T.erase q, f p :=
    Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) (Finset.mem_erase.mpr ⟨ne,hr⟩)
  omega

theorem unique_other_supplier {a : ℕ} {R : Finset ℕ}
    (prime : ∀ r ∈ R, Nat.Prime r)
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (supplier : 6121 ∈ R ∨ 1531 ∈ R) :
    383 ∈ R ∧ ∃ q ∈ R, q ≠ 383 ∧ (q+1).factorization 3 = 1 ∧
      ∀ r ∈ R, r ≠ 383 → r ≠ q → (r+1).factorization 3 = 0 := by
  let f (r : ℕ) := (r+1).factorization 3
  obtain ⟨big,mid,_⟩ := both_chains prime bal
  have c383 : 383 ∈ R := supplier.elim (fun h => (big h).2.2) mid
  have v53 : (53+1 : ℕ).factorization 3 = 3 := by decide +kernel
  have v383 : f 383 = 1 := by decide +kernel
  have total := Finset.sum_erase_add R f c383
  change (∑ r ∈ R, f r) + (53+1 : ℕ).factorization 3 = 5 at budget
  have one : ∑ r ∈ R.erase 383, f r = 1 := by omega
  obtain ⟨q,hq,hit,rest⟩ := sum_one_indicator one
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  exact ⟨c383,q,mem,ne,hit,fun r hr nr => rest r (Finset.mem_erase.mpr ⟨nr,hr⟩)⟩

end OMA.ElevenQ53Chain

namespace OMA.ElevenQ53PositiveCharge
open ElevenQ53Quarter ElevenQ53Window ElevenCensusReplay ElevenReplaySound SixtyOneWindow

def skip (s : Node) (xs : List ℕ) : Node := xs.foldl after s

def remove (S : Finset ℕ) (xs : List ℕ) : Finset ℕ := xs.foldl Finset.erase S

theorem realizes_after_prefix {a b : ℕ} (xs : List ℕ) {s S}
    (r : Realizes true a s S) (h : PrefixAt b xs S)
    (limit : ∀ p ∈ xs, p+1 < 2^128) : Realizes true a (skip s xs) (remove S xs) := by
  induction xs generalizing s S with
  | nil => exact r
  | cons p ps ih =>
    obtain ⟨mem,least,tail⟩ := h
    exact ih (after_realizes r mem least (limit p (by simp))) tail
      (fun q hq => limit q (List.mem_cons_of_mem _ hq))

theorem retained {q : ℕ} (xs : List ℕ) {S : Finset ℕ}
    (mem : q ∈ S) (out : q ∉ xs) : q ∈ remove S xs := by
  induction xs generalizing S with
  | nil => exact mem
  | cons p ps ih =>
    have ne : q ≠ p := fun same => out (by simp [same])
    exact ih (Finset.mem_erase.mpr ⟨ne,mem⟩) (fun h => out (List.mem_cons_of_mem _ h))

theorem remove_subset (xs : List ℕ) (S : Finset ℕ) : remove S xs ⊆ S := by
  induction xs generalizing S with
  | nil => exact fun _ h => h
  | cons p qs ih => exact fun _ h => Finset.mem_of_mem_erase (ih (S.erase p) h)

def belowExcept (ends : List Node) (bound forbidden : ℕ) : ℕ → Node → Bool
  | 0, _ => false
  | k+1, s =>
      if bound < s.first then true else
      if route ends 1 s [] then true else
      hasWindow s && (choices true s (floor s) (ceiling s)).all (fun p =>
        if bound < p then true else if p = forbidden then true else
        if 3 ∣ p+1 then route ends 48 (after s p) [] else belowExcept ends bound forbidden k (after s p))

theorem belowExcept_sound {a : ℕ} (ha : 262 ≤ a) (ends : List Node)
    (closed : ∀ n∈ends, ∀ U, ¬Realizes true a n U) (bound forbidden fuel : ℕ) {s S}
    (r : Realizes true a s S) (absent : forbidden ∉ S) (ok : belowExcept ends bound forbidden fuel s = true)
    {q : ℕ} (mem : q ∈ S) (source : 3 ∣ q+1) : bound < q := by
  have sat {U : Finset ℕ} : Honors [] U := fun _ h => (List.not_mem_nil h).elim
  induction fuel generalizing s S with
  | zero => simp [belowExcept] at ok
  | succ k ih =>
    simp only [belowExcept] at ok
    split at ok
    next past => exact lt_of_lt_of_le past (r.lower q mem)
    next _ =>
      split at ok
      next fast => exact (route_sound ha ends closed 1 r sat fast).elim
      next _ =>
        simp only [Bool.and_eq_true,List.all_eq_true] at ok
        obtain ⟨up,gap,lim⟩ : 2^s.twos < 2*s.denominator ∧
            2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128 :=
          of_decide_eq_true ok.1
        obtain ⟨p,hp,pmem,least,small⟩ := next_live r ha up gap lim
        have step := ok.2 p hp
        have child := after_realizes r pmem least small
        by_cases high : bound < p
        · exact lt_of_lt_of_le high (least q mem)
        · simp only [if_neg high] at step
          by_cases forbidden_at_p : p = forbidden
          · exact (absent (forbidden_at_p ▸ pmem)).elim
          · simp only [if_neg forbidden_at_p] at step
            by_cases hit : 3 ∣ p+1
            · exact (route_sound ha ends closed 48 child sat (by simpa only [if_pos hit] using step)).elim
            · have ne : q ≠ p := fun eq => hit (eq ▸ source)
              exact ih child (fun h => absent (Finset.mem_of_mem_erase h)) (by simpa only [if_neg hit] using step) (Finset.mem_erase.mpr ⟨ne,mem⟩)

def sz10000 : Node := ⟨[211,8191,12241,15493,28031],[],2361258393866636347471,72,28032⟩
def pz10000 : Plan := .next 7 [(97927,.tail 7),(131071,.tail 5)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10000 : validate [] 2 sz10000 pz10000=true := by decide +kernel
def sz10001 : Node := ⟨[127,211,12241,16381,26717],[],36894726756825899653,66,26718⟩
def pz10001 : Plan := .jump 33554166 1 [53593,97927,106867,131071,391711,524287,783421,1048573,1566847,1728511,3109213,4194271,6267367,16777183,22549147,33292033,33548287] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10001 : validate [] 1 sz10001 pz10001=true := by decide +kernel
def sz10002 : Node := ⟨[16381,28031,53593,499711,783421,1048573,4194271],[],10889036919171134841976582601832964192003,134,7995391⟩
def pz10002 : Plan := .tail 8
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10002 : validate [] 1 sz10002 pz10002=true := by decide +kernel
def sz10003 : Node := ⟨[127,16381,28031,31231,524287,1566847,1728511],[],664614119815044246244256358568234621,120,7995391⟩
def pz10003 : Plan := .tail 7
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10003 : validate [] 1 sz10003 pz10003=true := by decide +kernel
def sz10004 : Node := ⟨[127,211,16381,31231,524287,1566847,1793983],[],5192297920683789841123947090144953,113,7995391⟩
def pz10004 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10004 : validate [] 1 sz10004 pz10004=true := by decide +kernel
def sz10005 : Node := ⟨[127,12241,16381,31231,524287,1728511,1793983],[],332307086759753800445657430464935859,119,7995391⟩
def pz10005 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10005 : validate [] 1 sz10005 pz10005=true := by decide +kernel
def sz10006 : Node := ⟨[127,16381,28031,31231,391711,1728511],[],316912705873015864182134332579,99,7995391⟩
def pz10006 : Plan := .tail 4
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10006 : validate [] 1 sz10006 pz10006=true := by decide +kernel
def sz10007 : Node := ⟨[211,16381,28031,31231,1048573,3109213],[],2535301517125804200907801518943,102,7995391⟩
def pz10007 : Plan := .tail 4
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10007 : validate [] 1 sz10007 pz10007=true := by decide +kernel
def sz10008 : Node := ⟨[16381,28031,53593,131071,499711,1048573,6267367],[],2722259444480506357195406777704387613881,132,7995391⟩
def pz10008 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10008 : validate [] 1 sz10008 pz10008=true := by decide +kernel
def sz10009 : Node := ⟨[16381,53593,499711,524287,1793983,4194271,6267367],[],2787594111134710809691821773187432621445427,142,7995391⟩
def pz10009 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10009 : validate [] 1 sz10009 pz10009=true := by decide +kernel
def sz10010 : Node := ⟨[127,211,16381,31231,391711,1793983],[],2475880566908000842625244647,92,7995391⟩
def pz10010 : Plan := .tail 4
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10010 : validate [] 1 sz10010 pz10010=true := by decide +kernel
def sz10011 : Node := ⟨[61,127,211,12241,16381,28031],[],2361266655274012590619,72,28032⟩
def pz10011 : Plan := .jump 7995390 1 [31231,53593,97927,102967,131071,391711,499711,524287,783421,1048573,1566847,1728511,1793983,3109213,3810181,4194271,6267367] [(⟨[127,16381,28031,31231,391711,1728511],[],316912705873015864182134332579,99,7995391⟩,.exit),(⟨[127,211,16381,31231,391711,1793983],[],2475880566908000842625244647,92,7995391⟩,.exit),(⟨[211,16381,28031,31231,1048573,3109213],[],2535301517125804200907801518943,102,7995391⟩,.exit),(⟨[127,16381,28031,31231,524287,1566847,1728511],[],664614119815044246244256358568234621,120,7995391⟩,.exit),(⟨[127,211,16381,31231,524287,1566847,1793983],[],5192297920683789841123947090144953,113,7995391⟩,.exit),(⟨[127,12241,16381,31231,524287,1728511,1793983],[],332307086759753800445657430464935859,119,7995391⟩,.exit),(⟨[16381,28031,53593,499711,783421,1048573,4194271],[],10889036919171134841976582601832964192003,134,7995391⟩,.exit),(⟨[16381,28031,53593,131071,499711,1048573,6267367],[],2722259444480506357195406777704387613881,132,7995391⟩,.exit),(⟨[16381,53593,499711,524287,1793983,4194271,6267367],[],2787594111134710809691821773187432621445427,142,7995391⟩,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10011 : validate [sz10002,sz10003,sz10004,sz10005,sz10006,sz10007,sz10008,sz10009,sz10010] 2 sz10011 pz10011=true := by decide +kernel
def sz10012 : Node := ⟨[127,8191,24481,25741,28031],[],4722445233882749532499,73,28032⟩
def pz10012 : Plan := .jump 67108350 1 [131071,262111,524221,524287,1048447,1048573,1793983,2096893,4194271,12534271,14239747,14351863,16777183,28703743,33292033,33554167,56958991] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10012 : validate [] 1 sz10012 pz10012=true := by decide +kernel
def sz10013 : Node := ⟨[127,211,8191,24481,26717],[],36895471938237991303,66,26718⟩
def pz10013 : Plan := .tail 7
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10013 : validate [] 1 sz10013 pz10013=true := by decide +kernel
def sz10014 : Node := ⟨[61,127,211,8191,24481,28031],[],2361314346968061428569,72,28032⟩
def pz10014 : Plan := .jump 12561972 1 [31231,53593,102967,131071,262111,499711,524221,524287,1048447,1048573,1728511,1793983,2096893,3810181,4194271,7995391,12534271] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10014 : validate [] 1 sz10014 pz10014=true := by decide +kernel
def sz10015 : Node := ⟨[127,8191,12241,25741,28031],[],2361319068173634125539,72,28032⟩
def pz10015 : Plan := .jump 524220 1 [51481,97927,131071,262111,391711] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10015 : validate [] 1 sz10015 pz10015=true := by decide +kernel
def sz10016 : Node := ⟨[127,211,8191,12241,26717],[],18448489522322260183,65,26718⟩
def pz10016 : Plan := .jump 391710 1 [53593,97927,106867,131071,262111] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10016 : validate [] 1 sz10016 pz10016=true := by decide +kernel
def sz10017 : Node := ⟨[61,127,211,8191,12241,28031],[],1180705400973654668809,71,28032⟩
def pz10017 : Plan := .jump 262110 1 [31231,53593,97927,102967,131071] []
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem cz10017 : validate [] 1 sz10017 pz10017=true := by decide +kernel
theorem xz10000 : Dead sz10000 := closePlan 2 pz10000 knownNil cz10000
theorem xz10001 : Dead sz10001 := closePlan 1 pz10001 knownNil cz10001
theorem xz10002 : Dead sz10002 := closePlan 1 pz10002 knownNil cz10002
theorem xz10003 : Dead sz10003 := closePlan 1 pz10003 knownNil cz10003
theorem xz10004 : Dead sz10004 := closePlan 1 pz10004 knownNil cz10004
theorem xz10005 : Dead sz10005 := closePlan 1 pz10005 knownNil cz10005
theorem xz10006 : Dead sz10006 := closePlan 1 pz10006 knownNil cz10006
theorem xz10007 : Dead sz10007 := closePlan 1 pz10007 knownNil cz10007
theorem xz10008 : Dead sz10008 := closePlan 1 pz10008 knownNil cz10008
theorem xz10009 : Dead sz10009 := closePlan 1 pz10009 knownNil cz10009
theorem xz10010 : Dead sz10010 := closePlan 1 pz10010 knownNil cz10010
theorem xz10011 : Dead sz10011 := closePlan 2 pz10011 (prepend xz10002 (prepend xz10003 (prepend xz10004 (prepend xz10005 (prepend xz10006 (prepend xz10007 (prepend xz10008 (prepend xz10009 (prepend xz10010 knownNil))))))))) cz10011
theorem xz10012 : Dead sz10012 := closePlan 1 pz10012 knownNil cz10012
theorem xz10013 : Dead sz10013 := closePlan 1 pz10013 knownNil cz10013
theorem xz10014 : Dead sz10014 := closePlan 1 pz10014 knownNil cz10014
theorem xz10015 : Dead sz10015 := closePlan 1 pz10015 knownNil cz10015
theorem xz10016 : Dead sz10016 := closePlan 1 pz10016 knownNil cz10016
theorem xz10017 : Dead sz10017 := closePlan 1 pz10017 knownNil cz10017

theorem all_small_alternatives : Known [sz10000,sz10001,sz10011,sz10012,sz10013,sz10014,sz10015,sz10016,sz10017] := (prepend xz10000 (prepend xz10001 (prepend xz10011 (prepend xz10012 (prepend xz10013 (prepend xz10014 (prepend xz10015 (prepend xz10016 (prepend xz10017 knownNil)))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem small_source_test : belowExcept [sz10000,sz10001,sz10011,sz10012,sz10013,sz10014,sz10015,sz10016,sz10017] 48766 6143 24 ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩ = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem after_eight : skip ⟨[37,31,53],[1,1],140609583,28,54⟩ [61,73,127,211,383,1531,3061,6121] = ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩ := equal_of_match (by decide +kernel)

theorem sole_small_source
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) :
    383 ∈ R ∧ ∃ q ∈ R, (q = 6143 ∨ 48767 ≤ q) ∧ (q+1).factorization 3 = 1 ∧
      ∀ r ∈ R, r ≠ 383 → r ≠ q → (r+1).factorization 3 = 0 := by
  obtain ⟨h383,q,mem,ne,vone,others⟩ :=
    ElevenQ53Chain.unique_other_supplier (fun p hp => (prime p hp).2.1) bal budget (Or.inl first)
  refine ⟨h383,q,mem,?_,vone,others⟩
  by_cases exceptional : q = 6143
  · exact Or.inl exceptional
  · right
    have absent : 6143 ∉ R := by
      intro present
      have zero := others 6143 present (by decide) (Ne.symm exceptional)
      have one : (6143+1 : ℕ).factorization 3 = 1 := by decide +kernel
      omega
    let xs : List ℕ := [61,73,127,211,383,1531,3061,6121]
    have dv : 3 ∣ q+1 := by
      by_contra no
      have zero := Nat.factorization_eq_zero_of_not_dvd no
      omega
    have clean : xs.all (fun p => decide (p = 383 ∨ ¬3 ∣ p+1)) = true := by rfl
    have outside : q ∉ xs := fun h =>
      ((of_decide_eq_true (List.all_eq_true.mp clean q h))).elim ne (fun b => b dv)
    have limit : xs.all (fun p => decide (p+1 < 2^128)) = true := by rfl
    have segment : PrefixAt 6121 xs R :=
      ElevenQ53Positive.first_eight_if_6121 ha prime bal unused budget first
    have sat : Honors [(6121,true)] R := by
      intro t h
      have eq : t = (6121,true) := by simpa only [List.mem_singleton] using h
      subst t
      simp [first]
    obtain one | two := q53_realizes ha prime bal unused budget
    · exact (route_sound ha [] (fun _ h => (List.not_mem_nil h).elim)
        48 one sat ElevenQ53Positive.no_single).elim
    · have left := realizes_after_prefix xs two segment
        (fun p hp => of_decide_eq_true (List.all_eq_true.mp limit p hp))
      change Realizes true a (skip ⟨[37,31,53],[1,1],140609583,28,54⟩ [61,73,127,211,383,1531,3061,6121]) (remove R xs) at left
      rw [after_eight] at left
      exact belowExcept_sound ha [sz10000,sz10001,sz10011,sz10012,sz10013,sz10014,sz10015,sz10016,sz10017] (fun n hn U => all_small_alternatives n hn ha U)
        48766 6143 24 left (fun h => absent (remove_subset xs R h)) small_source_test
        (retained xs mem outside) dv

end OMA.ElevenQ53PositiveCharge

namespace OMA.ElevenQ53Supplier6143
open Finset ElevenQ53Quarter ElevenQ53Window ElevenCensusReplay ElevenReplaySound
open ElevenQ53PositiveCharge

def sv10000 : Node := ⟨[131071,1048447,1572607,38273023,210870271,2147477503,2147483647,3209166847,4261412863],[],28269553052138295216592901810231906913821117397119366439950289721897092479,245,4261412864⟩
def pv10000 : Plan := .tail 6
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10000 : PLift (validate [] 1 sv10000 pv10000=true) := ⟨by decide +kernel⟩
def sv10001 : Node := ⟨[127,131071,1048447,1572607,38273023,210870271,2147477503,2147483647,6418333693],[],1684996667764642239058300449856255551001260782095986033161407058429,221,6418333694⟩
def pv10001 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10001 : PLift (validate [] 1 sv10001 pv10001=true) := ⟨by decide +kernel⟩
def sv10002 : Node := ⟨[127,131071,1048447,1572607,38273023,210870271,2147477503,2147483647,3209166847],[],842498334013585459181850348185672188894240428689990448802399176191,220,3209166848⟩
def pv10002 : Plan := .next 4 [(4260888607,.tail 4),(4261412863,.exit),(6391074847,.tail 4),(6418333693,.exit),(6747848671,.tail 4),(8522760703,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10002 : PLift (validate [sv10000,sv10001] 2 sv10002 pv10002=true) := ⟨by decide +kernel⟩
def sv10003 : Node := ⟨[127,6121,131071,1048447,1572607,38273023,210870271,2147477503,2147483647],[],1606938046028354908918858708764574080813332565257998110286313,201,2147483648⟩
def pv10003 : Plan := .next 4 [(3209166847,.exit),(4260888607,.tail 2),(4261412863,.tail 4),(6391074847,.tail 2),(6747848671,.tail 3),(8522760703,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10003 : PLift (validate [sv10002] 2 sv10003 pv10003=true) := ⟨by decide +kernel⟩
def sv10004 : Node := ⟨[127,6121,131071,1048447,1572607,38273023,210870271,2147477503],[],748288839485796051288328487450677234802399668870679,170,2147477504⟩
def pv10004 : Plan := .next 2 [(2147483647,.exit),(3209166847,.next 4 [(4260888607,.tail 3),(4261412863,.tail 4),(6391074847,.tail 3),(6418333693,.tail 4),(6747848671,.tail 2)]),(4261412863,.tail 2),(6747848671,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10004 : PLift (validate [sv10003] 3 sv10004 pv10004=true) := ⟨by decide +kernel⟩
def sv10005 : Node := ⟨[127,6121,131071,1048447,1048573,1572607,38273023,210870271,2147483647],[],784637718152659125626134409299744705004566731403041316283,190,2147483648⟩
def pv10005 : Plan := .next 2 [(3209166847,.next 4 [(4260888607,.tail 3),(4261412863,.tail 4),(6391074847,.tail 3),(6418333693,.tail 4),(6747848671,.tail 2)]),(4261412863,.tail 2),(6747848671,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10005 : PLift (validate [] 3 sv10005 pv10005=true) := ⟨by decide +kernel⟩
def sv10006 : Node := ⟨[127,6121,131071,1048447,1048573,1572607,38273023,210870271],[],365375410075315523753617859004699887712144581189,159,210870272⟩
def pv10006 : Plan := .next 4 [(2147477503,.exit),(2147483647,.exit),(3209166847,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10006 : PLift (validate [sv10004,sv10005] 2 sv10006 pv10006=true) := ⟨by decide +kernel⟩
def sv10007 : Node := ⟨[127,6121,25741,131071,1048447,1048573,1572607,38273023],[],44601490699220929520889539278108955480017919,146,38273024⟩
def pv10007 : Plan := .next 3 [(210870271,.exit),(398011903,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10007 : PLift (validate [sv10006] 2 sv10007 pv10007=true) := ⟨by decide +kernel⟩
def sv10008 : Node := ⟨[73,127,6121,25741,1048447,1048573,1572607,67108351],[],43556143749953563583810648808773939324489,136,67108352⟩
def pv10008 : Plan := .next 4 [(210870271,.next 6 [(229600621,.tail 6),(303792127,.tail 2),(398011903,.tail 3),(536866807,.tail 2)]),(229600621,.tail 4),(398011903,.tail 3),(536866807,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10008 : PLift (validate [] 3 sv10008 pv10008=true) := ⟨by decide +kernel⟩
def sv10009 : Node := ⟨[73,6121,25741,1048447,1048573,1572607,33292033],[],170141183948009171829141057647842062281,128,33292034⟩
def pv10009 : Plan := .next 3 [(612366631,.next 6 [(2147483647,.tail 6),(3209166847,.tail 3)]),(2147477503,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10009 : PLift (validate [] 3 sv10009 pv10009=true) := ⟨by decide +kernel⟩
def sv10010 : Node := ⟨[73,127,6121,25741,131071,1048447,1048573,1572607],[],85070594529288367292673389486426346569,127,1572608⟩
def pv10010 : Plan := .next 3 [(33292033,.exit),(38273023,.exit),(67108351,.exit),(210870271,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10010 : PLift (validate [sv10007,sv10008,sv10009] 2 sv10010 pv10010=true) := ⟨by decide +kernel⟩
def sv10011 : Node := ⟨[73,25741,1048447,1048573,1554733,67108351,100646911,2147483647],[],11972621416481843889085391406245238624396135678195341,174,2147483648⟩
def pv10011 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10011 : PLift (validate [] 1 sv10011 pv10011=true) := ⟨by decide +kernel⟩
def sv10012 : Node := ⟨[73,25741,1048447,1048573,1554733,67108351,100646911],[],5575186303843292497530898034468356826745203,143,100646912⟩
def pv10012 : Plan := .next 4 [(2147477503,.tail 4),(2147483647,.exit),(8588877823,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10012 : PLift (validate [sv10011] 2 sv10012 pv10012=true) := ⟨by decide +kernel⟩
def sv10013 : Node := ⟨[73,6143,25741,1048447,1048573,67108351,199005823],[],43556143212668881501921864227610044199009,136,199005824⟩
def pv10013 : Plan := .next 5 [(210870271,.tail 5),(536866807,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10013 : PLift (validate [] 2 sv10013 pv10013=true) := ⟨by decide +kernel⟩
def sv10014 : Node := ⟨[73,6143,25741,1048447,1048573,1554733,67108351],[],340282370558887254993174173281275527539,129,67108352⟩
def pv10014 : Plan := .next 5 [(100646911,.exit),(199005823,.exit),(210870271,.tail 5),(536866807,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10014 : PLift (validate [sv10012,sv10013] 2 sv10014 pv10014=true) := ⟨by decide +kernel⟩
def sv10015 : Node := ⟨[73,6143,25741,131071,1048447,1048573,1554733],[],664614014901422796087037395184245619,120,1554734⟩
def pv10015 : Plan := .next 4 [(67108351,.exit),(100646911,.tail 4),(199005823,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10015 : PLift (validate [sv10014] 2 sv10015 pv10015=true) := ⟨by decide +kernel⟩
def sv10016 : Node := ⟨[73,25741,1048447,1048573,3120643,4194271,12535807],[],87112288558252643058662757939537243586301,137,12535808⟩
def pv10016 : Plan := .next 5 [(33554167,.tail 5),(38273023,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10016 : PLift (validate [] 2 sv10016 pv10016=true) := ⟨by decide +kernel⟩
def sv10017 : Node := ⟨[73,6121,25741,1048447,1048573,3120643,4194271],[],42535300540688320118686793865596963003,126,4194272⟩
def pv10017 : Plan := .next 2 [(12535807,.exit),(33554167,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10017 : PLift (validate [sv10016] 2 sv10017 pv10017=true) := ⟨by decide +kernel⟩
def sv10018 : Node := ⟨[73,6121,25741,131071,1048447,1048573,3120643],[],1329228458811688325879848192631725403,121,3120644⟩
def pv10018 : Plan := .next 1 [(4194271,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10018 : PLift (validate [sv10017] 2 sv10018 pv10018=true) := ⟨by decide +kernel⟩
def sv10019 : Node := ⟨[73,127,6121,6143,25741,131071,1048573,2096893],[],664614125427479045196943396961826139,120,2096894⟩
def pv10019 : Plan := .next 3 [(12535807,.next 4 [(25161727,.tail 4),(33292033,.tail 3),(38273023,.tail 3),(49930303,.tail 2)]),(25161727,.tail 3),(33292033,.tail 2),(38273023,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10019 : PLift (validate [] 3 sv10019 pv10019=true) := ⟨by decide +kernel⟩
def sv10020 : Node := ⟨[73,127,6121,6143,25741,131071,1048447,1048573],[],332307221189666865452648138800804681,119,1048574⟩
def pv10020 : Plan := .next 3 [(1554733,.exit),(1572607,.exit),(2096893,.exit),(3120643,.exit),(4194271,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10020 : PLift (validate [sv10010,sv10015,sv10018,sv10019] 2 sv10020 pv10020=true) := ⟨by decide +kernel⟩
def sv10021 : Node := ⟨[73,25741,1048447,1554733,1572607,16777183,33554167],[],696898298293996732658637789772124327616377,140,33554168⟩
def pv10021 : Plan := .next 5 [(199005823,.next 7 [(210870271,.tail 7),(229600621,.tail 4)]),(210870271,.tail 5),(229600621,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10021 : PLift (validate [] 3 sv10021 pv10021=true) := ⟨by decide +kernel⟩
def sv10022 : Node := ⟨[73,25741,1048447,1554733,1572607,4194271,16777183],[],87112289882918564775721518616311281866001,137,16777184⟩
def pv10022 : Plan := .next 3 [(33554167,.exit),(38273023,.tail 3),(199005823,.tail 3),(210870271,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10022 : PLift (validate [sv10021] 2 sv10022 pv10022=true) := ⟨by decide +kernel⟩
def sv10023 : Node := ⟨[73,25741,524287,1048447,1554733,1572607,4194271],[],2722259221100808495119157240568335759089,132,4194272⟩
def pv10023 : Plan := .next 2 [(16777183,.exit),(33554167,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10023 : PLift (validate [sv10022] 2 sv10023 pv10023=true) := ⟨by decide +kernel⟩
def sv10024 : Node := ⟨[73,25741,131071,524287,1048447,1554733,1572607],[],85070620941971577483611111127185710289,127,1572608⟩
def pv10024 : Plan := .next 1 [(4194271,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10024 : PLift (validate [sv10023] 2 sv10024 pv10024=true) := ⟨by decide +kernel⟩
def sv10025 : Node := ⟨[73,6143,25741,131071,524287,1048447,1554733],[],332307324364276262589332907493290961,119,1554734⟩
def pv10025 : Plan := .next 6 [(1572607,.exit),(2096893,.tail 6)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10025 : PLift (validate [sv10024] 2 sv10025 pv10025=true) := ⟨by decide +kernel⟩
def sv10026 : Node := ⟨[73,127,6121,6143,25741,131071,524287,1048447],[],166153769051717783966946063600204739,118,1048448⟩
def pv10026 : Plan := .next 7 [(1048573,.exit),(1554733,.exit),(1572607,.tail 7),(2096893,.tail 4),(3120643,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10026 : PLift (validate [sv10020,sv10025] 2 sv10026 pv10026=true) := ⟨by decide +kernel⟩
def sv10027 : Node := ⟨[73,127,25741,783487,1048447,16777183,33554167,100646911],[],2854495409269413497637960581564377426657884413,152,100646912⟩
def pv10027 : Plan := .next 4 [(210870271,.tail 4),(303792127,.tail 3),(1073733343,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10027 : PLift (validate [] 2 sv10027 pv10027=true) := ⟨by decide +kernel⟩
def sv10028 : Node := ⟨[73,127,6143,25741,783487,1048447,16777183,33554167],[],174224575050713748343354440878468396630269,138,33554168⟩
def pv10028 : Plan := .next 4 [(100646911,.exit),(210870271,.tail 4),(227807011,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10028 : PLift (validate [sv10027] 2 sv10028 pv10028=true) := ⟨by decide +kernel⟩
def sv10029 : Node := ⟨[73,127,6143,25741,783487,1048447,4194271,16777183],[],21778072530381463619044083976150399454197,135,16777184⟩
def pv10029 : Plan := .next 5 [(25161727,.tail 5),(33554167,.exit),(38273023,.tail 3),(49930303,.tail 2),(100646911,.tail 3),(210870271,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10029 : PLift (validate [sv10028] 2 sv10029 pv10029=true) := ⟨by decide +kernel⟩
def sv10030 : Node := ⟨[73,127,6143,25741,524287,783487,1048447,4194271],[],680564807139321685674988802089359368533,130,4194272⟩
def pv10030 : Plan := .next 5 [(16777183,.exit),(25161727,.tail 5),(33554167,.tail 3),(38273023,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10030 : PLift (validate [sv10029] 2 sv10030 pv10030=true) := ⟨by decide +kernel⟩
def sv10031 : Node := ⟨[73,127,6143,25741,131071,524287,783487,1048447],[],21267655293746644569010075238022154933,125,1048448⟩
def pv10031 : Plan := .next 6 [(3120643,.tail 6),(4194271,.exit),(16777183,.tail 3),(25161727,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10031 : PLift (validate [sv10030] 2 sv10031 pv10031=true) := ⟨by decide +kernel⟩
def sv10032 : Node := ⟨[73,127,6143,8191,25741,783487,1048573,4194271],[],10633825112770650955818552116825785471,124,4194272⟩
def pv10032 : Plan := .tail 6
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10032 : PLift (validate [] 1 sv10032 pv10032=true) := ⟨by decide +kernel⟩
def sv10033 : Node := ⟨[73,127,6143,8191,25741,131071,783487,1048573],[],332307114002877256007085246638682271,119,1048574⟩
def pv10033 : Plan := .next 6 [(3120643,.tail 6),(4194271,.exit),(25161727,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10033 : PLift (validate [sv10032] 2 sv10033 pv10033=true) := ⟨by decide +kernel⟩
def sv10034 : Node := ⟨[73,127,6143,8191,25741,131071,524287,783487],[],166153715458271868453781189010640949,118,783488⟩
def pv10034 : Plan := .next 3 [(1048447,.exit),(1048573,.exit),(1572607,.tail 3),(3120643,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10034 : PLift (validate [sv10031,sv10033] 2 sv10034 pv10034=true) := ⟨by decide +kernel⟩
def sv10035 : Node := ⟨[73,127,6121,6143,8191,25741,131071,524287],[],1298077558810908294337486975449667,111,524288⟩
def pv10035 : Plan := .next 6 [(783487,.exit),(1048447,.exit),(1048573,.tail 6),(1554733,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10035 : PLift (validate [sv10026,sv10034] 2 sv10035 pv10035=true) := ⟨by decide +kernel⟩
def sv10036 : Node := ⟨[127,6121,131071,262111,1572607,38273023,210870271],[],87112286078142291007340577705705426780809,137,210870272⟩
def pv10036 : Plan := .next 4 [(2147483647,.next 5 [(3209166847,.tail 5),(4261412863,.tail 2),(6747848671,.tail 2)]),(3209166847,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10036 : PLift (validate [] 3 sv10036 pv10036=true) := ⟨by decide +kernel⟩
def sv10037 : Node := ⟨[127,6121,25741,131071,262111,1572607,38273023],[],10633824034576503734943053261038220939,124,38273024⟩
def pv10037 : Plan := .next 1 [(210870271,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10037 : PLift (validate [sv10036] 2 sv10037 pv10037=true) := ⟨by decide +kernel⟩
def sv10038 : Node := ⟨[73,127,6121,25741,131071,262111,1572607],[],20282410263858299686723018666589,105,1572608⟩
def pv10038 : Plan := .next 7 [(33292033,.tail 4),(38273023,.exit),(67108351,.tail 7),(210870271,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10038 : PLift (validate [sv10037] 2 sv10038 pv10038=true) := ⟨by decide +kernel⟩
def sv10039 : Node := ⟨[73,6143,25741,131071,262111,1554733],[],158456329028002308001017514639,98,1554734⟩
def pv10039 : Plan := .next 3 [(67108351,.next 4 [(100646911,.tail 3),(199005823,.tail 4),(210870271,.tail 4)]),(100646911,.tail 3),(199005823,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10039 : PLift (validate [] 3 sv10039 pv10039=true) := ⟨by decide +kernel⟩
def sv10040 : Node := ⟨[73,127,6121,6143,25741,131071,262111],[],79228215473339197253693709661,97,262112⟩
def pv10040 : Plan := .next 5 [(1554733,.exit),(1572607,.exit),(3120643,.tail 5),(4194271,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10040 : PLift (validate [sv10038,sv10039] 2 sv10040 pv10040=true) := ⟨by decide +kernel⟩
def sv10041 : Node := ⟨[73,127,6121,6143,8191,25741,131071],[],2475891179470229653486519741,92,131072⟩
def pv10041 : Plan := .next 5 [(262111,.exit),(524287,.exit),(783487,.tail 5),(1048447,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10041 : PLift (validate [sv10035,sv10040] 2 sv10041 pv10041=true) := ⟨by decide +kernel⟩
def sv10042 : Node := ⟨[127,6121,6143,8191,25741,149503,524287],[],20282480934458216646602318882347,105,524288⟩
def pv10042 : Plan := .next 5 [(783487,.tail 5),(1048447,.tail 4),(1048573,.tail 3),(1554733,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10042 : PLift (validate [] 2 sv10042 pv10042=true) := ⟨by decide +kernel⟩
def sv10043 : Node := ⟨[127,6121,6143,8191,25741,149503],[],38685836067761009993767381,86,149504⟩
def pv10043 : Plan := .next 4 [(262111,.tail 4),(524287,.exit),(783487,.tail 3),(1048447,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10043 : PLift (validate [sv10042] 2 sv10043 pv10043=true) := ⟨by decide +kernel⟩
def sv10044 : Node := ⟨[73,127,6121,6143,8191,25741],[],18889694741554040584771,75,25742⟩
def pv10044 : Plan := .next 3 [(131071,.exit),(149503,.exit),(262111,.next 5 [(524221,.tail 5),(524287,.tail 4)]),(524287,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10044 : PLift (validate [sv10041,sv10043] 3 sv10044 pv10044=true) := ⟨by decide +kernel⟩
def sv10045 : Node := ⟨[31231,149503,1048573,4194271,12535807,100646911,532610821,1769996287],[],6277101743775129991937774864593999211123520118438882314257,193,1769996288⟩
def pv10045 : Plan := .tail 7
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10045 : PLift (validate [] 1 sv10045 pv10045=true) := ⟨by decide +kernel⟩
def sv10046 : Node := ⟨[211,31231,149503,1048573,4194271,12535807,100646911,532610821],[],748288839736166309991174855176028871266814552922621,170,532610822⟩
def pv10046 : Plan := .next 5 [(1769996287,.exit),(2147477503,.tail 5),(2147483647,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10046 : PLift (validate [sv10045] 2 sv10046 pv10046=true) := ⟨by decide +kernel⟩
def sv10047 : Node := ⟨[127,211,31231,149503,1048573,2096893,4194271,12535807,100646911],[],374144420570555589118519291557010716292929279739211,169,100646912⟩
def pv10047 : Plan := .next 4 [(532610821,.exit),(1769996287,.tail 4),(2030764543,.tail 3),(2147477503,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10047 : PLift (validate [sv10046] 2 sv10047 pv10047=true) := ⟨by decide +kernel⟩
def sv10048 : Node := ⟨[127,211,6143,31231,149503,1048573,2096893,4194271,12535807],[],22835963396481417933979752324785375978279796043,155,12535808⟩
def pv10048 : Plan := .next 2 [(100646911,.exit),(151895047,.tail 2),(252361063,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10048 : PLift (validate [sv10047] 2 sv10048 pv10048=true) := ⟨by decide +kernel⟩
def sv10049 : Node := ⟨[127,6121,149503,1048573,2096893,25161727,33554167,52717927],[],2923003289194244550046755251715462283258070361839,162,52717928⟩
def pv10049 : Plan := .next 6 [(398011903,.tail 4),(532610821,.tail 6),(1073733343,.tail 3),(2147477503,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10049 : PLift (validate [] 2 sv10049 pv10049=true) := ⟨by decide +kernel⟩
def sv10050 : Node := ⟨[127,211,6121,31231,149503,1048573,2096893,25161727,33554167],[],365375418080042682169002111922851255929303135237,159,33554168⟩
def pv10050 : Plan := .next 2 [(52717927,.exit),(252361063,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10050 : PLift (validate [sv10049] 2 sv10050 pv10050=true) := ⟨by decide +kernel⟩
def sv10051 : Node := ⟨[127,211,6121,31231,149503,1048573,2096893,4194271,25161727],[],45671928621145585303418876617523220292068469181,156,25161728⟩
def pv10051 : Plan := .next 2 [(33554167,.exit),(52717927,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10051 : PLift (validate [sv10050] 2 sv10051 pv10051=true) := ⟨by decide +kernel⟩
def sv10052 : Node := ⟨[127,211,6121,6143,31231,149503,1048573,2096893,4194271],[],11150373641670038408687216066744748572074429,144,4194272⟩
def pv10052 : Plan := .next 4 [(12535807,.exit),(25161727,.exit),(33554167,.tail 4),(49930303,.tail 2),(52717927,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10052 : PLift (validate [sv10048,sv10051] 2 sv10052 pv10052=true) := ⟨by decide +kernel⟩
def sv10053 : Node := ⟨[127,211,6121,6143,31231,131071,149503,1048573,2096893],[],348449259379599840893695733319163435097629,139,2096894⟩
def pv10053 : Plan := .next 4 [(3120643,.tail 2),(4194271,.exit),(12535807,.tail 4),(25161727,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10053 : PLift (validate [sv10052] 2 sv10053 pv10053=true) := ⟨by decide +kernel⟩
def sv10054 : Node := ⟨[127,6121,6143,31231,131071,149503,1048447,1048573,1728511],[],1427248021358322162220468642832136738839061691,151,1728512⟩
def pv10054 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10054 : PLift (validate [] 1 sv10054 pv10054=true) := ⟨by decide +kernel⟩
def sv10055 : Node := ⟨[127,211,6121,6143,31231,131071,149503,1048447,1048573],[],174224712776838548455010632641377955879391,138,1048574⟩
def pv10055 : Plan := .next 5 [(1554733,.tail 3),(1572607,.tail 5),(1728511,.exit),(2096893,.exit),(3120643,.tail 5),(4194271,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10055 : PLift (validate [sv10053,sv10054] 2 sv10055 pv10055=true) := ⟨by decide +kernel⟩
def sv10056 : Node := ⟨[6143,31231,131071,149503,524287,1048447,1554733,1728511],[],1427248464489700978793780253782744049232786771,151,1728512⟩
def pv10056 : Plan := .next 4 [(2096893,.next 6 [(16777183,.tail 2),(25161727,.tail 5),(55312351,.tail 6),(67108351,.tail 2)]),(4194271,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10056 : PLift (validate [] 3 sv10056 pv10056=true) := ⟨by decide +kernel⟩
def sv10057 : Node := ⟨[211,6143,31231,131071,149503,524287,1048447,1554733],[],174224766870055733822629785722022593080471,138,1554734⟩
def pv10057 : Plan := .next 7 [(1572607,.tail 7),(1728511,.exit),(2096893,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10057 : PLift (validate [sv10056] 2 sv10057 pv10057=true) := ⟨by decide +kernel⟩
def sv10058 : Node := ⟨[127,6121,31231,131071,149503,524287,1048447,1572607,1728511],[],182687804790215914457226538569092299679176505321,158,1728512⟩
def pv10058 : Plan := .next 4 [(2096893,.tail 4),(4194271,.tail 4),(12535807,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10058 : PLift (validate [] 2 sv10058 pv10058=true) := ⟨by decide +kernel⟩
def sv10059 : Node := ⟨[127,211,6121,31231,131071,149503,524287,1048447,1572607],[],22300770322396304073549314779066187737484021,145,1572608⟩
def pv10059 : Plan := .next 5 [(1728511,.exit),(2096893,.tail 5)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10059 : PLift (validate [sv10058] 2 sv10059 pv10059=true) := ⟨by decide +kernel⟩
def sv10060 : Node := ⟨[127,6121,6143,31231,131071,149503,524287,1048447,1728511],[],713624691245998753986687472731543225312605929,150,1728512⟩
def pv10060 : Plan := .next 3 [(2096893,.next 5 [(3120643,.tail 5),(4194271,.tail 4)]),(3120643,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10060 : PLift (validate [] 3 sv10060 pv10060=true) := ⟨by decide +kernel⟩
def sv10061 : Node := ⟨[127,211,6121,6143,31231,131071,149503,524287,1048447],[],87112439465473888850687705630080237002229,137,1048448⟩
def pv10061 : Plan := .next 3 [(1048573,.exit),(1554733,.exit),(1572607,.exit),(1728511,.exit),(2096893,.tail 3),(3120643,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10061 : PLift (validate [sv10055,sv10057,sv10059,sv10060] 2 sv10061 pv10061=true) := ⟨by decide +kernel⟩
def sv10062 : Node := ⟨[127,211,6143,31231,131071,149503,524287,783487,2096893],[],22300745404557223634199062234143836323755897,145,2096894⟩
def pv10062 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10062 : PLift (validate [] 1 sv10062 pv10062=true) := ⟨by decide +kernel⟩
def sv10063 : Node := ⟨[127,211,6143,31231,131071,149503,524287,783487,1048447],[],11150378019847368200287331877306759458938963,144,1048448⟩
def pv10063 : Plan := .next 5 [(2096893,.exit),(3120643,.tail 4),(4194271,.tail 5),(16777183,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10063 : PLift (validate [sv10062] 2 sv10063 pv10063=true) := ⟨by decide +kernel⟩
def sv10064 : Node := ⟨[127,211,6143,8191,31231,131071,149503,524287,783487],[],87112411367069382552054167170128453539539,137,783488⟩
def pv10064 : Plan := .next 5 [(1048447,.exit),(1048573,.tail 5),(1572607,.tail 4),(1728511,.tail 4),(3120643,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10064 : PLift (validate [sv10063] 2 sv10064 pv10064=true) := ⟨by decide +kernel⟩
def sv10065 : Node := ⟨[127,211,6121,6143,8191,31231,131071,149503,1048573],[],1361131866804029722432313785976331504223,131,1048574⟩
def pv10065 : Plan := .next 5 [(1554733,.tail 4),(1572607,.tail 5),(1728511,.tail 3),(3120643,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10065 : PLift (validate [] 2 sv10065 pv10065=true) := ⟨by decide +kernel⟩
def sv10066 : Node := ⟨[127,211,6121,6143,8191,31231,131071,149503,524287],[],680566582442123086408738826870587851637,130,524288⟩
def pv10066 : Plan := .next 4 [(783487,.exit),(1048447,.exit),(1048573,.exit),(1554733,.tail 4),(1572607,.tail 3),(1728511,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10066 : PLift (validate [sv10061,sv10064,sv10065] 2 sv10066 pv10066=true) := ⟨by decide +kernel⟩
def sv10067 : Node := ⟨[127,211,6121,6143,31231,131071,149503,262111],[],41538408450009389047313357475016171,116,262112⟩
def pv10067 : Plan := .next 5 [(1554733,.tail 3),(1572607,.tail 5),(1728511,.tail 5),(3120643,.tail 5),(4194271,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10067 : PLift (validate [] 2 sv10067 pv10067=true) := ⟨by decide +kernel⟩
def sv10068 : Node := ⟨[127,211,6121,6143,8191,31231,131071,149503],[],1298080216450385163867764844199051,111,149504⟩
def pv10068 : Plan := .next 6 [(262111,.exit),(524287,.exit),(783487,.tail 6),(1048447,.tail 6),(1554733,.tail 3),(1572607,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10068 : PLift (validate [sv10066,sv10067] 2 sv10068 pv10068=true) := ⟨by decide +kernel⟩
def sv10069 : Node := ⟨[73,127,211,6143,31231,131071,524221,524287,783487],[],2722265485052693654621916189213458237119,132,783488⟩
def pv10069 : Plan := .next 3 [(1048573,.next 4 [(1572607,.tail 4),(1728511,.tail 4),(3120643,.tail 2)]),(1572607,.tail 3),(1728511,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10069 : PLift (validate [] 3 sv10069 pv10069=true) := ⟨by decide +kernel⟩
def sv10070 : Node := ⟨[73,127,211,6121,6143,31231,131071,524221,524287],[],21267726246903315383587409866629028777,125,524288⟩
def pv10070 : Plan := .next 5 [(783487,.exit),(1048573,.tail 5),(1554733,.tail 3),(1572607,.tail 2),(1728511,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10070 : PLift (validate [sv10069] 2 sv10070 pv10070=true) := ⟨by decide +kernel⟩
def sv10071 : Node := ⟨[73,127,211,6121,6143,31231,131071,524221],[],40565045951746496448676793181271,106,524222⟩
def pv10071 : Plan := .next 3 [(524287,.exit),(783487,.tail 3),(1554733,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10071 : PLift (validate [sv10070] 2 sv10071 pv10071=true) := ⟨by decide +kernel⟩
def sv10072 : Node := ⟨[73,127,211,6121,6143,31231,131071,262111],[],20282561666660103144778867953661,105,262112⟩
def pv10072 : Plan := .next 1 [(524221,.exit),(524287,.next 4 [(783487,.tail 4),(1048573,.tail 4),(1554733,.tail 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10072 : PLift (validate [sv10071] 3 sv10072 pv10072=true) := ⟨by decide +kernel⟩
def sv10073 : Node := ⟨[73,127,211,6121,6143,8191,31231,131071],[],633832470257306655801869083741,100,131072⟩
def pv10073 : Plan := .next 1 [(149503,.exit),(262111,.exit),(524287,.next 5 [(783487,.tail 5),(1048447,.tail 3),(1048573,.tail 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10073 : PLift (validate [sv10068,sv10072] 3 sv10073 pv10073=true) := ⟨by decide +kernel⟩
def sv10074 : Node := ⟨[211,6121,6143,8191,31231,74167,524287],[],20282481636877409812180995934429,105,524288⟩
def pv10074 : Plan := .next 6 [(783487,.tail 6),(1048447,.tail 5),(1048573,.tail 3),(1572607,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10074 : PLift (validate [] 2 sv10074 pv10074=true) := ⟨by decide +kernel⟩
def sv10075 : Node := ⟨[211,6121,6143,8191,31231,74167],[],38685837407521853130405667,86,74168⟩
def pv10075 : Plan := .next 5 [(262111,.tail 3),(524287,.exit),(783487,.tail 5),(1048447,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10075 : PLift (validate [sv10074] 2 sv10075 pv10075=true) := ⟨by decide +kernel⟩
def sv10076 : Node := ⟨[127,211,6121,6143,8191,31231,149503],[],9903641663299930296310891381,94,149504⟩
def pv10076 : Plan := .next 4 [(262111,.next 5 [(524221,.next 5 [(524287,.tail 5),(783487,.tail 2)]),(524287,.tail 5)]),(524287,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10076 : PLift (validate [] 4 sv10076 pv10076=true) := ⟨by decide +kernel⟩
def sv10077 : Node := ⟨[73,127,211,6121,6143,8191,31231],[],4835794876496758671268771,83,31232⟩
def pv10077 : Plan := .next 4 [(53593,.tail 4),(74167,.exit),(131071,.exit),(149503,.exit),(262111,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10077 : PLift (validate [sv10073,sv10075,sv10076] 2 sv10077 pv10077=true) := ⟨by decide +kernel⟩
def sv10078 : Node := ⟨[61,73,6121,6143,8191,53593],[],18890076105594111028069,75,53594⟩
def pv10078 : Plan := .next 3 [(131071,.next 7 [(149503,.tail 7),(262111,.tail 4)]),(149503,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10078 : PLift (validate [] 3 sv10078 pv10078=true) := ⟨by decide +kernel⟩
def sv10079 : Node := ⟨[61,211,6121,6143,8191,74167],[],75560695522360252343977,77,74168⟩
def pv10079 : Plan := .tail 6
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10079 : PLift (validate [] 1 sv10079 pv10079=true) := ⟨by decide +kernel⟩
def sv10080 : Node := ⟨[127,6143,9343,51481,12535807,67108351],[],81129639710244220359224026310887,107,67108352⟩
def pv10080 : Plan := .next 7 [(100646911,.tail 7),(105433087,.tail 6)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10080 : PLift (validate [] 2 sv10080 pv10080=true) := ⟨by decide +kernel⟩
def sv10081 : Node := ⟨[127,6143,9343,51481,131071,12535807],[],158456329920272071753094519527,98,12535808⟩
def pv10081 : Plan := .next 4 [(33292033,.tail 4),(49930303,.tail 3),(67108351,.exit),(100646911,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10081 : PLift (validate [sv10080] 2 sv10081 pv10081=true) := ⟨by decide +kernel⟩
def sv10082 : Node := ⟨[127,6121,6143,9343,51481,131071],[],77371261015903112675609281,87,131072⟩
def pv10082 : Plan := .next 3 [(12535807,.exit),(25161727,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10082 : PLift (validate [sv10081] 2 sv10082 pv10082=true) := ⟨by decide +kernel⟩
def sv10083 : Node := ⟨[127,6121,6143,9343,51481],[],590300379305133192511,70,51482⟩
def pv10083 : Plan := .next 4 [(131071,.exit),(524287,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10083 : PLift (validate [sv10082] 2 sv10083 pv10083=true) := ⟨by decide +kernel⟩
def sv10084 : Node := ⟨[127,6121,6143,9343,25741],[],295155922839366630571,69,25742⟩
def pv10084 : Plan := .next 1 [(51481,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10084 : PLift (validate [sv10083] 2 sv10084 pv10084=true) := ⟨by decide +kernel⟩
def sv10085 : Node := ⟨[61,127,211,6121,9343,24571],[],590310753732036852197,70,24572⟩
def pv10085 : Plan := .next 6 [(49141,.composite),(53593,.tail 6),(102967,.tail 6),(131071,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10085 : PLift (validate [] 2 sv10085 pv10085=true) := ⟨by decide +kernel⟩
def sv10086 : Node := ⟨[61,127,211,6121,6143,9343],[],147583694606483349601,68,9344⟩
def pv10086 : Plan := .next 7 [(15493,.tail 4),(24571,.exit),(25741,.exit),(31231,.tail 7),(53593,.tail 2),(102967,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10086 : PLift (validate [sv10084,sv10085] 2 sv10086 pv10086=true) := ⟨by decide +kernel⟩
def sv10087 : Node := ⟨[211,6143,15493,97927,149503,4194271,16777183],[],5316912359559765505825883267209334809,123,16777184⟩
def pv10087 : Plan := .next 5 [(25161727,.tail 5),(33554167,.tail 5),(50138623,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10087 : PLift (validate [] 2 sv10087 pv10087=true) := ⟨by decide +kernel⟩
def sv10088 : Node := ⟨[211,6143,15493,97927,149503,524287,4194271],[],166153521139783167278614941525963001,118,4194272⟩
def pv10088 : Plan := .next 3 [(16777183,.exit),(25161727,.tail 3),(33554167,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10088 : PLift (validate [sv10087] 2 sv10088 pv10088=true) := ⟨by decide +kernel⟩
def sv10089 : Node := ⟨[211,6143,15493,97927,131071,149503,524287],[],5192298773568164650871471824483801,113,524288⟩
def pv10089 : Plan := .next 1 [(4194271,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10089 : PLift (validate [sv10088] 2 sv10089 pv10089=true) := ⟨by decide +kernel⟩
def sv10090 : Node := ⟨[211,6143,15493,97927,131071,149503],[],9903542856428186567417219623,94,149504⟩
def pv10090 : Plan := .next 4 [(524287,.exit),(1572607,.tail 4),(1728511,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10090 : PLift (validate [sv10089] 2 sv10090 pv10090=true) := ⟨by decide +kernel⟩
def sv10091 : Node := ⟨[73,211,6143,15493,97927,131071],[],4835746630631208868192993,83,131072⟩
def pv10091 : Plan := .next 3 [(149503,.exit),(524287,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10091 : PLift (validate [sv10090] 2 sv10091 pv10091=true) := ⟨by decide +kernel⟩
def sv10092 : Node := ⟨[73,211,6143,15493,97927],[],36894100377896017183,66,97928⟩
def pv10092 : Plan := .next 2 [(131071,.exit),(149503,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10092 : PLift (validate [sv10091] 2 sv10092 pv10092=true) := ⟨by decide +kernel⟩
def sv10093 : Node := ⟨[73,211,6143,12241,15493],[],4611809641118640889,63,15494⟩
def pv10093 : Plan := .next 7 [(97927,.exit),(131071,.tail 7),(149503,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10093 : PLift (validate [sv10092] 2 sv10093 pv10093=true) := ⟨by decide +kernel⟩
def sv10094 : Node := ⟨[211,6143,18541,31231,391711],[],75558078636267287045641,77,391712⟩
def pv10094 : Plan := .next 6 [(524287,.tail 5),(783421,.tail 6),(1572607,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10094 : PLift (validate [] 2 sv10094 pv10094=true) := ⟨by decide +kernel⟩
def sv10095 : Node := ⟨[211,6143,12241,18541,31231],[],2361195985271151080071,72,31232⟩
def pv10095 : Plan := .next 1 [(391711,.exit),(524287,.next 7 [(1048573,.tail 7),(1566847,.tail 4),(1572607,.tail 2)])]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10095 : PLift (validate [sv10094] 3 sv10095 pv10095=true) := ⟨by decide +kernel⟩
def sv10096 : Node := ⟨[61,211,6143,12241,18541],[],4611858573261830101,63,18542⟩
def pv10096 : Plan := .next 4 [(31231,.exit),(97927,.tail 4),(102967,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10096 : PLift (validate [sv10095] 2 sv10096 pv10096=true) := ⟨by decide +kernel⟩
def sv10097 : Node := ⟨[73,127,6143,24481,25741],[],9223479529324784341,64,25742⟩
def pv10097 : Plan := .next 7 [(131071,.tail 7),(149503,.tail 4)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10097 : PLift (validate [] 2 sv10097 pv10097=true) := ⟨by decide +kernel⟩
def sv10098 : Node := ⟨[127,211,6143,24481,31231,131071,149503,524287],[],332307749139467076161854144739589427,119,524288⟩
def pv10098 : Plan := .next 3 [(1048573,.next 6 [(1572607,.tail 6),(1728511,.tail 6),(3120643,.tail 2)]),(1572607,.tail 3),(1728511,.tail 3)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10098 : PLift (validate [] 3 sv10098 pv10098=true) := ⟨by decide +kernel⟩
def sv10099 : Node := ⟨[127,211,6143,24481,31231,131071,149503],[],633827939925016405445594006221,100,149504⟩
def pv10099 : Plan := .next 2 [(524287,.exit),(1572607,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10099 : PLift (validate [sv10098] 2 sv10099 pv10099=true) := ⟨by decide +kernel⟩
def sv10100 : Node := ⟨[73,127,211,6143,24481,31231,131071],[],309488368892438262760803211,89,131072⟩
def pv10100 : Plan := .next 1 [(149503,.exit)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10100 : PLift (validate [sv10099] 2 sv10100 pv10100=true) := ⟨by decide +kernel⟩
def sv10101 : Node := ⟨[73,127,211,6143,24481,31231],[],2361226883844925748341,72,31232⟩
def pv10101 : Plan := .next 5 [(74167,.tail 5),(131071,.exit),(149503,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10101 : PLift (validate [sv10100] 2 sv10101 pv10101=true) := ⟨by decide +kernel⟩
def sv10102 : Node := ⟨[73,127,6143,12241,25741],[],4611928145029397701,63,25742⟩
def pv10102 : Plan := .next 3 [(51481,.next 6 [(74167,.tail 6),(97927,.tail 5),(131071,.tail 4)]),(74167,.tail 3),(97927,.tail 3),(131071,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10102 : PLift (validate [] 3 sv10102 pv10102=true) := ⟨by decide +kernel⟩
def sv10103 : Node := ⟨[73,127,211,6143,12241,31231],[],1180661667625739801701,71,31232⟩
def pv10103 : Plan := .tail 5
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10103 : PLift (validate [] 1 sv10103 pv10103=true) := ⟨by decide +kernel⟩
def sv10104 : Node := ⟨[61,211,6121,6143,18541],[],2306117664156168781,62,18542⟩
def pv10104 : Plan := .next 6 [(24571,.tail 6),(25741,.tail 2)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10104 : PLift (validate [] 2 sv10104 pv10104=true) := ⟨by decide +kernel⟩
def sv10105 : Node := ⟨[61,73,127,211,6121,24571],[],4612296374016770867,63,24572⟩
def pv10105 : Plan := .next 5 [(25741,.tail 5),(31231,.tail 4),(49141,.composite)]
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def cv10105 : PLift (validate [] 2 sv10105 pv10105=true) := ⟨by decide +kernel⟩
theorem xv10000 : Dead sv10000 := closePlan 1 pv10000 knownNil cv10000.down
theorem xv10001 : Dead sv10001 := closePlan 1 pv10001 knownNil cv10001.down
theorem xv10002 : Dead sv10002 := closePlan 2 pv10002 (prepend xv10000 (prepend xv10001 knownNil)) cv10002.down
theorem xv10003 : Dead sv10003 := closePlan 2 pv10003 (prepend xv10002 knownNil) cv10003.down
theorem xv10004 : Dead sv10004 := closePlan 3 pv10004 (prepend xv10003 knownNil) cv10004.down
theorem xv10005 : Dead sv10005 := closePlan 3 pv10005 knownNil cv10005.down
theorem xv10006 : Dead sv10006 := closePlan 2 pv10006 (prepend xv10004 (prepend xv10005 knownNil)) cv10006.down
theorem xv10007 : Dead sv10007 := closePlan 2 pv10007 (prepend xv10006 knownNil) cv10007.down
theorem xv10008 : Dead sv10008 := closePlan 3 pv10008 knownNil cv10008.down
theorem xv10009 : Dead sv10009 := closePlan 3 pv10009 knownNil cv10009.down
theorem xv10010 : Dead sv10010 := closePlan 2 pv10010 (prepend xv10007 (prepend xv10008 (prepend xv10009 knownNil))) cv10010.down
theorem xv10011 : Dead sv10011 := closePlan 1 pv10011 knownNil cv10011.down
theorem xv10012 : Dead sv10012 := closePlan 2 pv10012 (prepend xv10011 knownNil) cv10012.down
theorem xv10013 : Dead sv10013 := closePlan 2 pv10013 knownNil cv10013.down
theorem xv10014 : Dead sv10014 := closePlan 2 pv10014 (prepend xv10012 (prepend xv10013 knownNil)) cv10014.down
theorem xv10015 : Dead sv10015 := closePlan 2 pv10015 (prepend xv10014 knownNil) cv10015.down
theorem xv10016 : Dead sv10016 := closePlan 2 pv10016 knownNil cv10016.down
theorem xv10017 : Dead sv10017 := closePlan 2 pv10017 (prepend xv10016 knownNil) cv10017.down
theorem xv10018 : Dead sv10018 := closePlan 2 pv10018 (prepend xv10017 knownNil) cv10018.down
theorem xv10019 : Dead sv10019 := closePlan 3 pv10019 knownNil cv10019.down
theorem xv10020 : Dead sv10020 := closePlan 2 pv10020 (prepend xv10010 (prepend xv10015 (prepend xv10018 (prepend xv10019 knownNil)))) cv10020.down
theorem xv10021 : Dead sv10021 := closePlan 3 pv10021 knownNil cv10021.down
theorem xv10022 : Dead sv10022 := closePlan 2 pv10022 (prepend xv10021 knownNil) cv10022.down
theorem xv10023 : Dead sv10023 := closePlan 2 pv10023 (prepend xv10022 knownNil) cv10023.down
theorem xv10024 : Dead sv10024 := closePlan 2 pv10024 (prepend xv10023 knownNil) cv10024.down
theorem xv10025 : Dead sv10025 := closePlan 2 pv10025 (prepend xv10024 knownNil) cv10025.down
theorem xv10026 : Dead sv10026 := closePlan 2 pv10026 (prepend xv10020 (prepend xv10025 knownNil)) cv10026.down
theorem xv10027 : Dead sv10027 := closePlan 2 pv10027 knownNil cv10027.down
theorem xv10028 : Dead sv10028 := closePlan 2 pv10028 (prepend xv10027 knownNil) cv10028.down
theorem xv10029 : Dead sv10029 := closePlan 2 pv10029 (prepend xv10028 knownNil) cv10029.down
theorem xv10030 : Dead sv10030 := closePlan 2 pv10030 (prepend xv10029 knownNil) cv10030.down
theorem xv10031 : Dead sv10031 := closePlan 2 pv10031 (prepend xv10030 knownNil) cv10031.down
theorem xv10032 : Dead sv10032 := closePlan 1 pv10032 knownNil cv10032.down
theorem xv10033 : Dead sv10033 := closePlan 2 pv10033 (prepend xv10032 knownNil) cv10033.down
theorem xv10034 : Dead sv10034 := closePlan 2 pv10034 (prepend xv10031 (prepend xv10033 knownNil)) cv10034.down
theorem xv10035 : Dead sv10035 := closePlan 2 pv10035 (prepend xv10026 (prepend xv10034 knownNil)) cv10035.down
theorem xv10036 : Dead sv10036 := closePlan 3 pv10036 knownNil cv10036.down
theorem xv10037 : Dead sv10037 := closePlan 2 pv10037 (prepend xv10036 knownNil) cv10037.down
theorem xv10038 : Dead sv10038 := closePlan 2 pv10038 (prepend xv10037 knownNil) cv10038.down
theorem xv10039 : Dead sv10039 := closePlan 3 pv10039 knownNil cv10039.down
theorem xv10040 : Dead sv10040 := closePlan 2 pv10040 (prepend xv10038 (prepend xv10039 knownNil)) cv10040.down
theorem xv10041 : Dead sv10041 := closePlan 2 pv10041 (prepend xv10035 (prepend xv10040 knownNil)) cv10041.down
theorem xv10042 : Dead sv10042 := closePlan 2 pv10042 knownNil cv10042.down
theorem xv10043 : Dead sv10043 := closePlan 2 pv10043 (prepend xv10042 knownNil) cv10043.down
theorem xv10044 : Dead sv10044 := closePlan 3 pv10044 (prepend xv10041 (prepend xv10043 knownNil)) cv10044.down
theorem xv10045 : Dead sv10045 := closePlan 1 pv10045 knownNil cv10045.down
theorem xv10046 : Dead sv10046 := closePlan 2 pv10046 (prepend xv10045 knownNil) cv10046.down
theorem xv10047 : Dead sv10047 := closePlan 2 pv10047 (prepend xv10046 knownNil) cv10047.down
theorem xv10048 : Dead sv10048 := closePlan 2 pv10048 (prepend xv10047 knownNil) cv10048.down
theorem xv10049 : Dead sv10049 := closePlan 2 pv10049 knownNil cv10049.down
theorem xv10050 : Dead sv10050 := closePlan 2 pv10050 (prepend xv10049 knownNil) cv10050.down
theorem xv10051 : Dead sv10051 := closePlan 2 pv10051 (prepend xv10050 knownNil) cv10051.down
theorem xv10052 : Dead sv10052 := closePlan 2 pv10052 (prepend xv10048 (prepend xv10051 knownNil)) cv10052.down
theorem xv10053 : Dead sv10053 := closePlan 2 pv10053 (prepend xv10052 knownNil) cv10053.down
theorem xv10054 : Dead sv10054 := closePlan 1 pv10054 knownNil cv10054.down
theorem xv10055 : Dead sv10055 := closePlan 2 pv10055 (prepend xv10053 (prepend xv10054 knownNil)) cv10055.down
theorem xv10056 : Dead sv10056 := closePlan 3 pv10056 knownNil cv10056.down
theorem xv10057 : Dead sv10057 := closePlan 2 pv10057 (prepend xv10056 knownNil) cv10057.down
theorem xv10058 : Dead sv10058 := closePlan 2 pv10058 knownNil cv10058.down
theorem xv10059 : Dead sv10059 := closePlan 2 pv10059 (prepend xv10058 knownNil) cv10059.down
theorem xv10060 : Dead sv10060 := closePlan 3 pv10060 knownNil cv10060.down
theorem xv10061 : Dead sv10061 := closePlan 2 pv10061 (prepend xv10055 (prepend xv10057 (prepend xv10059 (prepend xv10060 knownNil)))) cv10061.down
theorem xv10062 : Dead sv10062 := closePlan 1 pv10062 knownNil cv10062.down
theorem xv10063 : Dead sv10063 := closePlan 2 pv10063 (prepend xv10062 knownNil) cv10063.down
theorem xv10064 : Dead sv10064 := closePlan 2 pv10064 (prepend xv10063 knownNil) cv10064.down
theorem xv10065 : Dead sv10065 := closePlan 2 pv10065 knownNil cv10065.down
theorem xv10066 : Dead sv10066 := closePlan 2 pv10066 (prepend xv10061 (prepend xv10064 (prepend xv10065 knownNil))) cv10066.down
theorem xv10067 : Dead sv10067 := closePlan 2 pv10067 knownNil cv10067.down
theorem xv10068 : Dead sv10068 := closePlan 2 pv10068 (prepend xv10066 (prepend xv10067 knownNil)) cv10068.down
theorem xv10069 : Dead sv10069 := closePlan 3 pv10069 knownNil cv10069.down
theorem xv10070 : Dead sv10070 := closePlan 2 pv10070 (prepend xv10069 knownNil) cv10070.down
theorem xv10071 : Dead sv10071 := closePlan 2 pv10071 (prepend xv10070 knownNil) cv10071.down
theorem xv10072 : Dead sv10072 := closePlan 3 pv10072 (prepend xv10071 knownNil) cv10072.down
theorem xv10073 : Dead sv10073 := closePlan 3 pv10073 (prepend xv10068 (prepend xv10072 knownNil)) cv10073.down
theorem xv10074 : Dead sv10074 := closePlan 2 pv10074 knownNil cv10074.down
theorem xv10075 : Dead sv10075 := closePlan 2 pv10075 (prepend xv10074 knownNil) cv10075.down
theorem xv10076 : Dead sv10076 := closePlan 4 pv10076 knownNil cv10076.down
theorem xv10077 : Dead sv10077 := closePlan 2 pv10077 (prepend xv10073 (prepend xv10075 (prepend xv10076 knownNil))) cv10077.down
theorem xv10078 : Dead sv10078 := closePlan 3 pv10078 knownNil cv10078.down
theorem xv10079 : Dead sv10079 := closePlan 1 pv10079 knownNil cv10079.down
theorem xv10080 : Dead sv10080 := closePlan 2 pv10080 knownNil cv10080.down
theorem xv10081 : Dead sv10081 := closePlan 2 pv10081 (prepend xv10080 knownNil) cv10081.down
theorem xv10082 : Dead sv10082 := closePlan 2 pv10082 (prepend xv10081 knownNil) cv10082.down
theorem xv10083 : Dead sv10083 := closePlan 2 pv10083 (prepend xv10082 knownNil) cv10083.down
theorem xv10084 : Dead sv10084 := closePlan 2 pv10084 (prepend xv10083 knownNil) cv10084.down
theorem xv10085 : Dead sv10085 := closePlan 2 pv10085 knownNil cv10085.down
theorem xv10086 : Dead sv10086 := closePlan 2 pv10086 (prepend xv10084 (prepend xv10085 knownNil)) cv10086.down
theorem xv10087 : Dead sv10087 := closePlan 2 pv10087 knownNil cv10087.down
theorem xv10088 : Dead sv10088 := closePlan 2 pv10088 (prepend xv10087 knownNil) cv10088.down
theorem xv10089 : Dead sv10089 := closePlan 2 pv10089 (prepend xv10088 knownNil) cv10089.down
theorem xv10090 : Dead sv10090 := closePlan 2 pv10090 (prepend xv10089 knownNil) cv10090.down
theorem xv10091 : Dead sv10091 := closePlan 2 pv10091 (prepend xv10090 knownNil) cv10091.down
theorem xv10092 : Dead sv10092 := closePlan 2 pv10092 (prepend xv10091 knownNil) cv10092.down
theorem xv10093 : Dead sv10093 := closePlan 2 pv10093 (prepend xv10092 knownNil) cv10093.down
theorem xv10094 : Dead sv10094 := closePlan 2 pv10094 knownNil cv10094.down
theorem xv10095 : Dead sv10095 := closePlan 3 pv10095 (prepend xv10094 knownNil) cv10095.down
theorem xv10096 : Dead sv10096 := closePlan 2 pv10096 (prepend xv10095 knownNil) cv10096.down
theorem xv10097 : Dead sv10097 := closePlan 2 pv10097 knownNil cv10097.down
theorem xv10098 : Dead sv10098 := closePlan 3 pv10098 knownNil cv10098.down
theorem xv10099 : Dead sv10099 := closePlan 2 pv10099 (prepend xv10098 knownNil) cv10099.down
theorem xv10100 : Dead sv10100 := closePlan 2 pv10100 (prepend xv10099 knownNil) cv10100.down
theorem xv10101 : Dead sv10101 := closePlan 2 pv10101 (prepend xv10100 knownNil) cv10101.down
theorem xv10102 : Dead sv10102 := closePlan 3 pv10102 knownNil cv10102.down
theorem xv10103 : Dead sv10103 := closePlan 1 pv10103 knownNil cv10103.down
theorem xv10104 : Dead sv10104 := closePlan 2 pv10104 knownNil cv10104.down
theorem xv10105 : Dead sv10105 := closePlan 2 pv10105 knownNil cv10105.down

theorem dead_alternatives : Known [sv10044,sv10077,sv10078,sv10079,sv10086,sv10093,sv10096,sv10097,sv10101,sv10102,sv10103,sv10104,sv10105] := (prepend xv10044 (prepend xv10077 (prepend xv10078 (prepend xv10079 (prepend xv10086 (prepend xv10093 (prepend xv10096 (prepend xv10097 (prepend xv10101 (prepend xv10102 (prepend xv10103 (prepend xv10104 (prepend xv10105 knownNil)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def trace_nine : PLift (tracePrefix [] 6143 48 [6143] ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩ [(6143,true)] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem after_nine : skip ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩ [6143] = ⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,6144⟩ := equal_of_match (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def trace_alt0 : PLift (tracePrefix [sv10044,sv10077,sv10078,sv10079,sv10086,sv10093,sv10096,sv10097,sv10101,sv10102,sv10103,sv10104,sv10105] 24571 48 [8191,24571] ⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,6144⟩ [(8191,true)] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def trace_alt1 : PLift (tracePrefix [sv10044,sv10077,sv10078,sv10079,sv10086,sv10093,sv10096,sv10097,sv10101,sv10102,sv10103,sv10104,sv10105] 24571 48 [12241,24481,24571] ⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,6144⟩ [(8191,false),(24481,true)] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def trace_alt2 : PLift (tracePrefix [sv10044,sv10077,sv10078,sv10079,sv10086,sv10093,sv10096,sv10097,sv10101,sv10102,sv10103,sv10104,sv10105] 24571 48 [12241,24571] ⟨[61,73,127,211,6121,6143],[],1153121021756746711,61,6144⟩ [(8191,false),(24481,false)] = true) := ⟨by decide +kernel⟩

theorem append_prefix {a b : ℕ} (xs ys : List ℕ) {S : Finset ℕ}
    (h : PrefixAt a xs S) (tail : PrefixAt b ys (remove S xs)) :
    PrefixAt b (xs ++ ys) S := by
  induction xs generalizing S with
  | nil => exact tail
  | cons p qs ih =>
    obtain ⟨mem,least,rest⟩ := h
    exact ⟨mem,least,ih rest tail⟩

theorem filter_of_prefix {bound : ℕ} {S : Finset ℕ} (xs : List ℕ)
    (h : PrefixAt bound xs S) (small : xs.all (fun q => decide (q≤bound))=true) :
    S.filter (fun q => q≤bound) = xs.toFinset := by
  ext q
  simp only [Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨mem,lt⟩
    exact (prefix_membership xs h lt).mp mem
  · intro mem
    have lt := of_decide_eq_true (List.all_eq_true.mp small q mem)
    exact ⟨(prefix_membership xs h lt).mpr mem,lt⟩

theorem support_through_24571
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) (special : 6143 ∈ R) :
    R.filter (fun q => q≤24571) = ([61,73,127,211,383,1531,3061,6121,6143,8191,24571] : List ℕ).toFinset ∨
    R.filter (fun q => q≤24571) = ([61,73,127,211,383,1531,3061,6121,6143,12241,24481,24571] : List ℕ).toFinset ∨
    R.filter (fun q => q≤24571) = ([61,73,127,211,383,1531,3061,6121,6143,12241,24571] : List ℕ).toFinset := by
  let xs : List ℕ := [61,73,127,211,383,1531,3061,6121]
  let S := remove R xs
  let U := remove S [6143]
  have seg8 : PrefixAt 6121 xs R := ElevenQ53Positive.first_eight_if_6121 ha prime bal unused budget first
  have limit : xs.all (fun p => decide (p+1<2^128))=true := by rfl
  have source : 6143∈S := retained xs special (by decide)
  have sat8 : Honors [(6121,true)] R := by
    intro t h
    have eq : t=(6121,true) := by simpa only [List.mem_singleton] using h
    subst t
    simp [first]
  obtain one|two := q53_realizes ha prime bal unused budget
  · exact (route_sound ha [] (fun _ h => (List.not_mem_nil h).elim) 48 one sat8 ElevenQ53Positive.no_single).elim
  · have earlier := realizes_after_prefix xs two seg8 (fun p hp => of_decide_eq_true (List.all_eq_true.mp limit p hp))
    change Realizes true a (skip ⟨[37,31,53],[1,1],140609583,28,54⟩ [61,73,127,211,383,1531,3061,6121]) S at earlier
    rw [after_eight] at earlier
    have sat9 : Honors [(6143,true)] S := by
      intro t h
      have eq : t=(6143,true) := by simpa only [List.mem_singleton] using h
      subst t
      simp [source]
    have seg9 : PrefixAt 6143 [6143] S := tracePrefix_sound ha [] (fun _ h => (List.not_mem_nil h).elim)
      6143 48 [6143] earlier sat9 trace_nine.down
    have now := realizes_after_prefix [6143] earlier seg9 (fun p hp => by
      have eq : p=6143 := by simpa only [List.mem_singleton] using hp
      subst p
      decide)
    change Realizes true a (skip ⟨[61,73,127,211,6121],[1],563139030647931,50,6122⟩ [6143]) U at now
    rw [after_nine] at now
    have finish (ys : List ℕ) (h : PrefixAt 24571 ys U)
        (bound : (xs++([6143]++ys)).all (fun p => decide (p≤24571))=true) :
        R.filter (fun q => q≤24571) = (xs++([6143]++ys)).toFinset :=
      filter_of_prefix _ (append_prefix xs _ seg8 (append_prefix [6143] ys seg9 h)) bound
    have openEnds : ∀ n∈[sv10044,sv10077,sv10078,sv10079,sv10086,sv10093,sv10096,sv10097,sv10101,sv10102,sv10103,sv10104,sv10105], ∀ V, ¬Realizes true a n V :=
      fun n hn V => dead_alternatives n hn ha V
    by_cases eight : 8191∈U
    · left
      have sat : Honors [(8191,true)] U := by
        intro t h
        have eq : t=(8191,true) := by simpa only [List.mem_singleton] using h
        subst t
        simp [eight]
      exact finish [8191,24571] (tracePrefix_sound ha _ openEnds 24571 48 _ now sat trace_alt0.down) (by rfl)
    · right
      by_cases extra : 24481∈U
      · left
        have sat : Honors [(8191,false),(24481,true)] U := by
          intro t h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> simp [eight,extra]
        exact finish [12241,24481,24571] (tracePrefix_sound ha _ openEnds 24571 48 _ now sat trace_alt1.down) (by rfl)
      · right
        have sat : Honors [(8191,false),(24481,false)] U := by
          intro t h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> simp [eight,extra]
        exact finish [12241,24571] (tracePrefix_sound ha _ openEnds 24571 48 _ now sat trace_alt2.down) (by rfl)

theorem forced_recipient_24571
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) (special : 6143 ∈ R) :
    24571∈R ∧ 6143∣24571+1 ∧ ∀ p∈R, 6143∣p+1 → p=24571 := by
  have h := support_through_24571 ha prime bal unused budget first special
  have allowed : 24571∈R.filter (fun q => q≤24571) := by
    rcases h with h|h|h <;> rw [h] <;> decide
  have own := (Finset.mem_filter.mp allowed).1
  have divides : 6143∣24571+1 := by decide
  have pr : Nat.Prime 6143 := by norm_num1
  refine ⟨own,divides,?_⟩
  intro p hp edge
  obtain one|two := q53_realizes ha prime bal unused budget
  · exact (ElevenPartitionBridge.graph one.state).2.1 p hp 24571 own 6143 pr (by decide) (by decide) edge divides
  · exact (ElevenPartitionBridge.graph two.state).2.1 p hp 24571 own 6143 pr (by decide) (by decide) edge divides

end OMA.ElevenQ53Supplier6143

namespace Eleven37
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

end Eleven37

namespace OMA.ElevenStateSources
open Finset ElevenPartitionBridge

theorem index_of_binary_257 {a : ℕ} (hit : 257 ∣ 2^a+1) : a%16=8 := by
  have period : (2:ℕ)^16 ≡ 1 [MOD 257] := by decide
  have scale : ((2:ℕ)^16)^(a/16) ≡ 1 [MOD 257] := by simpa only [one_pow] using period.pow (a/16)
  have reduce : (2:ℕ)^a ≡ 2^(a%16) [MOD 257] := by
    calc
      (2:ℕ)^a = (2^16)^(a/16)*2^(a%16) := by
        rw [←pow_mul,←pow_add]
        congr 1
        omega
      _ ≡ 1*2^(a%16) [MOD 257] := scale.mul_right _
      _ = _ := one_mul _
  have small : 257 ∣ 2^(a%16)+1 := Nat.modEq_zero_iff_dvd.mp
    ((reduce.add_right 1).symm.trans hit.modEq_zero_nat)
  have table : (List.range 16).all (fun t => decide (257∣2^t+1 → t=8))=true := by decide
  exact (of_decide_eq_true (List.all_eq_true.mp table _ (List.mem_range.mpr (Nat.mod_lt a (by decide))))) small

theorem index_of_state {a z b : ℕ} {O S : Finset ℕ} (s : State a z b O S) : a%16=8 := by
  apply index_of_binary_257
  have pr : Nat.Prime 257 := by norm_num1
  have inD : 257 ∣ denominator b O :=
    dvd_mul_of_dvd_left (dvd_mul_right 257 (3^b)) _
  have hit : 257 ∣ (2^a+1)*2^z*(∏ r∈S,(r+1)) := by
    rw [s.balance]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right inD _) _
  rcases pr.dvd_mul.mp hit with left|right
  · rcases pr.dvd_mul.mp left with seed|pow
    · exact seed
    · have le := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow pow)
      omega
  · obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp right
    exact (s.no257 q hq dv).elim

theorem binary_residue {a z b p : ℕ} {O S : Finset ℕ} (s : State a z b O S)
    (pr : p.Prime) (seed : p∣2^a+1) : p%32=1 := by
  obtain ⟨d,_,_,dv,_⟩ := Eleven37.seed_order_class (index_of_state s) pr seed
  have div : 32 ∣ p-1 := (dvd_mul_right 32 d).trans dv
  have pos := pr.pos
  omega

theorem exact_ordinary_sources {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    (2^a+1).factorization c + (∑ r∈S,(r+1).factorization c) = if c∈O∪S then 1 else 0 := by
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
  have notpow : ¬c ∣ 2^z := fun h => c2
    ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 2^z≠0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notpow,add_zero] at valuations
  exact valuations

theorem unique_supply_of_nonresidue {a z b p : ℕ} {O S : Finset ℕ}
    (s : State a z b O S) (member : p∈O∪S) (nonroot : p%32≠1) :
    ∃! q, q∈S ∧ p∣q+1 := by
  have properties : p.Prime ∧ 5≤p := by
    rcases mem_union.mp member with old|future
    · exact s.old p old
    · exact s.future p future
  have c2 : p≠2 := by omega
  have c3 : p≠3 := by omega
  have c257 : p≠257 := by rintro rfl; exact nonroot (by decide)
  have noseed : ¬p∣2^a+1 := fun h => nonroot (binary_residue s properties.1 h)
  have counted := exact_ordinary_sources s properties.1 c2 c3 c257
  rw [if_pos member,Nat.factorization_eq_zero_of_not_dvd noseed,zero_add] at counted
  have found : ∃q∈S,p∣q+1 := by
    by_contra! no
    have zeros : (∑q∈S,(q+1).factorization p)=0 :=
      Finset.sum_eq_zero (fun q hq => Nat.factorization_eq_zero_of_not_dvd (no q hq))
    omega
  obtain ⟨q,hq,dq⟩ := found
  exact ⟨q,⟨hq,dq⟩,fun j hj => (graph s).2.1 j hj.1 q hq p properties.1 c2 c3 hj.2 dq⟩

end OMA.ElevenStateSources

namespace OMA.ElevenQ53Cascade
open Finset ElevenQ53Window ElevenQ53Supplier6143 ElevenStateSources

def blocked : List ℕ := [5,7,11,17]
def wheel : ℕ := 232503627230152752288815
def test (k : ℕ) : Bool :=
  let p := 24571*k-1
  let g := Nat.gcd p wheel
  decide (p=786271) || blocked.any (fun d => decide (d∣k)) || decide (1<g ∧ g<p)
theorem checked : (List.range 42).all (fun n => test (2+6*n))=true := by decide +kernel

theorem multiplier_bound {p k : ℕ} (prime : p.Prime) (eq : p+1=24571*k) (mod6 : k%6=2)
    (no : ∀t∈blocked,¬t∣p+1) : p=786271 ∨ 6241033≤p := by
  by_cases high : 254≤k
  · right; omega
  · left
    have small : k/6 ∈ List.range 42 := by simp; omega
    have ok := List.all_eq_true.mp checked (k/6) small
    have exactK : 2+6*(k/6)=k := by omega
    have exactP : 24571*k-1=p := by omega
    rw [exactK] at ok
    simp only [test,exactP,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
    rcases ok with (yes|slot)|comp
    · exact yes
    · obtain ⟨r,hr,hk⟩ := slot
      have bad : r ∣ p+1 := by rw [eq]; exact dvd_mul_of_dvd_right hk _
      exact (no r hr bad).elim
    · rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p wheel) with one|whole <;> omega

theorem join_small_residues {p k : ℕ} (nd2 : p%2≠0) (nd3 : p%3≠0)
    (ns : (p+1)%3≠0) (l2 : (p+1)%2=k%2) (l3 : (p+1)%3=k%3) : k%6=2 := by omega

theorem multiplier_residue {p k : ℕ} (prime : p.Prime) (lo : 24571≤p+1)
    (none : (p+1).factorization 3=0) (eq : p+1=24571*k) : k%6=2 := by
  have ne2 : 2 ≠ p := by omega
  have ne3 : 3 ≠ p := by omega
  have nd2 : ¬2∣p := fun h => ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp h)
  have nd3 : ¬3∣p := fun h => ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h)
  have ns3 : ¬3∣p+1 := by
    intro h
    have pos := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) h
    exact pos.ne' none
  rw [Nat.dvd_iff_mod_eq_zero] at nd2 nd3 ns3
  have l2 : (p+1)%2=k%2 := by
    rw [eq,Nat.mul_mod,show 24571%2=1 by decide,one_mul,Nat.mod_mod]
  have l3 : (p+1)%3=k%3 := by
    rw [eq,Nat.mul_mod,show 24571%3=1 by decide,one_mul,Nat.mod_mod]
  exact join_small_residues nd2 nd3 ns3 l2 l3

theorem supplier_separated {p : ℕ} (bound : 24571≤p+1) : p≠383 ∧ p≠6143 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem forced_second_supplier
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) (special : 6143 ∈ R) :
    24571∈R ∧ 6143∣24571+1 ∧ ∃ p ∈ R, 24571∣p+1 ∧
      (p=786271 ∨ 6241033≤p) ∧ ∀ j∈R, 24571∣j+1 → j=p := by
  obtain ⟨present,division,_⟩ := forced_recipient_24571 ha prime bal unused budget first special
  have unique : ∃! q, q∈R ∧ 24571∣q+1 := by
    obtain one|two := q53_realizes ha prime bal unused budget
    · exact unique_supply_of_nonresidue one.state (Finset.mem_union.mpr (Or.inr present)) (by decide)
    · exact unique_supply_of_nonresidue two.state (Finset.mem_union.mpr (Or.inr present)) (by decide)
  obtain ⟨p,⟨hp,edge⟩,only⟩ := unique
  have min := Nat.le_of_dvd (Nat.succ_pos p) edge
  obtain ⟨_,q,hq,_,_,allOthers⟩ := ElevenQ53PositiveCharge.sole_small_source ha prime bal unused budget first
  have v : (6143+1 : ℕ).factorization 3 = 1 := by decide +kernel
  have same : q=6143 := by
    by_contra other
    have bad := allOthers 6143 special (by decide) (Ne.symm other)
    rw [v] at bad
    exact Nat.one_ne_zero bad
  subst q
  have sep := supplier_separated min
  have zero := allOthers p hp sep.1 sep.2
  have pp := (prime p hp).2.1
  have no (r : ℕ) (hr : r∈blocked) : ¬r∣p+1 := by
    have verified : blocked.all (fun t => decide (t.Prime ∧ t≠2 ∧
        ¬t∣3^5*257*37*31*53 ∧ t≤17))=true := by decide +kernel
    have facts := of_decide_eq_true (List.all_eq_true.mp verified r hr)
    intro div
    have forced := ElevenQ53Chain.successor_mem (fun j hj => (prime j hj).2.1)
      bal facts.1 facts.2.1 facts.2.2.1 hp div
    have big := (prime r forced).1
    have tiny := facts.2.2.2
    exact (by decide : ¬53<17) (lt_of_lt_of_le big tiny)
  obtain ⟨k,eq⟩ := edge
  have mod6 := multiplier_residue pp min zero eq
  exact ⟨present,division,p,hp,⟨k,eq⟩,multiplier_bound pp eq mod6 no,
    fun j hj dj => only j ⟨hj,dj⟩⟩

theorem bound_next_recipient {p : ℕ} (prime : p.Prime)
    (h : 786271 ∣ p+1) : 6290167 ≤ p := by
  obtain ⟨k,eq⟩ := h
  by_contra! low
  have small : k-1∈List.range 7 := by simp; omega
  have table : (List.range 7).all (fun j =>
      let n := 786271*(j+1)-1
      let g := Nat.gcd n 2670
      decide (1<g ∧ g<n))=true := by decide +kernel
  have witness := of_decide_eq_true (List.all_eq_true.mp table (k-1) small)
  have value : 786271*(k-1+1)-1=p := by omega
  change 1<Nat.gcd (786271*(k-1+1)-1) 2670 ∧ Nat.gcd (786271*(k-1+1)-1) 2670<786271*(k-1+1)-1 at witness
  rw [value] at witness
  rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p 2670) with one|all <;> omega

theorem exceptional_large_factor
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) (special : 6143 ∈ R) :
    ∃ p∈R, 6241033 ≤ p := by
  obtain ⟨_,_,p,hp,_,casesP,_⟩ := forced_second_supplier ha prime bal unused budget first special
  rcases casesP with small|large
  · subst p
    have supply : ∃!q, q∈R ∧ 786271∣q+1 := by
      obtain one|two := q53_realizes ha prime bal unused budget
      · exact unique_supply_of_nonresidue one.state (Finset.mem_union.mpr (Or.inr hp)) (by decide)
      · exact unique_supply_of_nonresidue two.state (Finset.mem_union.mpr (Or.inr hp)) (by decide)
    obtain ⟨q,⟨hq,hit⟩,_⟩ := supply
    exact ⟨q,hq,le_trans (by decide : 6241033 ≤ 6290167) (bound_next_recipient (prime q hq).2.1 hit)⟩
  · exact ⟨p,hp,large⟩

theorem compulsory_large_factor
    {a : ℕ} {R : Finset ℕ} (ha : 262 ≤ a)
    (prime : ∀ r ∈ R, 53 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(53+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*53)*(∏ r ∈ R, r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R, (r+1).factorization 3) + (53+1 : ℕ).factorization 3 = 5)
    (first : 6121 ∈ R) : ∃ p∈R, 48767 ≤ p := by
  obtain ⟨_,q,hq,choice,_⟩ := ElevenQ53PositiveCharge.sole_small_source ha prime bal unused budget first
  rcases choice with eq|high
  · subst q
    obtain ⟨p,hp,large⟩ := exceptional_large_factor ha prime bal unused budget first hq
    exact ⟨p,hp,le_trans (by decide : 48767 ≤ 6241033) large⟩
  · exact ⟨q,hq,high⟩

end OMA.ElevenQ53Cascade
#print axioms OMA.ElevenQ53Cascade.forced_second_supplier

#print axioms OMA.ElevenQ53Cascade.compulsory_large_factor
