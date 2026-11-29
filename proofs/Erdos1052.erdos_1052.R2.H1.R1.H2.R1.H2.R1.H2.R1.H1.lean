import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2.R1.
Credit: @RGerhardt-Pressmind

A unitary perfect number `n` whose exponent `a` of `2` is at most `11` is `6`, `60`, `90` or `87360`.
For `a < 5` this is `small_two_exponent` of the reduction R2. For `a = 5, ..., 11` it is an exhaustive
search, checked by a verified checker. With `x_p = p ^ v_p(n)` the product formula for the sum of the
unitary divisors reads `(2 ^ a + 1) * prod (x_p + 1) = 2 ^ (a + 1) * prod x_p` over the odd primes of
`n`. A state of the search consists of the components that are known exactly (`D`), of pending primes
that divide `n` with an exponent at least `L` (`P`), and of a bound `M` below which every odd prime
factor of `n` is in one of the two lists. A state is contradictory if
* the factors `x_p + 1` already contain more than `a + 1` factors `2` (each is even),
* the product over `D` exceeds its target, or meets it while primes are pending,
* a prime of `D` divides the left side more often than its exponent allows,
* an odd prime below `M` that is in neither list divides the left side, or
* even the largest possible contribution of the pending primes and of the at most `k` further primes
  (each at most `(M + 1) / M`) does not reach the target, `k` being the number of unused factors `2`.
The tree branches on the exponent of a pending prime (`L` or larger), on whether the next prime
divides `n`, and adds the odd primes of the left side as pending primes. Equality without pending
primes determines `n`. The trees were found by a search outside Lean.
-/

namespace OMA.UPN11

open Finset

/-- A search tree: `d` a dead end, `s` a solution, `f r` a forced prime, `x p L` the exponent of the
pending prime `p` is `L` or larger, `w q` the prime `q` divides `n` or not. -/
inductive T where
  | d : T
  | s : T
  | f : ℕ → T → T
  | x : ℕ → ℕ → T → T → T
  | w : ℕ → T → T → T

def keys (D : List (ℕ × ℕ)) : List ℕ := D.map Prod.fst

def prodS (D : List (ℕ × ℕ)) : ℕ := (D.map (fun y => y.1 ^ y.2 + 1)).prod

def prodX (D : List (ℕ × ℕ)) : ℕ := (D.map (fun y => y.1 ^ y.2)).prod

def A (a : ℕ) (D : List (ℕ × ℕ)) : ℕ := (2 ^ a + 1) * prodS D

def B (a : ℕ) (D : List (ℕ × ℕ)) : ℕ := 2 ^ (a + 1) * prodX D

/-- A lower bound for the exponent of `2` in `m`, capped by the fuel. -/
def v2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m % 2 = 0 ∧ m ≠ 0 then v2 f (m / 2) + 1 else 0

def isPrimeB (r : ℕ) : Bool :=
  decide (2 ≤ r) && (List.range r).all (fun d => decide (d < 2) || decide (r % d ≠ 0))

def notPrimeB (r : ℕ) : Bool :=
  (List.range r).any (fun d => decide (2 ≤ d) && decide (r % d = 0))

def nodupB : List ℕ → Bool
  | [] => true
  | y :: l => decide (y ∉ l) && nodupB l

/-- The state `D` (exact components), `P` (pending primes with a lower bound for the exponent) and
`M` (every odd prime factor below `M` is listed) is contradictory. -/
def deadB (a : ℕ) (D P : List (ℕ × ℕ)) (M : ℕ) : Bool :=
  decide (a + 1 < v2 (a + 2) (prodS D) + P.length) ||
  decide (B a D < A a D) ||
  (decide (A a D = B a D) && decide (0 < P.length)) ||
  D.any (fun y => decide (A a D % y.1 ^ (y.2 + 1) = 0)) ||
  (List.range M).any (fun r => decide (3 ≤ r) && decide (A a D % r = 0) && isPrimeB r &&
    decide (r ∉ keys D) && decide (r ∉ keys P)) ||
  decide (A a D * prodS P * (M + 1) ^ (a + 1 - (v2 (a + 2) (prodS D) + P.length)) <
    B a D * prodX P * M ^ (a + 1 - (v2 (a + 2) (prodS D) + P.length)))

def check (a : ℕ) : T → List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Bool
  | T.d, D, P, M => nodupB (keys D ++ keys P) && deadB a D P M
  | T.s, D, P, _ => nodupB (keys D) && decide (P.length = 0) && decide (A a D = B a D) &&
      decide (2 ^ a * prodX D ∈ [6, 60, 90, 87360])
  | T.f r t, D, P, M => nodupB (keys D) && isPrimeB r && decide (r ≠ 2) &&
      decide (A a D % r = 0) && check a t D ((r, 1) :: P) M
  | T.x p L t1 t2, D, P, M => decide ((p, L) ∈ P) &&
      check a t1 ((p, L) :: D) (P.erase (p, L)) M &&
      check a t2 D ((p, L + 1) :: P.erase (p, L)) M
  | T.w q t1 t2, D, P, M => decide (M ≤ q) &&
      (List.range (q - M)).all (fun i => decide (M + i ∈ keys D) || decide (M + i ∈ keys P) ||
        notPrimeB (M + i)) &&
      check a t1 D ((q, 1) :: P) (q + 1) && check a t2 D P (q + 1)

theorem v2_dvd : ∀ (f m : ℕ), 2 ^ v2 f m ∣ m := by
  intro f
  induction f with
  | zero => intro m; simp [v2]
  | succ f ih =>
    intro m
    rw [v2]
    split_ifs with h
    · have h1 := ih (m / 2)
      have h2 : m / 2 * 2 = m := by omega
      rw [pow_succ]
      calc 2 ^ v2 f (m / 2) * 2 ∣ m / 2 * 2 := mul_dvd_mul_right h1 2
        _ = m := h2
    · simp

theorem isPrimeB_sound {r : ℕ} (h : isPrimeB r = true) : r.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [Nat.prime_def_lt]
  refine ⟨h.1, fun m hm hd => ?_⟩
  have h2 := h.2 m (List.mem_range.mpr hm)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [zero_dvd_iff] at hd
      have := h.1
      omega
    · omega
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h2

theorem notPrimeB_sound {r : ℕ} (h : notPrimeB r = true) : ¬ r.Prime := by
  unfold notPrimeB at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, h2⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
  intro hp
  have hdr : d < r := List.mem_range.mp hd
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h2.2) with h3 | h3 <;> omega

theorem nodupB_sound : ∀ l : List ℕ, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons y l ih =>
    intro h
    rw [nodupB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

/-- The odd primes of `n`. -/
def O (n : ℕ) : Finset ℕ := n.primeFactors.erase 2

/-- The component of `n` at the prime `p`. -/
def g (n p : ℕ) : ℕ := p ^ n.factorization p

theorem mem_O {n p : ℕ} (h : p ∈ O n) : p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ n ≠ 0 := by
  unfold O at h
  rw [Finset.mem_erase, Nat.mem_primeFactors] at h
  exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩

theorem fact_pos {n p : ℕ} (h : p ∈ O n) : 1 ≤ n.factorization p :=
  (mem_O h).1.factorization_pos_of_dvd (mem_O h).2.2.2 (mem_O h).2.2.1

theorem g_pos {n p : ℕ} (h : p ∈ O n) : 0 < g n p := pow_pos (mem_O h).1.pos _

theorem g_odd {n p : ℕ} (h : p ∈ O n) : ¬ 2 ∣ g n p := by
  intro h2
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (mem_O h).1).mp h3
  exact (mem_O h).2.1 h4.symm

theorem le_g {n p : ℕ} (h : p ∈ O n) : p ≤ g n p := by
  unfold g
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (mem_O h).1.pos (fact_pos h)

theorem eqn {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (2 ^ n.factorization 2 + 1) * ∏ p ∈ O n, (g n p + 1) = 2 * n ∧
    2 * n = 2 ^ (n.factorization 2 + 1) * ∏ p ∈ O n, g n p ∧
    n = 2 ^ n.factorization 2 * ∏ p ∈ O n, g n p := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have h2 := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.two_mem_primeFactors_of_unitaryPerfect hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod (n := n) hpos.ne'
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self (n := n) hpos.ne'
  rw [hsum] at hprod
  rw [← Finset.mul_prod_erase _ _ h2] at hprod
  rw [← Finset.mul_prod_erase _ _ h2] at hself
  have hs : ∏ p ∈ O n, (g n p + 1) = ∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x) :=
    Finset.prod_congr rfl (fun p _ => by simp only [g, add_comm])
  have hg : ∏ p ∈ O n, g n p = ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x := rfl
  rw [hs, hg]
  refine ⟨?_, ?_, hself.symm⟩
  · rw [hprod]; ring
  · rw [pow_succ]
    calc 2 * n = 2 * (2 ^ n.factorization 2 * ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x) :=
          congrArg (fun z => 2 * z) hself.symm
      _ = _ := by ring

theorem list_prod_keys (D : List (ℕ × ℕ)) (F : ℕ × ℕ → ℕ) (G : ℕ → ℕ)
    (h : ∀ y ∈ D, F y = G y.1) (hnd : (keys D).Nodup) :
    (D.map F).prod = ∏ p ∈ (keys D).toFinset, G p := by
  rw [List.prod_toFinset G hnd]
  unfold keys
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left h)

theorem prodS_eq {n : ℕ} {D : List (ℕ × ℕ)}
    (hD : ∀ y ∈ D, y.1 ∈ O n ∧ n.factorization y.1 = y.2) (hnd : (keys D).Nodup) :
    prodS D = ∏ p ∈ (keys D).toFinset, (g n p + 1) :=
  list_prod_keys D _ _ (fun y hy => by simp only [g, (hD y hy).2]) hnd

theorem prodX_eq {n : ℕ} {D : List (ℕ × ℕ)}
    (hD : ∀ y ∈ D, y.1 ∈ O n ∧ n.factorization y.1 = y.2) (hnd : (keys D).Nodup) :
    prodX D = ∏ p ∈ (keys D).toFinset, g n p :=
  list_prod_keys D _ _ (fun y hy => by simp only [g, (hD y hy).2]) hnd

theorem keys_sub {n : ℕ} {D : List (ℕ × ℕ)} (hD : ∀ y ∈ D, y.1 ∈ O n) :
    (keys D).toFinset ⊆ O n := by
  intro p hp
  rw [List.mem_toFinset] at hp
  unfold keys at hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
  exact hD y hy

theorem mem_keys {D : List (ℕ × ℕ)} {y : ℕ × ℕ} (h : y ∈ D) : y.1 ∈ keys D :=
  List.mem_map_of_mem h

theorem A_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D : List (ℕ × ℕ)}
    (hD : ∀ y ∈ D, y.1 ∈ O n ∧ n.factorization y.1 = y.2) (hnd : (keys D).Nodup) :
    A (n.factorization 2) D ∣ 2 * n := by
  rw [← (eqn hn).1]
  unfold A
  rw [prodS_eq hD hnd]
  exact mul_dvd_mul_left _
    (Finset.prod_dvd_prod_of_subset _ _ _ (keys_sub (fun y hy => (hD y hy).1)))

theorem mem_O_of_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (h2 : r ≠ 2)
    (hd : r ∣ 2 * n) : r ∈ O n := by
  have hn0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  unfold O
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) h2
  · exact Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hr, h, hn0⟩⟩

/-- The product over the listed components never exceeds its target, and equality means that all odd
primes are listed. -/
theorem cmp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D : List (ℕ × ℕ)}
    (hD : ∀ y ∈ D, y.1 ∈ O n ∧ n.factorization y.1 = y.2) (hnd : (keys D).Nodup) :
    A (n.factorization 2) D ≤ B (n.factorization 2) D ∧
    (A (n.factorization 2) D = B (n.factorization 2) D → O n ⊆ (keys D).toFinset) := by
  have hsub : (keys D).toFinset ⊆ O n := keys_sub (fun y hy => (hD y hy).1)
  obtain ⟨h1, h2, -⟩ := eqn hn
  have hn0 : 0 < n := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1
  have hS := Finset.prod_sdiff (f := fun p => g n p + 1) hsub
  have hG := Finset.prod_sdiff (f := fun p => g n p) hsub
  have hA : A (n.factorization 2) D * ∏ p ∈ O n \ (keys D).toFinset, (g n p + 1) = 2 * n := by
    unfold A
    rw [prodS_eq hD hnd, ← h1, ← hS]
    ring
  have hB : B (n.factorization 2) D * ∏ p ∈ O n \ (keys D).toFinset, g n p = 2 * n := by
    unfold B
    rw [prodX_eq hD hnd, h2, ← hG]
    ring
  have hGpos : 0 < ∏ p ∈ O n \ (keys D).toFinset, g n p :=
    Finset.prod_pos (fun p hp => g_pos (Finset.mem_sdiff.mp hp).1)
  have hle : ∏ p ∈ O n \ (keys D).toFinset, g n p ≤ ∏ p ∈ O n \ (keys D).toFinset, (g n p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have h3 := mul_lt_mul_of_pos_right hlt hGpos
    have h4 := Nat.mul_le_mul (le_refl (A (n.factorization 2) D)) hle
    omega
  · intro hAB p hp
    by_contra hnot
    have hne : (O n \ (keys D).toFinset).Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hnot⟩⟩
    have hlt : ∏ p ∈ O n \ (keys D).toFinset, g n p < ∏ p ∈ O n \ (keys D).toFinset, (g n p + 1) :=
      Finset.prod_lt_prod_of_nonempty (fun p hp => g_pos (Finset.mem_sdiff.mp hp).1)
        (fun _ _ => Nat.lt_succ_self _) hne
    have hApos : 0 < A (n.factorization 2) D := by
      rcases Nat.eq_zero_or_pos (A (n.factorization 2) D) with h0 | h0
      · rw [h0, zero_mul] at hA
        omega
      · exact h0
    have h3 := mul_lt_mul_of_pos_left hlt hApos
    rw [hAB] at h3 hA
    omega

structure Inv (n : ℕ) (D P : List (ℕ × ℕ)) (M : ℕ) : Prop where
  hD : ∀ y ∈ D, y.1 ∈ O n ∧ n.factorization y.1 = y.2
  hP : ∀ y ∈ P, y.1 ∈ O n ∧ y.2 ≤ n.factorization y.1
  hM : ∀ r ∈ O n, r < M → r ∈ keys D ∨ r ∈ keys P

theorem even_s {n p : ℕ} (h : p ∈ O n) : 2 ∣ g n p + 1 := by
  have := g_odd h
  omega

theorem two_pow_card_dvd {n : ℕ} {K : Finset ℕ} (hK : K ⊆ O n) :
    2 ^ K.card ∣ ∏ p ∈ K, (g n p + 1) := by
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => even_s (hK hp))

/-- The product over all odd primes, split into the listed, the pending and the other ones. -/
theorem split3 {n : ℕ} {D P : List (ℕ × ℕ)} {M : ℕ} (hI : Inv n D P M)
    (hnd : (keys D ++ keys P).Nodup) (F : ℕ → ℕ) :
    ∏ p ∈ O n, F p = (∏ p ∈ (keys D).toFinset, F p) * (∏ p ∈ (keys P).toFinset, F p) *
      ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), F p := by
  have hsD : (keys D).toFinset ⊆ O n := keys_sub (fun y hy => (hI.hD y hy).1)
  have hsP : (keys P).toFinset ⊆ O n := keys_sub (fun y hy => (hI.hP y hy).1)
  have hdis : Disjoint (keys D).toFinset (keys P).toFinset := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact (List.disjoint_of_nodup_append hnd) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  rw [← Finset.prod_union hdis, mul_comm]
  exact (Finset.prod_sdiff (Finset.union_subset hsD hsP)).symm

theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D P : List (ℕ × ℕ)} {M : ℕ}
    (hI : Inv n D P M) (hnd : (keys D ++ keys P).Nodup) (f : ℕ) :
    v2 f (prodS D) + P.length + (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card ≤
      n.factorization 2 + 1 := by
  have hndD : (keys D).Nodup := hnd.of_append_left
  have hndP : (keys P).Nodup := hnd.of_append_right
  have hsP : (keys P).toFinset ⊆ O n := keys_sub (fun y hy => (hI.hP y hy).1)
  obtain ⟨h1, h2, -⟩ := eqn hn
  have d1 : 2 ^ v2 f (prodS D) ∣ ∏ p ∈ (keys D).toFinset, (g n p + 1) := by
    rw [← prodS_eq hI.hD hndD]
    exact v2_dvd _ _
  have hcard : (keys P).toFinset.card = P.length := by
    rw [List.toFinset_card_of_nodup hndP]
    simp [keys]
  have d2 : 2 ^ P.length ∣ ∏ p ∈ (keys P).toFinset, (g n p + 1) := by
    rw [← hcard]
    exact two_pow_card_dvd hsP
  have d3 := two_pow_card_dvd (n := n) (K := O n \ ((keys D).toFinset ∪ (keys P).toFinset))
    Finset.sdiff_subset
  have d4 : 2 ^ (v2 f (prodS D) + P.length +
      (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card) ∣ ∏ p ∈ O n, (g n p + 1) := by
    rw [split3 hI hnd (fun p => g n p + 1), pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul d1 d2) d3
  have d5 : 2 ^ (v2 f (prodS D) + P.length +
      (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card) ∣
      2 ^ (n.factorization 2 + 1) * ∏ p ∈ O n, g n p := by
    rw [← h2, ← h1]
    exact Dvd.dvd.mul_left d4 _
  have hc : Nat.Coprime (2 ^ (v2 f (prodS D) + P.length +
      (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card)) (∏ p ∈ O n, g n p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right (fun p hp =>
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (g_odd hp)))
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hc.dvd_of_dvd_mul_right d5)

theorem arith (a b s1 x1 g1 l1 : ℕ) (h2 : (a + 1) * b ≤ a * (b + 1)) (h1 : s1 * x1 ≤ g1 * l1) :
    (a + 1) * s1 * (b * x1) ≤ a * g1 * ((b + 1) * l1) := by
  calc (a + 1) * s1 * (b * x1) = ((a + 1) * b) * (s1 * x1) := by ring
    _ ≤ (a * (b + 1)) * (g1 * l1) := Nat.mul_le_mul h2 h1
    _ = a * g1 * ((b + 1) * l1) := by ring

theorem list_ineq (n : ℕ) : ∀ P : List (ℕ × ℕ), (∀ y ∈ P, y.1 ^ y.2 ≤ g n y.1) →
    (P.map (fun y => g n y.1 + 1)).prod * prodX P ≤ (P.map (fun y => g n y.1)).prod * prodS P := by
  intro P
  induction P with
  | nil => intro _; simp [prodX, prodS]
  | cons y P ih =>
    intro h
    have h0 := h y List.mem_cons_self
    have h1 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [prodX, prodS, List.map_cons, List.prod_cons] at h1 ⊢
    have h2 : (g n y.1 + 1) * y.1 ^ y.2 ≤ g n y.1 * (y.1 ^ y.2 + 1) := by nlinarith
    exact arith _ _ _ _ _ _ h2 h1

/-- The upper bound: pending primes contribute at most their bound, each further prime at most
`(M + 1) / M`, and there are at most `k` further primes. -/
theorem under {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D P : List (ℕ × ℕ)} {M : ℕ}
    (hI : Inv n D P M) (hnd : (keys D ++ keys P).Nodup) (k : ℕ)
    (hk : (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card ≤ k) :
    B (n.factorization 2) D * prodX P * M ^ k ≤ A (n.factorization 2) D * prodS P * (M + 1) ^ k := by
  have hndD : (keys D).Nodup := hnd.of_append_left
  have hndP : (keys P).Nodup := hnd.of_append_right
  obtain ⟨h1, h2, -⟩ := eqn hn
  have hsP : (keys P).toFinset ⊆ O n := keys_sub (fun y hy => (hI.hP y hy).1)
  have hSP : ∏ p ∈ (keys P).toFinset, (g n p + 1) = (P.map (fun y => g n y.1 + 1)).prod :=
    (list_prod_keys P _ _ (fun _ _ => rfl) hndP).symm
  have hGP : ∏ p ∈ (keys P).toFinset, g n p = (P.map (fun y => g n y.1)).prod :=
    (list_prod_keys P _ _ (fun _ _ => rfl) hndP).symm
  have hE : A (n.factorization 2) D * ((P.map (fun y => g n y.1 + 1)).prod *
      ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), (g n p + 1)) =
      B (n.factorization 2) D * ((P.map (fun y => g n y.1)).prod *
      ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) := by
    have e1 : A (n.factorization 2) D * ((P.map (fun y => g n y.1 + 1)).prod *
        ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), (g n p + 1)) = 2 * n := by
      rw [← h1, split3 hI hnd (fun p => g n p + 1), ← hSP]
      unfold A
      rw [prodS_eq hI.hD hndD]
      ring
    have e2 : B (n.factorization 2) D * ((P.map (fun y => g n y.1)).prod *
        ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) = 2 * n := by
      rw [h2, split3 hI hnd (fun p => g n p), ← hGP]
      unfold B
      rw [prodX_eq hI.hD hndD]
      ring
    rw [e1, e2]
  have hl : (P.map (fun y => g n y.1 + 1)).prod * prodX P ≤
      (P.map (fun y => g n y.1)).prod * prodS P :=
    list_ineq n P (fun y hy => Nat.pow_le_pow_right (mem_O (hI.hP y hy).1).1.pos (hI.hP y hy).2)
  have hR : ∀ r ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), M ≤ g n r := by
    intro r hr
    rw [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hr
    have h3 : ¬ r < M := fun h4 => hr.2 (hI.hM r hr.1 h4)
    have h5 := le_g hr.1
    omega
  have hr1 : (∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), (g n p + 1)) *
      M ^ (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card ≤
      (∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) *
      (M + 1) ^ (O n \ ((keys D).toFinset ∪ (keys P).toFinset)).card := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun r hr => ?_)
    have := hR r hr
    nlinarith
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hr2 : (∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), (g n p + 1)) * M ^ k ≤
      (∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) * (M + 1) ^ k := by
    rw [he, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hr1 (Nat.pow_le_pow_left (Nat.le_succ M) e)
  have hpos : 0 < (P.map (fun y => g n y.1)).prod *
      ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p := by
    rw [← hGP]
    exact Nat.mul_pos (Finset.prod_pos (fun p hp => g_pos (hsP hp)))
      (Finset.prod_pos (fun p hp => g_pos (Finset.mem_sdiff.mp hp).1))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc B (n.factorization 2) D * prodX P * M ^ k * ((P.map (fun y => g n y.1)).prod *
        ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p)
      = B (n.factorization 2) D * ((P.map (fun y => g n y.1)).prod *
        ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) * (prodX P * M ^ k) := by ring
    _ = A (n.factorization 2) D * (((P.map (fun y => g n y.1 + 1)).prod * prodX P) *
        ((∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), (g n p + 1)) * M ^ k)) := by
        rw [← hE]; ring
    _ ≤ A (n.factorization 2) D * (((P.map (fun y => g n y.1)).prod * prodS P) *
        ((∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) * (M + 1) ^ k)) :=
        Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul hl hr2)
    _ = A (n.factorization 2) D * prodS P * (M + 1) ^ k * ((P.map (fun y => g n y.1)).prod *
        ∏ p ∈ O n \ ((keys D).toFinset ∪ (keys P).toFinset), g n p) := by ring

theorem dead_sound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {D P : List (ℕ × ℕ)} {M : ℕ}
    (hI : Inv n D P M) (hnd : (keys D ++ keys P).Nodup)
    (h : deadB (n.factorization 2) D P M = true) : False := by
  have hndD : (keys D).Nodup := hnd.of_append_left
  have hb := budget hn hI hnd (n.factorization 2 + 2)
  unfold deadB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · omega
  · exact absurd (cmp hn hI.hD hndD).1 (not_le.mpr h)
  · obtain ⟨hAB, hlen⟩ := h
    have hsub := (cmp hn hI.hD hndD).2 hAB
    obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hlen
    have h1 : y.1 ∈ keys D := List.mem_toFinset.mp (hsub (hI.hP y hy).1)
    exact (List.disjoint_of_nodup_append hnd) h1 (mem_keys hy)
  · obtain ⟨y, hy, hdiv⟩ := h
    have hq := mem_O (hI.hD y hy).1
    have h1 : y.1 ^ (y.2 + 1) ∣ 2 * n :=
      dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) (A_dvd hn hI.hD hndD)
    have hc : Nat.Coprime (y.1 ^ (y.2 + 1)) 2 :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes hq.1 Nat.prime_two).mpr hq.2.1)
    have h2 : y.1 ^ (y.2 + 1) ∣ n := hc.dvd_of_dvd_mul_left h1
    have h3 := Nat.pow_succ_factorization_not_dvd hq.2.2.2 hq.1
    rw [(hI.hD y hy).2] at h3
    exact h3 h2
  · obtain ⟨r, hr, ⟨⟨⟨⟨h3, hdiv⟩, hpr⟩, hnD⟩, hnP⟩⟩ := h
    have hrO := mem_O_of_dvd hn (isPrimeB_sound hpr) (by omega)
      (dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) (A_dvd hn hI.hD hndD))
    rcases hI.hM r hrO (List.mem_range.mp hr) with h4 | h4
    · exact hnD h4
    · exact hnP h4
  · have hu := under hn hI hnd
      (n.factorization 2 + 1 - (v2 (n.factorization 2 + 2) (prodS D) + P.length)) (by omega)
    exact absurd hu (not_le.mpr h)

theorem sound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ (t : T) (D P : List (ℕ × ℕ)) (M : ℕ), check (n.factorization 2) t D P M = true →
      Inv n D P M → n ∈ [6, 60, 90, 87360] := by
  intro t
  induction t with
  | d =>
    intro D P M h hI
    simp only [check, Bool.and_eq_true] at h
    exact (dead_sound hn hI (nodupB_sound _ h.1) h.2).elim
  | s =>
    intro D P M h hI
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hnd, -⟩, hAB⟩, hmem⟩ := h
    have hndD := nodupB_sound _ hnd
    have hsub := (cmp hn hI.hD hndD).2 hAB
    have heq : (keys D).toFinset = O n :=
      Finset.Subset.antisymm (keys_sub fun y hy => (hI.hD y hy).1) hsub
    have hn' := (eqn hn).2.2
    rw [← heq, ← prodX_eq hI.hD hndD] at hn'
    rw [hn']
    exact hmem
  | f r t ih =>
    intro D P M h hI
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hnd, hpr⟩, hr2⟩, hdiv⟩, hc⟩ := h
    have hndD := nodupB_sound _ hnd
    have hrO := mem_O_of_dvd hn (isPrimeB_sound hpr) hr2
      (dvd_trans (Nat.dvd_of_mod_eq_zero hdiv) (A_dvd hn hI.hD hndD))
    refine ih D ((r, 1) :: P) M hc ⟨hI.hD, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with h1 | h1
      · rw [h1]
        exact ⟨hrO, fact_pos hrO⟩
      · exact hI.hP y h1
    · intro q hq hqM
      rcases hI.hM q hq hqM with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1)
  | x p L t1 t2 ih1 ih2 =>
    intro D P M h hI
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hmem, hc1⟩, hc2⟩ := h
    have hpO : p ∈ O n := (hI.hP (p, L) hmem).1
    have hpL : L ≤ n.factorization p := (hI.hP (p, L) hmem).2
    have hkeys : ∀ q, q ∈ keys P → q = p ∨ q ∈ keys (P.erase (p, L)) := by
      intro q hq
      unfold keys at hq ⊢
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
      by_cases hyp : y = (p, L)
      · left
        rw [hyp]
      · right
        exact List.mem_map_of_mem ((List.mem_erase_of_ne hyp).mpr hy)
    by_cases hL : n.factorization p = L
    · refine ih1 _ _ M hc1 ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with h1 | h1
        · rw [h1]
          exact ⟨hpO, hL⟩
        · exact hI.hD y h1
      · intro y hy
        exact hI.hP y (List.mem_of_mem_erase hy)
      · intro q hq hqM
        rcases hI.hM q hq hqM with h1 | h1
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rcases hkeys q h1 with h2 | h2
          · left
            rw [h2]
            exact List.mem_cons_self
          · exact Or.inr h2
    · refine ih2 _ _ M hc2 ⟨hI.hD, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with h1 | h1
        · rw [h1]
          exact ⟨hpO, Nat.lt_of_le_of_ne hpL (fun h2 => hL h2.symm)⟩
        · exact hI.hP y (List.mem_of_mem_erase h1)
      · intro q hq hqM
        rcases hI.hM q hq hqM with h1 | h1
        · exact Or.inl h1
        · rcases hkeys q h1 with h2 | h2
          · right
            rw [h2]
            exact List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem _ h2)
  | w q t1 t2 ih1 ih2 =>
    intro D P M h hI
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨hMq, hall⟩, hc1⟩, hc2⟩ := h
    have hM' : ∀ r ∈ O n, r < q → r ∈ keys D ∨ r ∈ keys P := by
      intro r hr hrq
      by_cases hrM : r < M
      · exact hI.hM r hr hrM
      · have h1 := hall (r - M) (List.mem_range.mpr (by omega))
        rw [show M + (r - M) = r by omega] at h1
        rcases h1 with (h1 | h1) | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd (mem_O hr).1 (notPrimeB_sound h1)
    by_cases hq : q ∈ O n
    · refine ih1 D _ (q + 1) hc1 ⟨hI.hD, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with h1 | h1
        · rw [h1]
          exact ⟨hq, fact_pos hq⟩
        · exact hI.hP y h1
      · intro r hr hrq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hrq with h1 | h1
        · rcases hM' r hr h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (List.mem_cons_of_mem _ h2)
        · right
          rw [h1]
          exact List.mem_cons_self
    · refine ih2 D P (q + 1) hc2 ⟨hI.hD, hI.hP, ?_⟩
      intro r hr hrq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrq with h1 | h1
      · exact hM' r hr h1
      · exact absurd (h1 ▸ hr) hq

theorem inv0 (n : ℕ) : Inv n [] [] 3 := by
  refine ⟨fun y hy => absurd hy List.not_mem_nil, fun y hy => absurd hy List.not_mem_nil, ?_⟩
  intro r hr h3
  have h1 := (mem_O hr).1.two_le
  have h2 := (mem_O hr).2.1
  omega

def c5 : T :=
  (T.f 3 (T.f 11 (T.x 3 1 (T.x 11 1 T.d (T.w 5 (T.x 5 1 T.d T.d) (T.w 7 (T.x 7 1 T.d T.d)
  T.d))) (T.x 3 2 (T.f 5 (T.x 5 1 (T.x 11 1 T.d (T.w 7 (T.x 7 1 T.d T.d) T.d)) (T.x 11 1 (T.x 5
  2 (T.f 13 T.d) (T.w 7 T.d T.d)) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 T.d) (T.w 7 T.d T.d))) (T.w
  7 T.d T.d))))) (T.x 11 1 (T.x 3 3 (T.f 7 T.d) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 T.d) (T.w 5
  T.d T.d))) (T.w 5 T.d T.d))) (T.x 3 3 (T.f 7 (T.x 7 1 T.d T.d)) (T.x 3 4 (T.f 41 (T.x 41 1
  (T.f 7 (T.x 7 1 T.d T.d)) (T.w 5 T.d T.d))) (T.w 5 T.d T.d))))))))

theorem ok5 : check 5 c5 [] [] 3 = true := by decide +kernel

def c6 : T :=
  (T.f 5 (T.f 13 (T.x 5 1 (T.f 3 (T.x 3 1 (T.x 13 1 (T.f 7 (T.x 7 1 T.s (T.x 7 2 T.d (T.w 11
  (T.x 11 1 T.d T.d) (T.w 17 T.d T.d))))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d)))
  (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)))) (T.x 3 2 T.d (T.x 13 1 (T.f 7 (T.x 7 1 (T.x 3
  3 T.d (T.x 3 4 (T.f 41 T.d) (T.w 11 T.d T.d))) (T.x 3 3 (T.x 7 2 T.d (T.w 11 T.d T.d)) (T.x 7
  2 T.d (T.x 3 4 (T.f 41 (T.x 41 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))))
  (T.x 3 3 (T.f 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d)))) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f
  7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d)))) (T.w 7 T.d T.d))) (T.w 7 (T.x 7 1 T.d T.d)
  T.d))))))) (T.x 13 1 (T.f 7 (T.x 7 1 (T.x 5 2 T.d (T.w 3 (T.x 3 1 T.d T.d) T.d)) (T.x 5 2 T.d
  (T.x 7 2 (T.w 3 (T.x 3 1 (T.w 11 T.d T.d) (T.x 3 2 (T.w 11 T.d T.d) (T.x 3 3 T.d (T.x 3 4
  (T.f 41 T.d) (T.w 11 T.d T.d))))) (T.w 11 T.d T.d)) (T.w 3 (T.x 3 1 (T.w 11 T.d T.d) (T.x 3 2
  (T.w 11 T.d T.d) (T.x 3 3 T.d (T.x 3 4 (T.f 41 T.d) (T.w 11 T.d T.d))))) (T.w 11 T.d
  T.d)))))) (T.x 5 2 (T.w 3 (T.x 3 1 (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)) (T.x 3 2 (T.w 7
  T.d T.d) (T.x 3 3 (T.f 7 T.d) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 T.d) (T.w 7 T.d T.d))) (T.w 7
  T.d T.d))))) (T.w 7 T.d T.d)) (T.w 3 (T.x 3 1 (T.w 7 T.d T.d) (T.x 3 2 (T.w 7 T.d T.d) (T.x 3
  3 (T.f 7 T.d) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 T.d) (T.w 7 T.d T.d))) (T.w 7 T.d T.d)))))
  (T.w 7 T.d T.d)))))))

theorem ok6 : check 6 c6 [] [] 3 = true := by decide +kernel

def c7 : T :=
  (T.f 3 (T.f 43 (T.x 3 1 (T.x 43 1 (T.f 11 (T.x 11 1 T.d (T.w 5 (T.x 5 1 T.d T.d) (T.w 7 (T.x
  7 1 T.d T.d) T.d)))) (T.w 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 T.d (T.x
  7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7
  (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d)))
  (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))))) (T.x 3 2 (T.f 5 (T.x 5 1 (T.x 43 1 (T.f 11
  (T.x 11 1 T.d (T.w 7 (T.x 7 1 T.d T.d) T.d))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d
  T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x
  7 1 T.d (T.x 43 1 (T.f 11 T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))))) (T.x 43 1 (T.f 11 (T.x 11 1
  T.d (T.w 7 T.d T.d))) (T.w 7 T.d T.d)))) (T.x 43 1 (T.f 11 (T.x 11 1 (T.w 7 T.d T.d) (T.w 7
  T.d T.d))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))))) (T.x 3 3 (T.f 7 (T.x 7 1 (T.x 43 1
  T.d (T.w 5 T.d T.d)) (T.x 43 1 (T.f 11 (T.x 11 1 T.d T.d)) (T.x 7 2 (T.f 5 (T.x 5 1 T.d (T.x
  5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) T.d)) (T.w 11 T.d T.d)))) (T.w 5 T.d T.d))))) (T.x 43
  1 (T.f 11 (T.x 11 1 (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 T.d) (T.w 5 T.d T.d))) (T.w 5 T.d T.d))
  (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 (T.x 7 1 T.d T.d)) (T.w 5 T.d T.d))) (T.w 5 T.d T.d))))
  (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 (T.x 7 1 (T.w 5 T.d T.d) (T.x 7 2 (T.f 5 (T.x 5 1 T.d (T.x
  5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) T.d)) (T.w 11 T.d T.d)))) (T.w 5 T.d T.d)))) (T.w 5
  (T.x 5 1 (T.w 7 T.d T.d) T.d) (T.w 7 T.d T.d)))) (T.w 5 (T.x 5 1 (T.w 7 (T.x 7 1 T.d T.d)
  (T.w 11 T.d T.d)) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 T.d T.d)) T.d)) (T.w 7 T.d
  T.d))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d))))))))))

theorem ok7 : check 7 c7 [] [] 3 = true := by decide +kernel

def c8 : T :=
  (T.f 257 (T.w 3 (T.x 3 1 (T.w 5 (T.x 5 1 (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x
  13 1 (T.x 11 2 (T.f 61 T.d) T.d) T.d) T.d)) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w
  19 (T.x 19 1 T.d T.d) (T.w 23 (T.x 23 1 T.d T.d) (T.w 29 (T.x 29 1 T.d T.d) (T.w 31 (T.x 31 1
  T.d T.d) (T.w 37 (T.x 37 1 T.d T.d) (T.w 41 (T.x 41 1 T.d T.d) (T.w 43 (T.x 43 1 T.d T.d)
  (T.w 47 (T.x 47 1 T.d T.d) (T.w 53 (T.x 53 1 T.d T.d) (T.w 59 (T.x 59 1 T.d T.d) (T.w 61 (T.x
  61 1 T.d T.d) (T.w 67 (T.x 67 1 T.d T.d) (T.w 71 (T.x 71 1 T.d T.d) (T.w 73 (T.x 73 1 T.d
  T.d) (T.w 79 (T.x 79 1 T.d T.d) (T.w 83 (T.x 83 1 T.d T.d) (T.w 89 (T.x 89 1 T.d T.d) (T.w 97
  (T.x 97 1 T.d T.d) (T.w 101 (T.x 101 1 T.d T.d) (T.w 103 (T.x 103 1 T.d T.d) (T.w 107 (T.x
  107 1 T.d T.d) (T.w 109 (T.x 109 1 T.d T.d) (T.w 113 (T.x 113 1 T.d T.d) (T.w 127 (T.x 127 1
  T.d T.d) (T.w 131 T.d T.d)))))))))))))))))))))))))) T.d) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19
  (T.x 19 1 T.d T.d) (T.w 23 (T.x 23 1 T.d T.d) T.d))))) (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d
  (T.w 13 (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17
  1 T.d T.d) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1
  T.d T.d) (T.w 19 T.d T.d)))))) (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 T.d (T.w 17 T.d T.d))
  (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)))) (T.w 13 (T.x 13 1 T.d (T.w 17 (T.x 17 1 T.d
  T.d) (T.w 19 T.d T.d))) (T.w 17 (T.x 17 1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d)
  (T.w 23 T.d T.d)))))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2
  (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d T.d) (T.w 11
  T.d T.d))) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d
  T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))))) (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x
  7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)))) (T.w 11 (T.x 11 1 (T.w 13 T.d T.d)
  (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))))) (T.x 3 2 (T.f 5 (T.x 5 1
  (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))))
  (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d
  T.d)))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d
  T.d)))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d
  T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))) (T.x 3 3 (T.f 7 (T.x 7 1 (T.w 5 T.d T.d) (T.x 7
  2 (T.f 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11
  T.d T.d)))) (T.w 5 (T.x 5 1 (T.w 11 T.d T.d) (T.x 5 2 (T.f 13 T.d) T.d)) (T.w 11 T.d T.d)))))
  (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 (T.x 7 1 (T.w 5 T.d T.d) (T.x 7 2 (T.f 5 (T.x 5 1 T.d (T.x
  5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w 5 (T.x 5 1
  (T.w 11 T.d T.d) (T.x 5 2 (T.f 13 T.d) T.d)) (T.w 11 T.d T.d))))) (T.w 5 (T.x 5 1 (T.w 7 (T.x
  7 1 T.d (T.x 7 2 T.d T.d)) (T.w 11 T.d T.d)) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 T.d
  T.d)) T.d)) (T.w 7 T.d T.d))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d))))) (T.w 5 (T.x 5 1
  (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d)) (T.x 5 2 (T.f 13 (T.x
  13 1 (T.f 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 T.d T.d))) (T.w
  7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d)))
  (T.w 11 T.d T.d))))))) (T.w 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w 11
  T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d
  T.d)))) (T.w 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))
  (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))))

theorem ok8 : check 8 c8 [] [] 3 = true := by decide +kernel

def c9 : T :=
  (T.f 3 (T.f 19 (T.x 3 1 T.d (T.x 3 2 T.d (T.x 19 1 (T.f 5 (T.x 5 1 (T.x 3 3 T.d (T.x 3 4 (T.f
  41 (T.x 41 1 T.d (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w
  7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w
  13 T.d T.d))))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.x 3 3 T.d (T.x 3 4 (T.f 41 T.d)
  (T.w 11 T.d T.d))) (T.x 3 3 (T.x 7 2 T.d (T.w 11 T.d T.d)) (T.x 7 2 T.d (T.x 3 4 (T.f 41 (T.x
  41 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))))) (T.x 3 3 (T.f 7 (T.x 7 1 T.d
  (T.x 7 2 T.d (T.w 11 T.d T.d)))) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 (T.x 7 1 T.d (T.x 7 2 T.d
  (T.w 11 T.d T.d)))) (T.w 7 T.d T.d))) (T.w 7 (T.x 7 1 T.d T.d) T.d))))) (T.x 3 3 (T.f 7 (T.x
  7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.x 3 4 (T.f 41 (T.x 41 1
  (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 T.d
  T.d))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d))))))) (T.x 3 3 (T.f 7 (T.x 7 1 (T.w 5 (T.x 5
  1 T.d T.d) (T.w 11 T.d T.d)) (T.x 7 2 (T.f 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11
  T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13
  1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))) (T.x 3 4 (T.f
  41 (T.x 41 1 (T.f 7 (T.x 7 1 (T.w 5 (T.x 5 1 T.d T.d) (T.w 11 T.d T.d)) (T.x 7 2 (T.f 5 (T.x
  5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))
  (T.w 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11
  T.d T.d))) (T.w 11 T.d T.d))))) (T.w 5 (T.x 5 1 (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d
  T.d))) (T.w 11 T.d T.d)) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 T.d (T.x 7 2 (T.w 11 T.d
  T.d) (T.w 11 T.d T.d)))) (T.w 7 T.d T.d))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w
  7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))) (T.w 5 (T.x 5 1 (T.w 7
  (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w 13
  T.d T.d))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d
  T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d
  (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 (T.w 11 T.d
  T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))))))))

theorem ok9 : check 9 c9 [] [] 3 = true := by decide +kernel

def c10 : T :=
  (T.f 5 (T.f 41 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.x 41 1 T.d (T.w 3
  (T.x 3 1 (T.w 11 (T.x 11 1 (T.w 17 T.d T.d) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w
  19 T.d T.d))) (T.x 3 2 T.d (T.x 3 3 T.d (T.x 3 4 (T.w 11 T.d T.d) (T.w 11 T.d T.d))))) (T.w
  11 T.d T.d))) (T.x 41 1 (T.f 3 (T.x 3 1 (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d (T.w 17 T.d T.d))
  (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)))) (T.x 3 2 T.d (T.x 3 3 (T.x 7 2 T.d (T.w 11 T.d
  T.d)) (T.x 7 2 T.d (T.x 3 4 T.d (T.w 11 T.d T.d))))))) (T.x 7 2 T.d (T.w 3 (T.x 3 1 (T.w 11
  (T.x 11 1 (T.w 17 T.d T.d) (T.w 17 T.d T.d)) (T.w 17 T.d T.d)) (T.x 3 2 T.d (T.x 3 3 (T.w 11
  T.d T.d) (T.x 3 4 (T.w 11 T.d T.d) (T.w 11 T.d T.d))))) (T.w 11 T.d T.d)))))) (T.x 41 1 (T.f
  3 (T.f 7 (T.x 3 1 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)) (T.x 7 2 T.d (T.w 11
  (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)))) (T.x 7 1 (T.x 3 2 T.d (T.x 3 3 T.d (T.x 3 4 T.d (T.w
  11 T.d T.d)))) (T.x 3 2 T.d (T.x 3 3 (T.x 7 2 T.d (T.w 11 T.d T.d)) (T.x 7 2 T.d (T.x 3 4 T.d
  (T.w 11 T.d T.d))))))))) (T.w 3 (T.x 3 1 (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 17
  T.d T.d)) (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)))) (T.w 11 (T.x 11 1 (T.w
  17 T.d T.d) (T.w 17 T.d T.d)) (T.w 17 T.d T.d))) (T.x 3 2 T.d (T.x 3 3 (T.f 7 (T.x 7 1 (T.w
  11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d)))) (T.x 3 4 (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w
  11 T.d T.d))) (T.w 11 T.d T.d)) (T.w 7 (T.x 7 1 T.d (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11
  T.d T.d)))))) (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 (T.x
  11 1 T.d T.d) T.d)))))) (T.x 41 1 (T.f 3 (T.f 7 (T.x 3 1 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w
  13 T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))) (T.x 7 2 (T.w 11 (T.x 11 1 T.d
  (T.w 13 (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 (T.w 17 T.d T.d)
  T.d) (T.w 17 T.d T.d))) (T.w 11 (T.x 11 1 T.d (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 (T.w 17 T.d
  T.d) T.d) (T.w 17 T.d T.d))))) (T.x 7 1 (T.x 3 2 (T.w 11 T.d T.d) (T.x 3 3 T.d (T.x 3 4 T.d
  (T.w 11 T.d T.d)))) (T.x 3 2 (T.x 7 2 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)) (T.w 11
  (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))) (T.x 3 3 (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))
  (T.x 7 2 (T.x 3 4 T.d (T.w 11 T.d T.d)) (T.x 3 4 T.d (T.w 11 T.d T.d))))))))) (T.w 3 (T.x 3 1
  (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17
  T.d T.d))) (T.x 7 2 (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1
  (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))) (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d))
  (T.w 13 (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))))) (T.w 11 (T.x 11 1 (T.w 13 (T.x
  13 1 T.d T.d) (T.w 17 T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13
  1 T.d (T.w 17 T.d T.d)) (T.w 17 T.d T.d)))) (T.x 3 2 (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7
  2 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)) (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d)
  (T.w 13 T.d T.d))) (T.x 3 3 (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w
  11 T.d T.d)))) (T.x 3 4 (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11
  T.d T.d))) (T.w 11 T.d T.d)) (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w
  11 T.d T.d))) (T.w 11 T.d T.d)))))) (T.w 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d
  T.d) (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)))))))))

theorem ok10 : check 10 c10 [] [] 3 = true := by decide +kernel

def c11 : T :=
  (T.f 3 (T.f 683 (T.x 3 1 (T.w 5 (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w
  11 (T.x 11 1 T.d (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 (T.x 19 1 T.d T.d) T.d))) (T.w 17 (T.x 17
  1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 (T.x 23 1 T.d T.d) (T.w 29 T.d
  T.d))))) (T.x 7 2 (T.w 11 (T.x 11 1 T.d (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))) (T.w 17
  (T.x 17 1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d)))) (T.w 11 (T.x
  11 1 T.d (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d
  T.d))))))) (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w 17 T.d T.d)) (T.w 17 T.d T.d)) (T.x 7 2
  (T.w 11 (T.x 11 1 T.d (T.w 17 T.d T.d)) (T.w 17 T.d T.d)) (T.w 11 (T.x 11 1 T.d (T.w 17 T.d
  T.d)) (T.w 17 T.d T.d)))) (T.w 11 (T.x 11 1 T.d (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d)
  (T.w 19 T.d T.d)))))) (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 (T.w 17 T.d
  T.d) T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 (T.x 19 1
  T.d T.d) (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))))
  (T.x 7 2 (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d)))
  (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)) (T.w 17 T.d T.d)) (T.w 17 (T.x
  17 1 T.d T.d) (T.w 19 T.d T.d)))) (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 (T.w 17 T.d T.d)
  T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)) (T.w
  17 T.d T.d)) (T.w 17 T.d T.d))))) (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 T.d (T.w 17 T.d
  T.d)) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 T.d (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d)
  (T.w 19 T.d T.d))))))) (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 (T.w 17 (T.x
  17 1 T.d T.d) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17
  1 T.d T.d) (T.w 19 T.d T.d)))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d (T.w 19 (T.x 19 1 T.d
  T.d) (T.w 23 T.d T.d))) (T.w 19 (T.x 19 1 T.d (T.w 23 T.d T.d)) (T.w 23 (T.x 23 1 T.d T.d)
  (T.w 29 T.d T.d)))) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))) (T.w 17 (T.x 17 1 T.d (T.w
  19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))))) (T.x 7 2 T.d (T.w 11 (T.x 11 1
  T.d (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)) (T.w 17 T.d T.d)) (T.w 17
  T.d T.d))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d
  T.d) (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))))))
  (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 T.d (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w
  19 T.d T.d)))) (T.w 13 (T.x 13 1 T.d (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))) (T.w 17
  (T.x 17 1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))))))) (T.x 3 2
  (T.f 5 (T.x 5 1 (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d
  T.d) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d
  T.d) (T.w 19 T.d T.d)))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d (T.w 19 (T.x 19 1 T.d T.d)
  (T.w 23 T.d T.d))) (T.w 19 (T.x 19 1 T.d (T.w 23 T.d T.d)) (T.w 23 (T.x 23 1 T.d T.d) (T.w 29
  T.d T.d)))) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))) (T.w 17 (T.x 17 1 T.d (T.w 19 T.d
  T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d))))) (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d (T.w
  13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)) (T.w 17 T.d T.d)) (T.w 17 T.d
  T.d))) (T.w 13 (T.x 13 1 (T.w 17 (T.x 17 1 T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d)
  (T.w 23 T.d T.d))) (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d)))))) (T.w 11
  (T.x 11 1 T.d (T.w 13 (T.x 13 1 T.d (T.w 17 T.d T.d)) (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d
  T.d)))) (T.w 13 (T.x 13 1 T.d (T.w 17 (T.x 17 1 T.d T.d) (T.w 19 T.d T.d))) (T.w 17 (T.x 17 1
  T.d (T.w 19 T.d T.d)) (T.w 19 (T.x 19 1 T.d T.d) (T.w 23 T.d T.d)))))) (T.x 5 2 (T.f 13 (T.x
  13 1 (T.f 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)) (T.x 7 2 T.d (T.w 11 (T.x
  11 1 (T.w 17 T.d T.d) (T.w 17 T.d T.d)) (T.w 17 T.d T.d))))) (T.w 7 (T.x 7 1 (T.w 11 T.d T.d)
  (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)))) (T.w 11 (T.x 11 1 (T.w 17 T.d
  T.d) (T.w 17 T.d T.d)) (T.w 17 T.d T.d))))) (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w
  13 T.d T.d)) (T.x 7 2 (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13 T.d T.d))
  (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)))) (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d
  T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))))))) (T.x 3 3 (T.f 7 (T.x 7 1 (T.w 5 (T.x
  5 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))) (T.x 5 2 (T.f 13
  (T.x 13 1 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)) (T.x 7 2 (T.f 5 (T.x 5
  1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w
  5 (T.x 5 1 (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 (T.w 17 T.d
  T.d) T.d) (T.w 17 T.d T.d))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))
  (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))) (T.x 3 4 (T.f 41 (T.x 41 1 (T.f 7 (T.x 7 1 (T.w 5
  (T.x 5 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))) (T.x 5 2
  (T.f 13 (T.x 13 1 T.d (T.w 11 T.d T.d))) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)) (T.x 7 2 (T.f 5
  (T.x 5 1 T.d (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d
  T.d)))) (T.w 5 (T.x 5 1 (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13
  1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.w 11 T.d T.d) (T.w
  11 T.d T.d))) (T.w 11 T.d T.d))) (T.w 11 T.d T.d))))) (T.w 5 (T.x 5 1 (T.w 7 (T.x 7 1 (T.w 11
  (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)) (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d
  T.d)))) (T.w 11 (T.x 11 1 (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d)) (T.w 13 (T.x 13 1 T.d
  T.d) T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d)))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7
  (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 T.d
  (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 (T.w 11 T.d
  T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 (T.w 11
  T.d T.d) (T.x 7 2 T.d (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))))))
  (T.w 5 (T.x 5 1 (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 (T.w 13 T.d T.d) (T.w 13 T.d T.d)) (T.w 13
  (T.x 13 1 (T.w 17 T.d T.d) T.d) (T.w 17 T.d T.d))) (T.x 7 2 T.d (T.w 11 (T.x 11 1 (T.w 13
  (T.x 13 1 (T.w 17 T.d T.d) T.d) T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 (T.w 17 T.d T.d)
  T.d) (T.w 17 T.d T.d))))) (T.w 11 (T.x 11 1 (T.w 13 (T.x 13 1 T.d (T.w 17 T.d T.d)) (T.w 17
  T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d))) (T.w 13 (T.x 13 1 T.d (T.w 17 T.d
  T.d)) (T.w 17 T.d T.d)))) (T.x 5 2 (T.f 13 (T.x 13 1 (T.f 7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7
  2 (T.w 11 (T.x 11 1 T.d T.d) (T.w 17 T.d T.d)) (T.w 11 T.d T.d)))) (T.w 7 (T.x 7 1 (T.w 11
  T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1 T.d T.d) T.d)))) (T.w
  7 (T.x 7 1 (T.w 11 T.d T.d) (T.x 7 2 (T.w 11 T.d T.d) (T.w 11 T.d T.d))) (T.w 11 (T.x 11 1
  T.d T.d) (T.w 13 T.d T.d))))) (T.w 7 (T.x 7 1 (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d))
  (T.x 7 2 T.d (T.w 11 (T.x 11 1 T.d T.d) (T.w 13 T.d T.d)))) (T.w 11 (T.x 11 1 (T.w 13 T.d
  T.d) (T.w 13 T.d T.d)) (T.w 13 (T.x 13 1 T.d T.d) (T.w 17 T.d T.d)))))))))))

theorem ok11 : check 11 c11 [] [] 3 = true := by decide +kernel

end OMA.UPN11

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn ha
  by_cases h5 : n.factorization 2 < 5
  · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn h5 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · have key : n ∈ [6, 60, 90, 87360] := by
      have hc : n.factorization 2 = 5 ∨ n.factorization 2 = 6 ∨ n.factorization 2 = 7 ∨ n.factorization 2 = 8 ∨ n.factorization 2 = 9 ∨ n.factorization 2 = 10 ∨ n.factorization 2 = 11 := by omega
      rcases hc with h | h | h | h | h | h | h
      · exact OMA.UPN11.sound hn OMA.UPN11.c5 [] [] 3 (by rw [h]; exact OMA.UPN11.ok5)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c6 [] [] 3 (by rw [h]; exact OMA.UPN11.ok6)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c7 [] [] 3 (by rw [h]; exact OMA.UPN11.ok7)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c8 [] [] 3 (by rw [h]; exact OMA.UPN11.ok8)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c9 [] [] 3 (by rw [h]; exact OMA.UPN11.ok9)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c10 [] [] 3 (by rw [h]; exact OMA.UPN11.ok10)
          (OMA.UPN11.inv0 n)
      · exact OMA.UPN11.sound hn OMA.UPN11.c11 [] [] 3 (by rw [h]; exact OMA.UPN11.ok11)
          (OMA.UPN11.inv0 n)
    simpa using key
