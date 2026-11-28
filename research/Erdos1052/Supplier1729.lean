import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-!
# Forced simple factors for the repeated-prime kernel 5⁴

Let n be unitary perfect with 5⁴ as its only repeated odd prime power. Write
a = v₂(n), assume a ≥ 20 and a ≡ 2 mod 4, and let q be an odd prime factor
of n different from 5 for which 3 divides q + 1. If q is 23, 29, 47 or 59,
then each of 7, 13 and 19 divides n.

The path weights and their edge estimates build on MatriX-'s PR #39114 and
CataP97's uniform supplier bound for Aryan-Poonacha's PR #39239. Here
5 ∣ 2^a + 1 leaves at most three factors of 5 for the simple-prime terms.
Without 19, the factors other than 79 contribute at most (251/250)².
Without 13, any prime p assigned to 7 satisfies p ≥ 97. For q = 23
the first possible prime supplying 23 satisfies p ≥ 137.
-/
namespace FiveFourSupplierFactors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 4 / 3 * (303 / 301) else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 302 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 302) (by norm_num) (hlarge hd) hB (by norm_num [beta])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplierFactors, after beta, beta_bounds, beta_pos.
-- Assumes the same opens as the core proof.
private theorem five_source {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ : ∃ k, a = 2*(2*k+1) := ⟨a/4, by omega⟩
  rw [hk,pow_mul]
  change 2^2+1 ∣ (2^2)^(2*k+1)+1
  simpa only [one_pow] using (show Odd (2*k+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=2^2) (y:=1)

private theorem tightened_budget {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hT : T ⊆ P) : ¬5^4 ∣ ∏ p ∈ T, (p+1) := by
  intro hc
  have hfull : 5^4 ∣ ∏ p ∈ P, (p+1) :=
    hc.trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have hdiv : 5^4*5 ∣ 2^(m+1)*5^4*∏ p ∈ P,p := by
    rw [← E, mul_comm (5^4) 5]
    exact Nat.mul_dvd_mul ((five_source hmod).mul_right _) hfull
  rw [show 2^(m+1)*5^4*∏ p ∈ P,p = 5^4*(2^(m+1)*∏ p ∈ P,p) by ring] at hdiv
  have hrest : 5 ∣ 2^(m+1)*∏ p ∈ P,p := Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv
  have hprime : Nat.Prime 5 := by norm_num
  rcases hprime.dvd_mul.mp hrest with htwo | hp
  · have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow htwo)
    omega
  · obtain ⟨p,hp,hdivp⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hp
    exact h5 ((Nat.prime_dvd_prime_iff_eq hprime (hP p hp).1).mp hdivp ▸ hp)

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 3 := by
  have hb := tightened_budget hP hP5 E hmod hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
private theorem prod_custom {w : ℕ → ℚ} (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ w q ∧ w q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, w q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem custom_budget {w : ℕ → ℚ} {leaf19 : ℚ} (hwpos : ∀ q : ℕ, q.Prime → 1 ≤ w q)
    (hwle : ∀ q : ℕ, q ≠ 3 → w q ≤ beta q) (h19bound : (251/250 : ℚ) ≤ leaf19) {m : ℕ} {P L : Finset ℕ}
    (h19bl : 19 ∈ P → w 19 ≤ leaf19)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hmod : m % 4 = 2) (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, w q ≤ w 79 * leaf19 * (251/250 : ℚ)^1 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, w q ≤ ∏ q ∈ insert 79 U, w q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (by have := hwpos q (hP q (hLP hq)).1; linarith))
      (fun q hq _ => hwpos q (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hmod hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 2 := by omega
  have hp79 : (0 : ℚ) ≤ w 79 := by have := hwpos 79 (by norm_num); linarith
  have hp19 : (0 : ℚ) ≤ leaf19 := by linarith
  have halpha19 := h19bound
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ w q ∧ w q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    have hq3 : q ≠ 3 := fun e => hnm q hqL (e ▸ ⟨2,by decide⟩)
    exact ⟨by have := hwpos q hqP.1; linarith, (hwle q hq3).trans (beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1)⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (w 79) leaf19]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 1 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul (h19bl (hLP (hUL h19))) _ (Finset.prod_nonneg fun q hq => (by have := hwpos q (hP q (hLP (hUL (Finset.mem_of_mem_erase hq)))).1; linarith)) hp19
    exact (prod_custom V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, w q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_custom U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^2 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^1 := by ring
      _ ≤ leaf19 * (251/250)^1 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

/-- Bound the product on all retained paths with separate upper bounds for
the suppliers of 3 and 7 and the contribution of 19 at a terminal vertex. -/
private theorem constrained_cut {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) (hrP : r ∈ P) (hr3 : 3 ∣ r+1)
    (hr35 : 5 ≤ r)
    (b7 b19 br leaf19 : ℚ)
    (h19leaflo : (251/250:ℚ) ≤ leaf19) (h19leafhi : 19 ∈ P → b19 ≤ leaf19)
    (h7b : 8/7 ≤ b7 ∧ b7 ≤ beta 7)
    (h7 : b7 = beta 7 ∨ (∀ p ∈ P, 7 ∣ p+1 → ¬3 ∣ p+1 →
      (8/7:ℚ)*(((p:ℚ)+1)/((p:ℚ)-1)) ≤ b7))
    (h19 : b19 = beta 19 ∨ (b19 = 20/19 ∧ (19 ∣ r+1 ∨ 19 ∉ P)))
    (hbrlo : 1 + 1/(r:ℚ) ≤ br) (hbrhi : br ≤ ((r:ℚ)+1)/((r:ℚ)-1)) (hbrsmall : (4/3:ℚ)*br ≤ 2)
    (hbrstep : br = ((r:ℚ)+1)/((r:ℚ)-1) ∨
      ∀ p ∈ P, r ∣ p+1 → (1 + 1/(r:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) ≤ br)
    (hnum : (1 + 1/(2:ℚ)^20)*(626/625)*
      (((4/3*br*b7*beta 31*beta 127)*(2048/2047))*(beta 79*leaf19*(251/250))) < 2) : False := by
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hrne : r ≠ 79 ∧ r ≠ 157 ∧ r ≠ 313 ∧ r ≠ 31 ∧ r ≠ 127 := by omega
  obtain ⟨hr79,hr157,hr313,hr31,hr127⟩ := hrne
  have hrOld : beta r = ((r:ℚ)+1)/((r:ℚ)-1) := by
    apply beta_default
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> omega
  let w (p : ℕ) : ℚ := if p=3 then 4/3*br else if p=r then br else if p=7 then b7 else if p=19 then b19 else beta p
  have hw3 : w 3 = 4/3*br := by simp [w]
  have hw7 : w 7 = b7 := by simp [w,show (7:ℕ) ≠ r by omega]
  have hw19 : w 19 = b19 := by simp [w,show (19:ℕ) ≠ r by omega]
  have hwr : w r = br := by simp [w,show r ≠ 3 by omega]
  have hw79 : w 79 = beta 79 := by simp [w,Ne.symm hr79]
  have hw157 : w 157 = beta 157 := by simp [w,Ne.symm hr157]
  have hw313 : w 313 = beta 313 := by simp [w,Ne.symm hr313]
  have hw31 : w 31 = beta 31 := by simp [w,Ne.symm hr31]
  have hw127 : w 127 = beta 127 := by simp [w,Ne.symm hr127]
  have h19b : 20/19 ≤ b19 ∧ b19 ≤ beta 19 := by rcases h19 with rfl|⟨rfl,_⟩ <;> norm_num [beta]
  have hwle (p : ℕ) (h3 : p ≠ 3) : w p ≤ beta p := by
    by_cases hr : p=r
    · subst p; rwa [hwr,hrOld]
    by_cases he : p=7
    · subst p; exact hw7 ▸ h7b.2
    by_cases he' : p=19
    · subst p; exact hw19 ▸ h19b.2
    simp [w,h3,hr,he,he']
  have hb1 : 1 ≤ br := by
    have hnonneg : (0:ℚ) ≤ 1/(r:ℚ) := by positivity
    linarith only [hnonneg,hbrlo]
  have hwb (p : ℕ) (hp : 2 ≤ p) :
      1+1/(p:ℚ) ≤ w p ∧ w p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases hp3 : p=3
    · subst p; rw [hw3]
      norm_num
      constructor <;> linarith only [hb1,hbrsmall]
    refine ⟨?_,(hwle p hp3).trans (beta_bounds hp).2⟩
    by_cases hr : p=r
    · subst p; rwa [hwr]
    by_cases he : p=7
    · subst p; rw [hw7]; norm_num; exact h7b.1
    by_cases he' : p=19
    · subst p; rw [hw19]; norm_num; exact h19b.1
    simpa [w,hp3,hr,he,he'] using (beta_bounds hp).1
  have hwge (p : ℕ) (hp : p.Prime) : 1 ≤ w p := by
    have h := (hwb p hp.two_le).1
    have : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
    linarith
  have hs : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ x, x.Prime → x ≠ 2 → x ∉ ({5}:Finset ℕ) → x ∣ p+1 → c ≤ x) →
      w c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*w p ≤ w c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP p hp).1
    have hcp := (hP c hc).1
    have hc2 := (hP c hc).2
    have heq (x : ℕ) (hx : x.Prime) (hx2 : x ≠ 2) (hx5 : x ∉ ({5}:Finset ℕ))
        (hxp : x ∣ p+1) (hxr : x ∣ r+1) := S3 x hx hx2 hx5 p hp r hrP hxp hxr
    by_cases hc3 : c=3
    · subst c
      have hpr := heq 3 (by decide) (by decide) (by decide) hd hr3
      subst p; rw [hw3,hwr]; norm_num
    have hp3 : p ≠ 3 := by
      rintro rfl
      have := hcp.dvd_of_dvd_pow (show c ∣ 2^2 by exact hd)
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_two).mp this)
    by_cases hcr : c=r
    · subst c
      rcases hbrstep with deflt|step
      · exact (hne (hwr.trans deflt)).elim
      · rw [hwr]; exact (mul_le_mul_of_nonneg_left (hwb p hpp.two_le).2 (by positivity)).trans (step p hp hd)
    by_cases hc79 : c=79
    · subst c
      have he := S3 79 (by decide) (by decide) (by decide) p hp 157 h157 hd (by decide)
      subst p; rw [hw79,hw157]; norm_num [beta]
    by_cases hc157 : c=157
    · subst c
      have he := S3 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide)
      subst p; rw [hw157,hw313]; norm_num [beta]
    by_cases hc313 : c=313
    · subst c; exact (S8 313 (by norm_num) (by decide) (by decide) (by norm_num) p hp hd).elim
    by_cases hcSeven : c=7 ∧ b7 ≠ beta 7
    · obtain ⟨rfl, hne7⟩ := hcSeven
      rcases h7 with eq|step
      · exact (hne7 eq).elim
      have hnot : ¬3 ∣ p+1 := by
        intro h3
        have := hmin 3 (by decide) (by decide) (by decide) h3
        omega
      rw [hw7]
      have hstep := (mul_le_mul_of_nonneg_left (hwb p hpp.two_le).2 (by norm_num : (0:ℚ) ≤ 8/7)).trans (step p hp hd hnot)
      norm_num at hstep ⊢
      exact hstep
    have hdef : w c = beta c := by
      by_cases hc7 : c=7
      · subst c; rw [hw7]
        by_contra hne'
        exact hcSeven ⟨rfl,hne'⟩
      by_cases hc19 : c=19
      · subst c; rw [hw19]
        rcases h19 with eq|⟨_,hdiv|habs⟩
        · exact eq
        · have he := heq 19 (by decide) (by decide) (by decide) hd hdiv
          have := hmin 3 (by decide) (by decide) (by decide) (he ▸ hr3); omega
        · exact (habs hc).elim
      simp [w,hc3,hcr,hc7,hc19]
    rw [hdef]
    have hmin3 := hmin 3 (by decide) (by decide) (by decide)
    have hc5 : c ≠ 5 := fun he => h5 (he ▸ hc)
    have hcl : 5 ≤ c := by
      have := hcp.two_le
      by_contra! hlt; interval_cases c <;> first | contradiction | norm_num at hcp
    have hh := beta_edge hpp (hP p hp).2 (fun he => h5 (he ▸ hp)) hmin3
      (fun ha => by have := hmin3 ha; omega) hcp hc2 hd hc79 hc157 hc313
    exact (mul_le_mul_of_nonneg_left (hwle p hp3) (by positivity)).trans hh
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK54 (by norm_num) E w (fun p hp => hwb p (hP p hp).1.two_le) hs
  let M := L.filter (fun q => ∃ k : ℕ, q+1 = 2^k)
  let Z := L.filter (fun q => ¬∃ k : ℕ, q+1 = 2^k)
  have hm := mersenne_bound w M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨lt_of_lt_of_le (by decide : (0:ℚ)<1) (hwge q (hP q (hLP (Finset.mem_filter.mp hq).1)).1),
      (hwb q (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩)
    ⟨hwge 3 (by decide),hwge 7 (by decide),hwge 31 (by decide),hwge 127 (by decide)⟩
  have hz := custom_budget hwge hwle h19leaflo (fun h19P => by rw [hw19]; exact h19leafhi h19P)
    hP h5 E hmod ((Finset.filter_subset _ _).trans hLP : Z ⊆ P) h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L,w q ≤ ((w 3*w 7*w 31*w 127)*(2048/2047))*(w 79*leaf19*(251/250)^1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q+1=2^k) w]
    have hn3 : 0 ≤ w 3 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 3 (by decide))
    have hn7 : 0 ≤ w 7 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 7 (by decide))
    have hn31 : 0 ≤ w 31 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 31 (by decide))
    have hn127 : 0 ≤ w 127 := le_trans (by norm_num : (0:ℚ) ≤ 1) (hwge 127 (by norm_num))
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (by have := hwge q (hP q (hLP (Finset.mem_filter.mp hq).1)).1; linarith))
      (by positivity)
  have hpower : (2:ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by decide) ha
  have htime : 1 + 1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hmain' : (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(626/625)*∏ q ∈ L,w q := by norm_num at hmain ⊢; exact hmain
  have htotal := hmain'.trans (mul_le_mul (mul_le_mul_of_nonneg_right htime (by norm_num : (0:ℚ) ≤ 626/625))
    hprod (Finset.prod_nonneg fun q hq => (by have := hwge q (hP q (hLP hq)).1; linarith)) (by positivity))
  rw [hw3,hw7,hw79,hw31,hw127,pow_one] at htotal
  exact (not_lt_of_ge htotal) hnum
private theorem required_factors {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hmod : a % 4 = 2) (hrP : r ∈ P) (hr3 : 3 ∣ r+1)
    (hset : r ∈ ({23,29,47,59} : Finset ℕ)) : 7 ∈ P ∧ 13 ∈ P ∧ 19 ∈ P := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hset
  have h19 : 19 ∈ P := by
    by_contra habs
    rcases hset with rfl|rfl|rfl|rfl
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) (beta 7) (beta 19) (24/22) (251/250)
        (by norm_num) (fun h => (habs h).elim) (by norm_num [beta]) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) (beta 7) (beta 19) (30/28) (251/250)
        (by norm_num) (fun h => (habs h).elim) (by norm_num [beta]) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) (beta 7) (beta 19) (48/46) (251/250)
        (by norm_num) (fun h => (habs h).elim) (by norm_num [beta]) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) (beta 7) (beta 19) (60/58) (251/250)
        (by norm_num) (fun h => (habs h).elim) (by norm_num [beta]) (Or.inl rfl) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
  have h13 : 13 ∈ P := by
    by_contra habs
    have hstep7 (p : ℕ) (hp : p ∈ P) (hdiv : 7 ∣ p+1) (hno : ¬3 ∣ p+1) :
        (8/7:ℚ)*(((p:ℚ)+1)/((p:ℚ)-1)) ≤ (8/7)*(98/96) := by
      have hb : 97 ≤ p := by
        obtain ⟨k,hk⟩ := hdiv
        by_contra! hsmall
        have hkbound : k ≤ 13 := by omega
        have hform : p = 7*k-1 := by omega
        have hpp := (hP p hp).1
        have hn13 : p ≠ 13 := fun he => habs (he ▸ hp)
        rw [hform] at hpp hno hn13
        interval_cases k <;> first | (norm_num at hpp; done) | (norm_num at hno; done) | (norm_num at hn13; done)
      have hh := B_anti (a:=97) (b:=p) (by decide) hb
      have hmt : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 98/96 := by norm_num at hh ⊢; exact hh
      exact mul_le_mul_of_nonneg_left hmt (by norm_num)
    rcases hset with rfl|rfl|rfl|rfl
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) ((8/7)*(98/96)) (beta 19) ((1+1/23)*(138/136)) (beta 19)
        (by norm_num [beta]) (fun _ => le_rfl) (by norm_num [beta]) (Or.inr hstep7) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · right; intro p hp hd
        have hb : 137 ≤ p := by
          obtain ⟨k,hk⟩ := hd
          by_contra! hsmall
          have hkbound : k ≤ 5 := by omega
          have hform : p = 23*k-1 := by omega
          have hp' := (hP p hp).1
          rw [hform] at hp'
          interval_cases k <;> norm_num at hp'
        have hh := B_anti (a:=137) (b:=p) (by decide) hb
        have hmt : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 138/136 := by norm_num at hh ⊢; exact hh
        exact mul_le_mul_of_nonneg_left hmt (by norm_num)
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) ((8/7)*(98/96)) (beta 19) (30/28) (beta 19)
        (by norm_num [beta]) (fun _ => le_rfl) (by norm_num [beta]) (Or.inr hstep7) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) ((8/7)*(98/96)) (beta 19) (48/46) (beta 19)
        (by norm_num [beta]) (fun _ => le_rfl) (by norm_num [beta]) (Or.inr hstep7) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
    · apply constrained_cut hP h5 E ha hmod hrP hr3 (by decide) ((8/7)*(98/96)) (beta 19) (60/58) (beta 19)
        (by norm_num [beta]) (fun _ => le_rfl) (by norm_num [beta]) (Or.inr hstep7) (Or.inl rfl)
        (by norm_num) (by norm_num) (by norm_num)
      · left; norm_num
      · norm_num [beta]
  obtain ⟨S1,-⟩ := facts hP hK54 E
  exact ⟨S1 7 (by decide) (by decide) (by decide) 13 h13 (by decide),h13,h19⟩

theorem required_factors_of_unitaryPerfect {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hmod : padicValNat 2 n % 4 = 2) (hq : q.Prime) (hqd : q ∣ n)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q+1)
    (hqset : q ∈ ({23,29,47,59}:Finset ℕ)) : 7*13*19 ∣ n := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ)) := by
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨⟨hq2,Nat.mem_primeFactors.mpr ⟨hq,hqd,h.2.ne'⟩⟩,hq5⟩
  obtain ⟨h7,h13,h19⟩ := required_factors hP h5 E ha hmod hqP hq3 hqset
  have hd (p : ℕ) (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5}:Finset ℕ))) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (7*13) 19)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 7 13) (hd 7 h7) (hd 13 h13)) (hd 19 h19)

end FiveFourSupplierFactors
#print axioms FiveFourSupplierFactors.required_factors_of_unitaryPerfect
