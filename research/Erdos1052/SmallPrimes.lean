import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

import Mathlib



/-! Auxiliary results for the 11, 13, 17, 19 branch of Erdős 1052. The main bound on v₂(n) remains open. -/

/-! A forced simple prime in the unitary-perfect-number balance equation. -/

namespace ForcedSeven

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one master_gen mersenne_bound
  one_add_le_B two_pow_of_no_odd_prime facts not_two_pow_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 table_finish table_finish_skip)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8/5 else if p = 5 then 6/5 else if p = 7 then 1 else (p+1)/(p-1 : ℚ)

private lemma noSeven_bound {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz7 : 7 ≤ z) (hm : m % 4 = 2) (h7 : 7 ∉ P)
    (E : (2^m+1) * (1+z^e) * ∏ p ∈ P, (p+1) = 2^(m+1) * z^e * ∏ p ∈ P, p) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z) ∧
      (2 : ℚ) ≤ (1+1/(2:ℚ)^m) * (((1+z^e:ℕ):ℚ)/((z^e:ℕ):ℚ)) *
        ((8/5 * (16/15) * (64/63) * (2048/2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x+1), (((x:ℚ)+1)/((x:ℚ)-1))) := by
  classical
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z^e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have bounds (p) (hp : p ∈ P) : 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have hne : p ≠ 7 := fun h => h7 (h ▸ hp)
    by_cases h : p=3
    · subst p; norm_num [weight]
    by_cases h' : p=5
    · subst p; norm_num [weight]
    simpa [weight,h,h',hne] using one_add_le_B (hP p hp).1.two_le
  obtain ⟨L,hLP,hleaf,hmain⟩ := master_gen hP hK (pow_pos hz.pos _) E weight bounds (by
    intro p hp c hc hd _ hne
    have hne7 : c ≠ 7 := fun h => h7 (h ▸ hc)
    by_cases h : c=3
    · subst c
      have hp5 := h3 p hp hd
      subst p; norm_num [weight]
    by_cases h' : c=5
    · subst c; exact (h5 p hp hd).elim
    exact (hne (by simp [weight,h,h',hne7])).elim)
  have endLeaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hleaf x hx c hc h2 hd)
  refine ⟨L,hLP,endLeaf,hmain.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have pos (x) (hx : x ∈ L) : 0 < weight x := lt_of_lt_of_le (by positivity) (bounds x (hLP hx)).1
  have mBound := mersenne_bound weight (L.filter (fun x => ¬ z ∣ x+1))
    (fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1)
    (fun x hx => two_pow_of_no_odd_prime (fun c hc h2 hd =>
      (Finset.mem_filter.mp hx).2 (endLeaf x (Finset.mem_filter.mp hx).1 c hc h2 hd ▸ hd)))
    (fun x hx => ⟨pos x (Finset.mem_filter.mp hx).1, (bounds x (hLP (Finset.mem_filter.mp hx).1)).2⟩)
    (by norm_num [weight])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x+1) weight, mul_comm]
  apply mul_le_mul _ _ (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le) (by norm_num)
  · exact mBound.trans (le_of_eq (by norm_num [weight]))
  · exact Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bounds x (hLP (Finset.mem_filter.mp hx).1)).2)

/-- A unique repeated odd prime z ≥ 11 forces 7 | n whenever v₂(n) ≥ 10 is 2 modulo 4. -/
theorem seven_dvd_large {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz11 : 11 ≤ z)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (hmod : padicValNat 2 n % 4 = 2) (ha : 10 ≤ padicValNat 2 n) : 7 ∣ n := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((single z).mpr rfl).2.2
  by_contra h7
  have off : 7 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) := fun mem =>
    h7 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1))
  have bound := noSeven_bound hP hz (by omega) hmod off E
  by_cases h17 : 17 ≤ z
  · exact table_finish hP hz (by norm_num) h17 ha he (by norm_num) bound (by norm_num)
  have hcases : z=11 ∨ z=13 := by
    interval_cases z <;> norm_num at *
  rcases hcases with rfl | rfl <;>
    exact table_finish_skip (s:=1) hP hz (by norm_num)
      (fun k hk hk' => by interval_cases k; decide)
      ha he (by norm_num) bound (by norm_num)


/-- A unique repeated odd prime z ≥ 11 forces 7 | n throughout the class v₂(n) = 2 mod 4. -/
theorem seven_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz11 : 11 ≤ z)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (hmod : padicValNat 2 n % 4 = 2) : 7 ∣ n := by
  classical
  by_cases ha : 10 ≤ padicValNat 2 n
  · exact seven_dvd_large h hz hz11 single hmod ha
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨h3,h5,_,_⟩ := setup5 hP hz (by omega) E hmod
  have hK : ∀ c : ℕ, c.Prime → c ∣ z^(n.factorization z) → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨fromSum,fromSeed,_⟩ := facts hP hK E
  by_contra h7
  have off : 7 ∉ P := fun mem =>
    h7 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp mem).1))
  rcases (show padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 by omega) with hm | hm
  · have hpow : ¬ 2 ∣ z^n.factorization z := fun hd =>
      (by omega : 2 ≠ z) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd))
    have hd := not_two_pow_dvd hP hpow E
    rw [hm] at hd
    apply hd
    have hsmall : ({3,5} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h5x
      · exact h3
      · exact (Finset.mem_singleton.mp h5x).symm ▸ h5
    have h24 := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hsmall
    norm_num at h24
    have heven : Odd (z^n.factorization z) := (hz.odd_of_ne_two (by omega)).pow
    have h2 : 2 ∣ 1+z^n.factorization z := by obtain ⟨u,hu⟩ := heven; omega
    simpa [Nat.mul_assoc, P] using (show 16 ∣ (2^2+1) * ((1+z^n.factorization z) * ∏ p ∈ P, (p+1)) from
      (show 16 ∣ 2*24 by decide).trans ((mul_dvd_mul h2 h24).mul_left _))
  · by_cases h13 : 13 = z
    · subst z
      have bound := noSeven_bound hP hz (by norm_num) hmod off E
      have he : 2 ≤ n.factorization 13 :=
        (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((single 13).mpr rfl).2.2
      exact table_finish_skip (s:=1) hP hz (by norm_num)
        (fun k hk hk' => by interval_cases k; decide)
        (show 6 ≤ padicValNat 2 n by omega) he (by norm_num) bound (by norm_num)
    · have hin13 := fromSeed 13 (by decide) (by decide) (by simpa using h13) (by rw [hm]; decide)
      exact off (fromSum 7 (by decide) (by decide) (by simpa using (show 7 ≠ z by omega)) 13 hin13 (by decide))

end ForcedSeven

namespace CoreExponent

private theorem carry_gap (x y k u v : ℤ) (hy : 1 ≤ y) (hk : 1 ≤ k)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : u+v = k*x) (hp : u*v = k+x*y) :
    x < 11*y^2 := by
  by_contra! h
  have hy2 : y ≤ y^2 := by nlinarith only [mul_nonneg (by omega : 0 ≤ y) (by omega : 0 ≤ y-1)]
  have hx : y+2 < x := by nlinarith only [h, hy2, hy]
  have hk' : k ≤ y := by
    by_contra! hn
    nlinarith only [mul_nonneg (show 0 ≤ k-y-1 by omega) (show 0 ≤ x-1 by omega),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv), hs, hp, hx]
  have small : u ≤ 2*y ∨ v ≤ 2*y := by
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_right (show 2*y+1 ≤ u by omega) (show 0 ≤ v by omega)
    have h2 := mul_le_mul_of_nonneg_right (show 2*y+1 ≤ v by omega) (show 0 ≤ u by omega)
    have h3 := mul_nonneg (show 0 ≤ k-1 by omega) (mul_nonneg (show 0 ≤ 2*y by omega) (show 0 ≤ x by omega))
    have h4 := mul_pos (show 0 < k by omega) (show 0 < x-2 by omega)
    nlinarith only [h1,h2,h3,h4,hp,congrArg (fun a : ℤ => (2*y+1)*a) hs]
  have absurd_small (w s : ℤ) (hw : 1 ≤ w) (hw' : w ≤ 2*y)
      (hsum : w+s=k*x) (hprod : w*s=k+x*y) : False := by
    have hdiv : x ∣ w^2+k := by
      refine ⟨w*k-y, ?_⟩
      linear_combination w * hsum - hprod
    have hx' : x ≤ w^2+k := Int.le_of_dvd (by positivity) hdiv
    have hl := mul_nonneg (show 0 ≤ 2*y-w by omega) (show 0 ≤ 2*y+w by omega)
    nlinarith only [hx',hl,h,hk',hy2,hy]
  rcases small with h|h
  · exact absurd_small u v hu h hs hp
  · apply absurd_small v u hv h
    · simpa only [add_comm v u] using hs
    · simpa only [mul_comm v u] using hp

/-- If z^j divides q+1 for any divisor q of z^e+1, then 7j is at most 2e. -/
theorem seven_mul_le {z e j q : ℕ} (hz : 11 ≤ z) (hj : 0 < j)
    (hdiv : q ∣ z ^ e + 1) (hval : z ^ j ∣ q + 1) : 7 * j ≤ 2 * e := by
  let x : ℤ := (z : ℤ) ^ j
  have hz0 : 0 < z := by omega
  have hxnat : z ≤ z^j := by simpa using Nat.pow_le_pow_right hz0 (show 1 ≤ j by omega)
  have hx : 11 ≤ x := by dsimp only [x]; exact_mod_cast hz.trans hxnat
  have gap {b c : ℕ} (h : b < c) : z * z^b ≤ z^c := by
    simpa [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right hz0 (Nat.succ_le_of_lt h)
  have hje : j ≤ e := by
    by_contra! he
    have qle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
    have lo := Nat.le_of_dvd (Nat.succ_pos _) hval
    nlinarith only [qle, lo, gap he, Nat.pow_pos hz0 (n := e), Nat.mul_le_mul_right (z^e) hz]
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨u, hu⟩ := hval
  obtain ⟨h, hh⟩ := Nat.pow_dvd_pow z hje
  let v : ℤ := (u : ℤ) * t - h
  have ha : (q : ℤ) + 1 = x * u := by dsimp only [x]; exact_mod_cast hu
  have hc : (z : ℤ)^e + 1 = q * t := by exact_mod_cast ht
  have hd : (z : ℤ)^e = x * h := by dsimp only [x]; exact_mod_cast hh
  have hb : (t : ℤ) + 1 = x * v := by
    dsimp [v]
    linear_combination (t : ℤ) * ha + hc - hd
  have hu1 : 1 ≤ (u : ℤ) := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x) (show (u : ℤ) ≤ 0 by omega); omega
  have hv1 : 1 ≤ v := by by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ x) (show v ≤ 0 by omega); omega
  have hq : x - 1 ≤ (q : ℤ) := by nlinarith only [ha, mul_nonneg (by omega : 0 ≤ x) (sub_nonneg.mpr hu1)]
  have ht' : x - 1 ≤ (t : ℤ) := by nlinarith only [hb, mul_nonneg (by omega : 0 ≤ x) (sub_nonneg.mpr hv1)]
  have he2 : 2*j ≤ e := by
    by_contra! hlt
    have h := gap hlt
    rw [Nat.mul_comm 2 j, pow_mul] at h
    have h' : (z : ℤ) * z^e ≤ x^2 := by dsimp only [x]; exact_mod_cast h
    have hP : 0 ≤ (z : ℤ)^e := by positivity
    have hz' : (3 : ℤ) ≤ z := by exact_mod_cast (show 3 ≤ z by omega)
    nlinarith only [h', hx, hc, mul_le_mul hq ht' (by omega) (by positivity : 0 ≤ (q : ℤ)), mul_nonneg (sub_nonneg.mpr hz') hP, sq_nonneg (x-2)]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le he2
  let B : ℤ := (z : ℤ)^r
  have hP : (z : ℤ)^e = x^2 * B := by
    rw [hr, pow_add, Nat.mul_comm 2 j, pow_mul]
  have hprod : x * (x * (u * v - B) - (u + v)) = 0 := by
    linear_combination -(v * x) * ha - (q : ℤ) * hb - hc + hP + ha
  have hsum := (mul_eq_zero.mp hprod).resolve_left (by omega)
  let k : ℤ := u * v - B
  have hsum' : (u : ℤ) + v = k * x := by dsimp only [k]; linarith only [hsum, mul_comm x ((u : ℤ)*v-B)]
  have hk : 1 ≤ k := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show k ≤ 0 by omega) (by omega : 0 ≤ x)
    omega
  have hB : B = (u : ℤ)*v-k := by dsimp only [k]; omega
  have hkbound : k*(x-1)-1 ≤ B := by nlinarith only [hsum', hB, mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)]
  have hlow : x-2 ≤ B := by nlinarith only [hkbound, mul_nonneg (sub_nonneg.mpr hk) (by omega : 0 ≤ x-1)]
  have hrj : j ≤ r := by
    by_contra! hlt
    have h : (z : ℤ) * B ≤ x := by dsimp only [B, x]; exact_mod_cast gap hlt
    have hz' : (3 : ℤ) ≤ z := by exact_mod_cast (show 3 ≤ z by omega)
    nlinarith only [h, hx, hlow, mul_nonneg (sub_nonneg.mpr hz') (by omega : 0 ≤ B)]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hrj
  let y : ℤ := (z : ℤ)^s
  have hy : 1 ≤ y := by
    have h : 0 < y := by dsimp only [y]; positivity
    omega
  have hBy : B = x*y := by dsimp only [B,x,y]; rw [hs,pow_add]
  have hbnd := carry_gap x y k (u : ℤ) v hy hk hu1 hv1 hsum' (by linarith only [hB,hBy])
  have hcap : j ≤ 2*s := by
    by_contra! hlt
    have hg := gap hlt
    rw [Nat.mul_comm 2 s,pow_mul] at hg
    have hi : (z : ℤ) * y^2 ≤ x := by dsimp only [y,x]; exact_mod_cast hg
    have hge : (11 : ℤ) ≤ z := by exact_mod_cast hz
    nlinarith only [hbnd,hi,mul_nonneg (sub_nonneg.mpr hge) (sq_nonneg y)]
  omega

end CoreExponent

namespace ExactCore

/-- The first nonzero binary digit of z^(2^(k+1))-1, starting with z² = 9 mod 16. -/
lemma lift_square {z : ℕ} (hz : ∃ u : ℕ, z^2 = 1 + 8*(2*u+1)) (k : ℕ) :
    ∃ v : ℕ, z^(2^(k+1)) = 1 + 2^(k+3)*(2*v+1) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v + 2^(k+1)*(2*v+1)^2, ?_⟩
    rw [show 2^(k+1+1) = 2^(k+1)*2 by ring, pow_mul, hv]
    ring

lemma product_one {m : ℕ} (l : List ℕ) (h : ∀ p ∈ l, p ≡ 1 [MOD m]) :
    l.prod ≡ 1 [MOD m] := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    simpa only [List.prod_cons, mul_one] using
      (h p List.mem_cons_self).mul (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- For each exact dyadic class of the exponent, one odd core prime fails the
next, stronger congruence. For z = 11, 13 or 19 the input on z² is immediate. -/
theorem sharp_prime {z k t : ℕ} (hz : ∃ u : ℕ, z^2 = 1+8*(2*u+1)) (ht : Odd t) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ z^(2^(k+1)*t)+1 ∧ ¬ 2^(k+3) ∣ p-1 := by
  obtain ⟨v, hv⟩ := lift_square hz k
  let h := 2^(k+2)
  let n := 1+h*(2*v+1)
  have hh : 0 < h := by dsimp [h]; positivity
  have hbase : z^(2^(k+1))+1 = 2*n := by
    rw [hv]; dsimp [n,h]; ring
  have hn : 0 < n := by dsimp [n]; omega
  have hnodd : Odd n := by
    refine ⟨2^(k+1)*(2*v+1), ?_⟩
    dsimp [n,h]; ring
  have hd : z^(2^(k+1))+1 ∣ z^(2^(k+1)*t)+1 := by
    simpa only [pow_mul, one_pow] using ht.nat_add_dvd_pow_add_pow (x:=z^(2^(k+1))) (y:=1)
  by_contra! hall
  have hpall : ∀ p ∈ n.primeFactorsList, p ≡ 1 [MOD 2^(k+3)] := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd := Nat.dvd_of_mem_primeFactorsList hp
    have hne : p ≠ 2 := by
      rintro rfl
      obtain ⟨w, hw⟩ := hnodd
      omega
    have hzm : p ∣ z^(2^(k+1))+1 := hbase ▸ hdvd.trans (dvd_mul_left n 2)
    exact ((Nat.modEq_iff_dvd' hprime.one_lt.le).mpr (hall p hprime hne (hzm.trans hd))).symm
  have hprod := product_one n.primeFactorsList hpall
  rw [Nat.prod_primeFactorsList hn.ne'] at hprod
  have had := (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp hprod.symm
  change 2^(k+2+1) ∣ 1+h*(2*v+1)-1 at had
  rw [pow_succ] at had
  change h*2 ∣ 1+h*(2*v+1)-1 at had
  have : h*2 ∣ h*(2*v+1) := by simpa using had
  have : 2 ∣ 2*v+1 := Nat.dvd_of_mul_dvd_mul_left hh this
  omega

lemma base_cases {z : ℕ} (hz : z ∈ ({11,13,19} : Finset ℕ)) :
    ∃ u : ℕ, z^2 = 1 + 8*(2*u+1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨7, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨22, rfl⟩

end ExactCore

/-! A seven-divisor has a unique larger supplier in the single-core branch. -/

namespace ForcedSeven

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem seven_not_base_two (a : ℕ) : ¬ 7 ∣ 2^a+1 := by
  have h8 : 2^3 % 7 = 1 := by decide
  have aux : 2^a % 7 = 2^(a%3) % 7 := by
    conv_lhs => rw [← Nat.mod_add_div a 3, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^3), h8]
    simp
  intro h
  have zero := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, aux] at zero
  have _ := Nat.mod_lt a (by decide : 0 < 3)
  interval_cases r : a%3 <;> simp at zero

private theorem seven_not_even {z e : ℕ} (even : Even e) : ¬ 7 ∣ 1+z^e := by
  obtain ⟨k,rfl⟩ := even
  intro h
  have zero := Nat.mod_eq_zero_of_dvd h
  rw [pow_add, Nat.add_mod, Nat.mul_mod] at zero
  have _ := Nat.mod_lt (z^k) (by decide : 0 < 7)
  interval_cases r : (z^k)%7 <;> simp at zero

/-- For z ≠ 13 (in the four-prime task: z=11,17,19), a unique simple prime supplies 7;
its residue is 13 modulo 42 and only 13 is possible below 223. -/
theorem seven_supplier {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz11 : 11 ≤ z)
    (not13 : z ≠ 13) (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (he : Even (n.factorization z)) (hmod : padicValNat 2 n % 4 = 2) (h7 : 7 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ z ∧ 7 ∣ p+1 ∧ p%42=13 ∧ (p=13 ∨ 223≤p) ∧
      ∀ q : ℕ, q.Prime → q ∣ n → q ≠ z → 7 ∣ q+1 → q=p := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by simp; omega
  have h7P : 7 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,h.2.ne'⟩⟩,h7z⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ z^(n.factorization z) → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨source,_,unique,_,_,square,_⟩ := facts hP hK E
  have h7prime : Nat.Prime 7 := by decide
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h7P).mul_left ((2^(padicValNat 2 n+1)) * z^n.factorization z)
  rw [← E] at hprod
  rcases h7prime.dvd_mul.mp hprod with hfirst | hproduct
  · rcases h7prime.dvd_mul.mp hfirst with hbase | hcore
    · exact (seven_not_base_two _ hbase).elim
    · exact (seven_not_even he hcore).elim
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff h7prime.prime _).mp hproduct
  obtain ⟨_,_,no5,only5⟩ := setup5 hP hz (by omega) E hmod
  have hpp := (hP p hp).1
  have hn2 := (hP p hp).2
  have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hn2)
  have hmod3 : p%3=1 := by
    have h30 : p%3 ≠ 0 := by
      intro h0
      have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have h32 : p%3 ≠ 2 := by
      intro h2
      have hp5 := only5 p hp (by omega)
      omega
    omega
  have hmod42 : p%42=13 := by omega
  have hsize : p=13 ∨ 223≤p := by
    by_contra! hn
    have opts : p=55 ∨ p=97 ∨ p=139 ∨ p=181 := by omega
    rcases opts with rfl|rfl|rfl|rfl
    · norm_num at hpp
    · exact square 7 h7prime (by decide) h7z 97 hp (by decide)
    · exact no5 139 hp (by decide)
    · have h13 := source 13 (by decide) (by decide) (by simpa using Ne.symm not13) 181 hp (by decide)
      have contra := unique 7 h7prime (by decide) h7z 181 hp 13 h13 hdiv (by decide)
      omega
  refine ⟨p,hpp,Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1),
    ?_,hdiv,hmod42,hsize,?_⟩
  · exact fun hh => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr hh)
  · intro q hq hqn hqz hqd
    have hq2 : q ≠ 2 := by rintro rfl; norm_num at hqd
    have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq,hqn,h.2.ne'⟩⟩,by simpa using hqz⟩
    exact unique 7 h7prime (by decide) h7z q hqP p hp hqd hdiv

end ForcedSeven

namespace CoreExponent

/-- The congruence of the cofactor of z^j in q+1 with respect to the common exponent. -/
theorem cofactor_pow {z q g E J u : ℕ} (hq : q ∣ z^(g*E)+1)
    (hu : q+1 = u*z^(g*J)) :
    (u : ZMod q)^E = (-1 : ZMod q)^J := by
  have h1 : (z : ZMod q)^(g*E) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff (z^(g*E)+1) q).mpr hq
  have h0 := congrArg (fun a : ℕ => (a : ZMod q)) hu
  push_cast at h0
  have h2 : (u : ZMod q) * (z : ZMod q)^(g*J)=1 := by simpa using h0.symm
  have he : ((z : ZMod q)^(g*J))^E = (-1 : ZMod q)^J := by
    rw [← h1, ← pow_mul, ← pow_mul, Nat.mul_right_comm]
  have h3 := congrArg (fun a : ZMod q => a^E) h2
  simp only [mul_pow, he, one_pow] at h3
  rcases neg_one_pow_eq_or (R := ZMod q) J with h|h
  · simpa [h] using h3
  · rw [h] at h3 ⊢
    simpa using congrArg Neg.neg h3

private theorem mixed_component {z k t q : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hk : q ∣ z^(2^k*t)+1) : 2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let b := (z : ZMod q)^t
  have hb : b^(2^k) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h0 := (ZMod.natCast_eq_zero_iff (z^(2^k*t)+1) q).mpr hk
    push_cast at h0
    simpa [b, ← pow_mul, Nat.mul_comm] using h0
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hn : b^(2^k) ≠ 1 := by
    rw [hb]
    intro hh
    apply h2ne
    linear_combination -hh
  have hf : b^(2^(k+1))=1 := by rw [pow_succ,pow_mul,hb]; norm_num
  have ho : orderOf b = 2^(k+1) := orderOf_eq_prime_pow hn hf
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow (by positivity : 2^k ≠ 0)] at hb
    exact (zero_ne_one : (0 : ZMod q) ≠ 1) (by simpa using congrArg Neg.neg hb)
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one hb0

/-- If a prime from z^e+1 routes straight into z, the odd part of e cannot be small. -/
theorem terminal_cost {z e k t j q : ℕ}
    (hz : z=11 ∨ z=13 ∨ z=17 ∨ z=19) (hk : 4 ≤ k) (he : e=2^k*t)
    (hq : q.Prime) (hs : q ∣ z^e+1) (hr : q+1=2*z^j) :
    3 * 2^(k-4) ≤ 16*t := by
  have hz3 : 8 < z := by rcases hz with h|h|h|h <;> omega
  have hzodd : Odd z := by rcases hz with h|h|h|h <;> rw [h] <;> decide
  have hzmax : padicValNat 2 (z+1) + padicValNat 2 (z-1) ≤ 5 := by
    have H : ¬ (2:ℕ)^6 ∣ (z+1)*(z-1) := by
      rcases hz with h|h|h|h <;> rw [h] <;> decide
    have h0 : (z+1)*(z-1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have h6 := mt (padicValNat_dvd_iff_le (p:=2) (n:=6) h0).mpr H
    rw [padicValNat.mul (by omega) (by omega)] at h6
    omega
  have hj : 0 < j := by
    by_contra! h
    have hj0 : j=0 := by omega
    simp [hj0] at hr
    have := hq.two_le
    omega
  have hqodd : q ≠ 2 := by
    rintro rfl
    omega
  have hmod := mixed_component (z:=z) (k:=k) (t:=t) hq hqodd (he ▸ hs)
  have hzj : 1 < z^j := Nat.one_lt_pow (by omega) (by omega)
  have hdzj : 2^k ∣ z^j-1 := by
    rw [show q-1=(z^j-1)*2 by omega, pow_succ] at hmod
    exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) hmod
  have hpow : z^(2*j)-1 = (z^j-1)*(z^j+1) := by
    rw [Nat.mul_comm 2 j, pow_mul]
    have h := Nat.pow_two_sub_pow_two (z^j) 1
    simpa [mul_comm] using h
  have hdouble : 2^(k+1) ∣ z^(2*j)-1 := by
    rw [pow_succ,hpow]
    exact mul_dvd_mul hdzj (even_iff_two_dvd.mp ((show Odd (z^j) from hzodd.pow).add_odd (by decide : Odd (1:ℕ))))
  have hpos : 0 < z^(2*j)-1 := by
    have h : 1 < z^(2*j) := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hle := (padicValNat_dvd_iff_le (p:=2) (by omega : z^(2*j)-1 ≠ 0)).mp hdouble
  have hval := padicValNat.pow_two_sub_one (x:=z) (n:=2*j) (by omega)
    (fun hd => hzodd.not_two_dvd_nat hd) (by omega) (even_two_mul _)
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by omega : j≠0), padicValNat_self] at hval
  have hdj : 2^(k-4) ∣ j := (padicValNat_dvd_iff_le (p:=2) (by omega : j≠0)).mpr (by omega)
  obtain ⟨J,hJ⟩ := hdj
  have hEP : e = 2^(k-4)*(16*t) := by
    rw [he]
    have h : 2^k = 2^(k-4)*16 := by
      calc
        (2:ℕ)^k = 2^(k-4+4) := by congr 1; omega
        _ = _ := by rw [pow_add]; norm_num
    rw [h,Nat.mul_assoc]
  have hres := cofactor_pow (q:=q) (z:=z) (g:=2^(k-4)) (E:=16*t) (J:=J) (u:=2) (hEP ▸ hs) (hJ ▸ hr)
  have hsmall : q ≤ 2^(16*t)+1 := by
    rcases neg_one_pow_eq_or (R := ZMod q) J with hd|hd
    · rw [hd] at hres
      have htp : 0 < t := by
        by_contra! ht
        have : t=0 := by omega
        simp [he,this] at hs
        exact hqodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hs)
      have hpowpos : 1 < (2:ℕ)^(16*t) := Nat.one_lt_pow (by omega) (by decide)
      have hD : q ∣ 2^(16*t)-1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
        simpa using sub_eq_zero.mpr hres
      have := Nat.le_of_dvd (by omega : 0<2^(16*t)-1) hD
      omega
    · rw [hd] at hres
      have hD : q ∣ 2^(16*t)+1 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        simpa using eq_neg_iff_add_eq_zero.mp hres
      exact Nat.le_of_dvd (by positivity) hD
  have hlow : (2:ℕ)^(3*j) ≤ z^j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hg : 2^(k-4) ≤ j := Nat.le_of_dvd hj ⟨J,hJ⟩
  have hpowle : (2:ℕ)^(3*j) ≤ 2^(16*t) := by omega
  have he' := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpowle
  omega

/-- In particular, in the pure power-of-two subfamily with k at least seven,
a prime in the seed cannot have just 2 and z in its successor. -/
theorem no_terminal_pure {z k q j : ℕ} (hz : z=11 ∨ z=13 ∨ z=17 ∨ z=19)
    (hk : 7 ≤ k) (hq : q.Prime) (hs : q ∣ z^(2^k)+1) : q+1 ≠ 2*z^j := by
  intro hr
  have h := terminal_cost (t:=1) hz (by omega : 4 ≤ k) (by simp) hq hs hr
  have hn : (2:ℕ)^3 ≤ 2^(k-4) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hn h
  omega

/-- In the low-odd-part range each odd core prime must feed another simple odd prime. -/
theorem exists_simple_child {z e k t q : ℕ}
    (hz : z=11 ∨ z=13 ∨ z=17 ∨ z=19) (hk : 4 ≤ k) (he : e=2^k*t)
    (ht : 16*t < 3*2^(k-4)) (hq : q.Prime) (hq2 : q ≠ 2) (hs : q ∣ z^e+1) :
    ∃ p, p.Prime ∧ p ≠ 2 ∧ p ≠ z ∧ p ∣ q+1 := by
  have hm := mixed_component (z:=z) (k:=k) (t:=t) hq hq2 (he ▸ hs)
  have h4 : 4 ∣ q-1 := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ k+1)).trans hm
  obtain ⟨w, hw⟩ := h4
  have hqeq : q+1 = 2*(2*w+1) := by have := hq.two_le; omega
  have hbase : 2*w+1 ∣ q+1 := ⟨2, by omega⟩
  by_contra! h
  have hzpow := Nat.eq_prime_pow_of_unique_prime_dvd (n:=2*w+1) (p:=z) (by omega) (by
    intro p hp hd
    by_contra hpz
    have hp2 : p ≠ 2 := by rintro rfl; omega
    exact h p hp hp2 hpz (hd.trans hbase))
  have hh : q+1 = 2*z^(2*w+1).primeFactorsList.length := by
    calc
      q+1 = 2*(2*w+1) := hqeq
      _ = _ := congrArg (2*·) hzpow
  exact (not_le_of_gt ht) (terminal_cost hz hk he hq hs hh)

end CoreExponent

/-! Restrictions on the 2-component when 17 is the unique repeated odd prime. -/

namespace SeventeenSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private lemma odd_source {d a : ℕ} (h : a % (2*d) = d) : 2^d + 1 ∣ 2^a + 1 := by
  have ha : a = d * (2 * (a/(2*d)) + 1) := by
    have hc := Nat.mod_add_div a (2*d)
    rw [h] at hc
    nlinarith
  rw [ha, pow_mul]
  simpa using (show Odd (2 * (a/(2*d)) + 1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow
    (x:=2^d) (y:=1)

/-- In the exceptional fourth residue class, neither 3 nor the repeated prime
17 can divide the exponent of the 2-component. -/
theorem no_three_or_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) : ¬3 ∣ padicValNat 2 n ∧ ¬17 ∣ padicValNat 2 n := by
  classical
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz : Nat.Prime 17 := by norm_num
  have hpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨-, F2, -, -, -, F6, -, -⟩ := facts hP hK E
  constructor
  · intro h3
    have hd := odd_source (d:=12) (a:=padicValNat 2 n) (by omega)
    have hp := F2 241 (by norm_num) (by norm_num) (by simp) ((by norm_num : 241 ∣ 2^12+1).trans hd)
    exact F6 11 (by norm_num) (by norm_num) (by simp) 241 hp (by norm_num)
  · intro h17
    have hd := odd_source (d:=68) (a:=padicValNat 2 n) (by omega)
    have hp := F2 354689 (by norm_num) (by norm_num) (by simp)
      ((by norm_num : 354689 ∣ 2^68+1).trans hd)
    exact F6 3 (by norm_num) (by norm_num) (by simp) 354689 hp (by norm_num)

private lemma mod289 (k : ℕ) : 2^(8*k+4)+1 ≡ 17*(2*k+1) [MOD 289] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc := ih.mul_left 256
    have h' : 2^(8*(k+1)+4) + 256 ≡ 256*(17*(2*k+1)) [MOD 289] := by
      convert hc using 1
      rw [show 8*(k+1)+4 = 8*k+4+8 by omega, pow_add]
      ring
    apply Nat.ModEq.add_right_cancel' 255
    convert h'.trans (Nat.modEq_iff_dvd.mpr (show (289 : ℤ) ∣
        (17*((2 : ℤ)*(k+1)+1)+255) - 256*(17*(2*k+1)) from ⟨-30*k-14, by ring⟩)) using 1

/-- The contribution from the 2-component to the 17-adic balance is exactly one. -/
theorem source_once {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ha : padicValNat 2 n % 8 = 4) :
    17 ∣ 2^(padicValNat 2 n)+1 ∧ ¬ 17^2 ∣ 2^(padicValNat 2 n)+1 := by
  have h17 := (no_three_or_seventeen h hS ha).2
  let k := padicValNat 2 n / 8
  have he : padicValNat 2 n = 8*k+4 := by dsimp [k]; omega
  rw [he] at h17 ⊢
  constructor
  · exact (by norm_num : 17 ∣ 2^4+1).trans (odd_source (d:=4) (a:=8*k+4) (by omega))
  · intro h2
    have hh : 289 ∣ 17*(2*k+1) := Nat.modEq_zero_iff_dvd.mp ((mod289 k).symm.trans h2.modEq_zero_nat)
    have ht : 17 ∣ 2*k+1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 17) hh
    omega

end SeventeenSource

/-! Small compulsory suppliers of 3 for unitary perfect numbers with repeated odd prime 17.
Uses the path and leaf bounds in the published ancestor reductions. -/
namespace SeventeenSmall
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one
  master_gen mersenne_bound two_pow_of_no_odd_prime B_anti one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (nx7 nx13_103 nx31 nx61 far_step kk_le table_close zleaves_two)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 4/3 * (24/23 * (138/136))
  else if p = 7 then 64/51
  else if p = 13 then 14/13 * (104/102)
  else if p = 23 then 24/23 * (138/136)
  else if p = 31 then 32/31 * (62/61 * (488/486))
  else if p = 61 then 62/61 * (488/486)
  else ((p:ℚ)+1)/((p:ℚ)-1)

private lemma weight_bounds {p : ℕ} (hp : p.Prime) :
    1 + 1 / (p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  unfold weight
  split_ifs with h3 h7 h13 h23 h31 h61
  all_goals first | subst p; norm_num | exact ⟨one_add_le_B hp.two_le,le_rfl⟩

private lemma min_parent23 {p : ℕ} (hp : p.Prime) (hd : 23 ∣ p+1) : 137 ≤ p := by
  by_contra! h
  obtain ⟨k,hk⟩ := hd
  have hk6 : k ≤ 5 := by omega
  have he : p = 23*k-1 := by omega
  subst p
  interval_cases k <;> norm_num at hp

private lemma compulsory {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hzP : 17 ∉ P) (ha : 10 ≤ a) (he : 4 ≤ e)
    (E : (2^a+1)*(1+17^e)*∏ p ∈ P,(p+1) = 2^(a+1)*17^e*∏ p ∈ P,p) :
    5 ∈ P ∨ 11 ∈ P := by
  classical
  by_contra! habs
  obtain ⟨h5,h11⟩ := habs
  have hz : Nat.Prime 17 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, -, -, -, F6, -, -⟩ := facts hP hK E
  have h29 : 29 ∉ P := fun hh => h5 (F1 5 (by norm_num) (by norm_num) (by simp) 29 hh (by decide))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hp c _ hd hmin hne
    have hpp := (hP p hp).1
    have h2 := (hP p hp).2
    have hw := (weight_bounds hpp).2
    by_cases h : c=3
    · subst c
      by_cases h23 : p=23
      · subst p; norm_num [weight]
      have h41 : 41 ≤ p := by
        by_contra! hlt
        have check : ∀ x : Fin 41, x.val.Prime → 3 ∣ x.val+1 →
          x.val ∈ ({2,5,11,17,23,29}: Finset ℕ) := by decide
        have hh := check ⟨p,hlt⟩ hpp hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
      exact far_step (c:=3) (N:=41) (by norm_num) h41 hw (by norm_num [weight])
    by_cases h7 : c=7
    · subst c
      rcases nx7 (z:=17) (by decide) hpp hd (F6 7 (by norm_num) (by norm_num) (by simp) p hp) hmin with rfl | hfar
      · norm_num [weight]
      · exact far_step (c:=7) (N:=181) (by decide) hfar hw (by norm_num [weight])
    by_cases h13 : c=13
    · subst c
      exact far_step (c:=13) (N:=103) (by decide) (nx13_103 hpp hd) hw (by norm_num [weight])
    by_cases h23 : c=23
    · subst c
      exact far_step (c:=23) (N:=137) (by decide) (min_parent23 hpp hd) hw (by norm_num [weight])
    by_cases h31 : c=31
    · subst c
      rcases nx31 (z:=17) (by decide) hpp hd hmin with rfl | hfar
      · norm_num [weight]
      · exact far_step (c:=31) (N:=991) (by decide) hfar hw (by norm_num [weight])
    by_cases h61 : c=61
    · subst c
      exact far_step (c:=61) (N:=487) (by decide) (nx61 hpp hd) hw (by norm_num [weight])
    exact False.elim (hne (by simp [weight,h,h7,h13,h23,h31,h61]))
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hP hK (by positivity) E weight
    (fun p hp => weight_bounds (hP p hp).1) h4
  have hpr (x) (hx : x ∈ L) := (hP x (hLP hx)).1
  have hwp (x) (hx : x ∈ L) : 0 < weight x :=
    lt_of_lt_of_le (by positivity) (weight_bounds (hpr x hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬17 ∣ x+1), weight x ≤
      (weight 3 * weight 7 * weight 31 * weight 127) * (2048/2047) := by
    apply mersenne_bound
    · exact fun x hx => hpr x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL,hx17⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx17 ((Finset.mem_singleton.mp (hL x hxL c hc h2 hd)) ▸ hd)
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨hwp x hxL,(weight_bounds (hpr x hxL)).2⟩
    · norm_num [weight]
  have hZ := zleaves_two (z:=17) (s:=5) (q0:=67) (q1:=271) hz (by decide) (by decide) (by decide)
    (fun k hk1 hk5 hkp => by interval_cases k <;> norm_num at *) (L:=L)
    (fun x hx => hP x (hLP hx)) (fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd))
  have hpart : ∏ x ∈ L.filter (fun x => 17 ∣ x+1), weight x ≤
      ∏ x ∈ L.filter (fun x => 17 ∣ x+1), (((x:ℚ)+1)/((x:ℚ)-1)) :=
    Finset.prod_le_prod (fun x hx => (hwp x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (weight_bounds (hpr x (Finset.mem_filter.mp hx).1)).2)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 17 ∣ x+1) weight, mul_comm _ (∏ x ∈ _, weight x)] at hm
  have hco := mul_le_mul hM hpart (Finset.prod_nonneg (fun x hx => (hwp x (Finset.mem_filter.mp hx).1).le))
    (by norm_num [weight] : 0 ≤ weight 3*weight 7*weight 31*weight 127*(2048/2047))
  have hmain := hm.trans (mul_le_mul_of_nonneg_left hco (by positivity))
  apply table_close ha hmain (by positivity) (kk_le (z:=17) (a:=17) (b:=4) (by decide) (by decide) he)
    (by norm_num [weight]) (le_trans (Finset.prod_nonneg (fun x hx => (hwp x (Finset.mem_filter.mp hx).1).le)) hpart) hZ
  norm_num [weight]

theorem five_or_eleven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hsing : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=17)
    (hm : 10 ≤ padicValNat 2 n) (he : 4 ≤ n.factorization 17) : 5 ∣ n ∨ 11 ∣ n := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' hsing
  have hz : Nat.Prime 17 := by norm_num
  have hpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hnon : 17 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17}: Finset ℕ)) := by simp
  rcases compulsory hP hnon hm he E with hh | hh
  · exact Or.inl (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hh).1))
  · exact Or.inr (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hh).1))

end SeventeenSmall

#print axioms ForcedSeven.seven_dvd
#print axioms ForcedSeven.seven_supplier
#print axioms CoreExponent.seven_mul_le
#print axioms CoreExponent.exists_simple_child
#print axioms ExactCore.sharp_prime
#print axioms ExactCore.base_cases
#print axioms SeventeenSource.no_three_or_seventeen
#print axioms SeventeenSource.source_once
#print axioms SeventeenSmall.five_or_eleven
