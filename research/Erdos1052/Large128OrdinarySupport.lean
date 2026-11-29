import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-! Classification and mutual exclusion of the two additional small simple primes in #44122.H3. -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

theorem product_simple_le_two {n : ℕ} (hn : IsUnitaryPerfect n) {X : Finset ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let W : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hW (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ W p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    apply (le_div_iff₀ (pow_pos hp0 _)).2
    simp
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have bal : ∏ p ∈ n.primeFactors, W p = 2 := by
    dsimp [W]
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ 2 (by exact_mod_cast hn0)
  have sub : X ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hx p hp).1, (hx p hp).2.1, hn0⟩
  calc
    ∏ p ∈ X, weight p = ∏ p ∈ X, W p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [W, weight, (hx p hp).2.2]
    _ ≤ ∏ p ∈ n.primeFactors, W p := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => le_trans zero_le_one (hW p (sub hp))) (fun p hp _ => hW p hp)
    _ = 2 := bal

theorem small_simple {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hsmall : p < 25000) :
    n.factorization p = 1 := by
  have h0 : n ≠ 0 := hn.2.ne'
  have hpos := hp.factorization_pos_of_dvd h0 hd
  have hlt : ¬ 2 ≤ n.factorization p := by
    intro h
    exact (Nat.not_le_of_gt hsmall) (hmin p ((hS p).2 ⟨hp, hne,
      (hp.pow_dvd_iff_le_factorization h0).2 h⟩))
  omega

theorem fixed_divides {n : ℕ} (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n) : ∀ p ∈ fixed, p ∣ n := by
  intro p hp
  simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem extra_product {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 4398379319617 / 4398046511104 := by
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have all_simple : ∀ p ∈ fixed ∪ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hf | he
    · obtain ⟨hpr, hodd, hlt⟩ := cert p hf
      exact ⟨hpr, hfixed p hf, small_simple hn hS hmin hpr hodd (hfixed p hf) hlt⟩
    · exact hx p he
  have h := product_simple_le_two hn all_simple
  rw [Finset.prod_union hdis, eval] at h
  linarith

theorem linear_count {X : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hx : ∀ p ∈ X, 0 < p ∧ p ≤ y) :
    1 + (X.card : ℚ) / y ≤ ∏ p ∈ X, weight p := by
  classical
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hs := hx p (Finset.mem_insert_self _ _)
    have hpq : (0 : ℚ) < p := by exact_mod_cast hs.1
    have hpy : (p : ℚ) ≤ y := by exact_mod_cast hs.2
    have hw : 1 + 1 / (y : ℚ) ≤ weight p := by
      unfold weight
      field_simp
      linarith
    have htail := ih (fun r hr => hx r (Finset.mem_insert_of_mem hr))
    have hcard : (0 : ℚ) ≤ X.card := by positivity
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (1 + 1 / (y : ℚ)) * (1 + (X.card : ℚ) / y) := by
        field_simp
        nlinarith
      _ ≤ weight p * ∏ r ∈ X, weight r :=
        mul_le_mul hw htail (by positivity) (by unfold weight; positivity)

theorem count_bound {n y : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ p ∈ fixed, p ∣ n)
    (hdis : Disjoint fixed X) (hy : 0 < y)
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ y) :
    4398046511104 * X.card ≤ 332808513 * y := by
  have h := extra_product hn hS hmin hfixed hdis
    (fun p hp => ⟨(hx p hp).1, (hx p hp).2.1, (hx p hp).2.2.1⟩)
  have hl := linear_count hy (fun p hp => ⟨(hx p hp).1.pos, (hx p hp).2.2.2⟩)
  have hrat := le_trans hl h
  have hyq : (0 : ℚ) < y := by exact_mod_cast hy
  have result : (4398046511104 : ℚ) * X.card ≤ 332808513 * y := by
    field_simp at hrat
    linarith
  exact_mod_cast result

theorem prime_gap {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hp : p.Prime) (hne : p ≠ 2) (hd : p ∣ n) (hout : p ∉ fixed) :
    13215 ≤ p := by
  by_contra! hsmall
  have hs := small_simple hn hS hmin hp hne hd (by omega)
  have dis : Disjoint fixed {p} := Finset.disjoint_singleton_right.mpr hout
  have h := count_bound (X := {p}) hn hS hmin hfixed dis hp.pos
    (by simpa only [Finset.mem_singleton, forall_eq] using
      (show p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ p ≤ p from ⟨hp, hd, hs, le_rfl⟩))
  simp only [Finset.card_singleton, Nat.mul_one] at h
  omega

theorem at_most_one {n : ℕ} {S X : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (hdis : Disjoint fixed X) (hx : ∀ p ∈ X, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p < 25000) :
    X.card ≤ 1 := by
  have h := count_bound (y := 24999) hn hS hmin hfixed hdis (by decide)
    (fun p hp => by
      obtain ⟨pr, ne, dvd, lt⟩ := hx p hp
      exact ⟨pr, dvd, small_simple hn hS hmin pr ne dvd lt, by omega⟩)
  omega

end OMA.Large128.Mass

namespace OMA.Large128.SimpleComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (qp : q.Prime) (q2 : q≠2)
    (div : q∣1+p^n.factorization p) : q∣n := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
  have all : q∣2*n := prod_eq_two_mul h ▸
    div.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  exact (qp.dvd_mul.mp all).resolve_left (fun x => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp x))

theorem collision {n p s c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (pn : p∣n) (sp : s.Prime) (sn : s∣n) (distinct : p≠s)
    (cp : c.Prime) (c2 : c≠2)
    (dc : c∣1+p^n.factorization p) (ds : c∣1+s^n.factorization s) : c^2∣n := by
  have sub : ({p,s} : Finset ℕ) ⊆ n.primeFactors := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  have two := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair distinct,prod_eq_two_mul h] at two
  have sq : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul dc ds).trans two
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp dv).symm)).symm
  exact (cop.pow_left 2).dvd_of_dvd_mul_left sq

end OMA.Large128.SimpleComponents

namespace OMA.Large128.LowSupport

open Finset Mass
open OMA.Large128.SimpleComponents (component collision)

private def free : Finset ℕ := {223,607,3967,8191,16381,19423}
private def saturated : Finset ℕ := {3,5,7,19,31}

private theorem half_bound {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime)
    (c2 : c≠2) (div : c∣r+1) : 2*c≤r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun d =>
      c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd even div)

private theorem possibilities : ∀ k : Fin 16, ∀v∈insert 1 free,
    13215≤2^k.val*v-1 → 2^k.val*v-1<50000 → (2^k.val*v-1).Prime →
    2^k.val*v-1=16381 ∨ 2^k.val*v-1=19423 := by
  have table : ∀k : Fin 16, ∀v∈insert 1 free,
      let r := 2^k.val*v-1
      13215≤r → r<50000 → r≠16381 → r≠19423 →
        ∃d∈({2,3,5,7,17,181} : Finset ℕ), 1<d ∧ d<r ∧ d∣r := by decide +kernel
  intro k v vm lo hi pr
  by_contra! off
  obtain ⟨d,_,one,less,dv⟩ := table k v vm lo hi off.1 off.2
  rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

private theorem narrow {r : ℕ} (rp : r.Prime) (lo : 13215≤r) (hi : r<50000)
    (support : ∀c, c.Prime → c≠2 → c∣r+1 → c∈free) : r=16381 ∨ r=19423 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vd : v∣r+1 := ⟨2^k,eq.trans (Nat.mul_comm _ _)⟩
  have pos : 0<v := by
    by_contra! bad
    have zero : v=0 := by omega
    simp [zero] at odd
  have ko : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have o := Nat.odd_iff.mp odd
    have rr := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have twok : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have two_v : 2*v ≤ r+1 := eq ▸ Nat.mul_le_mul_right v twok
  have vk : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
  have kr : k<16 := by
    by_contra! large
    have step : (2:ℕ)^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) large
    norm_num at step
    omega
  have free_factor (p : ℕ) (pp : p.Prime) (pd : p∣v) : p∈free := by
    have off : p≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr pd)
    exact support p pp off (pd.trans vd)
  have floor (p : ℕ) (m : p∈free) : 223≤p :=
    (by decide +kernel : ∀p∈free,223≤p) p m
  have values : v∈insert 1 free := by
    by_cases one : v=1
    · simp [one]
    obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd one
    have pm := free_factor p pp div
    obtain ⟨z,zv⟩ := div
    by_cases z1 : z=1
    · have v_eq : v=p := by simpa [z1] using zv
      rw [v_eq]; exact Finset.mem_insert_of_mem pm
    obtain ⟨q,qp,qz⟩ := Nat.exists_prime_and_dvd z1
    have zd : z∣v := ⟨p,zv.trans (Nat.mul_comm _ _)⟩
    have qm := free_factor q qp (qz.trans zd)
    have zdpos : 0<z := by
      by_contra! bad
      have zero : z=0 := by omega
      rw [zero,mul_zero] at zv
      omega
    have bound := Nat.mul_le_mul (floor p pm) ((floor q qm).trans (Nat.le_of_dvd zdpos qz))
    omega
  have rew : 2^k*v-1=r := by omega
  have candidates := possibilities ⟨k,kr⟩ v values
  specialize candidates (by simpa only [rew] using lo) (by simpa only [rew] using hi)
    (by simpa only [rew] using rp)
  simpa only [rew] using candidates

private theorem narrow_simple {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (rd : r∣n) (er : n.factorization r=1) (low : 13215≤r) (hi : r<50000)
    (previous : ∀c, c.Prime → c≠2 → c∣n → c∣r+1 → c∈Mass.fixed ∨ c=16381 ∨ c=19423) :
    r=16381 ∨ r=19423 := by
  apply narrow rp low hi
  intro c cp c2 cd
  have cc : c∣1+r^n.factorization r := by simpa [er,Nat.add_comm] using cd
  have cn := component hn rp rd cp c2 cc
  have known : c∈Mass.fixed ∨ c=16381 ∨ c=19423 := previous c cp c2 cn cd
  have cs : c∉saturated := by
    intro sat
    have donors : ∀x∈saturated, ∃s∈Mass.fixed,s≠2 ∧ s<13215 ∧ x∣s+1 := by decide +kernel
    obtain ⟨s,ms,s2,sl,d⟩ := donors c sat
    have sp : s.Prime := by
      simp only [Mass.fixed,Finset.mem_insert,Finset.mem_singleton] at ms
      rcases ms with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have es := Mass.small_simple hn hS hmin sp s2 (hf s ms) (by omega)
    have ds : c∣1+s^n.factorization s := by simpa [es,Nat.add_comm] using d
    have sq := collision hn rp rd sp (hf s ms) (by omega) cp c2 cc ds
    have bottom := hmin c ((hS c).mpr ⟨cp,c2,sq⟩)
    have bound := (by decide +kernel : ∀x∈saturated,x≤31) c sat
    omega
  rcases known with m|rfl|rfl
  · exact (by decide +kernel : ∀x∈Mass.fixed,x∉saturated → x∈free) c m cs
  · decide
  · decide

/-- Every odd prime divisor below 25000 is either forced in #44122.H3
or one of the two possible additional simple primes. -/
theorem below_25000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (hi : r<25000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  have low := Mass.prime_gap hn hS hmin hf rp r2 rd fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd (Mass.small_simple hn hS hmin rp r2 rd hi)
    low (by omega) ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  refine Or.inl ?_
  by_contra missing
  have gap := Mass.prime_gap hn hS hmin hf cp c2 cn missing
  omega

/-- The same list exhausts all *simple* odd prime divisors below 50000. -/
theorem simple_below_50000 {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (rp : r.Prime) (r2 : r≠2) (rd : r∣n) (er : n.factorization r=1) (hi : r<50000) :
    r∈Mass.fixed ∨ r=16381 ∨ r=19423 := by
  by_cases fm : r∈Mass.fixed
  · exact Or.inl fm
  refine Or.inr (narrow_simple hn hS hmin hf rp rd er (Mass.prime_gap hn hS hmin hf rp r2 rd fm) hi ?_)
  intro c cp c2 cn cd
  have half := half_bound rp r2 cp c2 cd
  have ne25 : c≠25000 := by rintro rfl; exact (by norm_num : ¬(25000:ℕ).Prime) cp
  exact below_25000 hn hS hmin hf cp c2 cn (by omega)

end OMA.Large128.LowSupport

namespace OMA.Large128.Official

/-- Every simple odd prime below 50000 is on this list. At most one of the two
additional primes can divide the same unitary-perfect number. -/
theorem structural {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p)
    (hfixed : ∀p∈({3,5,7,19,31,223,607,3967,8191}:Finset ℕ),p∣n) :
    (∀r : ℕ, r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈({3,5,7,19,31,223,607,3967,8191,16381,19423}:Finset ℕ)) ∧
      ¬(16381∣n ∧ 19423∣n) := by
  constructor
  · intro r pr r2 rn e small
    rcases LowSupport.simple_below_50000 hn hS hmin hfixed pr r2 rn e small with m|rfl|rfl
    · exact (by decide +kernel :
        Mass.fixed ⊆ ({3,5,7,19,31,223,607,3967,8191,16381,19423}:Finset ℕ)) m
    · decide
    · decide
  · rintro ⟨d1,d2⟩
    have dis : Disjoint Mass.fixed ({16381,19423}:Finset ℕ) := by decide +kernel
    have count := Mass.at_most_one hn hS hmin hfixed dis (by
      intro p m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨by norm_num,by decide,d1,by decide⟩
      · obtain rfl := Finset.mem_singleton.mp m
        exact ⟨by norm_num,by decide,d2,by decide⟩)
    have two : ({16381,19423}:Finset ℕ).card=2 := by decide
    omega

/-- Product bound for an arbitrary finite collection of further simple prime divisors. -/
theorem simple_product {n : ℕ} {S X : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p)
    (hfixed : ∀p∈({3,5,7,19,31,223,607,3967,8191}:Finset ℕ),p∣n)
    (dis : Disjoint ({3,5,7,19,31,223,607,3967,8191}:Finset ℕ) X)
    (simple : ∀p∈X,p.Prime ∧ p∣n ∧ n.factorization p=1) :
    ∏p∈X,(1+(p:ℚ))/(p:ℚ) ≤ 4398379319617/4398046511104 :=
  Mass.extra_product hn hS hmin hfixed dis simple

end OMA.Large128.Official
