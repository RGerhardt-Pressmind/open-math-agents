import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! The positive 19423 alternative of #59037.H4. In addition to the two small
ordinary-support and mass lemmas from the parent reductions (SimpleMass,
Large128Tools, Large128SmallSupport, OddMass, SupportCount), this source
contains the two-prime exclusion, the injective repeated-set bound, and
the options for the smallest remaining prime. All numeric tests are kernel checked. -/


section
/- # Products of the simple prime factors in the eightfold dyadic branch -/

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
end

section
/- Prime-power components and collisions in a unitary-perfect number. -/
namespace OMA.ElevenIndexPairs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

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

end OMA.ElevenIndexPairs
end

section
/- Classification of the possible small simple prime divisors in branch #44122.H3. -/
namespace OMA.Large128.LowSupport

open Finset Mass
open OMA.ElevenIndexPairs (component collision)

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

/-- There is at most one further simple prime below 50000. -/
theorem at_most_one_simple_below_50000 {n : ℕ} {S X : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hmin : ∀p∈S,25000≤p) (hf : ∀p∈Mass.fixed,p∣n)
    (dis : Disjoint Mass.fixed X)
    (hx : ∀p∈X,p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p<50000) : X.card≤1 := by
  apply Mass.at_most_one hn hS hmin hf dis
  intro p pm
  obtain ⟨pr,ne,dv,ex,lt⟩ := hx p pm
  refine ⟨pr,ne,dv,?_⟩
  rcases simple_below_50000 hn hS hmin hf pr ne dv ex lt with fixed|e|e
  · exact (Finset.disjoint_left.mp dis fixed pm).elim
  · omega
  · omega


end OMA.Large128.LowSupport
end

section
/- # Contribution from the repeated odd primes and the remaining ordinary primes -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def component (n p : ℕ) : ℚ :=
  (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

def extras (n : ℕ) (S : Finset ℕ) : Finset ℕ := (n.primeFactors.erase 2 \ S) \ fixed

theorem product_interpolation {X : Finset ℕ} (g : ℕ → ℚ) {t : ℚ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hg : ∀ p ∈ X, 0 ≤ g p) :
    ∏ p ∈ X, (1 + t * g p) ≤ 1 + t * ((∏ p ∈ X, (1 + g p)) - 1) := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hp ih =>
    have hgp := hg p (Finset.mem_insert_self _ _)
    have hrest (r : ℕ) (hr : r ∈ X) := hg r (Finset.mem_insert_of_mem hr)
    have hP : 1 ≤ ∏ r ∈ X, (1 + g r) := Finset.one_le_prod
      (fun r hr => by linarith [hrest r hr])
    have cross := mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) hgp)
      (sub_nonneg.mpr hP)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 + t * g p) * (1 + t * ((∏ r ∈ X, (1 + g r)) - 1)) :=
        mul_le_mul_of_nonneg_left (ih hrest) (by positivity)
      _ ≤ _ := by nlinarith only [cross]

theorem component_eq {n p : ℕ} (hp : 0 < p) :
    component n p = 1 + 1 / (p : ℚ) ^ n.factorization p := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  unfold component
  field_simp
  ring

theorem repeated_upper {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    ∏ p ∈ S, component n p ≤ 1 + 1 / 625000000 := by
  have hg (p : ℕ) (_ : p ∈ S) : 0 ≤ 5 / (p : ℚ) := by positivity
  have loc (p : ℕ) (hp : p ∈ S) :
      component n p ≤ 1 + (1 / 125000 : ℚ) * (5 / p) := by
    obtain ⟨pr, _, dvd⟩ := (hS p).1 hp
    have he := (pr.pow_dvd_iff_le_factorization hn.2.ne').1 dvd
    have hq : (25000 : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpos : (0 : ℚ) < p := by linarith
    have pw : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
      pow_le_pow_right₀ (by linarith) he
    rw [component_eq pr.pos]
    calc
      _ ≤ 1 + 1 / (p : ℚ) ^ 2 := by gcongr
      _ ≤ _ := by field_simp; nlinarith
  have first := Finset.prod_le_prod (fun p (_ : p ∈ S) => by unfold component; positivity) loc
  have second := product_interpolation (X := S) (fun p => 5 / (p : ℚ))
    (t := 1 / 125000) (by norm_num) (by norm_num) hg
  exact le_trans first (le_trans second (by linarith))

theorem extras_balance {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h2 : 2 ∣ n) :
    component n 2 * (∏ p ∈ S, component n p) *
        (8796093022208 / 4398379319617) * (∏ p ∈ extras n S, weight p) = 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have total : ∏ p ∈ n.primeFactors, component n p = 2 := by
    unfold component
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hn0)
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  have subS : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pr, ne, dvd⟩ := (hS p).1 hp
    exact Finset.mem_erase.mpr ⟨ne, Nat.mem_primeFactors.mpr ⟨pr,
      dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) dvd, hn0⟩⟩
  have cert : ∀ p ∈ fixed, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have subF : fixed ⊆ n.primeFactors.erase 2 \ S := by
    intro p hp
    obtain ⟨pr, ne, lt⟩ := cert p hp
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,
      Nat.mem_primeFactors.mpr ⟨pr, hfixed p hp, hn0⟩⟩, fun m => (not_le_of_gt lt) (hmin p m)⟩
  have one (p : ℕ) (hp : p ∈ n.primeFactors.erase 2 \ S) : component n p = weight p := by
    obtain ⟨he, hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨ne, hnmem⟩ := Finset.mem_erase.mp he
    obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hnmem
    have pos := pr.factorization_pos_of_dvd hn0 dvd
    have e : n.factorization p = 1 := by
      by_contra h
      exact hs ((hS p).2 ⟨pr, ne, (pr.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩)
    simp [component, weight, e]
  have eval : ∏ p ∈ fixed, weight p = 8796093022208 / 4398379319617 := by decide +kernel
  have hF : ∏ p ∈ fixed, component n p = 8796093022208 / 4398379319617 :=
    (Finset.prod_congr rfl (fun p hp => one p (subF hp))).trans eval
  have hX : ∏ p ∈ extras n S, component n p = ∏ p ∈ extras n S, weight p :=
    Finset.prod_congr rfl (fun p hp => one p (Finset.mem_sdiff.mp hp).1)
  rw [← Finset.mul_prod_erase _ _ htwo, ← Finset.prod_sdiff subS, ← Finset.prod_sdiff subF, hF] at total
  change (∏ p ∈ (n.primeFactors.erase 2 \ S) \ fixed, component n p) = _ at hX
  rw [hX] at total
  linarith only [total]

theorem lower_extras {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ q ∈ S, 25000 ≤ q) (hfixed : ∀ q ∈ fixed, q ∣ n)
    (h128 : 128 ≤ padicValNat 2 n) (hy : ∏ p ∈ S, (1 + 5 / (p : ℚ)) ≤ 5001 / 5000) :
    1000075670 / 1000000000 ≤ ∏ p ∈ extras n S, weight p := by
  have h2 := dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 128) h128)
  have hb := extras_balance hn hS hmin hfixed h2
  have two : component n 2 ≤ 1 + 1 / (2 : ℚ) ^ 128 := by
    have he : 128 ≤ n.factorization 2 := (n.factorization_def Nat.prime_two).symm ▸ h128
    have pw : (2 : ℚ)^128 ≤ 2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) he
    rw [component_eq (by decide : 0 < 2)]
    push_cast
    gcongr
  have sr := repeated_upper hn hS hmin hy
  have x0 : 0 ≤ ∏ p ∈ extras n S, weight p := Finset.prod_nonneg (by
    intro p hp
    unfold weight
    positivity)
  have s0 : 0 ≤ ∏ p ∈ S, component n p := Finset.prod_nonneg (by
    intro p hp
    unfold component
    positivity)
  have hs := mul_le_mul two sr s0 (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by norm_num : (0 : ℚ) ≤ 8796093022208 / 4398379319617)) x0
  rw [hb] at hm
  norm_num at hm ⊢
  linarith

end OMA.Large128.Mass
end

section
/- # Minimum number of ordinary primes after the nine prescribed primes are removed -/

open scoped BigOperators
open Erdos1052

namespace OMA.Large128.Mass

private theorem no_prime_interval {r : ℕ} (pr : r.Prime) :
    ¬(68378 ≤ r ∧ r ≤ 68386) ∧ ¬(41348 ≤ r ∧ r ≤ 41350) := by
  constructor <;> rintro ⟨lo,hi⟩ <;> interval_cases r <;> norm_num at pr

theorem four_if_large {X : Finset ℕ}
    (large : ∀ p ∈ X, 50000 ≤ p)
    (lower : 1000075670 / 1000000000 ≤ ∏ p ∈ X, weight p) :
    4 ≤ X.card := by
  by_contra! few
  have up (p : ℕ) (hp : p ∈ X) : weight p ≤ (50001 / 50000 : ℚ) := by
    have h : (50000 : ℚ) ≤ p := by exact_mod_cast large p hp
    unfold weight
    field_simp
    linarith
  have b := Finset.prod_le_prod (fun p (_ : p ∈ X) => by unfold weight; positivity) up
  rw [Finset.prod_const] at b
  have c : (50001/50000 : ℚ)^X.card ≤ (50001/50000 : ℚ)^3 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith [le_trans (le_trans lower b) c]

theorem three_if_small {X : Finset ℕ} {p : ℕ} (pm : p ∈ X)
    (choice : p = 16381 ∨ p = 19423) (pr : ∀r∈X, r.Prime)
    (lower : 1000075670 / 1000000000 ≤ ∏ r ∈ X, weight r)
    (upper : ∏ r ∈ X, weight r ≤ 4398379319617 / 4398046511104) : 3 ≤ X.card := by
  by_contra! few
  have erase := Finset.card_erase_of_mem pm
  rw [← Finset.mul_prod_erase _ _ pm] at lower upper
  by_cases empty : X.erase p = ∅
  · rw [empty,Finset.prod_empty,mul_one] at lower
    rcases choice with rfl | rfl <;> norm_num [weight] at lower
  · have pos : 0 < (X.erase p).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show (X.erase p).card = 1 by omega)
    have rmem : r ∈ X.erase p := hr ▸ Finset.mem_singleton_self r
    have rp := pr r (Finset.mem_erase.mp rmem).2
    have hp : (0 : ℚ) < r := by exact_mod_cast rp.pos
    rw [hr,Finset.prod_singleton] at lower upper
    have bounds := no_prime_interval rp
    rcases choice with rfl | rfl
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 68378 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 68377 := by exact_mod_cast (show r ≤ 68377 by omega)
        linarith
      have b : r ≤ 68386 := by
        by_contra! h
        have hh : (68387 : ℚ) ≤ r := by exact_mod_cast (show 68387 ≤ r by omega)
        linarith
      exact bounds.1 ⟨a,b⟩
    · norm_num [weight] at lower upper
      field_simp at lower upper
      have a : 41348 ≤ r := by
        by_contra! h
        have hh : (r : ℚ) ≤ 41347 := by exact_mod_cast (show r ≤ 41347 by omega)
        linarith
      have b : r ≤ 41350 := by
        by_contra! h
        have hh : (41351 : ℚ) ≤ r := by exact_mod_cast (show 41351 ≤ r by omega)
        linarith
      exact bounds.2 ⟨a,b⟩

theorem extras_card {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hmin : ∀q∈S, 25000≤q) (fd : ∀p∈fixed, p∣n)
    (ha : 128 ≤ padicValNat 2 n) (hy : ∏p∈S,(1+5/(p:ℚ)) ≤ 5001/5000) :
    3 ≤ (extras n S).card ∧
    ((¬16381∣n ∧ ¬19423∣n) → 4 ≤ (extras n S).card) := by
  let X := extras n S
  have simple (p : ℕ) (m : p ∈ X) : p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
    obtain ⟨m, nf⟩ := Finset.mem_sdiff.mp m
    obtain ⟨m, ns⟩ := Finset.mem_sdiff.mp m
    obtain ⟨ne, m⟩ := Finset.mem_erase.mp m
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp m
    have hp := pr.factorization_pos_of_dvd hn.2.ne' dv
    refine ⟨pr,ne,dv,?_,nf⟩
    by_contra bad
    exact ns ((hS p).2 ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  have lo := lower_extras hn hS hmin fd ha hy
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr
    (fun p pf xp => (Finset.mem_sdiff.mp xp).2 pf)
  have up := extra_product hn hS hmin fd dis (fun p m => by
    obtain ⟨pr, _, dv, e, _⟩ := simple p m
    exact ⟨pr,dv,e⟩)
  have options (p : ℕ) (m : p ∈ X) (small : p < 50000) : p=16381 ∨ p=19423 := by
    obtain ⟨pr, ne, dv, e, nf⟩ := simple p m
    exact (OMA.Large128.LowSupport.simple_below_50000 hn hS hmin fd pr ne dv e small).resolve_left nf
  have large_case (none : ∀p∈X, p≠16381 ∧ p≠19423) : 4 ≤ X.card := by
    apply four_if_large _ lo
    intro p m
    by_contra! h
    rcases options p m h with h1 | h2
    · exact (none p m).1 h1
    · exact (none p m).2 h2
  constructor
  · by_cases small : ∃p∈X, p<50000
    · obtain ⟨p,m,h⟩ := small
      exact three_if_small m (options p m h) (fun q mq => (simple q mq).1) lo up
    · push Not at small
      exact le_trans (by decide : 3 ≤ 4) (four_if_large small lo)
  · rintro ⟨n1,n2⟩
    apply large_case
    intro p m
    have d := (simple p m).2.2.1
    exact ⟨fun e => n1 (e ▸ d),fun e => n2 (e ▸ d)⟩

end OMA.Large128.Mass
end

section
/- The exact residual mass for the 19423 branch, and the rational bounds for two primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

abbrev L : ℚ := 1942446973841/1942400000000
abbrev U : ℚ := 140740892133313/140737488355328

private theorem wmono {x y : ℕ} (xp : 0 < x) (le : x ≤ y) : weight y ≤ weight x := by
  have xq : (0:ℚ) < x := by exact_mod_cast xp
  have lq : (x:ℚ) ≤ y := by exact_mod_cast le
  exact (div_le_div_iff₀ (xq.trans_le lq) xq).mpr (by nlinarith)

private theorem wprod {a b x y : ℕ} (ap : 0 < a) (bp : 0 < b) (ax : a ≤ x) (bv : b ≤ y) :
    weight x * weight y ≤ weight a * weight b :=
  mul_le_mul (wmono ap ax) (wmono bp bv) (by unfold weight; positivity) (by unfold weight; positivity)

theorem pair_bounds {q r : ℕ} (base : 50000 ≤ q) (order : q < r) (lower : L ≤ weight q*weight r) :
    q ≤ 82702 ∧ r ≤ 239044 := by
  constructor
  · by_contra! large
    have bounds := wprod (by decide : 0 < 82703) (by decide : 0 < 82703) (by omega : 82703 ≤ q) (by omega : 82703 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])
  · by_contra! large
    have bounds := wprod (by decide : 0 < 50000) (by decide : 0 < 239045) base (by omega : 239045 ≤ r)
    exact (not_lt_of_ge (lower.trans bounds)) (by norm_num [weight,L])

private theorem weight_from_kernel {q u : ℕ} (large : 50000 ≤ q) (upos : 0 < u) (half : 2*u ≤ q+1) :
    weight q ≤ 1+(5/(u:ℚ))/9 := by
  have qpos : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have upos' : (0:ℚ)<u := by exact_mod_cast upos
  have small : 9*(u:ℚ) ≤ 5*q := by exact_mod_cast (show 9*u ≤ 5*q by omega)
  unfold weight
  field_simp
  nlinarith

theorem no_distinct_kernels {q r u v : ℕ} (ql : 50000 ≤ q) (rl : 50000 ≤ r)
    (up : 0 < u) (vp : 0 < v) (halfq : 2*u ≤ q+1) (halfr : 2*v ≤ r+1)
    (lower : L ≤ weight q * weight r)
    (thin : (1+5/(u:ℚ))*(1+5/(v:ℚ)) ≤ 5001/5000) : False := by
  have left := weight_from_kernel ql up halfq
  have right := weight_from_kernel rl vp halfr
  have pair := mul_le_mul left right (by unfold weight; positivity : 0 ≤ weight r) (by positivity)
  let A : ℚ := 5/u
  let B : ℚ := 5/v
  change (1+A)*(1+B) ≤ 5001/5000 at thin
  change weight q*weight r ≤ (1+A/9)*(1+B/9) at pair
  have cross : 0 ≤ A*B := by dsimp [A,B]; positivity
  have interp : (1+A/9)*(1+B/9) ≤ 1+((1+A)*(1+B)-1)/9 := by nlinarith only [cross]
  have lim := lower.trans (pair.trans interp)
  norm_num [L] at lim
  linarith

theorem near2 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (2*q-1 ≤ r ∧ r ≤ 2*q+1)) : False := by
  have qpos := qp.pos
  have bottom : 62022 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 62021) (by omega : r ≤ 124043)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 62026 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 62027) (by decide : 0 < 124053) (by omega : 62027 ≤ q) (by omega : 124053 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near3 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (3*q-1 ≤ r ∧ r ≤ 3*q+2)) : False := by
  have qpos := qp.pos
  have bottom : 55130 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 55129) (by omega : r ≤ 165389)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 55134 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 55135) (by decide : 0 < 165404) (by omega : 55135 ≤ q) (by omega : 165404 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem near4 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : (4*q-1 ≤ r ∧ r ≤ 4*q+3)) : False := by
  have qpos := qp.pos
  have bottom : 51685 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 51684) (by omega : r ≤ 206739)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 51688 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 51689) (by decide : 0 < 206755) (by omega : 51689 ≤ q) (by omega : 206755 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed126943 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=126943) : False := by
  have qpos := qp.pos
  have bottom : 61322 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 61321) (by omega : r ≤ 126943)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 61328 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 61329) (by decide : 0 < 126943) (by omega : 61329 ≤ q) (by omega : 126943 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed131071 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=131071) : False := by
  have qpos := qp.pos
  have bottom : 60403 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 60402) (by omega : r ≤ 131071)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 60409 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 60410) (by decide : 0 < 131071) (by omega : 60410 ≤ q) (by omega : 131071 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

theorem fixed155383 {q r : ℕ} (qp : q.Prime) (rp : 0 < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U) (shape : r=155383) : False := by
  have qpos := qp.pos
  have bottom : 56340 ≤ q := by
    by_contra! small
    have cmp := wprod qpos rp (by omega : q ≤ 56339) (by omega : r ≤ 155383)
    exact (not_lt_of_ge (cmp.trans upper)) (by norm_num [weight,U])
  have top : q ≤ 56345 := by
    by_contra! large
    have cmp := wprod (by decide : 0 < 56346) (by decide : 0 < 155383) (by omega : 56346 ≤ q) (by omega : 155383 ≤ r)
    exact (not_lt_of_ge (lower.trans cmp)) (by norm_num [weight,L])
  interval_cases q <;> norm_num1 at qp

end OMA.Large128.With19423
end

section
/- Ordinary successor factorizations below the pair mass cutoff. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

def heads : Finset ℕ := {223,3967,8191,19423}
private def odds : Finset ℕ := {1,223,3967,8191,19423,49729}

theorem twice_dvd {r c : ℕ} (rp : r.Prime) (r2 : r≠2) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣r+1) : 2*c∣r+1 := by
  have even : 2∣r+1 := by have := Nat.odd_iff.mp (rp.odd_of_ne_two r2); omega
  have cop : (2:ℕ).Coprime c := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => c2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cp).mp d).symm)
  exact cop.mul_dvd_of_dvd_of_dvd even dv

private theorem tiny_odd {v : ℕ} (positive : 0 < v) (odd : Odd v) (cap : v ≤ 119522)
    (allowed : ∀p,p.Prime → p∣v → p∈heads) : v∈odds := by
  by_cases one : v=1
  · simp [one,odds]
  obtain ⟨x,xp,xd⟩ := Nat.exists_prime_and_dvd one
  have xm := allowed x xp xd
  obtain ⟨z,eq⟩ := xd
  by_cases z1 : z=1
  · have vx : v=x := by simpa [z1] using eq
    rw [vx]
    exact (by decide : heads⊆odds) xm
  obtain ⟨y,yp,yd⟩ := Nat.exists_prime_and_dvd z1
  have zv : z∣v := ⟨x,eq.trans (mul_comm _ _)⟩
  have ym := allowed y yp (yd.trans zv)
  have zp : 0<z := by
    by_contra! h
    have zero : z=0 := by omega
    rw [zero,mul_zero] at eq
    omega
  have size : x*y ≤ 119522 := by
    have le := Nat.mul_le_mul_left x (Nat.le_of_dvd zp yd)
    omega
  have both := (by decide +kernel : ∀x∈heads,∀y∈heads,x*y≤119522 → x=223 ∧ y=223) x xm y ym size
  rcases both with ⟨rfl,rfl⟩
  obtain ⟨k,zk⟩ := yd
  have ov := Nat.odd_iff.mp odd
  have vk : v=49729 := by omega
  simp [vk,odds]

private theorem pure_table : ∀k : Fin 18, ∀v∈odds,
    let t := 2^k.val*v-1
    50000≤t → t≤239044 → t≠126943 → t≠131071 → t≠155383 →
      ∃d∈({3,5,7,271}: Finset ℕ),
        1 < d ∧ d < t ∧ d∣t := by decide +kernel

theorem pure_options {r : ℕ} (rp : r.Prime) (lo : 50000 ≤ r) (hi : r ≤ 239044)
    (support : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads) : r=126943 ∨ r=131071 ∨ r=155383 := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : r+1≠0)
  have vp : 0<v := by have := Nat.odd_iff.mp odd; omega
  have kp : k≠0 := by
    rintro rfl
    simp only [pow_zero,one_mul] at eq
    have := Nat.odd_iff.mp odd
    have := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    omega
  have two : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have vv := Nat.mul_le_mul_right v two
  have cap : v ≤ 119522 := by omega
  have vd : v∣r+1 := ⟨2^k,eq.trans (mul_comm _ _)⟩
  have kk : k < 18 := by
    by_contra! bad
    have big : (2:ℕ)^18 ≤ 2^k := Nat.pow_le_pow_right (by decide) bad
    have le : 2^k ≤ r+1 := Nat.le_of_dvd (Nat.succ_pos _) ⟨v,eq⟩
    norm_num at big
    omega
  have vm := tiny_odd vp odd cap (fun c cp cd => support c cp (fun two => by
    subst c
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr cd)) (cd.trans vd))
  by_contra! none
  have tv : 2^k*v-1=r := by omega
  have table := pure_table ⟨k,kk⟩ v vm
  dsimp only at table
  rw [tv] at table
  obtain ⟨d,_,gt,lt,dv⟩ := table lo hi none.1 none.2.1 none.2.2
  have pair := (Nat.dvd_prime rp).mp dv
  omega

/-- One repeated prime must divide the successor of the smaller member. -/
theorem smaller_from_kernel {q u : ℕ} (ql : 50000 ≤ q) (qh : q ≤ 82702) (ul : 25000 ≤ u)
    (dv : 2*u∣q+1) : q+1=2*u := by
  obtain ⟨j,eq⟩ := dv
  by_cases zero : j=0
  · simp [zero] at eq
  by_cases one : j=1
  · simpa [one] using eq
  have le := Nat.mul_le_mul_left (2*u) (show 2 ≤ j by omega)
  omega

/-- A direct q-edge or a repeated factor shared by q+1,r+1 gives a narrow linear band. -/
theorem no_pair_link {q r : ℕ} (qp : q.Prime) (ql : 50000 ≤ q) (ord : q < r)
    (rh : r ≤ 239044) (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (link : (2*q ∣ r+1) ∨ (q+1 ∣ r+1)) : False := by
  rcases link with direct|shared
  · obtain ⟨j,eq⟩ := direct
    have max : j ≤ 2 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (2*q) large
      omega
    interval_cases j
    · simp at eq
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)
  · obtain ⟨j,eq⟩ := shared
    have max : j ≤ 4 := by
      by_contra! large
      have le := Nat.mul_le_mul_left (q+1) large
      omega
    interval_cases j
    · simp at eq
    · simp at eq; omega
    · exact near2 qp (by omega) lower upper (by omega)
    · exact near3 qp (by omega) lower upper (by omega)
    · exact near4 qp (by omega) lower upper (by omega)

end OMA.Large128.With19423
end

section
/- The successor alternatives exhaust every possible pair in the residual mass interval. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass

theorem pair_impossible {q r : ℕ} {S : Finset ℕ} (qprime : q.Prime) (rprime : r.Prime)
    (ql : 50000 ≤ q) (order : q < r)
    (lower : L ≤ weight q*weight r) (upper : weight q*weight r ≤ U)
    (floor : ∀s∈S,25000 ≤ s) (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (qs : ∀c,c.Prime → c≠2 → c∣q+1 → c∈heads ∨ c∈S)
    (rs : ∀c,c.Prime → c≠2 → c∣r+1 → c∈heads ∨ c=q ∨ c∈S) : False := by
  obtain ⟨qh,rh⟩ := pair_bounds ql order lower
  have rl : 50000 ≤ r := by omega
  have x : ∃u∈S,u.Prime ∧ u≠2 ∧ u∣q+1 := by
    by_contra none
    have vals := pure_options qprime ql (by omega) (fun c cp c2 dc =>
      (qs c cp c2 dc).resolve_right (fun m => none ⟨c,m,cp,c2,dc⟩))
    omega
  obtain ⟨u,um,up,u2,uq⟩ := x
  have uq2 := twice_dvd qprime (by omega) up u2 uq
  have qeq := smaller_from_kernel ql qh (floor u um) uq2
  by_cases direct : q∣r+1
  · exact no_pair_link qprime ql order rh lower upper (Or.inl (twice_dvd rprime (by omega) qprime (by omega) direct))
  by_cases kernel : ∃v∈S,v.Prime ∧ v≠2 ∧ v∣r+1
  · obtain ⟨v,vm,vp,v2,vr⟩ := kernel
    have vr2 := twice_dvd rprime (by omega) vp v2 vr
    by_cases same : u=v
    · subst v
      exact no_pair_link qprime ql order rh lower upper (Or.inr (qeq.symm ▸ vr2))
    have sub : ({u,v}:Finset ℕ)⊆S := by
      intro t mt
      rcases Finset.mem_insert.mp mt with rfl|h
      · exact um
      · rw [Finset.mem_singleton] at h
        subst t
        exact vm
    have cap := Finset.prod_le_prod_of_subset_of_one_le (f:=fun x:ℕ => 1+5/(x:ℚ)) sub
      (fun _ _ => by positivity) (fun z _ _ => by
        have non : (0:ℚ) ≤ 5/(z:ℚ) := by positivity
        linarith)
    rw [Finset.prod_pair same] at cap
    exact no_distinct_kernels ql rl up.pos vp.pos (Nat.le_of_dvd (Nat.succ_pos _) uq2)
      (Nat.le_of_dvd (Nat.succ_pos _) vr2) lower (cap.trans thin)
  · have vals := pure_options rprime rl rh (fun c cp c2 dc =>
      (rs c cp c2 dc).resolve_right (fun h => h.elim (fun eq => direct (eq ▸ dc))
        (fun m => kernel ⟨c,m,cp,c2,dc⟩)))
    rcases vals with eq|eq|eq
    · exact fixed126943 qprime rprime.pos lower upper eq
    · exact fixed131071 qprime rprime.pos lower upper eq
    · exact fixed155383 qprime rprime.pos lower upper eq

end OMA.Large128.With19423
end

section
/- With 19423 present, the residual product needs at least three additional simple primes. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052 OMA.ElevenIndexPairs

private def known : Finset ℕ := insert 19423 fixed
private def spent : Finset ℕ := {3,5,7,19,31,607}

theorem extras_data {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (mem : p∈extras n S) :
    p.Prime ∧ p≠2 ∧ p∣n ∧ n.factorization p=1 ∧ p∉fixed := by
  obtain ⟨m,nf⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨m,ns⟩ := Finset.mem_sdiff.mp m
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp m
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
  refine ⟨pr,ne,dv,?_,nf⟩
  by_contra bad
  exact ns ((hS p).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem known_numbers : ∀s∈known,s.Prime ∧ s≠2 ∧ s<25000 := by
  intro s m
  simp only [known,fixed,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
private theorem known_donor : ∀c∈spent,∃s∈known,c∣s+1 := by decide +kernel
private theorem open_choice : ∀c∈known,c∉spent → c∈heads := by decide +kernel

theorem free_successor {n z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n)
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c∈S ∨ (c∈(extras n S).erase 19423 ∧ c < z) := by
  by_cases inKernel : c∈S
  · exact Or.inr (Or.inl inKernel)
  obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS zm
  have comp : c∣1+z^n.factorization z := by simpa [ze,Nat.add_comm] using dv
  have cn := OMA.ElevenIndexPairs.component hn zp zn cp c2 comp
  by_cases ck : c∈known
  · refine Or.inl (open_choice c ck ?_)
    intro used
    obtain ⟨s,sm,ds⟩ := known_donor c used
    obtain ⟨sp,s2,sl⟩ := known_numbers s sm
    have sn : s∣n := by
      rcases Finset.mem_insert.mp sm with eq|sf
      · exact eq ▸ d194
      · exact fd s sf
    have se := small_simple hn hS floor sp s2 sn sl
    have sq := collision hn zp zn sp sn (by omega) cp c2 comp
      (by simpa [se,Nat.add_comm] using ds)
    exact inKernel ((hS c).2 ⟨cp,c2,sq⟩)
  have nf : c∉fixed := fun cf => ck (Finset.mem_insert_of_mem cf)
  have cm : c∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨c2,Nat.mem_primeFactors.mpr ⟨cp,cn,hn.2.ne'⟩⟩,inKernel⟩,nf⟩
  have not194 : c≠19423 := fun eq => ck (by simp [known,eq])
  have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd zp (by omega) cp c2 dv)
  exact Or.inr (Or.inr ⟨Finset.mem_erase.mpr ⟨not194,cm⟩,by omega⟩)

private theorem support {n q r z c : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (all : extras n S = {19423,q,r})
    (zm : z∈extras n S) (zl : 50000 ≤ z) (cp : c.Prime) (c2 : c≠2)
    (dv : c∣z+1) : c∈heads ∨ c=q ∨ c=r ∨ c∈S := by
  rcases free_successor hn hS floor fd d194 zm zl cp c2 dv with h|h|⟨ce,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · obtain ⟨ne,cm⟩ := Finset.mem_erase.mp ce
    rw [all] at cm
    simp only [Finset.mem_insert,Finset.mem_singleton] at cm
    exact Or.inr ((cm.resolve_left ne).imp_right Or.inl)

theorem four_with_19423 {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000)
    (d194 : 19423∣n) (off163 : ¬16381∣n) : 4 ≤ (extras n S).card := by
  classical
  let X := extras n S
  have min := (extras_card hn hS floor fd ha thin).1
  by_contra! few
  change 3 ≤ X.card at min
  change X.card < 4 at few
  have Xcard : X.card=3 := by omega
  have pp : Nat.Prime 19423 := by norm_num1
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈X := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨pp,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have cy : (X.erase 19423).card=2 := by rw [Finset.card_erase_of_mem pm,Xcard]
  have sorted : ∃q r, q<r ∧ X.erase 19423={q,r} := by
    obtain ⟨x,y,ne,h⟩ := Finset.card_eq_two.mp cy
    rcases lt_or_gt_of_ne ne with ord|ord
    · exact ⟨x,y,ord,h⟩
    · exact ⟨y,x,ord,h.trans (Finset.pair_comm _ _)⟩
  obtain ⟨q,r,order,pair⟩ := sorted
  have qer : q∈X.erase 19423 := by rw [pair]; simp
  have rer : r∈X.erase 19423 := by rw [pair]; simp
  have qm := (Finset.mem_erase.mp qer).2
  have rm := (Finset.mem_erase.mp rer).2
  have qdata := extras_data hn hS qm
  have rdata := extras_data hn hS rm
  have ql : 50000 ≤ q := by
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd qdata.1 qdata.2.1
      qdata.2.2.1 qdata.2.2.2.1 small with fm|eq|eq
    · exact qdata.2.2.2.2 fm
    · exact off163 (eq ▸ qdata.2.2.1)
    · exact (Finset.mem_erase.mp qer).1 eq
  have actual : extras n S={19423,q,r} := by
    change X=insert 19423 {q,r}
    rw [←pair,Finset.insert_erase pm]
  have lo := lower_extras hn hS floor fd ha thin
  have dis : Disjoint fixed X := Finset.disjoint_left.mpr (fun s sf sx => (Finset.mem_sdiff.mp sx).2 sf)
  have hi := extra_product hn hS floor fd dis (fun z h => by
    obtain ⟨zp,_,zn,ze,_⟩ := extras_data hn hS h
    exact ⟨zp,zn,ze⟩)
  change 1000075670/1000000000 ≤ ∏u∈X,weight u at lo
  rw [←Finset.mul_prod_erase _ _ pm,pair,Finset.prod_pair (Nat.ne_of_lt order)] at lo hi
  have val : weight 19423=19424/19423 := by norm_num [weight]
  rw [val] at lo hi
  apply pair_impossible qdata.1 rdata.1 ql order (by dsimp [L]; linarith) (by dsimp [U]; linarith) floor thin
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd qdata.1 qdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual qm ql cp c2 div with h|h|h|h
    · exact Or.inl h
    · omega
    · omega
    · exact Or.inr h
  · intro c cp c2 div
    have half := Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd rdata.1 rdata.2.1 cp c2 div)
    rcases support hn hS floor fd d194 actual rm (by omega) cp c2 div with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · omega
    · exact Or.inr (Or.inr h)

end OMA.Large128.With19423
end

section
/- Specific deficit when every remaining simple successor has a different repeated prime divisor. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

private abbrev scale : ℚ := 50001/500000

private theorem one_kernel {p u : ℕ} (pl : 50000 ≤ p) (positive : 0 < u) (half : 2*u ≤ p+1) :
    weight p ≤ 1+scale*(5/(u:ℚ)) := by
  have pp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have up : (0:ℚ)<u := by exact_mod_cast positive
  have linear : 100000*(u:ℚ) ≤ 50001*p := by exact_mod_cast (show 100000*u ≤ 50001*p by omega)
  unfold weight scale
  field_simp
  nlinarith

/-- The product of all simple factors that can be assigned different repeated
successor factors is at most 1.0000200004. -/
theorem injective_kernel_cap {T S : Finset ℕ} (f : ℕ → ℕ)
    (large : ∀p∈T,50000 ≤ p) (assign : ∀p∈T,f p∈S ∧ 0 < f p ∧ 2*f p ≤ p+1)
    (inj : Set.InjOn f (T: Set ℕ)) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    ∏p∈T,weight p ≤ 2500050001/2500000000 := by
  let V := T.image f
  let g : ℕ → ℚ := fun u => 1+scale*(5/(u:ℚ))
  have first : ∏p∈T,weight p ≤ ∏p∈T,g (f p) := by
    apply Finset.prod_le_prod (fun p _ => by unfold weight; positivity)
    intro p pm
    exact one_kernel (large p pm) (assign p pm).2.1 (assign p pm).2.2
  have image : ∏u∈V,g u = ∏p∈T,g (f p) := Finset.prod_image (fun x hx y hy eq => inj hx hy eq)
  have subset : V ⊆ S := by
    intro u um
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp um
    exact (assign p pm).1
  have bounds (u : ℕ) : 1 ≤ g u := by
    dsimp [g,scale]
    have pos : 0 ≤ (5:ℚ)/u := by positivity
    linarith
  have second := Finset.prod_le_prod_of_subset_of_one_le (f:=g) subset
    (fun p _ => (by norm_num : (0:ℚ)≤1).trans (bounds p)) (fun p _ _ => bounds p)
  have weighted := product_interpolation (X:=S) (fun i => 5/(i:ℚ)) (t:=scale)
    (by norm_num [scale]) (by norm_num [scale]) (fun i _ => by positivity)
  change ∏u∈S,g u ≤ _ at weighted
  rw [←image] at first
  have result := first.trans (second.trans weighted)
  dsimp only [scale] at result
  linarith

/-- The complete residual set must either have an ordinary-only successor or
two distinct successors sharing a repeated prime. -/
theorem kernel_dilemma {T S : Finset ℕ} (large : ∀p∈T,50000 ≤ p)
    (simple : ∀p∈T,p.Prime) (repeatPrime : ∀u∈S,u.Prime ∧ u≠2)
    (lower : L ≤ ∏p∈T,weight p) (thin : ∏u∈S,(1+5/(u:ℚ)) ≤ 5001/5000) :
    (∃p∈T,∀u∈S,¬u∣p+1) ∨
      (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  classical
  by_cases uncovered : ∃p∈T,∀u∈S,¬u∣p+1
  · exact Or.inl uncovered
  right
  by_contra shared
  have cover (p : ℕ) (pm : p∈T) : ∃u∈S,u∣p+1 := by
    by_contra none
    exact uncovered ⟨p,pm,fun u um du => none ⟨u,um,du⟩⟩
  let f : ℕ → ℕ := fun p => if h : p∈T then (cover p h).choose else 0
  have use' (p : ℕ) (pm : p∈T) : f p∈S ∧ f p∣p+1 := by
    simpa only [f,dif_pos pm] using (cover p pm).choose_spec
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro p pm q qm eq
    by_contra ne
    exact shared ⟨p,pm,q,qm,ne,f p,(use' p pm).1,(use' p pm).2,eq.symm ▸ (use' q qm).2⟩
  have cap := injective_kernel_cap f large (fun p pm => by
    obtain ⟨um,dp⟩ := use' p pm
    obtain ⟨up,u2⟩ := repeatPrime _ um
    have base := large p pm
    exact ⟨um,up.pos,Nat.le_of_dvd (Nat.succ_pos _) (twice_dvd (simple p pm) (by omega) up u2 dp)⟩) inj thin
  exact (not_lt_of_ge (lower.trans cap)) (by norm_num [L])

end OMA.Large128.With19423
end

section
/- Successor factors of the actual remaining simple primes, including the smallest. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem remaining_bounds {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    (∀p∈(extras n S).erase 19423,p.Prime ∧ 50000 ≤ p) ∧
      L ≤ ∏p∈(extras n S).erase 19423,weight p := by
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  constructor
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,p2,pn,pe,nf⟩ := extras_data hn hS mem
    refine ⟨pp,?_⟩
    by_contra! small
    rcases OMA.Large128.LowSupport.simple_below_50000 hn hS floor fd pp p2 pn pe small with mf|eq|eq
    · exact nf mf
    · exact off163 (eq ▸ pn)
    · exact ne eq
  · have lo := lower_extras hn hS floor fd ha thin
    rw [←Finset.mul_prod_erase _ _ pm,show weight 19423=19424/19423 by norm_num [weight]] at lo
    dsimp [L]
    linarith

theorem raw_kernel_dilemma {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    let T := (extras n S).erase 19423
    (∃p∈T,∀u∈S,¬u∣p+1) ∨ (∃p∈T,∃q∈T,p≠q ∧ ∃u∈S,u∣p+1 ∧ u∣q+1) := by
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  exact kernel_dilemma (fun r hr => (data r hr).2) (fun r hr => (data r hr).1)
    (fun s m => ⟨((hS s).1 m).1,((hS s).1 m).2.1⟩) low thin

/-- Up to 239044 the least remaining simple prime has only three ordinary
possibilities, or its successor is twice, four times or eight times a repeated prime. -/
theorem raw_least_options {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p ≤ 239044) :
    (p=126943 ∨ p=131071 ∨ p=155383) ∨ ∃u∈S,p+1=2*u ∨ p+1=4*u ∨ p+1=8*u := by
  have mem := (Finset.mem_erase.mp pm).2
  have pp := (extras_data hn hS mem).1
  have resolved (c : ℕ) (cp : c.Prime) (c2 : c≠2) (dv : c∣p+1) : c∈heads ∨ c∈S := by
    rcases free_successor hn hS floor fd d194 mem low cp c2 dv with h|h|⟨m,h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim ((Nat.not_lt_of_ge (least c m)) h)
  by_cases someKernel : ∃u∈S,u∣p+1
  · right
    obtain ⟨u,um,dv⟩ := someKernel
    obtain ⟨up,u2,_⟩ := (hS u).mp um
    have base := floor _ um
    obtain ⟨k,eq⟩ := twice_dvd pp (by omega) up u2 dv
    have max : k ≤ 4 := by
      by_contra! highk
      have upper := Nat.mul_le_mul_left (2*u) highk
      omega
    refine ⟨u,um,?_⟩
    interval_cases k
    · simp at eq
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · have tri := resolved 3 Nat.prime_three (by decide) ⟨2*u,by omega⟩
      rcases tri with small|kernel
      · exact False.elim ((by decide : 3∉heads) small)
      · have := floor _ kernel
        omega
    · exact Or.inr (Or.inr (by omega))
  · exact Or.inl (pure_options pp low high (fun c cp c2 dc => (resolved c cp c2 dc).resolve_right
      (fun m => someKernel ⟨c,m,dc⟩)))

theorem raw_least_under_100000 {n p : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (d194 : 19423∣n) (pm : p∈(extras n S).erase 19423)
    (least : ∀q∈(extras n S).erase 19423,p ≤ q) (low : 50000 ≤ p) (high : p < 100000) :
    (p+1)/2∈S := by
  rcases raw_least_options hn hS floor fd d194 pm least low (by omega) with pure|⟨u,um,shape⟩
  · omega
  · have bound := floor _ um
    have up := ((hS u).mp um).1
    have ne : u≠25000 := fun eq => (by norm_num1 : ¬Nat.Prime 25000) (eq ▸ up)
    have same : (p+1)/2=u := by omega
    exact same ▸ um

end OMA.Large128.With19423
end

section
/- With the minimum possible four extra primes, a concrete small repeated prime is forced. -/
namespace OMA.Large128.With19423
open OMA.Large128.Mass Erdos1052

theorem raw_four_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n)
    (card : (extras n S).card=4) :
    let T := (extras n S).erase 19423
    ∃p∈T,(∀q∈T,p≤q) ∧ p ≤ 124021 ∧ ∃u∈S,u ≤ 62011 ∧ (p+1=2*u ∨ p+1=4*u) := by
  classical
  let T := (extras n S).erase 19423
  have nS : 19423∉S := fun m => (by have := floor _ m; omega)
  have pm : 19423∈extras n S := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,d194,hn.2.ne'⟩⟩,nS⟩,by decide⟩
  have count : T.card=3 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem pm,card]
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' nonempty
  have mem : p∈T := T.min'_mem nonempty
  have least : ∀q∈T,p≤q := fun q qm => T.min'_le q qm
  obtain ⟨data,low⟩ := remaining_bounds hn hS floor fd ha thin d194 off163
  have bound : p ≤ 124053 := by
    by_contra! large
    have point (q : ℕ) (qm : q∈T) : weight q ≤ 124055/124054 := by
      have qbig : (124054:ℚ) ≤ q := by exact_mod_cast (show 124054 ≤ q by have := least q qm; omega)
      have pos : (0:ℚ)<q := by linarith
      unfold weight
      field_simp
      linarith
    have mass := Finset.prod_le_prod (fun q (_ : q∈T) => by unfold weight; positivity) point
    rw [Finset.prod_const,count] at mass
    exact (not_lt_of_ge (low.trans mass)) (by norm_num [L])
  have narrow : p ≤ 124021 := by
    by_contra! bottom
    have noPrime (v : ℕ) (bot : 124022 ≤ v) (top : v ≤ 124053) (vp : v.Prime) : False := by
      interval_cases v <;> norm_num1 at vp
    exact noPrime p (by omega) bound (data p mem).1
  refine ⟨p,mem,least,narrow,?_⟩
  rcases raw_least_options hn hS floor fd d194 mem least (data p mem).2 (by omega) with vals|⟨u,um,forms⟩
  · omega
  · have ul := floor u um
    refine ⟨u,um,by omega,?_⟩
    omega

theorem raw_five_or_small_kernel {n : ℕ} {S : Finset ℕ} (hn : IsUnitaryPerfect n)
    (hS : ∀s,s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) (floor : ∀s∈S,25000 ≤ s)
    (fd : ∀s∈fixed,s∣n) (ha : 128 ≤ padicValNat 2 n)
    (thin : ∏s∈S,(1+5/(s:ℚ)) ≤ 5001/5000) (d194 : 19423∣n) (off163 : ¬16381∣n) :
    5 ≤ (extras n S).card ∨ ∃u∈S,u ≤ 62011 := by
  by_cases five : 5 ≤ (extras n S).card
  · exact Or.inl five
  have four := four_with_19423 hn hS floor fd ha thin d194 off163
  obtain ⟨_,_,_,_,u,um,ub,_⟩ := raw_four_small_kernel hn hS floor fd ha thin d194 off163 (by omega)
  exact Or.inr ⟨u,um,ub⟩

end OMA.Large128.With19423
end

#print axioms OMA.Large128.With19423.four_with_19423
#print axioms OMA.Large128.With19423.raw_kernel_dilemma
#print axioms OMA.Large128.With19423.raw_least_options
#print axioms OMA.Large128.With19423.raw_least_under_100000
#print axioms OMA.Large128.With19423.raw_four_small_kernel
#print axioms OMA.Large128.With19423.raw_five_or_small_kernel
