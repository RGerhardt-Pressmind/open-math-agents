import OMAStatements.S_mo_302318

namespace SignedPart302318
open OMA.S_mo_302318 Finset Polynomial
open scoped Classical

def sg (v : Bool) : ℤ := if v then -1 else 1

def char {n : ℕ} (b : Slot n → Bool) (m : Row n) : ℤ :=
  ∏ u ∈ OMA.S_mo_302318.support m, sg (b u)

def weight {n : ℕ} (b : Slot n → Bool) : ℕ :=
  ((partitions n).filter fun m => char b m = -1).card

lemma char_cases {n : ℕ} (b : Slot n → Bool) (m : Row n) :
    char b m = 1 ∨ char b m = -1 := by
  unfold char
  generalize OMA.S_mo_302318.support m = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    rw [prod_insert hu]
    rcases ih with h|h <;> rw [h] <;> cases b u <;> norm_num [sg]

lemma char_full {n : ℕ} (b : Slot n → Bool) (m : Row n) :
    char b m = ∏ u : Slot n, if u ∈ OMA.S_mo_302318.support m then sg (b u) else 1 := by
  rw [← Finset.prod_filter]
  simp [char]

lemma orth {n : ℕ} (t : Finset (Row n)) :
    ∑ b : Slot n → Bool, ∏ m ∈ t, char b m =
      if balanced t then (2 : ℤ) ^ Fintype.card (Slot n) else 0 := by
  classical
  let d (u : Slot n) := (t.filter fun m => u ∈ OMA.S_mo_302318.support m).card
  have hp (b : Slot n → Bool) : (∏ m ∈ t, char b m) = ∏ u, sg (b u) ^ d u := by
    simp_rw [char_full]
    rw [Finset.prod_comm]
    apply prod_congr rfl
    intro u _
    rw [← Finset.prod_filter]
    simp [d]
  simp_rw [hp]
  rw [← Fintype.prod_sum (fun u (v : Bool) => sg v ^ d u)]
  have hsum (u : Slot n) : (∑ v : Bool, sg v ^ d u) = if Even (d u) then 2 else 0 := by
    rw [Fintype.sum_bool]
    simp only [sg, if_true, Bool.false_eq_true, if_false, one_pow, neg_one_pow_eq_ite]
    split <;> norm_num
  simp_rw [hsum]
  by_cases h : balanced t
  · rw [if_pos h]
    calc
      _ = ∏ _u : Slot n, (2 : ℤ) := prod_congr rfl (fun u _ => if_pos (h u))
      _ = _ := by simp
  · rw [if_neg h]
    have h' : ¬ ∀ u, Even (d u) := h
    obtain ⟨u, hu⟩ := not_forall.mp h'
    exact Finset.prod_eq_zero (mem_univ u) (if_neg hu)

noncomputable def dualTerm {n : ℕ} (t : Finset (Row n)) : ℤ[X] :=
  (1 + X) ^ ((partitions n).card - t.card) * (1 - X) ^ t.card

noncomputable def factorTerm {n : ℕ} (b : Slot n → Bool) (m : Row n) : ℤ[X] :=
  (C (char b m) * (1 - X)) + (1 + X)

lemma factor_expand {n : ℕ} (b : Slot n → Bool) :
    ∏ m ∈ partitions n, factorTerm b m =
      ∑ t ∈ (partitions n).powerset, dualTerm t * C (∏ m ∈ t, char b m) := by
  classical
  unfold factorTerm
  rw [Finset.prod_add]
  apply sum_congr rfl
  intro t ht
  rw [Finset.prod_mul_distrib, ← map_prod]
  simp only [Finset.prod_const, Finset.card_sdiff_of_subset (mem_powerset.mp ht)]
  unfold dualTerm
  ring

lemma factor_monomial {n : ℕ} (b : Slot n → Bool) :
    ∏ m ∈ partitions n, factorTerm b m = C ((2 : ℤ) ^ (partitions n).card) * X ^ weight b := by
  classical
  have h (m : Row n) : factorTerm b m = C (2 : ℤ) * (if char b m = -1 then X else 1) := by
    rcases char_cases b m with hc|hc <;> simp [factorTerm, hc] <;> ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp [weight]

lemma duality (n : ℕ) :
    C ((2 : ℤ) ^ Fintype.card (Slot n)) * enumerator n =
      C ((2 : ℤ) ^ (partitions n).card) * ∑ b : Slot n → Bool, X ^ weight b := by
  classical
  let D : ℤ[X] := ∑ b : Slot n → Bool, ∏ m ∈ partitions n, factorTerm b m
  have h₁ : D = C ((2 : ℤ) ^ (partitions n).card) * ∑ b : Slot n → Bool, X ^ weight b := by
    dsimp only [D]
    simp_rw [factor_monomial]
    rw [Finset.mul_sum]
  rw [← h₁]
  dsimp only [D]
  simp_rw [factor_expand]
  rw [Finset.sum_comm]
  unfold enumerator
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, ← map_sum, orth]
  by_cases h : balanced t <;> simp [h, dualTerm, mul_comm]

lemma degree_max {n : ℕ} (q : Slot n → Bool) (hq : ∀ b : Slot n → Bool, weight b ≤ weight q) :
    (enumerator n).natDegree = weight q := by
  classical
  have H := congrArg Polynomial.natDegree (duality n)
  rw [natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_C_mul (pow_ne_zero _ (by norm_num))] at H
  rw [H]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp [finsetSum_coeff, coeff_X_pow, fun b => Nat.ne_of_gt (lt_of_le_of_lt (hq b) hj)]
  · simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_boole, ne_eq, Int.natCast_eq_zero,
      Finset.card_eq_zero]
    exact Finset.nonempty_iff_ne_empty.mp ⟨q, by simp⟩

end SignedPart302318

namespace SignedPart302318
open OMA.S_mo_302318 Finset Polynomial

def entry (e : ℕ → ℕ → Bool) (k j : ℕ) : ℤ :=
  if j = 0 then 1 else if e k j then -1 else 1

noncomputable def shortFactor (e : ℕ → ℕ → Bool) (k n : ℕ) : ℤ[X] :=
  ∑ j : Fin (n + 1), C (entry e k j.val) * X ^ (k * j.val)

def agree (n : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ t ≤ n, PowerSeries.coeff t f = PowerSeries.coeff t g

lemma agree_mul {n : ℕ} {f g h k : PowerSeries ℤ} (hf : agree n f g) (hh : agree n h k) :
    agree n (f * h) (g * k) := by
  intro t ht
  simp only [PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro z hz
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
  rw [hf z.1 (by omega), hh z.2 (by omega)]

lemma agree_poly_prod {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (g : ι → ℤ[X]) (h : ∀ i ∈ s, agree n (f i) (g i : PowerSeries ℤ)) :
    agree n (∏ i ∈ s, f i) ((∏ i ∈ s, g i : ℤ[X]) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agree]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Polynomial.coe_mul]
    exact agree_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma agree_short (e : ℕ → ℕ → Bool) (k n : ℕ) (hk : 0 < k) :
    agree n (signedFactor e k) (shortFactor e k n : PowerSeries ℤ) := by
  classical
  intro t ht
  simp only [Polynomial.coeff_coe, shortFactor, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, signedFactor, PowerSeries.coeff_mk]
  by_cases hd : k ∣ t
  · let j : Fin (n + 1) := ⟨t / k, by exact Nat.lt_succ_of_le ((Nat.div_le_self ..).trans ht)⟩
    have hj : k * j.val = t := Nat.mul_div_cancel' hd
    have he (z : Fin (n + 1)) (hz : z ≠ j) : t ≠ k * z.val := by
      intro h
      apply hz
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left hk (h.symm.trans hj.symm)
    rw [Finset.sum_eq_single j]
    · rw [if_pos hj.symm, mul_one]
      by_cases ht0 : t = 0
      · have hj0 : j.val = 0 := by simp [j, ht0]
        simp [entry, ht0, hj0]
      · have hj0 : j.val ≠ 0 := fun h => ht0 (by simpa [h] using hj.symm)
        simp [ht0, hd, entry, hj0, j]
    · intro z _ hz
      simp [he z hz]
    · simp
  · have he (z : Fin (n + 1)) : t ≠ k * z.val := fun h => hd ⟨z.val,h⟩
    have ht0 : t ≠ 0 := fun h => hd (h ▸ dvd_zero _)
    simp [hd, ht0, he]

lemma agree_large (e : ℕ → ℕ → Bool) {n k : ℕ} (hk : n < k) :
    agree n (signedFactor e k) 1 := by
  intro t ht
  rw [PowerSeries.coeff_one, signedFactor, PowerSeries.coeff_mk]
  by_cases ht0 : t = 0
  · simp [ht0]
  · have hd : ¬ k ∣ t := fun h => (Nat.not_le_of_lt (lt_of_le_of_lt ht hk)) (Nat.le_of_dvd (by omega) h)
    simp [hd, ht0]

lemma stable (e : ℕ → ℕ → Bool) {n N : ℕ} (h : n ≤ N) :
    coefficient N n e = coefficient n n e := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [← ih]
    unfold coefficient
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    let f := ∏ i : Fin N, signedFactor e (i.val + 1)
    have hh := agree_mul (f:=f) (g:=f) (fun _ _ => rfl) (agree_large e (show n < N+1 by omega))
    simpa only [mul_one, f] using hh n (le_refl n)

lemma coefficient_sum (e : ℕ → ℕ → Bool) (n : ℕ) :
    coefficient n n e = ∑ m ∈ partitions n, ∏ i : Fin n, entry e (i.val + 1) (m i).val := by
  classical
  unfold coefficient
  have h := agree_poly_prod (n:=n) univ (fun i : Fin n => signedFactor e (i.val + 1))
    (fun i => shortFactor e (i.val + 1) n) (fun i _ => agree_short e _ n (Nat.zero_lt_succ _))
  rw [h n (le_refl n), Polynomial.coeff_coe]
  unfold shortFactor
  rw [Fintype.prod_sum]
  simp only [Polynomial.finsetSum_coeff]
  unfold partitions
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
  by_cases hm : (∑ i : Fin n, (i.val + 1) * (m i).val) = n
  · rw [if_pos hm.symm, if_pos hm, mul_one]
  · rw [if_neg (Ne.symm hm), if_neg hm, mul_zero]

end SignedPart302318

namespace SignedPart302318
open OMA.S_mo_302318 Finset Polynomial

def restrictSigns (n : ℕ) (e : ℕ → ℕ → Bool) (u : Slot n) : Bool := e (u.1.val + 1) u.2.val

def liftSigns {n : ℕ} (b : Slot n → Bool) (k j : ℕ) : Bool :=
  if hk : k - 1 < n then if hj : j < n + 1 then b (⟨k-1,hk⟩, ⟨j,hj⟩) else false else false

lemma restrict_lift {n : ℕ} (b : Slot n → Bool) : restrictSigns n (liftSigns b) = b := by
  funext ⟨i, j⟩
  simp [restrictSigns, liftSigns, i.isLt, j.isLt]

lemma char_rows {n : ℕ} (e : ℕ → ℕ → Bool) (m : Row n) :
    char (restrictSigns n e) m = ∏ i : Fin n, entry e (i.val + 1) (m i).val := by
  unfold char OMA.S_mo_302318.support
  rw [Finset.prod_image (by intro a ha b hb h; exact congrArg Prod.fst h), Finset.prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : m i = 0
  · simp [h, entry]
  · have hv : (m i).val ≠ 0 := fun he => h (Fin.ext he)
    simp [h, entry, hv, restrictSigns, sg]
    rfl

lemma char_sum {n : ℕ} (b : Slot n → Bool) :
    (∑ m ∈ partitions n, char b m) = ((partitions n).card : ℤ) - 2 * weight b := by
  classical
  have h (m : Row n) : char b m = 1 - 2 * (if char b m = -1 then (1:ℤ) else 0) := by
    rcases char_cases b m with h|h <;> norm_num [h]
  conv_lhs => enter [2, m]; rw [h m]
  rw [sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [weight]

lemma coefficient_weight {n N : ℕ} (e : ℕ → ℕ → Bool) (h : n ≤ N) :
    coefficient N n e = ((partitions n).card : ℤ) - 2 * weight (restrictSigns n e) := by
  rw [stable e h, coefficient_sum]
  simp_rw [← char_rows]
  exact char_sum _

lemma least_at (n N : ℕ) (hN : n ≤ N) :
    IsLeast {z : ℤ | ∃ e : ℕ → ℕ → Bool, coefficient N n e = z} (minimumFormula n) := by
  classical
  obtain ⟨q, _, hm⟩ := univ.exists_max_image (@weight n) univ_nonempty
  have hd := degree_max q (fun b => hm b (mem_univ _))
  constructor
  · refine ⟨liftSigns q, ?_⟩
    rw [coefficient_weight _ hN, restrict_lift, minimumFormula, hd]
  · rintro z ⟨e, rfl⟩
    rw [coefficient_weight _ hN, minimumFormula, hd]
    have h := hm (restrictSigns n e) (mem_univ _)
    exact sub_le_sub_left (by exact_mod_cast Nat.mul_le_mul_left 2 h) _

lemma odd_min (n : ℕ) (hn : Odd n) : minimumFormula n = -((partitions n).card : ℤ) := by
  classical
  let e (k j : ℕ) : Bool := decide (¬Even (k*j))
  have he (k j : ℕ) : entry e k j = (-1 : ℤ) ^ (k*j) := by
    by_cases h : j = 0
    · simp [entry, h]
    · by_cases hpar : Even (k*j) <;> simp [entry, e, h, hpar, neg_one_pow_eq_ite]
  have hc : coefficient n n e = -((partitions n).card : ℤ) := by
    rw [coefficient_sum]
    have h (m : Row n) (hm : m ∈ partitions n) : (∏ i : Fin n, entry e (i.val + 1) (m i).val) = -1 := by
      simp_rw [he]
      rw [Finset.prod_pow_eq_pow_sum, (mem_filter.mp hm).2]
      exact hn.neg_one_pow
    rw [Finset.sum_congr rfl h]
    simp
  have hl := least_at n n (le_refl n)
  obtain ⟨a, ha⟩ := hl.1
  have hh := card_filter_le (s:=partitions n) (fun m => char (restrictSigns n a) m = -1)
  have hb : weight (restrictSigns n a) ≤ (partitions n).card := hh
  have gt := coefficient_weight a (le_refl n)
  have ht := hl.2 (show -((partitions n).card : ℤ) ∈ {z : ℤ | ∃ e, coefficient n n e = z} from ⟨e,hc⟩)
  omega

end SignedPart302318

theorem OMA.solution : type_of% @OMA.S_mo_302318.main := by
  intro n
  exact ⟨SignedPart302318.least_at n, SignedPart302318.odd_min n⟩
