import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! Uniform unit-fraction product bounds for an unknown support of a given size. -/
namespace OMA.SupplierCard43

/-- Numerator of the unit-fraction product for these denominators. -/
def shifted (s : Multiset ℕ) : ℕ := (s.map (fun x => x+1)).prod

private theorem shifted_cons (x : ℕ) (s : Multiset ℕ) :
    shifted (x ::ₘ s) = (x+1)*shifted s := by simp [shifted]

private theorem positive_product (s : Multiset ℕ) (positive : ∀x∈s, 0<x) :
    0<s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (positive x (Multiset.mem_cons_self ..))
      (ih (fun y hy => positive y (Multiset.mem_cons_of_mem hy)))

private theorem shifted_ge (s : Multiset ℕ) : s.prod ≤ shifted s := by
  induction s using Multiset.induction_on with
  | empty => simp [shifted]
  | cons x s ih =>
    rw [Multiset.prod_cons,shifted_cons]
    exact Nat.mul_le_mul (by omega) ih

/-- Control the excess of the product using only its least permitted denominator. -/
private theorem envelope (d : ℕ) (s : Multiset ℕ)
    (least : ∀x∈s, d≤x) (positive : ∀x∈s, 0<x) :
    shifted s ≤ 2^s.card * s.prod ∧
      d * shifted s ≤ (d+2^s.card)*s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp [shifted]
  | cons x s ih =>
    have dx := least x (Multiset.mem_cons_self ..)
    have xp := positive x (Multiset.mem_cons_self ..)
    obtain ⟨h,h'⟩ := ih (fun y hy => least y (Multiset.mem_cons_of_mem hy))
      (fun y hy => positive y (Multiset.mem_cons_of_mem hy))
    simp only [shifted_cons,Multiset.card_cons,Multiset.prod_cons,pow_succ]
    constructor
    · calc
        (x+1)*shifted s ≤ (2*x)*(2^s.card*s.prod) := Nat.mul_le_mul (by omega) h
        _ = _ := by ring
    · calc
        d*((x+1)*shifted s) = x*(d*shifted s)+d*shifted s := by ring
        _ ≤ x*((d+2^s.card)*s.prod)+x*(2^s.card*s.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h') (Nat.mul_le_mul dx h)
        _ = _ := by ring

/-- An explicit upper bound for all denominators in a product of a given length. -/
def height : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, A =>
    let first := A*2^(k+1)
    max first (height k (A*(first+1)))

theorem factors_bounded (k : ℕ) : ∀(C A R : ℕ) (s : Multiset ℕ), s.card=k →
    0<A → A≤C → (∀x∈s,0<x) → A*shifted s=R*s.prod → ∀x∈s,x≤height k C := by
  induction k with
  | zero =>
    intro C A R s size _ _ _ _ x mem
    have eq : s=0 := Multiset.card_eq_zero.mp size
    subst s
    simp at mem
  | succ k ih =>
    intro C A R s size ap ac positive balance
    have nonempty : s.toFinset.Nonempty := by
      by_contra h
      have nil : s=0 := by simpa using h
      simp [nil] at size
    let d := s.toFinset.min' nonempty
    have dm : d∈s := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have least : ∀x∈s,d≤x := fun x hx =>
      Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
    let tail := s.erase d
    have decomp : d ::ₘ tail = s := Multiset.cons_erase dm
    have count : tail.card=k := by
      have h := congrArg Multiset.card decomp
      simp only [Multiset.card_cons,size] at h
      omega
    have tailpos : ∀x∈tail,0<x := fun x hx =>
      positive x (decomp ▸ Multiset.mem_cons_of_mem hx)
    have tp := positive_product tail tailpos
    have strict : s.prod < shifted s := by
      rw [←decomp, Multiset.prod_cons, shifted_cons]
      calc
        d*tail.prod < (d+1)*tail.prod := by nlinarith
        _ ≤ (d+1)*shifted tail := Nat.mul_le_mul_left _ (shifted_ge tail)
    have gap : A<R := by
      by_contra! rev
      have small := Nat.mul_le_mul_right s.prod rev
      have strong := Nat.mul_lt_mul_of_pos_left strict ap
      omega
    have ep := (envelope d s least positive).2
    have prodpos := positive_product s positive
    have cancel : d*R ≤ A*(d+2^s.card) := by
      refine Nat.le_of_mul_le_mul_right (c:=s.prod) ?_ prodpos
      calc
        (d*R)*s.prod = d*(R*s.prod) := by ring
        _ = A*(d*shifted s) := by rw [←balance]; ring
        _ ≤ A*((d+2^s.card)*s.prod) := Nat.mul_le_mul_left _ ep
        _ = _ := by ring
    have inc := Nat.mul_le_mul_left d (show A+1≤R by omega)
    have boundA : d ≤ A*2^s.card := by nlinarith only [inc,cancel]
    have bound : d≤C*2^(k+1) := by
      rw [size] at boundA
      exact boundA.trans (Nat.mul_le_mul_right _ ac)
    have cap : A*(d+1)≤C*(C*2^(k+1)+1) :=
      Nat.mul_le_mul ac (by omega)
    have tailbal : (A*(d+1))*shifted tail=(R*d)*tail.prod := by
      rw [←decomp,shifted_cons,Multiset.prod_cons] at balance
      simpa only [Nat.mul_assoc] using balance
    have all := ih (C*(C*2^(k+1)+1)) (A*(d+1)) (R*d) tail count
      (Nat.mul_pos ap (by omega)) cap tailpos tailbal
    intro x hx
    rw [←decomp,Multiset.mem_cons] at hx
    rcases hx with rfl|rest
    · exact bound.trans (le_max_left _ _)
    · exact (all _ rest).trans (le_max_right _ _)


/-- With a variable prime supplying 43, a bound on the support size bounds
every individual denominator, even when none of the ordinary primes is fixed. -/
theorem physical_bounds {a q : ℕ} {V : Finset ℕ} (positive : 0<q)
    (ordinary : ∀p∈V,0<p) (edge : 43∣q+1)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)) =
      2^(a+1)*(3^8*q)*(∏p∈V,p)) :
    let B := height (V.card+2) (2^18)
    2^a≤B ∧ q≤B ∧ ∀p∈V,p≤B := by
  let s : Multiset ℕ := (2^a) ::ₘ q ::ₘ V.val
  have ps : ∀x∈s,0<x := by
    intro x hx
    change x ∈ (2^a) ::ₘ q ::ₘ V.val at hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl|rfl|other
    · positivity
    · exact positive
    · exact ordinary x other
  have card : s.card=V.card+2 := by simp [s]
  have quotient : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  have left : 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) =
      2*(2^18*((2^a+1)*((q+1)*(∏p∈V,(p+1))))) := by
    calc
      _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈V,(p+1)) := by ring
      _ = _ := by rw [quotient];ring
  have right : 43*(2^(a+1)*(3^8*q)*(∏p∈V,p)) =
      2*((43*3^8)*((2^a)*(q*(∏p∈V,p)))) := by rw [pow_succ (2:ℕ) a];ring
  have prim : V.val.prod=∏p∈V,p := by
    change V.val.prod=(V.val.map (fun t => t)).prod
    simp
  have combined : 2^18*shifted s=(43*3^8)*s.prod := by
    change 2^18*shifted ((2^a) ::ₘ q ::ₘ V.val)=(43*3^8)*(((2^a) ::ₘ q ::ₘ V.val).prod)
    rw [shifted_cons,shifted_cons,Multiset.prod_cons,Multiset.prod_cons,prim]
    change 2^18*((2^a+1)*((q+1)*(∏p∈V,(p+1)))) = (43*3^8)*(2^a*(q*(∏p∈V,p)))
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(2:ℕ))
    rw [←left,←right,bal]
  have all := factors_bounded (V.card+2) (2^18) (2^18) (43*3^8) s card
    (by decide) le_rfl ps combined
  exact ⟨all _ (Multiset.mem_cons_self ..),
    all _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..)),
    fun p hp => all p (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hp))⟩


/-- The three-adic budget charges every shift divisible by three at least once. -/
theorem charged_eight {a q : ℕ} {V : Finset ℕ}
    (cq : Nat.Coprime 3 q) (cv : ∀p∈V,Nat.Coprime 3 p)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)) =
      2^(a+1)*(3^8*q)*(∏p∈V,p)) :
    (V.filter (fun p => 3∣p+1)).card ≤ 8 := by
  let F := V.filter (fun p => 3∣p+1)
  have sub : F⊆V := Finset.filter_subset .. 
  have divs : 3^F.card ∣ ∏p∈V,(p+1) := by
    have each : (∏_p∈F,(3:ℕ)) ∣ ∏p∈F,(p+1) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [Finset.prod_const] at each
    exact each.trans (Finset.prod_dvd_prod_of_subset F V _ sub)
  have ds : 3^F.card ∣ 3^8*(2^(a+1)*q*(∏p∈V,p)) := by
    have left := divs.trans
      (Nat.dvd_mul_left (∏p∈V,(p+1)) ((2^a+1)*2^19*((q+1)/43)))
    rw [bal] at left
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using left
  have cp : Nat.Coprime 3 (2^(a+1)*q*(∏p∈V,p)) :=
    ((((by decide : Nat.Coprime 3 2).pow_right _).mul_right cq).mul_right (Nat.Coprime.prod_right cv))
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp
    ((cp.pow_left _).dvd_of_dvd_mul_right ds)

/-- At most eight ordinary primes lie outside the class 1 modulo 3. -/
theorem ordinary_card {a q : ℕ} {V : Finset ℕ}
    (cq : Nat.Coprime 3 q) (cv : ∀p∈V,Nat.Coprime 3 p)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)) =
      2^(a+1)*(3^8*q)*(∏p∈V,p)) :
    V.card ≤ (V.filter (fun p => p%3=1)).card+8 := by
  have eq : V.filter (fun p => ¬3∣p+1) = V.filter (fun p => p%3=1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,off⟩
      have hp3 := Nat.prime_three.coprime_iff_not_dvd.mp (cv p hp)
      exact ⟨hp,by omega⟩
    · rintro ⟨hp,right⟩
      exact ⟨hp,by omega⟩
  have part := Finset.card_filter_add_card_filter_not (s:=V) (fun p => 3∣p+1)
  rw [eq] at part
  have paid := charged_eight cq cv bal
  omega

/-- A fixed number of ordinary primes congruent to 1 modulo 3 uniformly
bounds the exponent's entire power of two, the supplier, and the full support. -/
theorem residue_uniform (K : ℕ) : ∃B : ℕ, ∀(a q : ℕ) (V : Finset ℕ),
    0<q → (∀p∈V,0<p) → Nat.Coprime 3 q → (∀p∈V,Nat.Coprime 3 p) →
    43∣q+1 → (V.filter (fun p => p%3=1)).card ≤ K →
    (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p) →
    2^a≤B ∧ q≤B ∧ ∀p∈V,p≤B := by
  refine ⟨(Finset.range (K+9)).sup (fun j => height (j+2) (2^18)), ?_⟩
  intro a q V pos ord cq cv edge card bal
  have total := ordinary_card cq cv bal
  have key : V.card ∈ Finset.range (K+9) := Finset.mem_range.mpr (by omega)
  have outer := Finset.le_sup (f:=fun j => height (j+2) (2^18)) key
  obtain ⟨tw,sup,all⟩ := physical_bounds pos ord edge bal
  exact ⟨tw.trans outer,sup.trans outer,fun p hp => (all p hp).trans outer⟩


end OMA.SupplierCard43

#print axioms OMA.SupplierCard43.factors_bounded

#print axioms OMA.SupplierCard43.physical_bounds

#print axioms OMA.SupplierCard43.residue_uniform
