import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-! Finite families of unitary-perfect numbers from the number of ordinary
dyadic successor runs. No bound on the repeated prime powers or on the
length of an individual run is assumed. The ordinary set consists of the
prime divisors greater than 3 whose exponent is one.

The main theorems are `finite_by_ordinary_breaks` and `exponent_iff_defects`
in `OMA.Large128.WholeRuns`. -/

section

/- A bounded third repeated prime in the 16381 alternative.

The genuine simple-prime product excludes the simultaneous ordinary primes
126943 and 131071. The two remaining path forests certify a strict lower
bound of 1.00001 on the kernel product. Admissibility gives at most 950
kernel primes and forces one of them below 480000000.
-/

/- A potential for ordinary prime paths, with discounts for composites
in the two possible short transitions. -/

namespace OMA.Large128.Mod35

private def table (r : ℕ) : ℕ :=
  #[7296,8192,6436,4680,5120,7808,6560,6440,4608,7328,7808,4904,6432,4682,7328,
    7744,8192,6440,4681,7328,6656,7424,6400,4672,7312,5024,8192,6440,4682,7296,
    7808,8192,4608,4682,6400][r%35]!

def coeff (r : ℕ) : ℚ := (table r : ℚ)/4096
def beta (p : ℕ) : ℚ := 1 + coeff p / ((p:ℚ)-1)

private def free (r : ℕ) : Prop := r%5≠0 ∧ r%7≠0
private instance (r : ℕ) : Decidable (free r) := inferInstanceAs (Decidable (_∧_))

private theorem data : ∀ r : Fin 35,
    4608 ≤ table r ∧ table r ≤ 8192 ∧
    (free (2*r.val+34) → 8192 + table (2*r.val+34) ≤ 2*table r) ∧
    (free (8*r.val+34) → 32768 + table (8*r.val+34) ≤ 8*table r) := by
  decide +kernel

private theorem table_res {p r : ℕ} (h : p%35=r%35) : table p=table r := by simp only [table,h]

theorem coeff_congr {p r : ℕ} (h : p ≡ r [MOD 35]) : coeff p=coeff r := by
  unfold coeff
  rw [table_res h]

theorem coeff_bounds (p : ℕ) : 9/8 ≤ coeff p ∧ coeff p ≤ 2 := by
  obtain ⟨lo,hi,_,_⟩ := data ⟨p%35,Nat.mod_lt _ (by decide)⟩
  change 4608 ≤ table (p%35) at lo
  change table (p%35) ≤ 8192 at hi
  rw [table_res (p:=p%35) (r:=p) (Nat.mod_mod ..)] at lo hi
  have lq : (4608:ℚ) ≤ table p := by exact_mod_cast lo
  have hq : (table p:ℚ) ≤ 8192 := by exact_mod_cast hi
  unfold coeff
  constructor <;> linarith only [lq,hq]

theorem bounds {p : ℕ} (hp : 2≤p) :
    1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  obtain ⟨lo,hi⟩ := coeff_bounds p
  have pp : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold beta
  constructor
  · apply add_le_add_right
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [pp, mul_nonneg (show 0≤coeff p-1 by linarith) (show (0:ℚ)≤p by linarith)]
  · have pd : (0:ℚ)<p-1 := by linarith
    apply (le_div_iff₀ pd).mpr
    have mult := div_mul_cancel₀ (coeff p) (ne_of_gt pd)
    linarith only [mul_add (1:ℚ) 0 0,show (1+coeff p/((p:ℚ)-1))*((p:ℚ)-1) = ((p:ℚ)-1)+coeff p by rw [add_mul,one_mul,mult],hi]

private theorem real_step {p c : ℕ} {t : ℚ} (hc : 2≤c) (hp : 2≤p)
    (tpos : 0<t) (sz : t*((c:ℚ)-1)≤(p:ℚ)-1)
    (coeff_step : t + coeff p ≤ t*coeff c) (slope : coeff p ≤ t) :
    (1+1/(c:ℚ))*beta p ≤ beta c := by
  have cq : (2:ℚ)≤c := by exact_mod_cast hc
  have pq : (2:ℚ)≤p := by exact_mod_cast hp
  have h : coeff p / ((p:ℚ)-1) ≤ coeff p / (t*((c:ℚ)-1)) :=
    div_le_div_of_nonneg_left (by linarith [(coeff_bounds p).1]) (mul_pos tpos (by linarith)) sz
  unfold beta
  apply (mul_le_mul_of_nonneg_left (add_le_add_right h 1) (by positivity : 0≤1+1/(c:ℚ))).trans
  have cd : (0:ℚ)<c-1 := by linarith
  have cz : (0:ℚ)<c := by linarith
  field_simp [cd,cz,tpos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr coeff_step) (show (0:ℚ)≤c by linarith),slope]

private theorem ratio {p c : ℕ} (pc : p.Prime) (c2 : c%2=1) (c3 : c%3=1) (p2 : p≠2)
    (p3 : p%3=1) (dv : c∣p+1) (no7 : ¬7∣p+1) :
    p+1=2*c ∨ p+1=8*c ∨ 16*c≤p+1 := by
  obtain ⟨n,eq⟩ := dv
  have pp := Nat.odd_iff.mp (pc.odd_of_ne_two p2)
  have tw := congrArg (·%2) eq
  have th := congrArg (·%3) eq
  rw [Nat.mul_mod,c2,one_mul,Nat.mod_mod] at tw
  rw [Nat.mul_mod,c3,one_mul,Nat.mod_mod] at th
  by_cases low : n<16
  · have alt : n=2 ∨ n=8 ∨ n=14 := by omega
    rcases alt with rfl|rfl|rfl
    · exact Or.inl (eq.trans (Nat.mul_comm c 2))
    · exact Or.inr (Or.inl (eq.trans (Nat.mul_comm c 8)))
    · exact (no7 ⟨2*c,by omega⟩).elim
  · exact Or.inr (Or.inr (eq ▸ (Nat.mul_le_mul_right c (by omega : 16≤n)).trans_eq (Nat.mul_comm n c)))

private theorem table_edge {c p : ℕ} (pp : p.Prime) (large : 7<p) (t : ℕ)
    (tcase : t=2 ∨ t=8) (eq : p+1=t*c) : (t:ℚ)+coeff p ≤ t*coeff c := by
  let r : Fin 35 := ⟨c%35,Nat.mod_lt _ (by decide)⟩
  have cr : c ≡ r.val [MOD 35] := (Nat.mod_modEq _ _).symm
  have pr : p ≡ t*r.val+34 [MOD 35] := by
    have eq35 : p+35=t*c+34 := by omega
    have congr := (cr.mul_left t).add_right 34
    rw [←eq35] at congr
    exact (Nat.add_modulus_modEq_iff).mp congr
  have f5 : p%5≠0 := fun eq5 => (by omega : 5≠p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp (Nat.dvd_iff_mod_eq_zero.mpr eq5))
  have f7 : p%7≠0 := fun eq7 => (by omega : 7≠p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp (Nat.dvd_iff_mod_eq_zero.mpr eq7))
  have fr : free (t*r.val+34) := ⟨(pr.of_dvd (by decide : 5∣35)) ▸ f5,
    (pr.of_dvd (by decide : 7∣35)) ▸ f7⟩
  have a := data r
  have rtab : table c=table r.val := table_res cr
  have ptab : table p=table (t*r.val+34) := table_res pr
  unfold coeff
  rw [rtab,ptab]
  rcases tcase with rfl|rfl
  · have hh := a.2.2.1 fr
    have hq : (8192:ℚ) + table (2*r.val+34) ≤ 2*(table r.val:ℚ) := by exact_mod_cast hh
    norm_num only [Nat.cast_ofNat]
    linarith only [hq]
  · have hh := a.2.2.2 fr
    have hq : (32768:ℚ) + table (8*r.val+34) ≤ 8*(table r.val:ℚ) := by exact_mod_cast hh
    norm_num only [Nat.cast_ofNat]
    linarith only [hq]

/-- A large ordinary child only needs the residues of the two primes and
the uniqueness of the supplier of 7. Composite or shared quotients are included. -/
theorem step {c p : ℕ} (cp : c.Prime) (pp : p.Prime) (cl : 7<c) (pl : 7<p)
    (c3 : c%3=1) (p3 : p%3=1) (dv : c∣p+1) (no7 : ¬7∣p+1) :
    (1+1/(c:ℚ))*beta p ≤ beta c := by
  have c2 := Nat.odd_iff.mp (cp.odd_of_ne_two (by omega))
  have raw := ratio pp c2 c3 (by omega) p3 dv no7
  rcases raw with eq|eq|sz
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<2) _ (table_edge pp pl 2 (Or.inl rfl) eq)
      (coeff_bounds p).2
    have h : (p:ℚ)+1=2*(c:ℚ) := by exact_mod_cast eq
    linarith
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<8) _ (table_edge pp pl 8 (Or.inr rfl) eq)
      (by linarith [(coeff_bounds p).2])
    have h : (p:ℚ)+1=8*(c:ℚ) := by exact_mod_cast eq
    linarith
  · apply real_step cp.two_le pp.two_le (by norm_num : (0:ℚ)<16) _
      (by linarith [(coeff_bounds c).1,(coeff_bounds p).2]) (by linarith [(coeff_bounds p).2])
    have h : 16*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sz
    linarith

end OMA.Large128.Mod35

/- A weighted leaf fiber for any positive integer u whose prime factors
are in the repeated support. Four small exponents use a finite table;
all remaining exponents are bounded by the complete geometric tail. -/

namespace OMA.Large128.Mod35
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def smallCost (r k : ℕ) : ℚ :=
  let p := 2^k*r+104
  if 1≤k ∧ p%3=1 ∧ p%5≠0 ∧ p%7≠0 then coeff p/(2:ℚ)^k else 0

private theorem small_table : ∀ r : Fin 105, r.val%5≠0 → r.val%7≠0 →
    ∑k∈range 9,smallCost r k ≤ 319/256 := by
  decide +kernel

private theorem geometric (T : Finset ℕ) (lo : ∀k∈T,9≤k) :
    ∑k∈T,(2:ℚ)/2^k ≤ 1/128 := by
  let n := max 9 (T.sup id + 1)
  have start : 9≤n := le_max_left _ _
  have sub : T⊆Ico 9 n := by
    intro k hk
    have hk' : k ≤ T.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨lo k hk,(Nat.lt_succ_of_le hk').trans_le (le_max_right _ _)⟩
  have formula : ∀ y, 9≤y → (∑k∈Ico 9 y,(2:ℚ)/2^k) = 1/128-4/2^y := by
    intro y h
    induction y,h using Nat.le_induction with
    | base => norm_num
    | succ m h ih => rw [sum_Ico_succ_top h,ih,pow_succ]; ring
  have inc := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (2:ℚ)/2^k) sub
    (fun _ _ _ => by positivity)
  rw [formula n start] at inc
  linarith only [inc,show (0:ℚ)≤4/2^n by positivity]

private theorem exponent_sum (T : Finset ℕ) (r : Fin 105) (r5 : r.val%5≠0) (r7 : r.val%7≠0) :
    ∑k∈T,(if k<9 then smallCost r k else (2:ℚ)/2^k) ≤ 321/256 := by
  let W (k : ℕ) : ℚ := if k<9 then smallCost r k else 2/2^k
  let A := T.filter (fun k => k<9)
  let H := T.filter (fun k => ¬k<9)
  have a : ∑k∈A,W k ≤ 319/256 := by
    have sub : A ⊆ range 9 := fun _ h => mem_range.mpr (mem_filter.mp h).2
    have inc := sum_le_sum_of_subset_of_nonneg (f:=smallCost r) sub (fun k _ _ => by
      unfold smallCost
      dsimp only
      split_ifs <;> first | positivity | exact div_nonneg (le_trans (by norm_num) (coeff_bounds _).1) (by positivity))
    have ident : ∑k∈A,W k = ∑k∈A,smallCost r k :=
      sum_congr rfl fun k hk => if_pos (mem_filter.mp hk).2
    rw [ident]
    exact inc.trans (small_table r r5 r7)
  have h : ∑k∈H,W k ≤ 1/128 := by
    have ident : ∑k∈H,W k = ∑k∈H,(2:ℚ)/2^k :=
      sum_congr rfl fun k hk => if_neg (mem_filter.mp hk).2
    rw [ident]
    exact geometric H (fun k hk => by have := (mem_filter.mp hk).2; omega)
  have part := T.sum_filter_add_sum_filter_not (fun k => k<9) W
  change (∑k∈A,W k)+(∑k∈H,W k) = ∑k∈T,W k at part
  change ∑k∈T,W k ≤ _
  linarith only [a,h,part]

private theorem leaf_weight {u k q : ℕ} (hu : 2≤u) (hk : 1≤k) (lq : 7<q)
    (eq : q+1=2^k*u) :
    (beta q-1)*((u:ℚ)-1) ≤ coeff q/(2:ℚ)^k := by
  have uq : (2:ℚ)≤u := by exact_mod_cast hu
  have qq : (7:ℚ)<q := by exact_mod_cast lq
  have kt : (2:ℚ)≤2^k := by
    exact_mod_cast ((by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) hk))
  have cast : (q:ℚ)+1=(2:ℚ)^k*(u:ℚ) := by exact_mod_cast eq
  have sz : (2:ℚ)^k*((u:ℚ)-1)≤(q:ℚ)-1 := by linarith only [kt,cast]
  have ud : 0<(u:ℚ)-1 := by linarith
  have frac := div_le_div_of_nonneg_left (by linarith [(coeff_bounds q).1] : 0≤coeff q)
    (mul_pos (by positivity : (0:ℚ)<2^k) ud) sz
  calc (beta q-1)*((u:ℚ)-1) = coeff q/((q:ℚ)-1)*((u:ℚ)-1) := by unfold beta; ring
       _ ≤ coeff q/((2:ℚ)^k*((u:ℚ)-1))*((u:ℚ)-1) := mul_le_mul_of_nonneg_right frac ud.le
       _ = coeff q/(2:ℚ)^k := by field_simp

private theorem source_res {u k q : ℕ} (eq : q+1=2^k*u) :
    q ≡ 2^k*(u%105)+104 [MOD 105] := by
  have base : u ≡ u%105 [MOD 105] := (Nat.mod_modEq _ _).symm
  have lift := (base.mul_left (2^k)).add_right 104
  have shift : q+105=2^k*u+104 := by omega
  rw [←shift] at lift
  exact Nat.add_modulus_modEq_iff.mp lift

/-- The product bound only depends on the displayed prime and residue data,
including for composite u and for arbitrarily large exponents k. -/
theorem fiber {u : ℕ} (hu : 25000≤u) (u5 : ¬5∣u) (u7 : ¬7∣u) (Q : Finset ℕ)
    (data : ∀q∈Q,q.Prime ∧ 7<q ∧ q%3=1 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∏q∈Q,beta q) ≤ 1+(251:ℚ)/(200*((u:ℚ)-1)) := by
  classical
  choose! k positive eq using fun q hq => (data q hq).2.2.2
  let r : Fin 105 := ⟨u%105,Nat.mod_lt _ (by decide)⟩
  let A (k : ℕ) : ℚ := if k<9 then smallCost r k else 2/2^k
  have inj : Set.InjOn k Q := by
    intro x hx y hy same
    have ex := eq x hx
    rw [same] at ex
    have ey := eq y hy
    omega
  have term : ∀q∈Q,(beta q-1)*((u:ℚ)-1) ≤ A (k q) := by
    intro q hq
    obtain ⟨qp,big,res,_⟩ := data q hq
    apply (leaf_weight (by omega) (positive q hq) big (eq q hq)).trans
    by_cases small : k q<9
    · have shift := source_res (eq q hq)
      have freeq (p : ℕ) (hp : p.Prime) (lt : p<q) : q%p≠0 := fun mod =>
        lt.ne ((Nat.prime_dvd_prime_iff_eq hp qp).mp (Nat.dvd_iff_mod_eq_zero.mpr mod))
      have p3 : (2^(k q)*r.val+104)%3=1 := Eq.trans (Eq.symm (shift.of_dvd (by decide : 3∣105))) res
      have p5 : (2^(k q)*r.val+104)%5≠0 := (shift.of_dvd (by decide : 5∣105)) ▸ freeq 5 (by decide) (by omega)
      have p7 : (2^(k q)*r.val+104)%7≠0 := (shift.of_dvd (by decide : 7∣105)) ▸ freeq 7 (by decide) big
      rw [show A (k q)=smallCost r (k q) from if_pos small]
      unfold smallCost
      rw [if_pos ⟨positive q hq,p3,p5,p7⟩,coeff_congr (shift.of_dvd (by decide : 35∣105))]
    · dsimp only [A]
      rw [if_neg small]
      exact div_le_div_of_nonneg_right (coeff_bounds q).2 (by positivity)
  have reg (p : ℕ) (pd : p∣105) (nd : ¬p∣u) : r.val%p≠0 := by
    have h := (Nat.mod_modEq u 105).of_dvd pd
    exact fun z => nd (Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans (Eq.symm h) z))
  have total := exponent_sum (Q.image k) r (reg 5 (by decide) u5) (reg 7 (by decide) u7)
  change ∑t∈Q.image k,A t ≤ _ at total
  rw [sum_image inj] at total
  have s := (sum_le_sum term).trans total
  rw [←sum_mul] at s
  let M : ℚ := ∑q∈Q,(beta q-1)
  let V : ℚ := ∏q∈Q,beta q
  change M*((u:ℚ)-1) ≤ 321/256 at s
  have nonneg : ∀q∈Q,0≤beta q-1 := by
    intro q hq
    have large := (data q hq).2.1
    have lower := (bounds (by omega : 2≤q)).1
    have : (0:ℚ)≤1/q := by positivity
    linarith
  have ppos : 0≤V := prod_nonneg (fun q hq => by linarith [nonneg q hq])
  have prodle := one_sub_sum_mul_prod_le Q (fun q => beta q-1) nonneg
  simp only [add_sub_cancel] at prodle
  change (1-M)*V≤1 at prodle
  have ug : (25000:ℚ)≤u := by exact_mod_cast hu
  have up : 0<(u:ℚ)-1 := by linarith
  have small : M≤(321/256)/((u:ℚ)-1) := (le_div_iff₀ up).mpr s
  have room : (1:ℚ)-(321/256)/((u:ℚ)-1)>0 := by
    have := (div_lt_iff₀ up).mpr (by linarith : (321/256:ℚ)<1*((u:ℚ)-1))
    linarith
  have rat : V ≤ 1/(1-(321/256)/((u:ℚ)-1)) := by
    apply (le_div_iff₀ room).mpr
    nlinarith only [prodle, mul_nonneg (sub_nonneg.mpr small) ppos]
  apply rat.trans
  rw [div_le_iff₀ room]
  field_simp
  linarith

end OMA.Large128.Mod35

/- Weighted kernel-leaf and Mersenne path bounds for the H3 hypotheses of reduction 44122.

The dyadic exponent, the repeated-prime product, the finite Mersenne weights,
the Mersenne tail, and the kernel-leaf weights enter independently.
The coefficient of the modular fiber table is a free rational parameter.
-/


/- Weighted kernel leaves and independent Mersenne weights for the 128-modulo-256 branch. -/

namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

abbrev oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

abbrev FiberData (N : Finset ℕ) (u : ℕ) :=
  u≠0 ∧ u≠1 ∧ ∀r : ℕ, r.Prime → r∣u → r∈N

abbrev KernelLeaf (N : Finset ℕ) (q : ℕ) :=
  2∣q+1 ∧ (q+1)%3=2 ∧ oddPart q≠1 ∧ ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N

abbrev KernelBound (N P : Finset ℕ) (β : ℕ → ℚ) (F : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) → ∏q∈L, β q ≤ F

abbrev MersenneBound (P : Finset ℕ) (β : ℕ → ℚ) (M : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, ∃k : ℕ, q+1=2^k) → ∏q∈L, β q ≤ M

abbrev FiberPoints (u : ℕ) (A : Finset ℕ) :=
  ∀q∈A, (q+1)%3=2 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u

abbrev FiberBound (N P : Finset ℕ) (β x : ℕ → ℚ) :=
  ∀u : ℕ, FiberData N u → 3≤u → u%3≠0 → ∀A : Finset ℕ, A⊆P →
    FiberPoints u A → ∏q∈A, β q ≤ 1+x u

abbrev EdgeBound (N P : Finset ℕ) (β : ℕ → ℚ) :=
  ∀p∈P, ∀c∈P, c∣p+1 →
    (∀d : ℕ, d.Prime → d≠2 → d∉N → d∣p+1 → c≤d) →
    β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c

abbrev Balance (m K K' : ℕ) (P : Finset ℕ) :=
  (2^m+1)*K'*(∏p∈P, (p+1))=2^(m+1)*K*(∏p∈P, p)

theorem fiber_inputs {N : Finset ℕ} (floor : ∀z∈N, 25000≤z) {u : ℕ} (hu : FiberData N u) :
    25001≤u ∧ ¬3∣u ∧ ¬5∣u ∧ ¬7∣u := by
  have le := floor _ (hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u))
  have upper := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
  have off {r : ℕ} (rp : r.Prime) (rl : r<25000) : ¬r∣u :=
    fun rd => (not_le_of_gt rl) (floor r (hu.2.2 r rp rd))
  have n2 := off Nat.prime_two (by decide)
  exact ⟨by omega,off Nat.prime_three (by decide),off (by norm_num) (by decide),off (by norm_num) (by decide)⟩

theorem fiber_floor {A : Finset ℕ} {u : ℕ} (ul : 25001≤u) (pts : FiberPoints u A) :
    ∀q∈A,50000≤q := by
  intro q hq
  obtain ⟨_,k,hk,eq⟩ := pts q hq
  have ge : 2^1≤2^k := Nat.pow_le_pow_right (by decide) hk
  have big := Nat.mul_le_mul_right u ge
  omega

theorem product_from_sum {ι : Type*} [DecidableEq ι] (U : Finset ι) (x : ι → ℚ) {D : ℚ}
    (nn : ∀u∈U, 0≤x u) (lt1 : D<1) (mass : ∑u∈U,x u ≤ D) :
    ∏u∈U,(1+x u) ≤ 1/(1-D) := by
  have crude := one_sub_sum_mul_prod_le U x nn
  have pos : 0 ≤ ∏u∈U,(1+x u) := Finset.prod_nonneg fun u hu => by linarith [nn u hu]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-D≤1-∑u∈U,x u) pos]

/-- An additive bound on the excess of the actual leaf weights gives a direct product bound. -/
theorem nleaf_additive {N P : Finset ℕ} {β : ℕ → ℚ} {D : ℚ} (lt1 : D<1)
    (one : ∀q∈P,1≤β q) (mass : ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) →
      ∑q∈L,(β q-1) ≤ D) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  have h := product_from_sum L (fun q => β q-1)
    (fun q hq => by linarith [one q (sub hq)]) lt1 (mass L sub leaf)
  simpa only [add_sub_cancel] using h

/-- Group the original weights by odd part. A caller may provide a different product
estimate on every fiber or restrict it to the actual simple primes in P. -/
theorem nleaf3 {N P : Finset ℕ} {β x : ℕ → ℚ} {D : ℚ}
    (no3 : 3∉N) (positive : ∀q∈P, 0≤β q) (nn : ∀u, FiberData N u → 0≤x u)
    (lt1 : D<1) (mass : ∀U : Finset ℕ, (∀u∈U, FiberData N u) → ∑u∈U, x u ≤ D)
    (fiber : FiberBound N P β x) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  let U := L.image oddPart
  have data : ∀q∈L, oddPart q≠0 ∧ ¬2∣oddPart q ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*oddPart q := by
    intro q hq
    have nz : q+1≠0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 nz).ne',Nat.not_dvd_ordCompl Nat.prime_two nz,
      Nat.prime_two.factorization_pos_of_dvd nz (leaf q hq).1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have actual : ∀u∈U, FiberData N u ∧ 3≤u ∧ u%3≠0 := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨nz,odd,_,_⟩ := data q hq
    obtain ⟨_,_,ne,smooth⟩ := leaf q hq
    have factors : ∀r : ℕ, r.Prime → r∣oddPart q → r∈N := fun r rp rd =>
      smooth r rp (fun e => odd (e ▸ rd)) (rd.trans (Nat.ordCompl_dvd (q+1) 2))
    exact ⟨⟨nz,ne,factors⟩,by omega,fun d => no3 (factors 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero d))⟩
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine (Finset.prod_le_prod (g:=fun u : ℕ => 1+x u)
    (fun u _ => Finset.prod_nonneg fun q hq => positive q (sub (Finset.mem_filter.mp hq).1)) ?_).trans
    (product_from_sum U x (fun u hu => nn u (actual u hu).1) lt1 (mass U fun u hu => (actual u hu).1))
  intro u hu
  obtain ⟨du,ul,u3⟩ := actual u hu
  apply fiber u du ul u3 _ (fun q hq => sub (Finset.mem_filter.mp hq).1)
  intro q hq
  obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,_,hk,eq⟩ := data q hqL
  exact ⟨(leaf q hqL).2.1,_,hk,by simpa only [hqu] using eq⟩

end OMA.WeightedLeaf128

/- The path-product estimate with three independent rational bounds. -/
namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

/-- The exact dyadic and repeated-prime factors multiply independent upper bounds on
Mersenne leaves and on the true weights of all the other leaves. -/
theorem masterU_exact {m K K' : ℕ} {N P : Finset ℕ} {β : ℕ → ℚ} {M F : ℚ}
    (hP : ∀p∈P, p.Prime ∧ p≠2) (hN : ∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z)
    (hK : ∀c : ℕ, c.Prime → c∣K → c∈N) (E : Balance m K K' P)
    (hB : ∀p∈P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (h4 : EdgeBound N P β) (hF : KernelBound N P β F) (hM : MersenneBound P β M) :
    2 ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(M*F) := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => oddPart q≠1) β
  have hzleaves : ∏q∈(P.filter (fun q => g q∉P)).filter (fun q => oddPart q≠1), β q ≤ F := by
    apply hF _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,hne⟩ := Finset.mem_filter.mp hq
    have prime := hP q (hLP q hqL)
    have h2 : 2∣q+1 := by
      rcases prime.1.eq_two_or_odd with e|o
      · exact absurd e prime.2
      · omega
    have hn3 : ¬3∣q+1 := fun d => by
      have := (hN 3 (hleaf q hqL 3 Nat.prime_three (by decide) d)).2.1
      omega
    have hnq : ¬3∣q := fun d => by
      have eq := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime.1).mp d).symm
      have odd3 : oddPart 3=1 := by
        change 4/2^(4:ℕ).factorization 2=1
        rw [show (4:ℕ)=2^2 by decide,Nat.prime_two.factorization_pow]
        norm_num
      exact hne (eq ▸ odd3)
    exact ⟨h2,by omega,hne,hleaf q hqL⟩
  have hmleaves : ∏q∈(P.filter (fun q => g q∉P)).filter (fun q => ¬oddPart q≠1), β q ≤ M := by
    apply hM _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1)
    intro q hq
    have one : oddPart q=1 := not_not.mp (Finset.mem_filter.mp hq).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    exact ⟨_,by simpa only [one,mul_one] using eq.symm⟩
  have prodLeaves : ∏q∈P.filter (fun q => g q∉P), β q ≤ M*F := by
    rw [←hsplit,mul_comm M F]
    have f0 : 0≤F := (Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le).trans hzleaves
    exact mul_le_mul hzleaves hmleaves
      (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le) f0
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have ratio0 : 0≤(K':ℚ)/K := div_nonneg (Nat.cast_nonneg _) hKq.le
  calc 2 = (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,(1+1/(p:ℚ))) := hEq.symm
       _ ≤ (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(M*F) :=
         mul_le_mul_of_nonneg_left (hpath.trans prodLeaves) (mul_nonneg (by positivity) ratio0)

/-- Round each factor separately. In H3 the exponent lower bound b is 128. -/
theorem masterU {m K K' b : ℕ} {N P : Finset ℕ} {β : ℕ → ℚ} {M F C : ℚ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (E : Balance m K K' P)
    (hB : ∀p∈P,1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (h4 : EdgeBound N P β) (hF : KernelBound N P β F) (hM : MersenneBound P β M)
    (hm : b ≤ m) (hC : (K':ℚ)/K ≤ C) : 2 ≤ (1+1/(2:ℚ)^b)*C*(M*F) := by
  have f0 : 0≤F := by
    have h := hF ∅ (by simp) (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  have m0 : 0≤M := by
    have h := hM ∅ (by simp) (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  have powers : (2:ℚ)^b ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
  have reciprocal : 1/(2:ℚ)^m ≤ 1/(2:ℚ)^b := one_div_le_one_div_of_le (by positivity) powers
  have dy : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^b := by linarith
  exact (masterU_exact hP hN hK E hB h4 hF hM).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul dy hC (by positivity) (by positivity)) (mul_nonneg m0 f0))

end OMA.WeightedLeaf128

/- The exact kernel ratio and reciprocal masses at the H3 support floor. -/
namespace OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem ratio_25000 {N Z : Finset ℕ} (hZ : Z⊆N) (hNb : ∀z∈N, 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) :
    ∏z∈Z,(1+1/(z:ℚ)^2) ≤ 1+1/625000000 := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (25000 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 125000 * (5 / (z : ℚ)) = 1 / 25000 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 125000 * (5 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

theorem smooth_25000 {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/5000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 5001 / 5000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_mass {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/25000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/5000)) :=
      mul_le_mul_of_nonneg_left (smooth_25000 hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/25000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_25000 {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 5001/5000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/25000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/25000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_mass hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)


/-- Adapt a modular table, stated solely for prime rows, to the actual weighted forest.
The comparison between beta and the table is used only at q at least 50000. -/
theorem fiber_table {N P : Finset ℕ} {β γ : ℕ → ℚ} {C : ℚ}
    (floor : ∀z∈N,25000≤z) (pr : ∀p∈P,p.Prime)
    (nn : ∀p∈P,0≤β p) (compare : ∀p∈P,50000≤p → β p≤γ p)
    (table : ∀u : ℕ, 25000≤u → ¬5∣u → ¬7∣u → ∀A : Finset ℕ,
      (∀q∈A, q.Prime ∧ 7<q ∧ q%3=1 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u) →
      ∏q∈A, γ q ≤ 1+C/((u:ℚ)-1)) : FiberBound N P β (fun u => C/((u:ℚ)-1)) := by
  intro u du _ _ A sub points
  obtain ⟨ug,_,u5,u7⟩ := fiber_inputs floor du
  have large := fiber_floor ug points
  refine (Finset.prod_le_prod (fun q hq => nn q (sub hq))
    (fun q hq => compare q (sub hq) (large q hq))).trans (table u (by omega) u5 u7 A ?_)
  intro q hq
  obtain ⟨rem,e⟩ := points q hq
  exact ⟨pr q (sub hq),by have := large q hq; omega,by omega,e⟩

end OMA.WeightedLeaf128

/- The Mersenne roots before exponent 31 and the contribution of the entire remaining tail. -/
namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

def mersenneFront : Finset ℕ := {3,7,31,127,8191,131071,524287}

private def properFactor (k : ℕ) : ℕ :=
  if 2∣k then 3 else if 3∣k then 7 else if k=11 then 23 else if k=23 then 47
  else if k=25 then 31 else 233

private theorem finite_front : ∀k : Fin 31, 2^(k:ℕ)-1∈mersenneFront ∨
    2^(k:ℕ)-1<2 ∨ (2≤properFactor k ∧ properFactor k<2^(k:ℕ)-1 ∧ properFactor k∣2^(k:ℕ)-1) := by
  decide +kernel

private theorem front_table (k : Fin 31) (pp : (2^(k:ℕ)-1).Prime) : 2^(k:ℕ)-1∈mersenneFront := by
  rcases finite_front k with mem|tiny|⟨lo,hi,dv⟩
  · exact mem
  · exact (not_lt_of_ge pp.two_le tiny).elim
  · rcases (Nat.dvd_prime pp).mp dv with one|self <;> omega

theorem mersenne_front_or_large {q k : ℕ} (prime : q.Prime) (eq : q+1=2^k) :
    q∈mersenneFront ∨ 2^31-1≤q := by
  by_cases small : k<31
  · have e : q=2^k-1 := by omega
    exact Or.inl (e ▸ front_table ⟨k,small⟩ (e ▸ prime))
  · have ge : 2^31≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact Or.inr (by omega)

/-- All small Mersenne primes have their individual weights. From exponent 31
onwards the general path bound and the doubling tail cover all remaining roots. -/
theorem mersenne_front31 {P : Finset ℕ} {β : ℕ → ℚ} (pr : ∀q∈P,q.Prime)
    (bounds : ∀q∈P,0≤β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (ones : ∀q∈mersenneFront,1≤β q) :
    MersenneBound P β ((∏q∈mersenneFront, β q)*((2:ℚ)^31/(2^31-4))) := by
  intro L sub isM
  let T := L.filter fun q => q∉mersenneFront
  have mem (q : ℕ) (hq : q∈T) : q∈L ∧ 2^31-1≤q := by
    obtain ⟨hqL,off⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,e⟩ := isM q hqL
    exact ⟨hqL,(mersenne_front_or_large (pr q (sub hqL)) e).resolve_left off⟩
  have upper : ∏q∈T,β q ≤ ∏q∈T,(((q:ℚ)+1)/((q:ℚ)-1)) :=
    Finset.prod_le_prod (fun q hq => (bounds q (sub (mem q hq).1)).1)
      (fun q hq => (bounds q (sub (mem q hq).1)).2)
  have tail : ∏q∈T,β q ≤ (2:ℚ)^31/(2^31-4) := by
    have t := tail_bound T.card T (2^31-1) rfl (by decide) (fun q hq => (mem q hq).2)
      (fun q hq r hr lt => by
        obtain ⟨k,e⟩ := isM q (mem q hq).1
        obtain ⟨j,e'⟩ := isM r (mem r hr).1
        have kj : k<j := by
          by_contra! contra
          have := Nat.pow_le_pow_right (n:=2) (by decide) contra
          omega
        have le := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
        rw [pow_succ] at le
        omega)
    exact upper.trans (t.trans (by norm_num))
  have front : ∏q∈L.filter (fun q => q∈mersenneFront),β q ≤ ∏q∈mersenneFront,β q :=
    Finset.prod_le_prod_of_subset_of_one_le (fun _ hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => (bounds q (sub (Finset.mem_filter.mp hq).1)).1) (fun q hq _ => ones q hq)
  rw [←Finset.prod_filter_mul_prod_filter_not L (fun q => q∈mersenneFront) β]
  exact mul_le_mul front tail (Finset.prod_nonneg fun q hq => (bounds q (sub (mem q hq).1)).1)
    (Finset.prod_nonneg fun q hq => (ones q hq).trans' zero_le_one)

/-- The explicit evaluation shortens numerical applications. -/
theorem mersenne_front_value (β : ℕ → ℚ) :
    (∏q∈mersenneFront, β q) = β 3*β 7*β 31*β 127*β 8191*β 131071*β 524287 := by
  rw [mersenneFront]
  rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),
    Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
  ring

end OMA.WeightedLeaf128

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


end OMA.Large128.Mass

/- The small simple primes and the possible short parents on their paths. -/
namespace OMA.Large128.With16381
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381}
def heads : Finset ℕ := {223,607,3967,16381}
def spent : Finset ℕ := {3,5,7,19,31,8191}

structure Forest (N P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime ∧ p≠2
  nfloor : ∀c∈N,25000≤c
  haveFixed : fixed⊆P
  small : ∀p∈P,p<50000 → p∈fixed
  child : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P, c∣p+1 → c∈P
  unique : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P,∀s∈P,c∣p+1 → c∣s+1 → p=s
  square : ∀c, c.Prime → c≠2 → c∉N → ∀p∈P, ¬c*c∣p+1

theorem of_balance {m K K' : ℕ} {N P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (floor : ∀c∈N,25000≤c)
    (inside : fixed⊆P) (small : ∀p∈P,p<50000 → p∈fixed)
    (factors : ∀c, c.Prime → c∣K → c∈N)
    (bal : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) : Forest N P := by
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts pr factors bal
  exact ⟨pr,floor,inside,small,child,unique,square⟩

def supplier (c : ℕ) := if c=3 then 5 else if c=5 then 19 else
  if c=7 then 223 else if c=19 then 607 else if c=31 then 3967 else 16381

theorem fixed_parent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈spent) (dv : c∣p+1) : p=supplier c := by
  obtain ⟨cp,c2,cl,sm,cs⟩ := (by
    intro q qm
    simp only [spent,Finset.mem_insert,Finset.mem_singleton] at qm
    rcases qm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [supplier,fixed]
    : ∀c∈spent,c.Prime ∧ c≠2 ∧ c<25000 ∧ supplier c∈fixed ∧ c∣supplier c+1) c cm
  exact F.unique c cp c2 (fun m => (Nat.not_le_of_lt cl) (F.nfloor _ m)) p pm (supplier c)
    (F.haveFixed sm) dv cs

theorem residue {N P : Finset ℕ} (F : Forest N P) {p : ℕ}
    (pm : p∈P) (lt : 50000≤p) : p%3=1 := by
  have spare : ¬3∣p+1 := fun d => by
    have e := fixed_parent F pm (by decide : 3∈spent) d
    change p=5 at e
    omega
  have no3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (F.prime p pm).1).mp d
    omega
  omega

private theorem high_parent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈P) (floor : 223≤c) (not8191 : c≠8191) (dv : c∣p+1) : 50000≤p := by
  by_contra! small
  have fixedp := F.small p pm small
  have cert : ∀x∈fixed, ∃k∈Finset.range 14, ∃v∈({1,3,5,7,19,31,8191}:Finset ℕ),
      x+1=2^k*v := by decide +kernel
  obtain ⟨k,_,v,m,eq⟩ := cert p fixedp
  rw [eq] at dv
  rcases (F.prime c cm).1.dvd_mul.mp dv with h|h
  · have e := (Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 Nat.prime_two).mp
      ((F.prime c cm).1.dvd_of_dvd_pow h)
    omega
  · by_cases special : v=8191
    · exact not8191 ((Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 (by norm_num : Nat.Prime 8191)).mp (special ▸ h))
    have bounds := (by decide : ∀v∈({1,3,5,7,19,31,8191}:Finset ℕ),v≠8191 → 0<v ∧ v≤31) v m special
    have le := Nat.le_of_dvd bounds.1 h
    omega

/-- Under the cutoff every odd cofactor other than the selected child must be a
single, strictly larger fixed prime. -/
theorem parent_shape {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (cm : c∈P) (floor : 223≤c) (not8191 : c≠8191) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z)
    (bound : p+1 < 2*c*25000) :
    50000≤p ∧ p%3=1 ∧ ∃k : Fin 16, ∃t∈insert 1 heads,
      (t=1 ∨ c<t) ∧ p=2^k.val*c*t-1 := by
  have large := high_parent F pm cm floor not8191 dv
  refine ⟨large,residue F pm large,?_⟩
  obtain ⟨k,v,ov,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
  have c2 : ¬c∣2^k := fun d =>
    (F.prime c cm).2 ((Nat.prime_dvd_prime_iff_eq (F.prime c cm).1 Nat.prime_two).mp
      ((F.prime c cm).1.dvd_of_dvd_pow d))
  have vc := (F.prime c cm).1.dvd_mul.mp (eq ▸ dv : c∣2^k*v)
  obtain ⟨t,et⟩ := vc.resolve_left c2
  have ot : Odd t := (Nat.odd_mul.mp (et ▸ ov : Odd (c*t))).2
  have tp : 0<t := by
    by_contra! zero
    have e : t=0 := by omega
    simp [e] at ot
  have eprod : 2^k*c*t=p+1 := by rw [eq,et]; ring
  have kop : 0<k := by
    by_contra! zero
    have e : k=0 := by omega
    rw [e,pow_zero,one_mul] at eq
    have even := Nat.odd_iff.mp ((F.prime p pm).1.odd_of_ne_two (F.prime p pm).2)
    have o := Nat.odd_iff.mp ov
    omega
  have two : (2:ℕ)≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) kop)
  have than : t<25000 := by
    have mult : 2*c*t≤p+1 := by
      rw [←eprod]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul_right c two)
    by_contra! bad
    have more := Nat.mul_le_mul_left (2*c) bad
    omega
  have kb : k<16 := by
    by_contra! high
    have powbound : (2:ℕ)^16 ≤ 2^k := Nat.pow_le_pow_right (by decide) high
    have a := Nat.mul_le_mul_right c powbound
    have pos : 1≤t := tp
    have b : 2^k*c ≤ 2^k*c*t := by simpa only [mul_one] using Nat.mul_le_mul_left (2^k*c) pos
    norm_num at a
    omega
  have hd (z : ℕ) (zp : z.Prime) (zt : z∣t) : z∈heads ∧ c<z := by
    have z2 : z≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ot) (even_iff_two_dvd.mpr zt)
    have zl := Nat.le_of_dvd tp zt
    have off : z∉N := fun m => by have h := F.nfloor _ m; omega
    have zd : z∣p+1 := by rw [←eprod]; exact zt.mul_left (2^k*c)
    have zP := F.child z zp z2 off p pm zd
    have zm := F.small z zP (by omega)
    have le := minimal z zp z2 off zd
    have nh : z≠c := by
      rintro rfl
      have ds : z*z∣p+1 := by
        obtain ⟨j,jt⟩ := zt
        refine ⟨2^k*j,?_⟩
        rw [←eprod,jt]; ring
      exact F.square z zp z2 off p pm ds
    have other : z≠8191 := by
      rintro rfl
      have e := fixed_parent F pm (by decide : 8191∈spent) zd
      change p=16381 at e
      omega
    have head : z∈heads := (by decide : ∀z∈fixed,223≤z → z≠8191 → z∈heads) z zm (by omega) other
    exact ⟨head,by omega⟩
  have repr : p=2^k*c*t-1 := by omega
  by_cases one : t=1
  · exact ⟨⟨k,kb⟩,t,by simp [one],Or.inl one,repr⟩
  obtain ⟨z,zp,zt⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨zm,zl⟩ := hd z zp zt
  obtain ⟨s,ts⟩ := zt
  have so : s=1 := by
    by_contra notone
    obtain ⟨y,yp,ys⟩ := Nat.exists_prime_and_dvd notone
    have sd : s∣t := ⟨z,ts.trans (mul_comm _ _)⟩
    have yl := (hd y yp (ys.trans sd)).2
    have sp : 0<s := by
      by_contra! bot
      have zz : s=0 := by omega
      simp [zz] at ts
      omega
    have ysle := Nat.le_of_dvd sp ys
    have zbig : 223≤z := by omega
    have sbig : 223 ≤ s := by omega
    have mult := Nat.mul_le_mul zbig sbig
    omega
  have same : t=z := by simpa [so] using ts
  exact ⟨⟨k,kb⟩,t,Finset.mem_insert_of_mem (same ▸ zm),Or.inr (same ▸ zl),repr⟩

end OMA.Large128.With16381

/- Rational weights on the fixed chains and the first Mersenne prime roots. -/
namespace OMA.Large128.With16381.Without126943
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

abbrev w (q : ℕ) : ℚ := 1+1/(q:ℚ)
abbrev B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

structure Profile where
  child : ℕ
  num : ℕ
  den : ℕ
  barrier : ℕ
  next : ℕ
deriving DecidableEq

def profiles : Finset Profile := [
  ⟨223,707712800000,707712324999,2979837,1769281⟩,
  ⟨607,15175000,15174999,30349999,19886533⟩,
  ⟨3967,406220800000,406220574999,3610835,2031103⟩,
  ⟨16381,838707200000,838707174999,67093892,33548287⟩,
  ⟨131071,16777088,16777083,6710835,4194271⟩,
  ⟨524287,1073739776,1073738751,2095102,1048573⟩,
  ⟨1048573,1073738752,1073738751,2147477503,0⟩,
  ⟨1769281,707712400000,707712324999,18872079,14154247⟩,
  ⟨2031103,406220600000,406220574999,32496348,16248823⟩,
  ⟨4194271,16777084,16777083,33554167,0⟩,
  ⟨14154247,707712350000,707712324999,56614723,28308493⟩,
  ⟨16248823,406220575000,406220574999,812441149999,0⟩,
  ⟨19886533,1272738112,1272738111,2545476223,0⟩,
  ⟨28308493,707712325000,707712324999,1415424649999,0⟩,
  ⟨33548287,838707175000,838707174999,1677414349999,0⟩].toFinset

def baseWeight : ℕ → ℚ
  | 223 => w 223 * (707712800000/707712324999)
  | 607 => w 607 * (15175000/15174999)
  | 3967 => w 3967 * (406220800000/406220574999)
  | 16381 => w 16381 * (838707200000/838707174999)
  | 131071 => w 131071 * (16777088/16777083)
  | 524287 => w 524287 * (1073739776/1073738751)
  | 1048573 => w 1048573 * (1073738752/1073738751)
  | 1769281 => w 1769281 * (707712400000/707712324999)
  | 2031103 => w 2031103 * (406220600000/406220574999)
  | 4194271 => w 4194271 * (16777084/16777083)
  | 14154247 => w 14154247 * (707712350000/707712324999)
  | 16248823 => w 16248823 * (406220575000/406220574999)
  | 19886533 => w 19886533 * (1272738112/1272738111)
  | 28308493 => w 28308493 * (707712325000/707712324999)
  | 33548287 => w 33548287 * (838707175000/838707174999)
  | p => B p

def altered : Finset ℕ := insert 126943 (insert 127 (spent ∪ profiles.image Profile.child))

private def specialWeight : ℕ → ℚ
  | 3 => w 3*w 5*w 19*baseWeight 607
  | 5 => w 5*w 19*baseWeight 607
  | 19 => w 19*baseWeight 607
  | 7 => w 7*baseWeight 223
  | 31 => w 31*baseWeight 3967
  | 8191 => w 8191*baseWeight 16381
  | 126943 => 1
  | 127 => 1
  | c => baseWeight c

def beta (c : ℕ) : ℚ := if c∈altered then specialWeight c else B c

private abbrev E (r : Profile) : ℚ := (r.num:ℚ)/r.den

private theorem weights : ∀c∈altered, c≠127 → c≠126943 → w c≤beta c ∧ beta c≤B c := by decide +kernel

private theorem numeric : ∀r∈profiles, 223≤r.child ∧ r.child≠8191 ∧ 2≤r.barrier ∧
    r.barrier<2*r.child*25000 ∧ B r.barrier≤E r ∧
    beta r.child=w r.child*E r ∧ (r.next≠0 → beta r.next≤E r) := by decide +kernel

private def divisors : Finset ℕ := {5,7,11,13,17,19,23,29,37,233,397,677,1483,11083,68699}

/-- For each short candidate outside the exceptional edge, one small factor
disproves primality. All arithmetic is bounded by sixteen dyadic exponents. -/
private theorem certificate : ∀r∈profiles, ∀k : Fin 16, ∀t∈insert 1 heads,
    let p := 2^k.val*r.child*t-1
    (t=1 ∨ r.child<t) → 50000≤p → p%3=1 → p<r.barrier → p≠126943 → p≠r.next →
      ∃s∈divisors, 1 < s ∧ s<p ∧ s∣p := by decide +kernel

theorem bounds {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P) :
    w p≤beta p ∧ beta p≤B p := by
  by_cases m : p∈altered
  · apply weights p m
    · rintro rfl
      exact (by decide : 127∉fixed) (F.small 127 pm (by decide))
    · rintro rfl
      exact miss pm
  · rw [beta,if_neg m]
    exact ⟨one_add_le_B (F.prime p pm).1.two_le,le_rfl⟩

theorem edge {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) (changed : beta c ≠ B c) :
    w c*beta p≤beta c := by
  have m : c∈altered := by
    by_contra bad
    exact changed (by simp [beta,bad])
  rcases Finset.mem_insert.mp m with eq|m
  · exact (miss (eq ▸ cm)).elim
  rcases Finset.mem_insert.mp m with eq|m
  · subst c
    exact ((by decide : 127∉fixed) (F.small _ cm (by decide))).elim
  rcases Finset.mem_union.mp m with small|row
  · have eq := fixed_parent F pm small dv
    rw [eq]
    exact (by decide +kernel : ∀c∈spent,w c*beta (supplier c)≤beta c) c small
  obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp row
  obtain ⟨floor,other,bar,lim,ratio,weight,follow⟩ := numeric r rm
  rw [weight]
  apply mul_le_mul_of_nonneg_left _ (show 0≤w r.child by positivity)
  by_cases large : r.barrier≤p
  · exact (bounds F miss p pm).2.trans ((B_anti bar large).trans ratio)
  · have small : p+1<2*r.child*25000 := by omega
    obtain ⟨hi,res,k,t,tm,ord,repr⟩ := parent_shape F pm cm floor other dv minimal small
    have ep : p=r.next := by
      by_contra off
      have factors := certificate r rm k t tm
      change (t=1 ∨ r.child<t) → 50000≤2^k.val*r.child*t-1 →
        (2^k.val*r.child*t-1)%3=1 → 2^k.val*r.child*t-1<r.barrier →
        2^k.val*r.child*t-1≠126943 → 2^k.val*r.child*t-1≠r.next →
          ∃s∈divisors, 1 < s ∧ s<2^k.val*r.child*t-1 ∧ s∣2^k.val*r.child*t-1 at factors
      rw [←repr] at factors
      obtain ⟨s,_,one,sm,div⟩ := factors ord hi res (by omega) (fun e => miss (e ▸ pm)) off
      rcases (Nat.dvd_prime (F.prime p pm).1).mp div with eq|eq <;> omega
    have nonzero : r.next≠0 := by omega
    rw [ep]
    exact follow nonzero

def front : Finset ℕ := {3,7,31,127,8191,131071,524287}

theorem front_one : ∀ p∈front, 1≤beta p := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step two_mul_le)
def combined (q : ℕ) : ℚ := if q<50000 then beta q else min (beta q) (Mod35.beta q)

theorem combined_le_fixed (q : ℕ) : combined q≤beta q := by
  unfold combined
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem combined_le_mod {q : ℕ} (hi : 50000≤q) : combined q≤Mod35.beta q := by
  simp only [combined,if_neg (Nat.not_lt_of_ge hi),min_le_right]

theorem combined_bounds {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (q : ℕ) (qm : q∈P) :
    w q≤combined q ∧ combined q≤B q := by
  have pair := bounds F miss q qm
  refine ⟨?_,(combined_le_fixed q).trans pair.2⟩
  unfold combined
  split
  · exact pair.1
  · exact le_min pair.1 (Mod35.bounds (F.prime q qm).1.two_le).1

theorem combined_edge {N P : Finset ℕ} (F : Forest N P) (miss : 126943∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) :
    w c*combined p≤combined c := by
  have wc : 0≤w c := by positivity
  have pmul := two_mul_le (F.prime c cm).1 (F.prime c cm).2 (F.prime p pm).1 (F.prime p pm).2 dv
  have fixed : w c*combined p≤beta c := by
    by_cases defaultWeight : beta c=B c
    · rw [defaultWeight]
      exact (mul_le_mul_of_nonneg_left (combined_bounds F miss p pm).2 wc).trans
        (B_step (F.prime c cm).1.two_le pmul)
    · exact (mul_le_mul_of_nonneg_left (combined_le_fixed p) wc).trans (edge F miss p pm c cm dv minimal defaultWeight)
  by_cases small : c<50000
  · simpa only [combined,if_pos small] using fixed
  · have ch : 50000≤c := by omega
    have ph : 50000≤p := by omega
    have no7 : ¬7∣p+1 := fun d => by
      have e := fixed_parent F pm (by decide : 7∈spent) d
      change p=223 at e
      omega
    have step := Mod35.step (F.prime c cm).1 (F.prime p pm).1 (by omega) (by omega)
      (residue F cm ch) (residue F pm ph) dv no7
    rw [show combined c=min (beta c) (Mod35.beta c) from if_neg small]
    exact le_min fixed ((mul_le_mul_of_nonneg_left (combined_le_mod ph) wc).trans step)

theorem combined_front_one : ∀q∈front,1≤combined q := by decide +kernel

theorem numerical_contradiction :
    (1+1/(2:ℚ)^128)*(1+1/625000000)*
      (((∏p∈front,combined p)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2 := by
  decide +kernel

end OMA.Large128.With16381.Without126943

/- Rational weights on the fixed chains and the first Mersenne prime roots. -/
namespace OMA.Large128.With16381.Without131071
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B)

abbrev w (q : ℕ) : ℚ := 1+1/(q:ℚ)
abbrev B (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

structure Profile where
  child : ℕ
  num : ℕ
  den : ℕ
  barrier : ℕ
  next : ℕ
deriving DecidableEq

def profiles : Finset Profile := [
  ⟨223,7077128,7077123,2830851,1769281⟩,
  ⟨607,9943267,9943266,19886533,0⟩,
  ⟨3967,8124416,8124351,249982,126943⟩,
  ⟨16381,16774144,16774143,33548287,0⟩,
  ⟨126943,8124352,8124351,16248703,0⟩,
  ⟨524287,1073739776,1073738751,2095102,1048573⟩,
  ⟨1048573,1073738752,1073738751,2147477503,0⟩,
  ⟨1769281,7077124,7077123,14154247,0⟩].toFinset

def baseWeight : ℕ → ℚ
  | 223 => w 223 * (7077128/7077123)
  | 607 => w 607 * (9943267/9943266)
  | 3967 => w 3967 * (8124416/8124351)
  | 16381 => w 16381 * (16774144/16774143)
  | 126943 => w 126943 * (8124352/8124351)
  | 524287 => w 524287 * (1073739776/1073738751)
  | 1048573 => w 1048573 * (1073738752/1073738751)
  | 1769281 => w 1769281 * (7077124/7077123)
  | p => B p

def altered : Finset ℕ := insert 131071 (insert 127 (spent ∪ profiles.image Profile.child))

private def specialWeight : ℕ → ℚ
  | 3 => w 3*w 5*w 19*baseWeight 607
  | 5 => w 5*w 19*baseWeight 607
  | 19 => w 19*baseWeight 607
  | 7 => w 7*baseWeight 223
  | 31 => w 31*baseWeight 3967
  | 8191 => w 8191*baseWeight 16381
  | 131071 => 1
  | 127 => 1
  | c => baseWeight c

def beta (c : ℕ) : ℚ := if c∈altered then specialWeight c else B c

private abbrev E (r : Profile) : ℚ := (r.num:ℚ)/r.den

private theorem weights : ∀c∈altered, c≠127 → c≠131071 → w c≤beta c ∧ beta c≤B c := by decide +kernel

private theorem numeric : ∀r∈profiles, 223≤r.child ∧ r.child≠8191 ∧ 2≤r.barrier ∧
    r.barrier<2*r.child*25000 ∧ B r.barrier≤E r ∧
    beta r.child=w r.child*E r ∧ (r.next≠0 → beta r.next≤E r) := by decide +kernel

private def divisors : Finset ℕ := {5,7,11,13,19,29,211,233}

/-- For each short candidate outside the exceptional edge, one small factor
disproves primality. All arithmetic is bounded by sixteen dyadic exponents. -/
private theorem certificate : ∀r∈profiles, ∀k : Fin 16, ∀t∈insert 1 heads,
    let p := 2^k.val*r.child*t-1
    (t=1 ∨ r.child<t) → 50000≤p → p%3=1 → p<r.barrier → p≠131071 → p≠r.next →
      ∃s∈divisors, 1 < s ∧ s<p ∧ s∣p := by decide +kernel

theorem bounds {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P) :
    w p≤beta p ∧ beta p≤B p := by
  by_cases m : p∈altered
  · apply weights p m
    · rintro rfl
      exact (by decide : 127∉fixed) (F.small 127 pm (by decide))
    · rintro rfl
      exact miss pm
  · rw [beta,if_neg m]
    exact ⟨one_add_le_B (F.prime p pm).1.two_le,le_rfl⟩

theorem edge {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) (changed : beta c ≠ B c) :
    w c*beta p≤beta c := by
  have m : c∈altered := by
    by_contra bad
    exact changed (by simp [beta,bad])
  rcases Finset.mem_insert.mp m with eq|m
  · exact (miss (eq ▸ cm)).elim
  rcases Finset.mem_insert.mp m with eq|m
  · subst c
    exact ((by decide : 127∉fixed) (F.small _ cm (by decide))).elim
  rcases Finset.mem_union.mp m with small|row
  · have eq := fixed_parent F pm small dv
    rw [eq]
    exact (by decide +kernel : ∀c∈spent,w c*beta (supplier c)≤beta c) c small
  obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp row
  obtain ⟨floor,other,bar,lim,ratio,weight,follow⟩ := numeric r rm
  rw [weight]
  apply mul_le_mul_of_nonneg_left _ (show 0≤w r.child by positivity)
  by_cases large : r.barrier≤p
  · exact (bounds F miss p pm).2.trans ((B_anti bar large).trans ratio)
  · have small : p+1<2*r.child*25000 := by omega
    obtain ⟨hi,res,k,t,tm,ord,repr⟩ := parent_shape F pm cm floor other dv minimal small
    have ep : p=r.next := by
      by_contra off
      have factors := certificate r rm k t tm
      change (t=1 ∨ r.child<t) → 50000≤2^k.val*r.child*t-1 →
        (2^k.val*r.child*t-1)%3=1 → 2^k.val*r.child*t-1<r.barrier →
        2^k.val*r.child*t-1≠131071 → 2^k.val*r.child*t-1≠r.next →
          ∃s∈divisors, 1 < s ∧ s<2^k.val*r.child*t-1 ∧ s∣2^k.val*r.child*t-1 at factors
      rw [←repr] at factors
      obtain ⟨s,_,one,sm,div⟩ := factors ord hi res (by omega) (fun e => miss (e ▸ pm)) off
      rcases (Nat.dvd_prime (F.prime p pm).1).mp div with eq|eq <;> omega
    have nonzero : r.next≠0 := by omega
    rw [ep]
    exact follow nonzero

def front : Finset ℕ := {3,7,31,127,8191,131071,524287}

theorem front_one : ∀ p∈front, 1≤beta p := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step two_mul_le)
def combined (q : ℕ) : ℚ := if q<50000 then beta q else min (beta q) (Mod35.beta q)

theorem combined_le_fixed (q : ℕ) : combined q≤beta q := by
  unfold combined
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem combined_le_mod {q : ℕ} (hi : 50000≤q) : combined q≤Mod35.beta q := by
  simp only [combined,if_neg (Nat.not_lt_of_ge hi),min_le_right]

theorem combined_bounds {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (q : ℕ) (qm : q∈P) :
    w q≤combined q ∧ combined q≤B q := by
  have pair := bounds F miss q qm
  refine ⟨?_,(combined_le_fixed q).trans pair.2⟩
  unfold combined
  split
  · exact pair.1
  · exact le_min pair.1 (Mod35.bounds (F.prime q qm).1.two_le).1

theorem combined_edge {N P : Finset ℕ} (F : Forest N P) (miss : 131071∉P) (p : ℕ) (pm : p∈P)
    (c : ℕ) (cm : c∈P) (dv : c∣p+1)
    (minimal : ∀z, z.Prime → z≠2 → z∉N → z∣p+1 → c≤z) :
    w c*combined p≤combined c := by
  have wc : 0≤w c := by positivity
  have pmul := two_mul_le (F.prime c cm).1 (F.prime c cm).2 (F.prime p pm).1 (F.prime p pm).2 dv
  have fixed : w c*combined p≤beta c := by
    by_cases defaultWeight : beta c=B c
    · rw [defaultWeight]
      exact (mul_le_mul_of_nonneg_left (combined_bounds F miss p pm).2 wc).trans
        (B_step (F.prime c cm).1.two_le pmul)
    · exact (mul_le_mul_of_nonneg_left (combined_le_fixed p) wc).trans (edge F miss p pm c cm dv minimal defaultWeight)
  by_cases small : c<50000
  · simpa only [combined,if_pos small] using fixed
  · have ch : 50000≤c := by omega
    have ph : 50000≤p := by omega
    have no7 : ¬7∣p+1 := fun d => by
      have e := fixed_parent F pm (by decide : 7∈spent) d
      change p=223 at e
      omega
    have step := Mod35.step (F.prime c cm).1 (F.prime p pm).1 (by omega) (by omega)
      (residue F cm ch) (residue F pm ph) dv no7
    rw [show combined c=min (beta c) (Mod35.beta c) from if_neg small]
    exact le_min fixed ((mul_le_mul_of_nonneg_left (combined_le_mod ph) wc).trans step)

theorem combined_front_one : ∀q∈front,1≤combined q := by decide +kernel

theorem numerical_contradiction :
    (1+1/(2:ℚ)^128)*(1+1/625000000)*
      (((∏p∈front,combined p)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2 := by
  decide +kernel

end OMA.Large128.With16381.Without131071

/- Smooth reciprocal mass with the smaller admissible product in the 16381 branch. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem smooth_ten {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/100000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 100001 / 100000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_ten {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/500000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/100000)) :=
      mul_le_mul_of_nonneg_left (smooth_ten hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/500000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_ten {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/500000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/500000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_ten hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)



end OMA.Large128.With16381

/- Admissibility converts the thin-product lower bound into a quantitative kernel witness. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem kernel_witness {N : Finset ℕ} (gap : ∀z∈N,N.card+3≤z)
    (admissible : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (mass : (100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ))) :
    N.card≤950 ∧ ∃z∈N,z<480000000 := by
  let g := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))-1
  have identity : ∀z∈N, g z=((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    have nonzero : (z:ℚ)-2-(N.card:ℚ)≠0 := by linarith
    dsimp [g]
    field_simp
    ring
  have nn : ∀z∈N,0≤g z := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    rw [identity z hz]
    exact div_nonneg (by positivity) (by linarith)
  have card : N.card≤950 := by
    by_contra! many
    have big : (951:ℚ)≤N.card := by exact_mod_cast many
    have cmp : ∏z∈N,(1+5/(z:ℚ)) ≤ ∏z∈N,(1+(5/954)*g z) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z hz
      have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
      rw [identity z hz]
      have fac : 1≤(5/954:ℚ)*((N.card:ℚ)+3)/5 := by linarith
      have den : 0<(z:ℚ)-2-(N.card:ℚ) := by linarith
      have z0 : 0<(z:ℚ) := by linarith
      have lo : 5/(z:ℚ) ≤ 5/((z:ℚ)-2-(N.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) den (by linarith)
      have prod := mul_le_mul_of_nonneg_right fac (div_nonneg (by norm_num : (0:ℚ)≤5) den.le)
      rw [one_mul] at prod
      calc 1+5/(z:ℚ) ≤ 1+(5/954)*((N.card:ℚ)+3)/5*(5/((z:ℚ)-2-(N.card:ℚ))) := by linarith
           _ = 1+5/954*(((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ))) := by ring
    have limit := cmp.trans (prod_one_add_mul_le N g (5/954) (by norm_num) (by norm_num) nn)
    have raw : ∏z∈N,(1+g z) = ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
      Finset.prod_congr rfl fun z _ => by dsimp [g]; ring
    rw [raw] at limit
    linarith
  refine ⟨card,?_⟩
  by_contra! high
  have sum : ∑z∈N,5/(z:ℚ) ≤ 950*(5/480000000) := by
    calc ∑z∈N,5/(z:ℚ) ≤ ∑_z∈N,(5/480000000 : ℚ) := by
           apply Finset.sum_le_sum
           intro z hz
           exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast high z hz)
         _ = (N.card:ℚ)*(5/480000000) := by simp
         _ ≤ 950*(5/480000000) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
  have up := product_from_sum N (fun z => 5/(z:ℚ)) (fun _ _ => by positivity) (by norm_num) sum
  exact (not_lt_of_ge (up.trans (by norm_num))) mass

end OMA.Large128.With16381

/- A new repeated prime in the branch with 16381. -/
namespace OMA.Large128.With16381
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem thin_contradiction {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : (K':ℚ)/K ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (thin : ∏z∈N,(1+5/(z:ℚ)) ≤ 100001/100000)
    (β : ℕ → ℚ) (bounds : ∀q∈P,1+1/(q:ℚ)≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (edge : EdgeBound N P β) (compare : ∀q∈P,50000≤q → β q≤Mod35.beta q)
    (ones : ∀q∈mersenneFront,1≤β q)
    (cap : (1+1/(2:ℚ)^128)*(1+1/625000000)*
        (((∏q∈mersenneFront,β q)*((2:ℚ)^31/(2^31-4)))*(1/(1-(251/200)*(25000/24999)^2/500000))) < 2) :
    False := by
  have pos : ∀p∈P, 0≤β p := fun p hp =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (bounds p hp).1
  have fib : FiberBound N P β (fun u => (251/200)/((u:ℚ)-1)) := by
    apply fiber_table F.nfloor (fun p hp => (F.prime p hp).1) pos compare
    intro u hu u5 u7 A pts
    simpa only [div_div] using Mod35.fiber hu u5 u7 A pts
  have leaves := nleaf_ten (fun z hz => ⟨(hN z hz).1,F.nfloor z hz⟩) thin pos
    (by norm_num : (0:ℚ)≤251/200) (by norm_num) fib
  have mers := mersenne_front31 (fun p hp => (F.prime p hp).1)
    (fun p hp => ⟨pos p hp,(bounds p hp).2⟩) ones
  have rat := ratio.trans (ratio_25000 (Z:=N) Finset.Subset.rfl F.nfloor (thin.trans (by norm_num)))
  exact (not_lt_of_ge (masterU F.prime hN hK E bounds edge leaves mers hm rat)) cap

theorem mass_gt_ten {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : (K':ℚ)/K ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (split : 126943∉P ∨ 131071∉P) : (100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ)) := by
  by_contra! thin
  rcases split with miss|miss
  · exact thin_contradiction F hN hK ratio E hm thin Without126943.combined
      (Without126943.combined_bounds F miss)
      (fun p hp c hc d mn _ => Without126943.combined_edge F miss p hp c hc d mn)
      (fun _ _ hi => Without126943.combined_le_mod hi) Without126943.combined_front_one
      Without126943.numerical_contradiction
  · exact thin_contradiction F hN hK ratio E hm thin Without131071.combined
      (Without131071.combined_bounds F miss)
      (fun p hp c hc d mn _ => Without131071.combined_edge F miss p hp c hc d mn)
      (fun _ _ hi => Without131071.combined_le_mod hi) Without131071.combined_front_one
      Without131071.numerical_contradiction

private theorem simple_exponent {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pr : q.Prime) (odd : q≠2) (qn : q∣n) (simple : q∉S) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' qn
  by_contra bad
  exact simple ((hS q).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

/-- The two simple factors cannot both fit the ordinary product once 16381 is present. -/
theorem not_both {n : ℕ} {N P : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (mem : ∀q : ℕ,q∈P ↔ q.Prime ∧ q≠2 ∧ q∣n ∧ q∉N) (base : fixed⊆P) :
    126943∉P ∨ 131071∉P := by
  by_contra! both
  have sub : insert 126943 (insert 131071 fixed)⊆P :=
    Finset.insert_subset both.1 (Finset.insert_subset both.2 base)
  have max := Mass.product_simple_le_two (X:=insert 126943 (insert 131071 fixed)) h (fun p hp => by
    obtain ⟨pp,p2,pn,out⟩ := (mem p).mp (sub hp)
    exact ⟨pp,pn,simple_exponent h hS pp p2 pn out⟩)
  exact (by decide +kernel : ¬(∏q∈insert 126943 (insert 131071 fixed),Mass.weight q)≤2) max

/-- The actual hypotheses for the 16381 alternative imply a repeated prime
between 25000 and 480 million, distinct from both known factors of the seventh Fermat number. -/
theorem actual {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈N,25000≤z ∧ N.card+3≤z) (fd : ∀p∈Mass.fixed,p∣n)
    (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈insert 16381 Mass.fixed) (d16381 : 16381∣n) :
    ((100001:ℚ)/100000 < ∏z∈N,(1+5/(z:ℚ))) ∧ N.card≤950 ∧
      ∃z∈N,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z<480000000 := by
  have hm : 128≤padicValNat 2 n := by omega
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,pr,hK,_,ratio,E,mem⟩ := setup7 h hS two
  have eq : fixed=insert 16381 Mass.fixed := by decide +kernel
  have cert : ∀p∈fixed,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inside : fixed⊆P := by
    intro p hp
    obtain ⟨pp,p2,cut⟩ := cert p hp
    rw [eq] at hp
    have pn : p∣n := (Finset.mem_insert.mp hp).elim (fun v => v ▸ d16381) (fd p)
    exact (mem p).mpr ⟨pp,p2,pn,fun ins => (not_le_of_gt cut) (size p ins).1⟩
  have low : ∀p∈P,p<50000 → p∈fixed := by
    intro p hp cut
    obtain ⟨pp,p2,pn,notN⟩ := (mem p).mp hp
    exact eq ▸ localPrimes p pp p2 pn (simple_exponent h hS pp p2 pn notN) cut
  have F := of_balance pr (fun z hz => (size z hz).1) inside low hK E
  have lb := mass_gt_ten F (fun z hz => ⟨((hS z).mp hz).1,le_trans (by decide) (size z hz).1,
    (size z hz).2⟩) hK ratio E hm (not_both h hS mem inside)
  obtain ⟨card,z,hz,hi⟩ := kernel_witness (fun p hp => (size p hp).2) adm lb
  exact ⟨lb,card,z,hz,((hS z).mp hz).1,((hS z).mp hz).2.2,(size z hz).1,hi⟩

end OMA.Large128.With16381

/- The literal H3 antecedent of the registered split forces a small repeated prime. -/
namespace OMA.Large128.With16381

theorem h3_witness : ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 16381 F) → 16381∣n → ¬19423∣n →
    ((100001:ℚ)/100000 < ∏z∈S,(1+5/(z:ℚ))) ∧ S.card≤950 ∧
      ∃z∈S,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z<480000000 := by
  intro n S
  dsimp only
  intro h hs size fd phase adm _ _ _ _ _ _ _ _ _ _ _ _ small hit _
  exact actual h hs size fd phase adm small hit

end OMA.Large128.With16381

end

section

/- Positive odd prime powers and their ordered dyadic successor runs in
a unitary-perfect number. The run estimates and modular state argument
adapt the earlier 257 binary-component proof; the first modulus is now a
prime factor of a full component, and its size bound comes from the total
binary valuation of all successors. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {f D n : ℕ} {p b k : ℕ→ℕ}
    (first : f.Prime) (oddFirst : 2 < f) (firstD : f∣ p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬f ∣ p i) :
    n+1 ≤ (D+1)*f := by
  let : Fact f.Prime := ⟨first⟩
  have nonzero : (2 : ZMod f)≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 f).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod f)=p (j+1)) :
      b i=b j ∧ (p i : ZMod f)=p j := by
    have same : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 same
    have h1 : (2 : ZMod f)^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod f)^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod f)) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod f)=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod f)=0 := by rw [←hc]; exact (ZMod.natCast_eq_zero_iff _ _).mpr firstD
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod f :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod f => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod f)=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count



theorem bounded_path_length {K B n : ℕ} {p b k : ℕ→ℕ}
    (valid : ∀i≤ n,Odd (p i) ∧ 2< p i)
    (separate : ∀i,0< i → i≤ n → (p 0).Coprime (p i))
    (odd' : ∀i≤ n,Odd (b i)) (cap : ∀i≤ n,b i≤ B)
    (pos : ∀i< n,0< k i)
    (err : ∀i< n,2^(k i)*b i=K+b (i+1))
    (step : ∀i< n,2^(k i)*p i=p (i+1)+1) :
    n ≤ (K+1)*p 0+B := by
  classical
  have short (m : ℕ) (mn : m≤ n) (all : ∀i≤ m,b i≤ K) : m+1≤(K+1)*p 0 :=
    by
      let f := (p 0).minFac
      obtain ⟨odd,large⟩ := valid 0 (by omega)
      have fp := Nat.minFac_prime (by omega : p 0≠1)
      have fd : f∣ p 0 := Nat.minFac_dvd _
      have f2 : f≠2 := by
        intro hit
        have bad : 2∣ p 0 := hit ▸ fd
        obtain ⟨v,hv⟩ := odd
        omega
      have floor : 2< f := by have t : 2≤ f := fp.two_le; omega
      have stop := path_length fp floor fd (fun i hi => ⟨odd' i (by omega),all i hi⟩)
        (fun i hi => err i (by omega)) (fun i hi => step i (by omega))
        (fun i hi him fi => Nat.not_coprime_of_dvd_of_dvd fp.one_lt fd fi (separate i hi (by omega)))
      exact stop.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) fd))
  by_cases all : ∀i≤ n,b i≤ K
  · have := short n le_rfl all
    omega
  push Not at all
  let s := Nat.find all
  obtain ⟨sn,ex⟩ : s≤ n ∧ K< b s := Nat.find_spec all
  have start : s≤(K+1)*p 0 := by
    by_cases z : s=0
    · omega
    have old := short (s-1) (by omega) (fun i hi => by
      have no := Nat.find_min all (show i< s by omega)
      omega)
    omega
  have rise (i : ℕ) (hi : s+i≤ n) : b s+i≤ b (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have si : s+i< n := by omega
      have pw : 2≤(2:ℕ)^(k (s+i)) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (pos _ si)
      have mul := Nat.mul_le_mul_right (b (s+i)) pw
      have recurrence := err _ si
      rw [←Nat.add_assoc s i 1]
      omega
  have endcap := cap n le_rfl
  have total := rise (n-s) (by omega)
  rw [Nat.add_sub_of_le sn] at total
  omega

structure Run where
  n : ℕ
  p : ℕ → ℕ
  k : ℕ → ℕ
  mono : StrictMono p
  valid : ∀i≤ n,Odd (p i) ∧ 2< p i
  step : ∀i< n,2^(k i)*p i=p (i+1)+1

namespace Run

theorem kpos (r : Run) {i : ℕ} (hi : i< r.n) : 0< r.k i := by
  have grow := r.mono (Nat.lt_add_one i)
  have e := r.step i hi
  by_contra! z
  simp [show r.k i=0 by omega] at e
  omega

theorem two_le (r : Run) (i : ℕ) : 2≤ r.p i :=
  (Nat.le_of_lt (r.valid 0 (Nat.zero_le _)).2).trans (r.mono.monotone (Nat.zero_le i))

theorem doubled (r : Run) {i : ℕ} (hi : i< r.n) : 2*r.p i≤ r.p (i+1)+1 := by
  rw [←r.step i hi]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (r.kpos hi))

def invPart (r : Run) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => (r.p i : ℚ)/(r.p i+1) * invPart r (i+1) t

def inv (r : Run) : ℚ := r.invPart 0 (r.n+1)

theorem inv_interval (r : Run) (i t : ℕ) :
    0< r.invPart i t ∧ r.invPart i t≤1 := by
  induction t generalizing i with
  | zero => simp [invPart]
  | succ t ih =>
    have ppos : (0:ℚ)< r.p i := by exact_mod_cast (show 0< r.p i by have := r.two_le i; omega)
    have qpos : (0:ℚ)< r.p i+1 := by positivity
    have z := ih (i+1)
    exact ⟨mul_pos (div_pos ppos qpos) z.1, (mul_le_mul_of_nonneg_left z.2
      (div_nonneg ppos.le qpos.le)).trans (by simpa using (div_le_one qpos).mpr (by linarith : (r.p i : ℚ)≤ r.p i+1))⟩

theorem inv_floor (r : Run) (i t : ℕ) (endp : i+t≤ r.n+1) :
    ((r.p i:ℚ)-1)/(r.p i+1) ≤ r.invPart i t := by
  have non (j : ℕ) : (0:ℚ)< r.p j := by
    have := r.two_le j
    exact_mod_cast (show 0< r.p j by omega)
  induction t generalizing i with
  | zero =>
    change _ ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith
  | succ t ih =>
    cases t with
    | zero =>
      simp only [invPart,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    | succ t =>
      have h := ih (i+1) (by omega)
      change _ ≤ (r.p i:ℚ)/(r.p i+1)*r.invPart (i+1) (t+1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      have edge : (2:ℚ)*r.p i≤ r.p (i+1)+1 := by exact_mod_cast r.doubled (show i< r.n by omega)
      have p1 : (0:ℚ)< r.p i+1 := by positivity
      have p2 : (0:ℚ)< r.p (i+1)+1 := by positivity
      rw [←mul_div_assoc]
      apply (le_div_iff₀ p2).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p1.le
      nlinarith only [edge]

end Run


open Finset

namespace Run

theorem inv_split (r : Run) (s i t : ℕ) :
    r.invPart s (i+t)=r.invPart s i * r.invPart (s+i) t := by
  induction i generalizing s with
  | zero => simp [invPart]
  | succ i ih =>
    rw [Nat.succ_add,invPart,invPart,ih]
    have z : s+1+i=s+(i+1) := by omega
    rw [z,mul_assoc]

def bits (r : Run) (i : ℕ) : ℕ := ∑t∈Finset.range i,r.k t

theorem inv_prefix (r : Run) (i : ℕ) (hi : i≤ r.n) :
    r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i))=r.p i := by
  induction i with
  | zero =>
    simp [invPart,bits,show (r.p 0:ℚ)+1≠0 by positivity]
  | succ i ih =>
    have old := ih (by omega)
    have e : (2:ℚ)^(r.k i)*r.p i=r.p (i+1)+1 := by exact_mod_cast r.step i (show i< r.n by omega)
    have b : r.bits (i+1)=r.bits i+r.k i := Finset.sum_range_succ _ _
    rw [r.inv_split 0 (i+1) 1,Nat.zero_add]
    rw [show r.invPart (i+1) 1=(r.p (i+1):ℚ)/(r.p (i+1)+1) by simp [invPart],b,pow_add]
    calc
      _ = (r.p (i+1)/(r.p (i+1)+1):ℚ)*
        ((2:ℚ)^(r.k i)*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))) := by ring
      _ = _ := by rw [old,e,div_mul_cancel₀ _ (by positivity)]

theorem defect (r : Run) (i t m : ℕ) (hm : m≤ r.p i) (endp : i+t≤ r.n+1) :
    1-r.invPart i t ≤ 2/((m:ℚ)+1) := by
  have fl := r.inv_floor i t endp
  have den : (0:ℚ)<(r.p i:ℚ)+1 := by positivity
  have dn : (0:ℚ)<(m:ℚ)+1 := by positivity
  have d : (m:ℚ)≤ r.p i := by exact_mod_cast hm
  have e : 1-((r.p i:ℚ)-1)/(r.p i+1)=2/((r.p i:ℚ)+1) := by field_simp; ring
  calc
    _ ≤ 1-((r.p i:ℚ)-1)/(r.p i+1) := sub_le_sub_left fl _
    _ = _ := e
    _ ≤ _ := (div_le_div_iff₀ den dn).mpr (by linarith)

end Run

def invRuns : List Run → ℚ
  | [] => 1
  | r::rs => r.inv * invRuns rs

theorem invRuns_interval (rs : List Run) : 0 < invRuns rs ∧ invRuns rs≤1 := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have v := r.inv_interval 0 (r.n+1)
    exact ⟨mul_pos v.1 ih.1, (mul_le_mul_of_nonneg_left ih.2 v.1.le).trans (by simpa using v.2)⟩

/-- Uniform reciprocal deficit beyond an arbitrary cutoff for several
dyadic runs. The lengths of the individual runs may be arbitrarily large. -/
theorem runs_defect (rs : List Run) (m : ℕ) (floor : ∀r∈rs,m≤ r.p 0) :
    1-invRuns rs ≤ (2:ℚ)*rs.length/(m+1) := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have one := r.defect 0 (r.n+1) m (floor r (by simp)) (by omega)
    have rem := ih (fun t ht => floor t (by simp [ht]))
    have v := r.inv_interval 0 (r.n+1)
    have z := invRuns_interval rs
    change 1-r.inv≤ _ at one
    change _ ∧ r.inv≤1 at v
    have pair : 1-r.inv*invRuns rs ≤ (1-r.inv)+(1-invRuns rs) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr z.2)]
    calc
      _ ≤ (1-r.inv)+(1-invRuns rs) := pair
      _ ≤ _ := add_le_add one rem
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The first prime of a row at a large exponent is bounded in terms
of the fixed numerator and the number of successor runs. -/
theorem first_prime {K D a : ℕ} (r : Run) (rs : List Run)
    (Dp : 0< D) (big : 2*D<2^a) (floor : ∀s∈rs,r.p 0≤ s.p 0)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p 0+1 ≤ 4*K*(rs.length+1) := by
  let t : ℚ := (2:ℚ)^a
  have tp : 0< t := by dsimp [t]; positivity
  have dp : (0:ℚ)< D := by exact_mod_cast Dp
  have lg : 2*(D:ℚ)< t := by dsimp [t]; exact_mod_cast big
  have pos : (0:ℚ)< K := by
    by_contra! z
    have inv := (invRuns_interval (r::rs)).1
    change t*K*invRuns (r::rs)=(t+1)*D at balance
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le z) inv.le,balance,
      mul_nonneg tp.le dp.le,dp]
  have v := (invRuns_interval (r::rs)).2
  change t*K*invRuns (r::rs)=(t+1)*D at balance
  have dk : D< K := by
    by_contra! z
    have zd : (K:ℚ)≤ D := by exact_mod_cast z
    nlinarith only [balance, mul_le_mul_of_nonneg_left v (mul_nonneg tp.le pos.le),
      mul_le_mul_of_nonneg_left zd tp.le,dp]
  have gap : (D:ℚ)+1≤ K := by exact_mod_cast dk
  have loss := runs_defect (r::rs) (r.p 0) (by simpa using floor)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at loss
  have pp : (0:ℚ)< r.p 0+1 := by positivity
  have bound := (le_div_iff₀ pp).mp loss
  have err : t≤2*(t*K*(1-invRuns (r::rs))) := by
    nlinarith only [balance,lg,mul_le_mul_of_nonneg_left gap tp.le]
  have bound' := mul_le_mul_of_nonneg_left bound (show 0≤2*(t*K) by positivity)
  have h : t*(r.p 0+1) ≤ t*(4*(K:ℚ)*(rs.length+1)) := by
    nlinarith only [bound',mul_le_mul_of_nonneg_right err pp.le]
  exact_mod_cast (le_of_mul_le_mul_left h tp)

open Finset

namespace Run

def tailInv (r : Run) (rs : List Run) (i : ℕ) : ℚ :=
  r.invPart (i+1) (r.n-i)*invRuns rs

def coeff (r : Run) (D i : ℕ) : ℕ := D*(r.p 0+1)*2^(r.bits i)

theorem prefix_balance {a K D : ℕ} (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (bal : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    (2:ℚ)^a*(K*r.p i:ℕ)*r.tailInv rs i=((2:ℚ)^a+1)*r.coeff D i := by
  have f : i+1+(r.n-i)=r.n+1 := by omega
  have s := r.inv_split 0 (i+1) (r.n-i)
  rw [f,Nat.zero_add] at s
  have e : invRuns (r::rs)=r.invPart 0 (i+1)*r.tailInv rs i := by
    change r.invPart 0 (r.n+1)*invRuns rs=_
    rw [s,mul_assoc]; rfl
  have pref := r.inv_prefix i hi
  push_cast
  calc
    _ = (2:ℚ)^a*K*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))*r.tailInv rs i := by rw [pref]; ring
    _ = ((2:ℚ)^a*K*invRuns (r::rs))*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)) := by rw [e]; ring
    _ = _ := by rw [bal]; simp only [coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem tail_bound (r : Run) (rs : List Run) (i : ℕ) (hi : i≤ r.n)
    (ordered : ∀q∈rs,r.p r.n≤ q.p 0) :
    r.tailInv rs i≤1 ∧ 1-r.tailInv rs i≤(2:ℚ)*(rs.length+1)/(r.p i+1) := by
  have h := r.inv_interval (i+1) (r.n-i)
  have v := invRuns_interval rs
  have low := r.defect (i+1) (r.n-i) (r.p i) (r.mono.monotone (by omega)) (by omega)
  have other := runs_defect rs (r.p i) (fun q hq => (r.mono.monotone hi).trans (ordered q hq))
  unfold tailInv
  refine ⟨(mul_le_mul_of_nonneg_left v.2 h.1.le).trans (by simpa using h.2),?_⟩
  have pair := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr v.2)
  calc
    _ ≤ (1-r.invPart (i+1) (r.n-i))+(1-invRuns rs) := by nlinarith only [pair]
    _ ≤ _ := add_le_add low other
    _ = _ := by ring

end Run

private theorem error_bound {p T C K H M : ℕ} {I : ℚ} (tp : 0< T) (cp : 0< C) (kp : 0< K)
    (size : p≤(T+1)*M) (small : I≤1) (defect : 1-I≤(H:ℚ)/(p+1))
    (bal : (T:ℚ)*(K*p:ℕ)*I=(T+1)*C) :
    C< K*p ∧ K*p-C≤ K*(M+H) := by
  have Tpos : (0:ℚ)< T := by exact_mod_cast tp
  have Cpos : (0:ℚ)< C := by exact_mod_cast cp
  have Kpos : (0:ℚ)< K := by exact_mod_cast kp
  have Pnon : (0:ℚ)≤ p := Nat.cast_nonneg _
  have Ppos : (0:ℚ)< p+1 := by positivity
  push_cast at bal
  have less : C< K*p := by
    have h := mul_le_mul_of_nonneg_left small (show 0≤(T:ℚ)*(K*p) by positivity)
    have v : (C:ℚ)< K*p := by
      by_contra! no
      nlinarith only [h,bal,mul_le_mul_of_nonneg_left no Tpos.le,Cpos]
    exact_mod_cast v
  have pbound : (p:ℚ)≤(T+1)*M := by exact_mod_cast size
  have loss := (le_div_iff₀ Ppos).mp defect
  have sh : (p:ℚ)*(1-I)≤ H := by nlinarith only [loss,small]
  have budget : (T+1:ℚ)*((K:ℚ)*p-C)≤(T+1)*(K*(M+H)) := by
    nlinarith only [bal,mul_le_mul_of_nonneg_left pbound Kpos.le,
      mul_le_mul_of_nonneg_left sh (mul_nonneg Tpos.le Kpos.le),mul_nonneg Kpos.le (Nat.cast_nonneg H : (0:ℚ)≤ H)]
  have final := le_of_mul_le_mul_left budget (by positivity)
  have ccast : ((K*p-C:ℕ):ℚ)=(K:ℚ)*p-C := by rw [Nat.cast_sub less.le,Nat.cast_mul]
  refine ⟨less,?_⟩
  exact_mod_cast (show ((K*p-C:ℕ):ℚ)≤ K*(M+H) by rw [ccast]; exact final)

def maxRunPrime (z t : ℕ) : ℕ :=
  let B := z*(4*z*t+2*t)
  let m := 4*z*t
  (z+B)^((z+1)*m+B)*m

/-- One whole initial pure block is bounded, irrespective of the lengths
of every later block and of the exponents on its own dyadic edges. -/
theorem initial_run {a K D z : ℕ} (r : Run) (rs : List Run)
    (Ko : Odd K) (Dp : 0< D) (Kz : K≤ z) (big : 2*D<2^a)
    (ordered : ∀s∈rs,r.p r.n≤ s.p 0) (size : ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p r.n ≤ maxRunPrime z (rs.length+1) ∧
    r.coeff D r.n< K*r.p r.n := by
  let B := z*(4*z*(rs.length+1)+2*(rs.length+1))
  let m := 4*z*(rs.length+1)
  let b (i : ℕ) := K*r.p i-r.coeff D i
  have Kpos : 0< K := by obtain ⟨a,e⟩ := Ko; omega
  have zpos : 0< z := Kpos.trans_le Kz
  have first := first_prime r rs Dp big (fun s hs =>
    (r.mono.monotone (Nat.zero_le r.n)).trans (ordered s hs)) balance
  have start : r.p 0≤ m := by
    have plus := Nat.mul_le_mul_right (rs.length+1) (Nat.mul_le_mul_left 4 Kz)
    dsimp [m]; omega
  have get (i : ℕ) (hi : i≤ r.n) :
      r.coeff D i< K*r.p i ∧ b i≤ B := by
    have h := r.tail_bound rs i hi ordered
    have e := r.prefix_balance rs i hi balance
    have cpos : 0< r.coeff D i := by unfold Run.coeff; positivity
    have raw := error_bound (T:=2^a) (H:=2*(rs.length+1)) (by positivity) cpos Kpos
      ((size i hi).trans (Nat.mul_le_mul_left _ start)) h.1 (by simpa using h.2) (by simpa using e)
    exact ⟨raw.1,raw.2.trans (Nat.mul_le_mul_right _ Kz)⟩
  have res (i : ℕ) (hi : i≤ r.n) : r.coeff D i+b i=K*r.p i := by
    have := (get i hi).1
    dsimp [b]; omega
  have odd (i : ℕ) (hi : i≤ r.n) : Odd (b i) := by
    have op := (r.valid i hi).1
    have o0 := (r.valid 0 (by omega)).1
    have ev : Even (r.coeff D i) := ((o0.add_one.mul_left D).mul_right (2^(r.bits i)))
    have oh := Ko.mul op
    rw [←res i hi] at oh
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := oh
    exact ⟨b i/2,by omega⟩
  have next (i : ℕ) (hi : i< r.n) : 2^(r.k i)*b i=K+b (i+1) := by
    have cw : 2^(r.k i)*r.coeff D i=r.coeff D (i+1) := by
      unfold Run.coeff Run.bits
      rw [Finset.sum_range_succ,pow_add]
      ring
    have v := congrArg (fun q : ℕ => 2^(r.k i)*q) (res i hi.le)
    change 2^(r.k i)*(r.coeff D i+b i)=2^(r.k i)*(K*r.p i) at v
    rw [Nat.mul_add,cw,Nat.mul_left_comm, r.step i hi,Nat.mul_add,Nat.mul_one] at v
    have after := res (i+1) (by omega)
    omega
  have len := bounded_path_length r.valid separate odd (fun i hi => (get i hi).2)
    (fun _ hi => r.kpos hi) next r.step
  have len' : r.n≤(z+1)*m+B :=
    len.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : K+1≤ z+1) start) _)
  have growth (i : ℕ) (hi : i< r.n) : r.p (i+1)≤(z+B)*r.p i := by
    have op : 0< b i := by obtain ⟨t,tv⟩ := odd i hi.le; omega
    have exp := Nat.le_mul_of_pos_right (2^(r.k i)) op
    rw [next i hi] at exp
    have cap := (get (i+1) (by omega)).2
    have size := Nat.mul_le_mul_right (r.p i) (show 2^(r.k i)≤ z+B by omega)
    rw [r.step i hi] at size
    omega
  have all (i : ℕ) (hi : i≤ r.n) : r.p i≤(z+B)^i*m := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      calc
        _ ≤ (z+B)*r.p i := growth i (by omega)
        _ ≤ (z+B)*((z+B)^i*m) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(all _ le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0< z+B) len')),(get _ le_rfl).1⟩

open Finset

def Ordered : List Run → Prop
  | [] => True
  | r::rs => (∀q∈rs,r.p r.n< q.p 0) ∧ Ordered rs

def horizon : ℕ → ℕ → ℕ
  | 0,z => 2*z
  | t+1,z => max (2*z) (horizon t (z*maxRunPrime z (t+1)))

theorem bound_runs (rs : List Run) {a K D z : ℕ}
    (odd : Odd K) (Dp : 0< D) (Dz : D≤ z) (Kz : K≤ z) (ord : Ordered rs)
    (size : ∀r∈rs,∀i≤ r.n,r.p i≤(2^a+1)*r.p 0)
    (separate : ∀r∈rs,∀i,0< i → i≤ r.n → (r.p 0).Coprime (r.p i))
    (eq : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D) : 2^a≤ horizon rs.length z := by
  induction rs generalizing K D z with
  | nil =>
    simp only [invRuns,mul_one] at eq
    have raw : 2^a*K=(2^a+1)*D := by exact_mod_cast eq
    have dp : 0<2^a := by positivity
    have dk : D< K := by
      by_contra! le
      have up := Nat.mul_le_mul_left (2^a) le
      nlinarith only [raw,up,Dp]
    have gap := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt dk)
    change 2^a≤2*z
    nlinarith only [gap,raw,Dz,Nat.zero_le z]
  | cons r rs ih =>
    by_cases short : 2^a≤2*z
    · exact short.trans (le_max_left ..)
    have endOdd := (r.valid r.n le_rfl).1
    have init := initial_run r rs odd Dp Kz (by omega) (fun q hq => (ord.1 q hq).le)
      (size r (by simp)) (separate r (by simp)) eq
    have target := r.prefix_balance rs r.n le_rfl eq
    simp only [Run.tailInv,Nat.sub_self,Run.invPart,one_mul] at target
    have kb := Nat.mul_le_mul Kz init.1
    have next := ih (odd.mul endOdd) (show 0< r.coeff D r.n by unfold Run.coeff; positivity)
      (init.2.le.trans kb) kb ord.2 (fun q hq => size q (by simp [hq])) (fun q hq => separate q (by simp [hq])) target
    exact next.trans (le_max_right ..)

namespace Run

def support (r : Run) : Finset ℕ := (Finset.range (r.n+1)).image r.p

theorem mem_support (r : Run) {q : ℕ} : q∈r.support ↔ ∃i≤ r.n,r.p i=q := by
  simp [support]

theorem support_valid (r : Run) {p : ℕ} (hp : p∈r.support) : Odd p ∧ 2< p := by
  obtain ⟨i,hi,rfl⟩ := r.mem_support.mp hp
  exact r.valid _ hi

def entryInv (p : ℕ) : ℚ := (p:ℚ)/(p+1)

theorem invPart_product (r : Run) (s t : ℕ) :
    r.invPart s t=∏i∈Finset.range t,entryInv (r.p (s+i)) := by
  induction t generalizing s with
  | zero => simp [invPart]
  | succ t ih =>
    rw [Finset.prod_range_succ',invPart,ih]
    simp only [Nat.add_zero,entryInv]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have eq : s+1+i=s+(i+1) := by omega
    rw [eq]

theorem inv_support (r : Run) : r.inv=∏p∈r.support,entryInv p := by
  rw [support,Finset.prod_image r.mono.injective.injOn]
  simpa only [Run.inv,Nat.zero_add] using r.invPart_product 0 (r.n+1)

end Run

def support : List Run → Finset ℕ
  | [] => ∅
  | r::rs => r.support∪support rs

theorem mem_runs {rs : List Run} {p : ℕ} : p∈support rs ↔ ∃r∈rs,p∈r.support := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih => simp [support,ih]

theorem inv_support (rs : List Run) (ord : Ordered rs) :
    invRuns rs=∏p∈support rs,Run.entryInv p := by
  induction rs with
  | nil => simp [invRuns,support]
  | cons r rs ih =>
    have dis : Disjoint r.support (support rs) := by
      apply Finset.disjoint_left.mpr
      intro p head tail
      obtain ⟨i,hi,rfl⟩ := r.mem_support.mp head
      obtain ⟨q,hq,hp⟩ := mem_runs.mp tail
      obtain ⟨j,_,e⟩ := q.mem_support.mp hp
      have x := r.mono.monotone hi
      have y := q.mono.monotone (Nat.zero_le j)
      have z := ord.1 q hq
      omega
    rw [support,Finset.prod_union dis,invRuns,r.inv_support,ih ord.2]



open Finset
open scoped Classical

def Pure (p q : ℕ) : Prop := ∃k : ℕ,2^k*p=q+1

noncomputable def pureBreaks : List ℕ → ℕ
  | x::y::ys => (if Pure x y then 0 else 1)+pureBreaks (y::ys)
  | _ => 0

def gaps : List ℕ → ℕ
  | x::y::ys => (if x∣ y+1 then 0 else 1)+gaps (y::ys)
  | _ => 0

namespace Run

def single (x : ℕ) (h : Odd x ∧ 2< x) : Run where
  n := 0
  p i := x+i
  k _ := 0
  mono := fun _ _ lt => Nat.add_lt_add_left lt x
  valid := fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using h
  step := fun i hi => by omega

theorem single_support (x : ℕ) (h : Odd x ∧ 2< x) : (single x h).support={x} := by
  simp [single,support]

def prepend (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : Run where
  n := r.n+1
  p := fun | 0 => x | i+1 => r.p i
  k := fun | 0 => k | i+1 => r.k i
  mono := strictMono_nat_of_lt_succ (fun | 0 => lt | i+1 => r.mono (Nat.lt_succ_self i))
  valid := fun | 0,_ => xp | i+1,h => r.valid i (by omega)
  step := fun | 0,_ => eq | i+1,h => r.step i (by omega)

theorem prepend_support (r : Run) (x k : ℕ) (xp : Odd x ∧ 2< x) (lt : x< r.p 0)
    (eq : 2^k*x=r.p 0+1) : (r.prepend x k xp lt eq).support=insert x r.support := by
  ext q
  rw [mem_support,Finset.mem_insert,mem_support]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i => exact Or.inr ⟨i,Nat.le_of_succ_le_succ hi,he⟩
  · rintro (rfl|h)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i+1,Nat.succ_le_succ hi,he⟩

end Run

private theorem head_cover (x : ℕ) (xs : List ℕ)
    (sorted : (x::xs).Pairwise (·<·)) (prime : ∀p∈x::xs,Odd p ∧ 2< p) :
    ∃r : Run,∃rs : List Run,r.p 0=x ∧ Ordered (r::rs) ∧
      support (r::rs)=(x::xs).toFinset ∧ (r::rs).length≤1+pureBreaks (x::xs) := by
  classical
  induction xs generalizing x with
  | nil =>
    let r := Run.single x (prime x (by simp))
    refine ⟨r,[],rfl,⟨by simp,trivial⟩,?_,by simp [pureBreaks]⟩
    simp [support,r,Run.single_support]
  | cons y ys ih =>
    have ch := List.pairwise_cons.mp sorted
    have old := ih y ch.2 (fun p hp => prime p (List.mem_cons_of_mem x hp))
    obtain ⟨r,rs,e,ord,covered,count⟩ := old
    have xy := ch.1 y (by simp)
    have xlt : x< r.p 0 := e ▸ xy
    have xp := prime x (by simp)
    by_cases edge : Pure x y
    · obtain ⟨k,hk⟩ := edge
      have eq : 2^k*x=r.p 0+1 := by rw [e]; exact hk
      let v := r.prepend x k xp xlt eq
      refine ⟨v,rs,rfl,⟨ord.1,ord.2⟩,?_,?_⟩
      · change v.support∪support rs=_
        rw [show v.support=insert x r.support from r.prepend_support .., Finset.insert_union]
        change insert x (support (r::rs))=_
        simp only [covered,List.toFinset_cons]
      · simpa only [List.length_cons,pureBreaks,if_pos (show Pure x y from ⟨k,hk⟩),Nat.zero_add] using count
    · let v := Run.single x xp
      refine ⟨v,r::rs,rfl,⟨?_,ord⟩,?_,?_⟩
      · intro q hq
        change x< q.p 0
        rcases List.mem_cons.mp hq with rfl|inRest
        · exact xlt
        · exact (xlt.trans_le (r.mono.monotone (Nat.zero_le r.n))).trans (ord.1 q inRest)
      · change v.support∪support (r::rs)=_
        simp only [show v.support={x} from Run.single_support ..,covered,List.toFinset_cons,Finset.singleton_union]
      · simp only [pureBreaks,if_neg edge,List.length_cons] at count ⊢
        omega

/-- Maximal successive dyadic runs give a cover with at most one more
block than there are non-dyadic consecutive pairs. -/
theorem sorted_cover (U : Finset ℕ) (prime : ∀p∈U,Odd p ∧ 2< p) :
    ∃rs : List Run,Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks (U.sort (·≤·)) := by
  classical
  let l := U.sort (·≤·)
  have mems : l.toFinset=U := Finset.sort_toFinset _ _
  have sorted : l.Pairwise (·<·) := U.sortedLT_sort.pairwise
  have pr (p : ℕ) (hp : p∈l) := prime p (mems ▸ List.mem_toFinset.mpr hp)
  change ∃rs : List Run, Ordered rs ∧ support rs=U ∧ rs.length≤1+pureBreaks l
  cases he : l with
  | nil =>
    have set : U=∅ := by rw [←mems,he]; rfl
    exact ⟨[],trivial,set.symm,by simp [pureBreaks]⟩
  | cons x xs =>
    obtain ⟨r,rs,_,ord,cov,card⟩ := head_cover x xs (he ▸ sorted) (he ▸ pr)
    exact ⟨r::rs,ord,cov.trans (he ▸ mems),card⟩



end OMA.Large128.WholeRuns

end

section

/- The normalization by the simple prime 3 bounds the total binary
divisibility of all successor edges of all prime-power components. -/
namespace OMA.Large128.WholeRuns
open Finset

theorem relative_size {a K D : ℕ} {U : Finset ℕ} (r : Run) (sub : r.support⊆U)
    (odd : Odd K) (valid : ∀p∈U,Odd p)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) :
    ∀i≤ r.n,r.p i≤(2^a+1)*r.p 0 := by
  have totalOdd : Odd (K*(∏p∈U,p)) := odd.mul
    (prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one valid)
  have twoPrime : Nat.Coprime 2 (K*(∏p∈U,p)) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun dv => by obtain ⟨k,hk⟩ := totalOdd; omega)
  have grows (i : ℕ) (hi : i≤ r.n) : r.p i≤2^(r.bits i)*r.p 0 := by
    induction i with
    | zero => simp [Run.bits]
    | succ i ih =>
      have old := ih (by omega)
      have edge := r.step i (by omega : i< r.n)
      have up := Nat.mul_le_mul_left (2^(r.k i)) old
      rw [edge] at up
      have extra : r.bits (i+1)=r.bits i+r.k i := sum_range_succ _ _
      rw [extra,pow_add]
      exact (Nat.le_succ _).trans (up.trans_eq (by ring))
  intro i hi
  let V := (range i).image fun j => r.p (j+1)
  have inc : V⊆U := by
    intro x hv
    obtain ⟨j,jv,rfl⟩ := mem_image.mp hv
    exact sub (r.mem_support.mpr ⟨j+1,by have := mem_range.mp jv; omega,rfl⟩)
  have dv : 2^(r.bits i)∣∏p∈V,(p+1) := by
    dsimp only [V]
    rw [prod_image (f:=fun p : ℕ => p+1) (by
      intro j _ k _ eq
      have h := r.mono.injective eq
      omega)]
    rw [Run.bits,←prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j hj
    have e := r.step j (by have := mem_range.mp hj; omega : j< r.n)
    exact ⟨r.p j,e.symm⟩
  have all := dv.trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) inc)
  have total : 2^(r.bits i)∣2^a*(K*(∏p∈U,p)) := by
    rw [←Nat.mul_assoc,←eq]
    exact all.trans (dvd_mul_left _ _)
  have exp := (twoPrime.pow_left _).dvd_of_dvd_mul_right total
  have cap := Nat.le_of_dvd (by positivity : 0<2^a) exp
  exact (grows i hi).trans (Nat.mul_le_mul_right _ (by omega))

def runHorizon (K D g : ℕ) :=
  (range (g+2)).sup fun j => (horizon j (max K D)).log2

/-- This bound is independent of the sizes of the coprime odd input values
and of the lengths of individual adjacency runs. -/
theorem full_component_bound {a K D g : ℕ} {U : Finset ℕ} (odd : Odd K) (dp : 0< D)
    (valid : ∀p∈U,Odd p ∧ 2< p) (cop : (U:Set ℕ).Pairwise Nat.Coprime)
    (few : pureBreaks (U.sort (·≤·))≤ g)
    (eq : (2^a+1)*D*(∏p∈U,(p+1))=2^a*K*(∏p∈U,p)) : a≤ runHorizon K D g := by
  obtain ⟨rs,ord,cover,card⟩ := sorted_cover U valid
  have incl (r : Run) (hr : r∈rs) : r.support⊆U := fun p hp => cover ▸ mem_runs.mpr ⟨r,hr,hp⟩
  have inv : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D := by
    rw [inv_support rs ord,cover]
    have cast := congrArg (fun x:ℕ => (x:ℚ)) eq
    push_cast at cast
    have nz : (∏p∈U,((p:ℚ)+1))≠0 := (prod_pos (fun _ _ => by positivity)).ne'
    simp only [Run.entryInv,prod_div_distrib]
    rw [←mul_div_assoc,div_eq_iff nz]
    exact cast.symm
  have bounded := bound_runs rs odd dp (le_max_right K D) (le_max_left K D) ord
    (fun r hr => relative_size r (incl r hr) odd (fun p hp => (valid p hp).1) eq) (by
      intro r hr i ip hi
      apply cop (incl r hr (r.mem_support.mpr ⟨0,Nat.zero_le _,rfl⟩))
        (incl r hr (r.mem_support.mpr ⟨i,hi,rfl⟩))
      exact (r.mono ip).ne) inv
  have log := (Nat.le_log2 (by have p:=pow_pos (by decide : 0<(2:ℕ)) a; omega)).mpr bounded
  exact log.trans (le_sup (f:=fun j => (horizon j (max K D)).log2) (mem_range.mpr (by omega)))

end OMA.Large128.WholeRuns

end

section

/- The normalized successor identity for complete odd prime-power values
of a unitary-perfect number in which 3 occurs simply. -/
namespace OMA.Large128.WholeRuns
open Finset

def bases (n : ℕ) := (n.primeFactors.erase 2).erase 3

def blocks (n : ℕ) := (bases n).image fun p => p^n.factorization p

private theorem base_facts {n p : ℕ} (np : 0< n) (hp : p∈bases n) :
    p.Prime ∧ 2< p ∧ 0< n.factorization p ∧ Odd (p^n.factorization p) ∧ 2< p^n.factorization p := by
  obtain ⟨_,h2⟩ := mem_erase.mp hp
  obtain ⟨p2,pm⟩ := mem_erase.mp h2
  obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp pm
  have low := pp.two_le
  have ep := pp.factorization_pos_of_dvd np.ne' pn
  have pw := Nat.pow_le_pow_right (by omega : 0< p) (by omega : 1≤ n.factorization p)
  rw [pow_one] at pw
  exact ⟨pp,by omega,ep,(pp.odd_of_ne_two p2).pow,by omega⟩

private theorem powered_coprime {n p q : ℕ} (np : 0< n) (hp : p∈bases n) (hq : q∈bases n)
    (ne : p≠q) : (p^n.factorization p).Coprime (q^n.factorization q) :=
  (((Nat.coprime_primes (base_facts np hp).1 (base_facts np hq).1).mpr ne).pow_left _).pow_right _

theorem block_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) :
    (∀w∈blocks n,Odd w ∧ 2< w) ∧ ((blocks n):Set ℕ).Pairwise Nat.Coprime ∧
    (2^(padicValNat 2 n)+1)*2*(∏w∈blocks n,(w+1))=
      2^(padicValNat 2 n)*3*(∏w∈blocks n,w) := by
  have valid (w : ℕ) (hw : w∈blocks n) : Odd w ∧ 2< w := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact (base_facts h.2 hp).2.2.2
  have pair : ((blocks n):Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact powered_coprime h.2 hp hq (fun eq => ne (eq ▸ rfl))
  have inj : Set.InjOn (fun p => p^n.factorization p) (bases n) := by
    intro p hp q hq equal
    by_contra ne
    change p^n.factorization p=q^n.factorization q at equal
    have cop := powered_coprime h.2 hp hq ne
    rw [equal,Nat.coprime_self] at cop
    have size := (base_facts h.2 hq).2.2.2.2
    omega
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,h.2.ne'⟩
  have threeM : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,three,h.2.ne'⟩⟩
  have extract (f : ℕ→ℕ) : ∏p∈n.primeFactors,f p=f 2*(f 3*∏p∈bases n,f p) := by
    rw [←mul_prod_erase n.primeFactors f twoM,←mul_prod_erase (n.primeFactors.erase 2) f threeM]
    rfl
  have pos := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self h.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [extract (fun p => p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at pos
  rw [extract (fun p => 1+p^n.factorization p),simple,pow_one,Nat.factorization_def n Nat.prime_two] at bal
  have balanced := bal.trans (congrArg (fun t : ℕ => 2*t) pos.symm)
  refine ⟨valid,pair,?_⟩
  simp only [blocks,prod_image inj]
  simp only [Nat.add_comm 1] at balanced
  nlinarith only [balanced]

theorem physical_full_breaks {n g : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (two : 2∣ n)
    (three : 3∣ n) (simple : n.factorization 3=1) (few : pureBreaks ((blocks n).sort (·≤·))≤ g) :
    padicValNat 2 n ≤ runHorizon 3 2 g := by
  obtain ⟨valid,cop,eq⟩ := block_data h two three simple
  exact full_component_bound (by decide) (by decide) valid cop few eq

end OMA.Large128.WholeRuns

end

section

/- At bounded repeated-prime count the unitary-perfect numbers with a
bounded number of breaks between ordinary dyadic successors form a finite
set. The repeated primes and their exponents can vary freely. -/
namespace OMA.Large128.WholeRuns
open Finset
open scoped Classical

private noncomputable def edgeCost : Option ℕ → ℕ → ℕ
  | none,_ => 0
  | some x,y => if Pure x y then 0 else 1

private noncomputable def scan (p : Option ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => edgeCost p x+scan (some x) xs

private theorem scan_cons (p : ℕ) (l : List ℕ) : scan (some p) l=pureBreaks (p::l) := by
  induction l generalizing p with
  | nil => simp [scan,pureBreaks]
  | cons x xs ih => simp only [scan,edgeCost,ih,pureBreaks]

private theorem scan_nil (l : List ℕ) : scan none l=pureBreaks l := by
  cases l with
  | nil => simp [scan,pureBreaks]
  | cons x xs => simp only [scan,edgeCost,Nat.zero_add,scan_cons]

private theorem cost_le (p : Option ℕ) (x : ℕ) : edgeCost p x≤1 := by
  cases p with
  | none => simp [edgeCost]
  | some p => simp only [edgeCost]; split <;> omega

private theorem scan_change (p q : Option ℕ) (l : List ℕ) : scan p l≤ scan q l+1 := by
  cases l with
  | nil => simp [scan]
  | cons x xs => simp only [scan]; have := cost_le p x; omega

theorem filter_breaks (f : ℕ→Bool) (l : List ℕ) :
    pureBreaks l≤ pureBreaks (l.filter f)+2*(l.filter fun x => !(f x)).length := by
  have scanBound (p : Option ℕ) : scan p l≤ scan p (l.filter f)+2*(l.filter fun x => !(f x)).length := by
    induction l generalizing p with
    | nil => simp [scan]
    | cons x xs ih =>
      cases t : f x with
      | true => simp only [List.filter_cons,t,Bool.not_true,if_true,Bool.false_eq_true,if_false,scan]
                have := ih (some x)
                omega
      | false => simp only [List.filter_cons,t,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,scan]
                 have rest := ih (some x)
                 have start := scan_change (some x) p (xs.filter f)
                 have add := cost_le p x
                 omega
  simpa only [scan_nil] using scanBound none

def ordinaryList (n : ℕ) := ((blocks n).sort (·≤·)).filter fun p => decide p.Prime

theorem ordinary_mem {n p : ℕ} (np : 0< n) :
    p∈ordinaryList n ↔ p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣ n ∧ n.factorization p=1 := by
  constructor
  · intro m
    obtain ⟨ls,test⟩ := List.mem_filter.mp m
    have pp : p.Prime := of_decide_eq_true test
    have inc := ((blocks n).mem_sort (·≤·)).mp ls
    obtain ⟨b,hb,eq⟩ := mem_image.mp inc
    have exp : n.factorization b=1 := by
      by_contra bad
      exact (Nat.Prime.not_prime_pow' bad) (eq ▸ pp)
    rw [exp,pow_one] at eq
    subst b
    obtain ⟨n3,mem⟩ := mem_erase.mp hb
    obtain ⟨n2,prime⟩ := mem_erase.mp mem
    exact ⟨pp,n2,n3,Nat.dvd_of_mem_primeFactors prime,exp⟩
  · rintro ⟨pr,p2,p3,dv,exp⟩
    apply List.mem_filter.mpr
    refine ⟨((blocks n).mem_sort (·≤·)).mpr (mem_image.mpr ⟨p,?_,by simp [exp]⟩),decide_eq_true pr⟩
    exact mem_erase.mpr ⟨p3,mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩⟩⟩

theorem break_bound {n : ℕ} {S : Finset ℕ} (np : 0< n)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) :
    pureBreaks ((blocks n).sort (·≤·))≤ pureBreaks (ordinaryList n)+2*S.card := by
  let l := (blocks n).sort (·≤·)
  let bad := l.filter fun x => !(decide x.Prime)
  have inc : bad.toFinset⊆S.image (fun p => p^n.factorization p) := by
    intro x hx
    obtain ⟨hm,abs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (((blocks n).mem_sort (·≤·)).mp hm)
    obtain ⟨_,mem⟩ := mem_erase.mp hp
    obtain ⟨p2,m⟩ := mem_erase.mp mem
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactors.mp m
    have ep := pr.factorization_pos_of_dvd np.ne' pn
    have ne : n.factorization p≠1 := by
      intro eq
      simp [eq,pr] at abs
    refine mem_image.mpr ⟨p,(hs p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization np.ne').mpr (by omega)⟩,rfl⟩
  have cnt := (card_le_card inc).trans card_image_le
  have nd : bad.Nodup := (Finset.sort_nodup _ _).filter _
  rw [List.toFinset_card_of_nodup nd] at cnt
  have old := filter_breaks (fun x => decide x.Prime) l
  change pureBreaks l≤ pureBreaks (ordinaryList n)+2*bad.length at old
  exact old.trans (by omega)

theorem exponent_by_ordinary_breaks {n m g : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣ n) (three : 3∣ n) (simple : n.factorization 3=1)
    (hs : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) (kernelCap : S.card≤ m)
    (chainCap : pureBreaks (ordinaryList n)≤ g) : padicValNat 2 n≤ runHorizon 3 2 (g+2*m) :=
  physical_full_breaks h two three simple ((break_bound h.2 hs).trans (by omega))

theorem finite_by_ordinary_breaks (m g : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
      (∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) ∧
      pureBreaks (ordinaryList n)≤ g}.Finite := by
  let W := ⋃c∈Set.Iic (runHorizon 3 2 (g+2*m)+2),{n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card=c}
  have fin : W.Finite := (Set.finite_Iic _).biUnion fun c _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors c
  apply fin.subset
  rintro n ⟨h,two,three,simple,⟨S,hs,cap⟩,chain⟩
  have exp := exponent_by_ordinary_breaks h two three simple hs cap chain
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le h
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨h,rfl⟩

end OMA.Large128.WholeRuns

end

section

/- A computable gap count and an equivalent bound for any family in
the 16381 branch or with the same bounded repeated-prime count. -/
namespace OMA.Large128.WholeRuns
open Finset

def oddPredecessor (q : ℕ) := (q+1)/2^(padicValNat 2 (q+1))

theorem pure_iff_predecessor {p q : ℕ} (odd : Odd p) : Pure p q ↔ p=oddPredecessor q := by
  have ny := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)
  change ¬2∣(q+1)/2^((q+1).factorization 2) at ny
  have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have ov : Odd (oddPredecessor q) := by
    unfold oddPredecessor
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.odd_iff.mpr (by omega)
  have de : 2^(padicValNat 2 (q+1))*oddPredecessor q=q+1 := by
    simpa only [oddPredecessor,Nat.factorization_def _ Nat.prime_two] using eq
  constructor
  · rintro ⟨k,hk⟩
    exact (two_part_unique odd ov (hk.trans de.symm)).2
  · rintro rfl
    exact ⟨_,de⟩

def defects (n : ℕ) :=
  let l:=ordinaryList n
  ((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length

private theorem breaks_zip (l : List ℕ) (odd : ∀p∈l,Odd p) :
    pureBreaks l=((l.zip l.tail).filter fun xy => decide (xy.1≠oddPredecessor xy.2)).length := by
  classical
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _=(if Pure x y then 0 else 1)+pureBreaks (y::ys) := rfl
      _=_ := by
        rw [breaks_zip (y::ys) (fun p hp => odd p (List.mem_cons_of_mem x hp)),pure_iff_predecessor (odd x (by simp))]
        by_cases hit : x=oddPredecessor y <;> simp [hit,Nat.add_comm]

theorem defects_eq {n : ℕ} (pos : 0< n) : defects n=pureBreaks (ordinaryList n) :=
  (breaks_zip _ fun p hp => by
    obtain ⟨pp,nt,_⟩ := (ordinary_mem pos).mp hp
    exact pp.odd_of_ne_two nt).symm

private theorem breaks_le_length (l : List ℕ) : pureBreaks l≤ l.length := by
  match l with
  | [] => decide
  | [x] => change 0≤1; decide
  | x::y::ys =>
    have h := breaks_le_length (y::ys)
    simp only [pureBreaks,List.length_cons] at h ⊢
    split <;> omega

theorem defects_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : defects n≤ padicValNat 2 n+1 := by
  rw [defects_eq h.2]
  have l := breaks_le_length (ordinaryList n)
  have nodup : (ordinaryList n).Nodup := (Finset.sort_nodup _ _).filter _
  have sub : (ordinaryList n).toFinset⊆n.primeFactors.filter (fun p => p≠2) := by
    intro p hp
    obtain ⟨pp,p2,_,pn,_⟩ := (ordinary_mem h.2).mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,h.2.ne'⟩,p2⟩
  have bound := (card_le_card sub).trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h)
  rw [List.toFinset_card_of_nodup nodup] at bound
  exact l.trans bound

theorem exponent_iff_defects {m : ℕ} (R : ℕ→Prop) (data : ∀n,R n →
    Erdos1052.IsUnitaryPerfect n ∧ 2∣ n ∧ 3∣ n ∧ n.factorization 3=1 ∧
    ∃S : Finset ℕ,(∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧ S.card≤ m) :
    (∃A : ℕ,∀n,R n → padicValNat 2 n≤ A) ↔ (∃g : ℕ,∀n,R n → defects n≤ g) := by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A+1,fun n hn => (defects_le (data n hn).1).trans (Nat.add_le_add_right (bound n hn) _)⟩
  · rintro ⟨g,cap⟩
    refine ⟨runHorizon 3 2 (g+2*m),?_⟩
    intro n hn
    obtain ⟨h,two,three,simple,S,hs,lim⟩ := data n hn
    exact exponent_by_ordinary_breaks h two three simple hs lim ((defects_eq h.2) ▸ cap n hn)

end OMA.Large128.WholeRuns

end

section

/- The H3 statement of the 16381 reduction is equivalent to a uniform
bound on the computable number of broken ordinary dyadic successor edges. -/
namespace OMA.Large128.WholeRuns
open Finset

def registeredDefects : Prop :=
  ∃ g : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) →
    (∀z∈S, 25000≤ z ∧ S.card+3≤ z) → (∀p∈F, p∣ n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤ z ∧ N.card+3≤ z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣ e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣ e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣ a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣ n → e r=1 → r<50000 → r∈insert 16381 F) → 16381∣ n → ¬19423∣ n → defects n≤ g

private theorem physical_two {n : ℕ} (res : padicValNat 2 n%256=128) : 2∣ n :=
  dvd_of_one_le_padicValNat (by omega : 1≤ padicValNat 2 n)

theorem registered_iff_defects : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H3 ↔ registeredDefects := by
  constructor
  · rintro ⟨A,bound⟩
    refine ⟨A+1,?_⟩
    intro n S
    dsimp only
    intro h hs size fd rem adm max thin pS p16 p64 p128 qS q8 phases ind wl wu small use unused
    have a := bound n S h hs size fd rem adm max thin pS p16 p64 p128 qS q8 phases ind wl wu small use unused
    exact (defects_le h).trans (Nat.add_le_add_right a 1)
  · rintro ⟨g,cap⟩
    refine ⟨runHorizon 3 2 (g+1900),?_⟩
    intro n S
    dsimp only
    intro h hs size fd rem adm max thin pS p16 p64 p128 qS q8 phases ind wl wu small use unused
    have few := cap n S h hs size fd rem adm max thin pS p16 p64 p128 qS q8 phases ind wl wu small use unused
    have limited := (OMA.Large128.With16381.actual h hs size fd rem adm small use).2.1
    have two := physical_two rem
    have three : 3∣ n := fd 3 (by decide)
    have positive := Nat.prime_three.factorization_pos_of_dvd h.2.ne' three
    have upper : ¬2≤ n.factorization 3 := by
      intro hi
      have member := (hs 3).mpr ⟨Nat.prime_three,by decide,
        (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr hi⟩
      have low := (size 3 member).1
      exact (by decide : ¬25000≤3) low
    have one := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)) positive
    exact @exponent_by_ordinary_breaks n 950 g S h two three one hs limited ((defects_eq h.2) ▸ few)

end OMA.Large128.WholeRuns

end
