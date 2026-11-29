import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2

/-! # The dyadic index of the 991 residual equations in Erdős 1052

The theorem `OMA.Weight257.Allocations991.original_index_gt_2000` uses the
hypotheses of H4 in reduction 53043. The two source equations leave eight
allocation records in the range from 320 to 2000. A separate finite forest
certificate excludes each of them.
-/

section

/-
# The two lowest allocations of the 991 case

From the exact raw 991 residual equations, `no_fixed_320_364` rules out
`(j,w)=(320,(15,19*991))` and `(364,(10,991))`. At 320 the odd source
has 7, 223, 1783 and 8191. At 364 the binary source has 31 and 991.
The upper bounds for their prime forests contradict the required lower
masses.

The finite forest tables and original source estimates are from
`RGerhardt-Pressmind/open-math-agents`, in particular
`Weight257CompanionRecords.lean` (70c1149ff5d470243277f6c470a46a7f4aa5be10)
and `Weight257Index391.lean` (77d299e172ded521493839ea8761d8b1226956f3).
-/

section

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤ w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤ p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤ deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤ x) (h1 : x<1) (hm : ∀k∈s,m≤ k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤ z.1 ∧ L≤ z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤ k ∧ L≤ l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → K≤ z.1 ∧ L≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0< D) (hm : 0< M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  let represents (p : ℕ) (k : ℕ) : Prop := p∈s → p+1=2^k*D
  have ex (p : ℕ) : ∃ k : ℕ, represents p k := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → 1≤ z.1 ∧ 1≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤ L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤ p)
    (large : ∀p∈s,M≤ p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7< M := by exact_mod_cast room
  have pos : (0:ℚ)< M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p : ℕ} (hp : 2≤ p) : A p≤ W t p ∧ W t p≤ B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∣ q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣ p+1
  three : ∀{p}, p∈P → 3∣ p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

set_option maxRecDepth 3000 in
theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)< p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣ p+1) ∨ (1< d ∧ d< p ∧ d∣ p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣ p+1 ∧ d< c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k< K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  have v := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr h))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  rcases v with hv|low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩
  · exact hv
  · have := (r.prime p hp).two_le; omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤ a) (he : 32≤ e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

abbrev PrimeEdge (c p : ℕ) := c.Prime ∧ c≠2 ∧ c≠257 ∧ c∣ p+1

theorem threeOut {P : Finset ℕ} (r : Rules P) {p : ℕ}
    (h : 3∣ p+1 ∧ p≠5) : p∉P :=
  fun hp => h.2 (r.three hp h.1)

theorem childOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (e : PrimeEdge c p) (absent : c∉P) : p∉P :=
  fun hp => absent (r.child hp e.1 e.2.1 e.2.2.1 e.2.2.2)

theorem squareOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (h : c.Prime ∧ c≠2 ∧ c≠257 ∧ c*c∣ p+1) : p∉P :=
  fun hp => r.square hp h.1 h.2.1 h.2.2.1 h.2.2.2

theorem sameOut {P : Finset ℕ} (r : Rules P) {p q c : ℕ} (known : q∈P)
    (h : PrimeEdge c p ∧ c∣ q+1 ∧ p≠q) : p∉P :=
  fun hp => h.2.2 (r.same hp known h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1)

theorem heavyOut {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    (p : ℕ) (small : List ℕ)
    (contains : small.all (fun q => decide (q=p ∨ q∈yes))=true)
    (heavy : 2 ≤ ∏q∈small.toFinset,A q) : p∉P := by
  intro hp
  apply (not_le_of_gt (h.r.light _ ?_)) heavy
  intro q hq
  have mem : q∈small := by simpa using hq
  have entry := of_decide_eq_true (List.all_eq_true.mp contains q mem)
  obtain eq|eq := entry
  · exact eq ▸ hp
  · exact h.has q eq

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤ q) (far : q≤ p) (cap : A c*B q≤ W t c) :
    A c*W t p≤ W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤ A c)).trans cap

theorem windowHint {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ) (pick : ℕ → ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (pick j) xs))=true) : p∈xs := by
  apply window r xs ((List.range K).map pick) hp edge least far pos
  apply List.all_eq_true.mpr
  intro j hj
  simpa only [List.getElem?_map,List.getElem?_range (List.mem_range.mp hj),Option.map_some,
    Option.getD_some] using List.all_eq_true.mp checked j hj

/- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1

end OMA.Weight257ProofTable

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p
end OMA.Weight257Bands

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 4096 in
theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣ q+1) : r∈X := by
  have all : r∣ s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0< U)
    (pos : ∀p∈X, 0< p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)< p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

end OMA.Weight257SmallCases

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases

theorem union_balance {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
  _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union s.dis]; ring
  _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [s.left,s.right]; ring
  _ = _ := by rw [←pow_add,←pow_add,s.two,s.odd,prod_union s.dis]

theorem xfixed {X A : Finset ℕ} {p : ℕ} (shape : fixed∩X=A) (pa : p∈A) : p∈X :=
  (mem_inter.mp (show p∈fixed∩X from shape ▸ pa)).2

theorem yfixed {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {A : Finset ℕ} {p : ℕ}
    (shape : fixed∩X=A) (pf : p∈fixed) (pa : p∉A) : p∈Y :=
  (mem_union.mp (s.supp pf)).resolve_left fun x => pa (shape ▸ mem_inter.mpr ⟨pf,x⟩)

theorem parent_y {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cy : c∈Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈Y :=
  (mem_union.mp hp).resolve_left (fun px => disjoint_left.mp s.dis
    ((same_side s hp pc c2 cz ed).mp px) cy)

theorem xdis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈X) : p∉Y := disjoint_left.mp s m

theorem ydis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈Y) : p∉X :=
  fun x => disjoint_left.mp s x m

end OMA.Weight257QuotaForest

end

section

open OMA.Weight257ProofTable

namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣ c*k ∧ p≠5
  else if w%2=0 then 1< w/2 ∧ w/2< p ∧ w/2∣ p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2< c ∧ w/2∣ c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

def rows (c : ℕ) (xs : List ℕ) (start : ℕ) (ws : List ℕ) : Bool :=
  (List.range ws.length).all (fun i => decide (row c (start+i) xs (ws[i]?.getD 0)))

theorem lookup {c start k : ℕ} {xs ws : List ℕ} (tab : rows c xs start ws=true)
    (low : start≤ k) (high : k< start+ws.length) : ∃w,row c k xs w := by
  let i:=k-start
  have eq : start+i=k := by dsimp [i]; omega
  have within : i< ws.length := by dsimp [i]; omega
  have h := of_decide_eq_true (List.all_eq_true.mp tab i (List.mem_range.mpr within))
  exact ⟨_,eq ▸ h⟩

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (table : ∀k< K,∃w,row c k xs w) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k< K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  obtain ⟨w,hw⟩ := table k h
  have shift : c*k-1=p := by omega
  unfold row at hw
  dsimp only at hw
  rw [shift,←eq] at hw
  split at hw
  · exact hw
  split at hw
  · have bound := (r.prime p hp).two_le
    omega
  split at hw
  · exact (hw.2 (r.three hp hw.1)).elim
  split at hw
  · rcases (Nat.dvd_prime (r.prime p hp)).mp hw.2.2 with h1|hp'
    · omega
    · omega
  · exact (Nat.not_le_of_lt hw.2.2.2.1) (least _ hw.1 hw.2.1 (by simpa using hw.2.2.1) hw.2.2.2.2)|>.elim

end OMA.Weight257FastRows

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 12000 in
structure KnownRange (P : Finset ℕ) (lo hi : ℚ) (cut : ℕ) (yes no : List ℕ) : Prop
    extends Weight257Strong.Known P yes no where
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi
  small : ∀p∈P,p< cut → p∈yes

set_option maxRecDepth 12000 in
def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
set_option maxRecDepth 12000 in
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 12000 in
private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤ B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣ q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

set_option maxRecDepth 12000 in
theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(33554432/33554413) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257QuotaForest

/- Multiplicatively closed lists of small multipliers. Any divisor of a
successor inside a fixed source belongs to that source, which bounds the
entire coefficient by a finite list of allowable smooth numbers. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257FastRows

set_option maxRecDepth 12000 in
private theorem smooth {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t< limit → d*t∈K) {k : ℕ}
    (pos : 0< k) (bound : k< limit) (factors : ∀d : ℕ,d.Prime → d∣ k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣ k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0< t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t< k := Nat.div_lt_self pos dp.one_lt
    have td : t∣ k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

set_option maxRecDepth 12000 in
theorem sparse_window {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {p c lim : ℕ} (fs : List ℕ) (ks : List (ℕ×ℕ)) (xs : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d)
    (range : p+1< c*lim) (positive : 0< c) (small : lim≤ cut)
    (tw : 2∈fs) (z : 257∈fs) (members : ∀q∈yes,c≤ q→q∈fs)
    (one : 1∈ks.map Prod.fst)
    (closed : ∀t∈(ks.map Prod.fst),∀d∈fs,d*t< lim→d*t∈ks.map Prod.fst)
    (cert : ks.all (fun v => decide (row c v.1 xs v.2))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have kb : k< lim := by rwa [eq,Nat.mul_lt_mul_left positive] at range
  have kp : 0< k := by by_contra! h'; rw [show k=0 by omega,Nat.mul_zero] at eq; omega
  have good : k∈ks.map Prod.fst := by
    apply smooth one closed kp kb
    intro d pd dk
    by_cases d2 : d=2
    · simpa [d2] using tw
    by_cases dz : d=257
    · simpa [dz] using z
    have dp : d∣ p+1 := eq ▸ (dk.trans (dvd_mul_left _ _))
    have member := h.r.child hp pd d2 dz dp
    have le := Nat.le_of_dvd kp dk
    exact members d (h.small d member (by omega)) (least d pd d2 (by simpa using dz) dp)
  obtain ⟨v,hv,pair⟩ := List.mem_map.mp good
  have check := of_decide_eq_true (List.all_eq_true.mp cert v hv)
  change row c v.1 xs v.2 at check
  rw [pair] at check
  have shift : c*k-1=p := by omega
  unfold row at check
  dsimp only at check
  rw [shift,←eq] at check
  split at check
  · exact check
  split at check
  · have := (h.r.prime p hp).two_le
    omega
  split at check
  · exact (check.2 (h.r.three hp check.1)).elim
  split at check
  · rcases (Nat.dvd_prime (h.r.prime p hp)).mp check.2.2 with v|v <;> omega
  · exact ((not_le_of_gt check.2.2.2.1) (least _ check.1 check.2.1
      (by simpa using check.2.2.1) check.2.2.2.2)).elim
end OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 16000 in
structure MassWindow (P : Finset ℕ) (lo hi : ℚ) : Prop where
  r : Rules P
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi

set_option maxRecDepth 16000 in
theorem pack {P : Finset ℕ} {lo hi : ℚ} (s : MassWindow P lo hi) (cut : ℕ) (yes no : List ℕ)
    (has : ∀p∈yes,p∈P) (lacks : ∀p∈no,p∉P)
    (overweight : hi ≤ A (cut-1) * ∏q∈yes.toFinset,A q) : KnownRange P lo hi cut yes no := by
  refine ⟨⟨s.r,has,lacks⟩,s.odd,s.lower,s.strict,?_⟩
  intro p hp hcut
  by_contra missing
  have fresh : p∉yes.toFinset := by simpa using missing
  have sub : yes.toFinset⊆P := fun q hq => has q (List.mem_toFinset.mp hq)
  have q := s.strict (insert p yes.toFinset) (insert_subset_iff.mpr ⟨hp,sub⟩)
  rw [prod_insert fresh] at q
  have pp : (0:ℚ)< p := by exact_mod_cast (s.r.prime p hp).pos
  have le : (p:ℚ)≤↑(cut-1) := by exact_mod_cast (show p≤ cut-1 by omega)
  have cp : (0:ℚ)<↑(cut-1) := pp.trans_le le
  have anti : A (cut-1) ≤ A p := by
    unfold A
    linarith [one_div_le_one_div_of_le pp le]
  have m0 : 0≤∏q∈yes.toFinset,A q := prod_nonneg fun _ _ => by unfold A; positivity
  exact (not_le_of_gt q) (overweight.trans (mul_le_mul_of_nonneg_right anti m0))

set_option maxRecDepth 16000 in
private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0< U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

set_option maxRecDepth 16000 in
private theorem range_of_ratio {P : Finset ℕ} {U V : ℕ} {lo hi g : ℚ}
    (r : Rules P) (odd : 2∉P)
    (bound : 4294967296≤ U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p))
    (scale : (V:ℚ)/(U:ℚ)=g) (sl : lo*(4294967297/4294967296)≤ g) (sh : g≤ hi) :
    MassWindow P lo hi := by
  have up : 0< U := by omega
  have uc : (4294967296:ℚ)≤ U := by exact_mod_cast bound
  have mult := (ratio r.prime up eq).trans scale
  have posU : 0<(U:ℚ) := by positivity
  have facL : 1<((U:ℚ)+1)/(U:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((U:ℚ)+1)/(U:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  refine ⟨r,odd,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  · intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

set_option maxRecDepth 16000 in
theorem scales {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j ∧
    (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  constructor
  · rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  · rw [←s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp

set_option maxRecDepth 16000 in
private theorem shrink {P Q : Finset ℕ} {U i j : ℕ} (r : Rules P) (sub : Q⊆P)
    (prime : ∀p∈Q,p.Prime) (eq : U*(∏p∈Q,(p+1))=2^i*257^j*(∏p∈Q,p)) : Rules Q where
  prime := prime
  outside := fun d => r.outside (sub d)
  child := fun {_p _c} hp => child prime eq hp
  same := fun {_p _q _c} hp hq => r.same (sub hp) (sub hq)
  square := fun {_p _c} hp => r.square (sub hp)
  three := fun {_p} hp => r.three (sub hp)
  light := fun S hS => r.light S (fun _ h => sub (hS h))

set_option maxRecDepth 16000 in
theorem on_x {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (ha : 32≤ a)
    (sl : lo*(4294967297/4294967296)≤ weight j) (sh : weight j≤ hi) : MassWindow X lo hi :=
  range_of_ratio (shrink r subset_union_left s.xp s.left)
    (fun hp => odd (mem_union_left _ hp)) (Nat.pow_le_pow_right (by decide : 0<2) ha)
    s.left (scales s).1 sl sh

set_option maxRecDepth 16000 in
theorem on_y {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (he : 32≤ e)
    (sl : lo*(4294967297/4294967296)≤2/weight j) (sh : 2/weight j≤ hi) : MassWindow Y lo hi :=
  range_of_ratio (shrink r subset_union_right s.yp s.right)
    (fun hp => odd (mem_union_right _ hp)) ((by decide : 4294967296≤(257:ℕ)^32).trans
      (Nat.pow_le_pow_right (by decide) he)) s.right (scales s).2 sl sh
end OMA.Weight257QuotaForest

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow320

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (57440661055771/50000000000000) (114881322138291/100000000000000) 24401 [7,223,1783,8191] [3,5,19,31,607,991,4111,7927]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11486317621/10000000000)),
  (223,(5025263959/5000000000)),
  (1783,(10005659489/10000000000)),
  (8191,(10001285119/10000000000)),
  (131071,(1000008571/1000000000)),
  (228223,(2000010187/2000000000)),
  (262111,(10000064259/10000000000)),
  (263167,(1000004503/1000000000)),
  (524221,(10000026107/10000000000)),
  (524287,(5000017821/5000000000)),
  (528391,(10000025957/10000000000)),
  (1048573,(1250002071/1250000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,223,1783,8191,16381}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({7,223,1783,8191,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→7≤ d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→223≤ d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→1783≤ d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*221 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=394042) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 1783)).trans (by decide +kernel)
  · have small := sparse_window (lim:=221) h [2,257,1783,8191] [(1,4),(2,10),(4,6),(8,34),(16,6),(32,10),(64,6),(128,0)] [228223] hp edge least
      (by omega : p+1<1783*221) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→8191≤ d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*38 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=311257) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 8191)).trans (by decide +kernel)
  · have small := sparse_window (lim:=38) h [2,257,8191] [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111] hp edge least
      (by omega : p+1<8191*38) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→131071≤ d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*17 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2228206) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=17) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6)] [] hp edge least
      (by omega : p+1<131071*17) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→228223≤ d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2966898) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 228223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=13) h [2,257] [(1,4),(2,10),(4,6),(8,34)] [] hp edge least
      (by omega : p+1<228223*13) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→262111≤ d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=786332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 262111)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [524221] hp edge least
      (by omega : p+1<262111*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→263167≤ d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2894836) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,214),(4,6),(8,10)] [] hp edge least
      (by omega : p+1<263167*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→524221≤ d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145325) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 524221)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,34),(4,6)] [] hp edge least
      (by omega : p+1<524221*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→524287≤ d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→528391≤ d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3170345) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<528391*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→1048573≤ d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145718) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,10)] [] hp edge least
      (by omega : p+1<1048573*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,1783,8191,131071,228223,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow320

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow364

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (51667747912697/50000000000000) (20667099169891/20000000000000) 18699 [31,991] [3,5,7,19,223,1783,4111,8191]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(31,(2583255197/2500000000)),
  (991,(312816059/312500000)),
  (131071,(10000096799/10000000000)),
  (263167,(10000056119/10000000000)),
  (528391,(5000018523/5000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  intro hp
  have cap := h.strict ({31,991,7927}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 31 (by decide))
    · exact (h.has 991 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7 {P} (h : H P) : 7∉P := by
  exact h.lacks 7 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({31,991,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 31 (by decide))
    · exact (h.has 991 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→31≤ d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→991≤ d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*876 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=868115) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 991)).trans (by decide +kernel)
  · have small := sparse_window (lim:=876) h [2,257,991] [(1,4),(2,14),(4,6),(8,0),(16,6),(32,38),(64,6),(128,14),(256,6),(257,4),(512,134),(514,6)] [7927] hp edge least
      (by omega : p+1<991*876) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→131071≤ d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048567) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=8) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<131071*8) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→263167≤ d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1315834) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=5) h [2,257] [(1,4),(2,214),(4,6)] [] hp edge least
      (by omega : p+1<263167*5) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→528391≤ d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1585172) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<528391*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({31,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[31,991,131071,263167,528391] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl
      · exact step31 h hp edge least
      · exact step991 h hp edge least
      · exact step131071 h hp edge least
      · exact step263167 h hp edge least
      · exact step528391 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow364

end

section

open scoped BigOperators
namespace OMA.Weight257.SmallExclusions991

def blocks : Finset (ℕ×ℕ) := {(0,1),(5,19),(11,1783),(10,991),
  (16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}

def fixed : Finset ℕ := {3,5,7,19,31,223,991,1783}

def picked (w : ℕ×ℕ) : Finset ℕ :=
  (if 19∣ w.2 then {3,5,19} else ∅) ∪
  (if 1783∣ w.2 then {7,223,1783} else ∅) ∪
  (if 991∣ w.2 then {31,991} else ∅)

private theorem partition_data :
    ∀w∈blocks, picked w⊆fixed ∧ 0< w.2 ∧ 0<33572107/w.2 ∧
    (∏p∈picked w,(p+1))*w.2=2^w.1*(∏p∈picked w,p) ∧
    (∏p∈fixed\picked w,(p+1))*(33572107/w.2)=2^(26-w.1)*(∏p∈fixed\picked w,p) := by
  decide +kernel

private theorem attach {s c h t : ℕ} {U B : Finset ℕ} (cp : 0< c) (dis : Disjoint U B)
    (balance : s*2^h*(∏p∈U,(p+1))=t*c*(∏p∈U,p))
    (block : (∏p∈B,(p+1))*c=2^h*(∏p∈B,p)) :
    s*(∏p∈U∪B,(p+1))=t*(∏p∈U∪B,p) := by
  rw [Finset.prod_union dis,Finset.prod_union dis]
  apply Nat.eq_of_mul_eq_mul_left cp
  calc
    _ = s*(∏p∈U,(p+1))*((∏p∈B,(p+1))*c) := by ring
    _ = s*(∏p∈U,(p+1))*(2^h*(∏p∈B,p)) := by rw [block]
    _ = (s*2^h*(∏p∈U,(p+1)))*(∏p∈B,p) := by ring
    _ = (t*c*(∏p∈U,p))*(∏p∈B,p) := by rw [balance]
    _ = _ := by ring

/- The eight possible allocations put complete prime chains on the two sides. -/
theorem restore_exact {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (wm : w∈blocks) (uv : Disjoint U V) (off991 : 991∉U∪V) (off1783 : 1783∉U∪V)
    (pr : ∀p∈U∪V,607≤ p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    ∃ X Y : Finset ℕ, X=U∪picked w ∧ Y=V∪(fixed\picked w) ∧ Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*(∏p∈X,p) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(∏p∈Y,p) := by
  obtain ⟨sub,wp,dp,bc,cc⟩ := partition_data w wm
  let B := picked w
  let C := fixed\B
  have cert : ∀p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 ∧ (p<607 ∨ p=991 ∨ p=1783) := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have away (p : ℕ) (mp : p∈U∪V) (mf : p∈fixed) : False := by
    have m := (pr p mp).1
    rcases (cert p mf).2.2.2 with small|rfl|rfl
    · omega
    · exact off991 mp
    · exact off1783 mp
  have csub (p : ℕ) (mc : p∈C) : p∈fixed := (Finset.mem_sdiff.mp mc).1
  have dub : Disjoint U B := Finset.disjoint_left.mpr (fun p pu pb =>
    away p (Finset.mem_union_left V pu) (sub pb))
  have dvc : Disjoint V C := Finset.disjoint_left.mpr (fun p pv pc =>
    away p (Finset.mem_union_right U pv) (csub p pc))
  have dxy : Disjoint (U∪B) (V∪C) := by
    apply Finset.disjoint_left.mpr
    intro p px py
    rcases Finset.mem_union.mp px with pu|pb <;> rcases Finset.mem_union.mp py with pv|pc
    · exact Finset.disjoint_left.mp uv pu pv
    · exact away p (Finset.mem_union_left V pu) (csub p pc)
    · exact away p (Finset.mem_union_right U pv) (sub pb)
    · exact (Finset.mem_sdiff.mp pc).2 pb
  have pfix (p : ℕ) (mp : p∈fixed) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨a,b,c,_⟩ := cert p mp
    exact ⟨a,b,c⟩
  have pbig (p : ℕ) (mp : p∈U∪V) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨b,a⟩ := pr p mp
    exact ⟨a,by omega,by omega⟩
  refine ⟨U∪B,V∪C,rfl,rfl,dxy,?_,?_,?_,attach wp dub binary bc,attach dp dvc odd cc⟩
  · by_cases mp : 5∈B
    · exact Or.inl (Finset.mem_union_right U mp)
    · exact Or.inr (Finset.mem_union_right V (Finset.mem_sdiff.mpr ⟨by decide,mp⟩))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_left V m))
      (fun m => pfix p (sub m))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_right U m))
      (fun m => pfix p (csub p m))

end OMA.Weight257.SmallExclusions991

end

section

namespace OMA.Weight257.SmallExclusions991
open Finset OMA.Weight257Strong OMA.Weight257SmallCases OMA.Weight257Bands OMA.Weight257QuotaForest

set_option maxRecDepth 16000 in
theorem exclude320 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 320 i' j' X Y)
    (full : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257) (he : 32≤ e)
    (n607 : 607∉X∪Y)
    (p4111 : 4111∈X∪Y) (choice : 7927∈X∪Y ∨ 8191∈X∪Y)
    (xs : ({3,5,19,31,991}:Finset ℕ)⊆X) (ys : ({7,223,1783}:Finset ℕ)⊆Y) : False := by
  have pr (p : ℕ) (hp : p∈X∪Y) := And.intro (full p hp).1 (full p hp).2.1
  have outside : 257∉X∪Y := fun h => (full 257 h).2.2 rfl
  have rules := buildRules pr outside (s.supp (by decide) : 5∈X∪Y) (union_balance s)
  have x3 : 3∈X := xs (by decide)
  have x5 : 5∈X := xs (by decide)
  have x19 : 19∈X := xs (by decide)
  have x31 : 31∈X := xs (by decide)
  have x991 : 991∈X := xs (by decide)
  have y7 : 7∈Y := ys (by decide)
  have y223 : 223∈Y := ys (by decide)
  have y1783 : 1783∈Y := ys (by decide)
  have n4111y : 4111∉Y := by
    intro y4111
    have sub : ({7,223,1783,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have x4111 := (mem_union.mp p4111).resolve_right n4111y
  have n7927 : 7927∉X∪Y := by
    intro u
    have x7927 := (same_side s u (c:=991) (by decide) (by decide) (by decide) (by decide)).mpr x991
    have sub : ({3,5,19,31,991,4111,7927}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have p8191 := choice.resolve_left n7927
  have n8191x : 8191∉X := by
    intro x8191
    have sub : ({3,5,19,31,991,4111,8191}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have y8191 := (mem_union.mp p8191).resolve_left n8191x
  have n3y := xdis s.dis x3
  have n5y := xdis s.dis x5
  have n19y := xdis s.dis x19
  have n31y := xdis s.dis x31
  have n991y := xdis s.dis x991
  have n607y : 607∉Y := fun y => n607 (mem_union_right _ y)
  have n7927y : 7927∉Y := fun y => n7927 (mem_union_right _ y)
  have window : MassWindow Y (57440661055771/50000000000000) (114881322138291/100000000000000) :=
    on_y s rules (fun hp => (pr 2 hp).2 rfl) he (by decide +kernel) (by decide +kernel)
  apply OMA.Weight257QuotaRow320.reject
  apply pack window 24401 [7,223,1783,8191] [3,5,19,31,607,991,4111,7927]
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · decide +kernel

set_option maxRecDepth 16000 in
theorem exclude364 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 364 i' j' X Y)
    (full : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257) (ha : 32≤ a)
    (choice : 7927∈X∪Y ∨ 8191∈X∪Y)
    (xs : ({31,991}:Finset ℕ)⊆X) (ys : ({3,5,7,19,223,1783}:Finset ℕ)⊆Y) : False := by
  have pr (p : ℕ) (hp : p∈X∪Y) := And.intro (full p hp).1 (full p hp).2.1
  have outside : 257∉X∪Y := fun h => (full 257 h).2.2 rfl
  have rules := buildRules pr outside (s.supp (by decide) : 5∈X∪Y) (union_balance s)
  have x31 : 31∈X := xs (by decide)
  have x991 : 991∈X := xs (by decide)
  have y3 : 3∈Y := ys (by decide)
  have y5 : 5∈Y := ys (by decide)
  have y7 : 7∈Y := ys (by decide)
  have y19 : 19∈Y := ys (by decide)
  have y223 : 223∈Y := ys (by decide)
  have y1783 : 1783∈Y := ys (by decide)
  have n4111x : 4111∉X := by
    intro x4111
    have sub : ({31,991,4111}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have n7927 : 7927∉X∪Y := by
    intro u
    have x7927 := (same_side s u (c:=991) (by decide) (by decide) (by decide) (by decide)).mpr x991
    have sub : ({31,991,7927}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have p8191 := choice.resolve_left n7927
  have n8191x : 8191∉X := by
    intro x8191
    have sub : ({31,991,8191}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have y8191 := (mem_union.mp p8191).resolve_left n8191x
  have n3x := ydis s.dis y3
  have n5x := ydis s.dis y5
  have n7x := ydis s.dis y7
  have n19x := ydis s.dis y19
  have n223x := ydis s.dis y223
  have n1783x := ydis s.dis y1783
  have window : MassWindow X (51667747912697/50000000000000) (20667099169891/20000000000000) :=
    on_x s rules (fun hp => (pr 2 hp).2 rfl) ha (by decide +kernel) (by decide +kernel)
  apply OMA.Weight257QuotaRow364.reject
  apply pack window 18699 [31,991] [3,5,7,19,223,1783,4111,8191]
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · decide +kernel

end OMA.Weight257.SmallExclusions991

end

section

namespace OMA.Weight257.SmallExclusions991
open Finset OMA.Weight257SmallCases

/- The 320 and 364 allocations both overfill one of the two finite prime forests. -/
theorem no_fixed_320_364 {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j:ℕ).log2 ≤ a) (je : j ≤ e) (wm : w∈blocks)
    (uv : Disjoint U V) (off607 : 607∉U∪V) (off991 : 991∉U∪V) (off1783 : 1783∉U∪V)
    (p4111 : 4111∈U∪V) (secondary : 7927∈U∪V ∨ 8191∈U∪V)
    (pr : ∀p∈U∪V,607 ≤ p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) :
    (j,w)≠(320,15,19*991) ∧ (j,w)≠(364,10,991) := by
  obtain ⟨X,Y,xm,ym,dis,_,xp,yp,xb,yb⟩ := restore_exact wm uv off991 off1783 pr binary odd
  have full (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 := (mem_union.mp h).elim (xp p) (yp p)
  have small : OMA.Weight257Bands.fixed⊆fixed := by decide
  have supp : OMA.Weight257Bands.fixed⊆X∪Y := by
    intro p hp
    by_cases h : p∈picked w
    · exact mem_union_left _ (xm ▸ mem_union_right U h)
    · exact mem_union_right _ (ym ▸ mem_union_right V (mem_sdiff.mpr ⟨small hp,h⟩))
  have conn : U∪V⊆X∪Y := by
    intro p hp
    rcases mem_union.mp hp with u|v
    · exact mem_union_left _ (xm ▸ mem_union_left _ u)
    · exact mem_union_right _ (ym ▸ mem_union_left _ v)
  have n607 : 607∉X∪Y := by
    have pick : picked w⊆fixed := by
      simp only [blocks,mem_insert,mem_singleton] at wm
      rcases wm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    intro h
    rw [xm,ym] at h
    rcases mem_union.mp h with x|y
    · rcases mem_union.mp x with u|b
      · exact off607 (mem_union_left _ u)
      · exact (by decide : 607∉fixed) (pick b)
    · rcases mem_union.mp y with v|c
      · exact off607 (mem_union_right _ v)
      · exact (by decide : 607∉fixed) (mem_sdiff.mp c).1
  have s : Sources a e (a-(257^j:ℕ).log2) j ((257^j:ℕ).log2+1) (e-j) X Y :=
    ⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,dis,supp,xb,yb,by omega,by omega⟩
  have main := conn p4111
  have either := secondary.imp (fun h => conn h) (fun h => conn h)
  constructor
  · intro bad
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj bad
    apply exclude320 s full (by omega) n607 main either
    · rw [xm]
      exact (show ({3,5,19,31,991}:Finset ℕ)⊆picked (15,19*991) by decide).trans subset_union_right
    · rw [ym]
      exact (show ({7,223,1783}:Finset ℕ)⊆fixed\picked (15,19*991) by decide).trans subset_union_right
  · intro bad
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj bad
    have lg : (257^364:ℕ).log2=2914 := by decide +kernel
    apply exclude364 s full (by omega) either
    · rw [xm]
      exact (show ({31,991}:Finset ℕ)⊆picked (10,991) by decide).trans subset_union_right
    · rw [ym]
      exact (show ({3,5,7,19,223,1783}:Finset ℕ)⊆fixed\picked (10,991) by decide).trans subset_union_right

end OMA.Weight257.SmallExclusions991

end

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 12000 in
def mass (S : Finset ℕ) : ℚ := ∏p∈S,A p

set_option maxRecDepth 12000 in
structure Known (X S O : Finset ℕ) : Prop where
  sub : S⊆X
  openChild : ∀ {p c : ℕ},p∈X\S → c∈S → c∣ p+1 → c∈O

set_option maxRecDepth 12000 in
structure Model (X : Finset ℕ) (lo hi : ℚ) : Prop where
  rules : Rules X
  odd : ∀p∈X,p≠2
  low : lo ≤ mass X
  high : ∀S⊆X,mass S< hi

set_option maxRecDepth 12000 in
theorem extend {X S O : Finset ℕ} {p : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (h : Known X S O) (hp : p∈X\S) :
    Known X (insert p S) (insert p (O.filter fun d => ¬d∣ p+1)) := by
  refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,h.sub⟩,?_⟩
  intro q c hq hc edge
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  rcases mem_insert.mp hc with rfl | old
  · exact mem_insert_self _ _
  · have qnp : q≠p := fun eq => out (eq ▸ mem_insert_self _ _)
    have qns : q∉S := fun qs => out (mem_insert_of_mem qs)
    have cx := h.sub old
    refine mem_insert_of_mem (mem_filter.mpr ⟨h.openChild (mem_sdiff.mpr ⟨qx,qns⟩) old edge,?_⟩)
    exact fun opposite => qnp (pr.same qx (mem_sdiff.mp hp).1 (pr.prime c cx) (odd c cx)
      (fun e => pr.outside (e ▸ cx)) edge opposite)

set_option maxRecDepth 12000 in
theorem uniform_cap {X S O : Finset ℕ} {M L : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (known : Known X S O) (cut : M≤257^(L+1)) (room : 4*L+7< M)
    (large : ∀p∈X\S,M≤ p) :
    mass X ≤ mass S * ((M:ℚ)/((M:ℚ)-4*(L:ℚ)-7)) * (B M)^O.card := by
  classical
  let R := X\S
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have xmem {p : ℕ} (h : p∈R) : p∈X := (mem_sdiff.mp h).1
  have neu {p : ℕ} (h : g p∈R) : g p≠1 := by
    intro eq
    have hpr := pr.prime _ (xmem h)
    exact Nat.not_prime_one (eq ▸ hpr)
  have gpX {p : ℕ} (h : p∈R) (ne : g p≠1) : g p∈X := by
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 ne
    exact pr.child (xmem h) prime n2 (by simpa only [Finset.mem_singleton] using nz) (hg p).1
  have path := path_bound g B R.card R rfl (fun p hp => (pr.prime p (xmem hp)).pos)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      have := two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1
      have := prime.two_le
      omega)
    (fun p hp q hq gp eq => by
      obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (neu gp)
      exact pr.same (xmem hp) (xmem hq) prime n2 (by simpa only [mem_singleton] using nz)
        (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (pr.prime p (xmem hp)).two_le)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      exact B_step prime.two_le (two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1))
  let T := R.filter fun p => g p∉R
  let U := T.filter fun p => g p=1
  let V := T.filter fun p => ¬g p=1
  have ur {p : ℕ} (hp : p∈U) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vr {p : ℕ} (hp : p∈V) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vp {p : ℕ} (hp : p∈V) : g p∈O := by
    have notR : g p∉R := (mem_filter.mp (mem_filter.mp hp).1).2
    have gx := gpX (vr hp) (mem_filter.mp hp).2
    have gs : g p∈S := by
      by_contra n
      exact notR (mem_sdiff.mpr ⟨gx,n⟩)
    exact known.openChild (vr hp) gs (hg p).1
  have card : V.card ≤ O.card := card_le_card_of_injOn g (fun _ hp => vp hp) (by
    intro p hp q hq eq
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (mem_filter.mp hp).2
    exact pr.same (xmem (vr hp)) (xmem (vr hq)) prime n2 (by simpa only [mem_singleton] using nz)
      (hg p).1 (eq ▸ (hg q).1))
  have small := OMA.Weight257Roots.combined_threshold U (by omega : 0< M) cut room
    (fun p hp => (pr.prime p (xmem (ur hp))).two_le)
    (fun p hp => by have := large p (ur hp);omega)
    (fun p hp => by
      by_cases pure : ∃k,p+1=2^k
      · exact Or.inl pure
      · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
          (pr.prime p (xmem (ur hp))) (odd p (xmem (ur hp))) ((hg p).2.1 (mem_filter.mp hp).2) pure))
  have Bpos {p : ℕ} (hp : 2≤ p) : 1≤ B p := by
    exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))).trans (one_add_le_B hp)
  have rest : (∏p∈V,B p) ≤ (B M)^O.card := calc
    _ ≤ ∏_p∈V,B M := prod_le_prod
      (fun p hp => (zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
      (fun p hp => B_anti (by omega) (large p (vr hp)))
    _ = (B M)^V.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (Bpos (by omega)) card
  have split : (∏p∈U,B p)*(∏p∈V,B p) = ∏p∈T,B p := prod_filter_mul_prod_filter_not T _ _
  have base : mass R * mass S = mass X := prod_sdiff known.sub
  rw [←base, mul_comm (mass R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _ => by unfold A; positivity))
  apply path.trans
  rw [←split]
  have qroom : (4:ℚ)*L+7< M := by exact_mod_cast room
  have mpos : (0:ℚ) < (M:ℚ)-4*(L:ℚ)-7 := by linarith
  exact mul_le_mul small rest (prod_nonneg (fun p hp => zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
    (div_nonneg (Nat.cast_nonneg _) mpos.le)

end OMA.Weight257Window

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 10000 in
theorem first_shape {X S O : Finset ℕ} {p : ℕ} (r : Rules X) (odd : ∀p∈X,p≠2)
    (state : Known X S O) (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) :
    ∃ T⊆O, ∃k l : ℕ, 1≤ k ∧ p+1=2^k*257^l*(∏c∈T,c) := by
  let n := p+1
  let T := (n.primeFactors.erase 2).erase 257
  have npos : n≠0 := by simp [n]
  have tt {c : ℕ} (hc : c∈T) : c.Prime ∧ c∣ n ∧ c≠2 ∧ c≠257 := by
    obtain ⟨nz,hc⟩ := mem_erase.mp hc
    obtain ⟨nt,hf⟩ := mem_erase.mp hc
    exact ⟨(Nat.mem_primeFactors.mp hf).1,(Nat.mem_primeFactors.mp hf).2.1,nt,nz⟩
  have cover : T⊆O := by
    intro c hc
    obtain ⟨pc,edge,n2,nz⟩ := tt hc
    have cx := r.child (mem_sdiff.mp hp).1 pc n2 nz edge
    have bound := two_mul_le pc n2 (r.prime p (mem_sdiff.mp hp).1) (odd p (mem_sdiff.mp hp).1) edge
    have cs : c∈S := by
      by_contra outside
      have h := first c (mem_sdiff.mpr ⟨cx,outside⟩)
      have := pc.two_le
      omega
    exact state.openChild hp cs edge
  have power {c : ℕ} (hc : c∈T) : n.factorization c=1 := by
    obtain ⟨prime,ed,n2,nz⟩ := tt hc
    have pos := prime.factorization_pos_of_dvd npos ed
    have no := r.square (mem_sdiff.mp hp).1 prime n2 nz
    have small : ¬2≤ n.factorization c := fun le => no (by
      simpa only [pow_two] using (prime.pow_dvd_iff_le_factorization npos).mpr le)
    omega
  let J := insert 2 (insert 257 T)
  have included : n.primeFactors⊆J := by
    intro q hq
    by_cases q2 : q=2
    · simp [J,q2]
    by_cases qz : q=257
    · simp [J,qz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨qz,mem_erase.mpr ⟨q2,hq⟩⟩))
  have full := prod_subset (f:=fun c : ℕ => c^(n.factorization c)) included (by
    intro c _ missed
    have z : n.factorization c=0 := by
      by_contra h
      apply missed
      exact (by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h)
    simp [z])
  have a2 : 2∉insert 257 T := by simp [T]
  have az : 257∉T := by simp [T]
  have reduced : (∏c∈T,c^(n.factorization c))=∏c∈T,c := prod_congr rfl (fun c hc => by rw [power hc,pow_one])
  have dv : 2∣ n := by
    rcases (r.prime p (mem_sdiff.mp hp).1).eq_two_or_odd with p2|podd
    · exact (odd p (mem_sdiff.mp hp).1 p2).elim
    · dsimp [n]; omega
  refine ⟨T,cover,n.factorization 2,n.factorization 257,Nat.prime_two.factorization_pos_of_dvd npos dv,?_⟩
  change n=_
  calc
    n = ∏c∈n.primeFactors,c^(n.factorization c) := Nat.prod_primeFactors_pow_factorization npos
    _ = ∏c∈J,c^(n.factorization c) := full
    _ = _ := by dsimp only [J]; rw [prod_insert a2,prod_insert az,reduced,mul_assoc]

/- Subset products up to the supplied bound, pruned before multiplication. -/
set_option maxRecDepth 10000 in
def products : List ℕ → ℕ → List ℕ
 | [],_ => [1]
 | c::cs,h => products cs h ++ if c=0 ∨ h< c then [] else (products cs (h/c)).map (c*·)

set_option maxRecDepth 10000 in
theorem products_cover (O : List ℕ) (T : Finset ℕ) (h : ℕ) (sub : T⊆O.toFinset)
    (positive : ∀c∈T,0< c) (bound : (∏c∈T,c)≤ h) : (∏c∈T,c)∈products O h := by
  induction O generalizing T h with
  | nil =>
    have e : T=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [e,products]
  | cons c os ih =>
    by_cases hc : c∈T
    · have co := positive c hc
      have split := mul_prod_erase T (fun z : ℕ => z) hc
      have large : c≤ h := by
        have hp : 0 < ∏z∈T.erase c,z := prod_pos fun q hq => positive q (mem_of_mem_erase hq)
        have ge := Nat.mul_le_mul_left c (show 1≤∏z∈T.erase c,z by omega)
        simpa only [Nat.mul_one] using ge.trans (split.trans_le bound)
      have subset : T.erase c⊆os.toFinset := by
        intro q hq
        have v := sub (mem_of_mem_erase hq)
        rw [List.toFinset_cons] at v
        exact (mem_insert.mp v).resolve_left (ne_of_mem_erase hq)
      have bnd : (∏z∈T.erase c,z)≤ h/c := (Nat.le_div_iff_mul_le co).mpr (by simpa [mul_comm] using split.trans_le bound)
      have child := ih (T.erase c) (h/c) subset (fun q hq => positive q (mem_of_mem_erase hq)) bnd
      apply List.mem_append_right
      rw [if_neg (show ¬(c=0 ∨ h< c) by omega)]
      exact List.mem_map.mpr ⟨_,child,split⟩
    · apply List.mem_append_left
      apply ih _ _ _ positive bound
      intro q hq
      have v := sub hq
      rw [List.toFinset_cons] at v
      exact (mem_insert.mp v).resolve_left (fun eq => hc (eq ▸ hq))

end OMA.Weight257Window

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
def doubles (h : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | fuel+1,n => if n≤ h then n :: doubles h fuel (2*n) else []

set_option maxRecDepth 12000 in
def smooth (h kfuel : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | zfuel+1,n => if 2*n≤ h then doubles h kfuel (2*n) ++ smooth h kfuel zfuel (257*n) else []

set_option maxRecDepth 12000 in
theorem doubles_cover {h n k fuel : ℕ} (steps : k< fuel) (bound : n*2^k≤ h) :
    n*2^k∈doubles h fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ f ih =>
    have base : n≤ h := (Nat.le_mul_of_pos_right n (by positivity : 0<2^k)).trans bound
    rw [doubles,if_pos base]
    cases k with
    | zero => simp
    | succ k =>
      have eq : n*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
theorem smooth_cover {h n l k zfuel kfuel : ℕ} (zs : l< zfuel) (ks : k< kfuel)
    (bound : n*257^l*2^(k+1)≤ h) : n*257^l*2^(k+1)∈smooth h kfuel zfuel n := by
  induction zfuel generalizing n l with
  | zero => omega
  | succ f ih =>
    have e : 2*n*(257^l*2^k)=n*257^l*2^(k+1) := by rw [pow_succ]; ring
    have base : 2*n≤ h := (Nat.le_mul_of_pos_right (2*n) (by positivity : 0<257^l*2^k)).trans (e.trans_le bound)
    rw [smooth,if_pos base]
    cases l with
    | zero =>
      have eq : n*257^0*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_left _ (doubles_cover ks bound)
    | succ l =>
      have eq : n*257^(l+1)*2^(k+1)=(257*n)*257^l*2^(k+1) := by rw [pow_succ 257]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_right _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
def catalog (O : List ℕ) (m h : ℕ) : List ℕ :=
  (products O (h/2)).flatMap fun d => ((smooth h 48 8 d).filter (fun n => m< n)).map (·-1)

set_option maxRecDepth 12000 in
theorem catalog_cover {X S : Finset ℕ} {O : List ℕ} {p m h : ℕ}
    (r : Rules X) (odd : ∀p∈X,p≠2) (state : Known X S O.toFinset)
    (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) (lower : m≤ p) (upper : p< h)
    (pow2 : h<2^48) (_pow257 : h<257^8) : p∈catalog O m h := by
  obtain ⟨T,sub,k,l,kpos,eq⟩ := first_shape r odd state hp first
  obtain ⟨b,rfl⟩ : ∃b,k=b+1 := ⟨k-1,by omega⟩
  let d := ∏c∈T,c
  have dp : 0< d := prod_pos fun c hc => by
    by_contra! no
    have z : c=0 := by omega
    have zero : d=0 := by exact prod_eq_zero hc z
    dsimp only [d] at zero
    rw [zero,mul_zero] at eq
    omega
  have bound : d*257^l*2^(b+1)≤ h := by
    calc d*257^l*2^(b+1) = p+1 := by rw [eq]; dsimp only [d]; ring
         _ ≤ h := upper
  have kp : 0 < 2^b := by positivity
  have lp : 0 < 257^l := by positivity
  have twoD : d*2≤ h := by
    have q := Nat.le_mul_of_pos_right (d*2) (by positivity : 0<257^l*2^b)
    calc _ ≤ (d*2)*(257^l*2^b) := q
         _ = d*257^l*2^(b+1) := by rw [pow_succ]; ring
         _ ≤ h := bound
  have dlo : d≤ h/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr twoD
  have posT (c : ℕ) (hc : c∈T) : 0< c := by
    by_contra! no
    have z : c=0 := by omega
    have nz : d=0 := prod_eq_zero hc z
    omega
  have enough2 : b<48 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) far
    rw [pow_succ] at bound
    have m := Nat.le_mul_of_pos_left (2^b*2) (Nat.mul_pos dp lp)
    omega
  have enough257 : l<8 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<257) far
    have m := Nat.le_mul_of_pos_left (257^l) dp
    have m' := Nat.le_mul_of_pos_right (d*257^l) (by positivity : 0<2^(b+1))
    omega
  have form : d*257^l*2^(b+1)=p+1 := by rw [eq]; dsimp only [d]; ring
  apply List.mem_flatMap.mpr
  refine ⟨d,products_cover O T (h/2) sub posT dlo,?_⟩
  apply List.mem_map.mpr
  refine ⟨p+1,List.mem_filter.mpr ⟨?_,by simpa using lower⟩,by omega⟩
  exact form ▸ smooth_cover enough257 enough2 bound

set_option maxRecDepth 12000 in
def Valid (opts : List ℕ) (q w : ℕ) : Prop := q∈opts ∨ q≤1 ∨
  (q≠5 ∧ 3∣ q+1) ∨ (1< w ∧ w< q ∧ w∣ q)
set_option maxRecDepth 12000 in
instance (opts q w) : Decidable (Valid opts q w) := by unfold Valid; infer_instance

set_option maxRecDepth 12000 in
def rows (opts : List ℕ) : List ℕ → List ℕ → Bool
 | [],_ => true
 | _::_,[] => false
 | q::qs,w::ws => decide (Valid opts q w) && rows opts qs ws

set_option maxRecDepth 12000 in
theorem allowed {X : Finset ℕ} (r : Rules X) {p : ℕ} {qs opts ws : List ℕ}
    (hp : p∈X) (member : p∈qs) (table : rows opts qs ws=true) : p∈opts := by
  induction qs generalizing ws with
  | nil => simp at member
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at table
    | cons w ws =>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at table
      rcases List.mem_cons.mp member with rfl|later
      · rcases table.1 with good|low|⟨n5,dv⟩|⟨one,lt,dv⟩
        · exact good
        · have := (r.prime p hp).two_le; omega
        · exact (n5 (r.three hp dv)).elim
        · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with eq|eq <;> omega
      · exact ih later table.2

end OMA.Weight257Window

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
inductive Tree where
  | step (m h l : ℕ) (witnesses : List ℕ) (children : List (ℕ×Tree))

set_option maxRecDepth 12000 in
def Bounds (lo hi : ℚ) (S O : List ℕ) (f m h l : ℕ) : Prop :=
  (m ≤ f ∨ (1 < m ∧ hi ≤ A (m-1)*mass S.toFinset)) ∧ h ≤ 257^(l+1) ∧ 4*l+7 < h ∧
  h < 2^48 ∧ h < 257^8 ∧ mass S.toFinset*((h:ℚ)/((h:ℚ)-4*(l:ℚ)-7))*(B h)^O.toFinset.card < lo
set_option maxRecDepth 12000 in
instance (lo hi S O f m h l) : Decidable (Bounds lo hi S O f m h l) := by unfold Bounds;infer_instance

set_option maxRecDepth 12000 in
def validate (lo hi : ℚ) : ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
 | 0,_,_,_,_ => false
 | fuel+1,S,O,f,.step m h l ws next =>
   decide (Bounds lo hi S O f m h l) &&
     (decide (h ≤ m) || rows (next.map Prod.fst) (catalog O m h) ws) &&
     next.all (fun z => validate lo hi fuel (z.1::S) (z.1::O.filter (fun q => ¬q ∣ z.1+1)) (z.1+1) z.2)

set_option maxRecDepth 12000 in
private theorem min_lower {X S : Finset ℕ} {m p : ℕ} {hi : ℚ}
    (upper : ∀A⊆X,mass A < hi) (sub : S⊆X) (pr : ∀q∈X,q.Prime) (hp : p∈X\S)
    (pos : 1 < m) (cal : hi ≤ A (m-1)*mass S) : m ≤ p := by
  obtain ⟨px,ns⟩ := mem_sdiff.mp hp
  by_contra! smaller
  have ppos : (0:ℚ) < p := by exact_mod_cast (pr p px).pos
  have mpos : (0:ℚ) < (m-1:ℕ) := by exact_mod_cast (show 0 < m-1 by omega)
  have ord : (p:ℚ) ≤ (m-1:ℕ) := by exact_mod_cast (show p ≤ m-1 by omega)
  have anti : A (m-1) ≤ A p := by
    have v : (1:ℚ)/(m-1:ℕ) ≤ 1/(p:ℚ) := (div_le_div_iff₀ mpos ppos).mpr (by simpa using ord)
    unfold A
    linarith
  have posS : 0 ≤ mass S := prod_nonneg fun p _ => by unfold A; positivity
  have ru := upper (insert p S) (insert_subset_iff.mpr ⟨px,sub⟩)
  have eq : mass (insert p S)=A p*mass S := prod_insert ns
  rw [eq] at ru
  exact (not_le_of_gt ru) (cal.trans (mul_le_mul_of_nonneg_right anti posS))

set_option maxRecDepth 12000 in
theorem sound {X : Finset ℕ} {lo hi : ℚ} (model : Model X lo hi) (fuel : ℕ)
    (S O : List ℕ) (f : ℕ) (t : Tree) (state : Known X S.toFinset O.toFinset)
    (after : ∀q∈X\S.toFinset,f ≤ q) (checked : validate lo hi fuel S O f t=true) : False := by
  induction fuel generalizing S O f t with
  | zero => simp [validate] at checked
  | succ n ih =>
    obtain ⟨m,h,l,ws,children⟩ := t
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨numeric,census⟩,verified⟩ := checked
    obtain ⟨mBound,cut,room,p2,p257,limit⟩ := numeric
    have existsNext : ∃q∈X\S.toFinset,q < h := by
      by_contra! large
      exact (not_lt_of_ge model.low) ((uniform_cap model.rules model.odd state cut room large).trans_lt limit)
    obtain ⟨q,qr,qh⟩ := existsNext
    let R := X\S.toFinset
    let p := R.min' ⟨q,qr⟩
    have pr : p∈R := R.min'_mem _
    have first (y : ℕ) (hy : y∈R) : p ≤ y := R.min'_le _ hy
    have ph : p < h := (first q qr).trans_lt qh
    have pm : m ≤ p := mBound.elim (fun mf => mf.trans (after p pr))
      (fun weight => min_lower model.high state.sub model.rules.prime pr weight.1 weight.2)
    have ch : h ≤ m ∨ rows (children.map Prod.fst) (catalog O m h) ws=true := by simpa using census
    have pass := ch.resolve_left (by omega)
    have member := allowed model.rules (mem_sdiff.mp pr).1
      (catalog_cover model.rules model.odd state pr first pm ph p2 p257) pass
    obtain ⟨⟨v,child⟩,hr,eq⟩ := List.mem_map.mp member
    dsimp only at eq
    subst v
    have level := List.all_eq_true.mp verified (p,child) hr
    have nextState := extend model.rules model.odd state pr
    have sets : (p::O.filter (fun z => ¬z ∣ p+1)).toFinset = insert p (O.toFinset.filter fun z => ¬z ∣ p+1) := by
      ext x
      simp
    apply ih (p::S) (p::O.filter (fun z => ¬z ∣ p+1)) (p+1) child _ _ level
    · simpa only [sets,List.toFinset_cons] using nextState
    · intro y hy
      rw [List.toFinset_cons] at hy
      obtain ⟨x,ns⟩ := mem_sdiff.mp hy
      have np : y≠p := fun eq => ns (eq ▸ mem_insert_self _ _)
      have yR : y∈R := mem_sdiff.mpr ⟨x,fun ys => ns (mem_insert_of_mem ys)⟩
      have le := first y yR
      omega

end OMA.Weight257Window

end

section

/- # Separation of the admissible allocations in the fixed 991 residual equations -/

open scoped BigOperators

namespace OMA.Weight257.Allocations991

def blocks : Finset (ℕ×ℕ) := {(0,1),(5,19),(11,1783),(10,991),
  (16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}

def anchor (w : ℕ×ℕ) : ℚ := (2 : ℚ)^w.1 / w.2

def width : ℚ := 33572107 / 33554432

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j : ℕ).log2

def Fits (j : ℕ) (w : ℕ×ℕ) : Prop :=
  w∈blocks ∧ anchor w < phase j ∧ phase j < width * anchor w

private theorem numerator_lt {b c t : ℕ} {X : Finset ℕ} (hc : 0<c)
    (pos : ∀p∈X,0<p) (h : (b+1)*c*(∏p∈X,(p+1))=t*(∏p∈X,p)) : b*c<t := by
  have hp : 0<∏p∈X,p := Finset.prod_pos pos
  have hle : (∏p∈X,p)≤∏p∈X,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have strict : b*c*(∏p∈X,p)<t*(∏p∈X,p) := calc
    _ < (b+1)*c*(∏p∈X,p) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hc) hp
    _ ≤ (b+1)*c*(∏p∈X,(p+1)) := Nat.mul_le_mul_left _ hle
    _ = _ := h
  exact Nat.lt_of_mul_lt_mul_right strict

/- The two raw equations put the same phase strictly between the endpoints of a narrow
interval allocated to w. Its common relative width is 33572107/33554432. -/
theorem of_balances {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j : ℕ).log2 ≤ a) (je : j≤e) (wm : w∈blocks)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j : ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j : ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) : Fits j w := by
  let d := (257^j : ℕ).log2
  change d ≤ a at da
  have row : ∀z∈blocks, z.1≤26 ∧ 0<z.2 ∧ z.2∣33572107 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := row w wm
  have hb := numerator_lt (by positivity) up binary
  have hc := numerator_lt (by positivity) vp odd
  have one : 2^d*2^w.1 < 257^j*w.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-d))
    calc
      _ = 2^a*2^w.1 := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel da]
      _ < 2^(a-d)*257^j*w.2 := hb
      _ = _ := by rw [mul_assoc]
  have two : 257^j*2^(26-w.1) < 2^(d+1)*(33572107/w.2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=257^(e-j))
    calc
      _ = 257^e*2^(26-w.1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel je]
      _ < 2^(d+1)*257^(e-j)*(33572107/w.2) := hc
      _ = _ := by ring
  have lo : (2 : ℚ)^d*2^w.1 < 257^j*(w.2:ℚ) := by exact_mod_cast one
  have hi : (257 : ℚ)^j*2^(26-w.1) < 2^(d+1)*((33572107/w.2 : ℕ):ℚ) := by exact_mod_cast two
  have pow26 : (2 : ℚ)^(26-w.1)*2^w.1 = 2^26 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((33572107/w.2 : ℕ):ℚ)*(w.2:ℚ)=33572107 := by exact_mod_cast Nat.div_mul_cancel wd
  have wpos : (0 : ℚ) < w.2 := by exact_mod_cast wp
  have hip : (257:ℚ)^j*(w.2:ℚ)*2^26 < (2:ℚ)^d*2^w.1*(2*33572107) := calc
    _ = ((257:ℚ)^j*2^(26-w.1))*((w.2:ℚ)*2^w.1) := by rw [←pow26]; ring
    _ < ((2:ℚ)^(d+1)*((33572107/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
      mul_lt_mul_of_pos_right hi (by positivity)
    _ = (2:ℚ)^d*2^w.1*(2*(((33572107/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
    _ = _ := by rw [divD]
  refine ⟨wm, ?_, ?_⟩
  · change (2:ℚ)^w.1/w.2 < 257^j/2^d
    exact (div_lt_div_iff₀ wpos (by positivity)).2 (by linarith only [lo])
  · change (257:ℚ)^j/2^d < (33572107/33554432)*((2:ℚ)^w.1/w.2)
    field_simp
    norm_num at hip
    linarith only [hip]

theorem unique_block {j : ℕ} {w v : ℕ×ℕ} (hw : Fits j w) (hv : Fits j v) : w=v := by
  have separate : ∀w∈blocks, ∀v∈blocks, w=v ∨ width*anchor w≤anchor v ∨ width*anchor v≤anchor w := by
    decide +kernel
  rcases separate w hw.1 v hv.1 with eq|le|le
  · exact eq
  · exact ((not_lt_of_ge le) (lt_trans hv.2.1 hw.2.2)).elim
  · exact ((not_lt_of_ge le) (lt_trans hw.2.1 hv.2.2)).elim

end OMA.Weight257.Allocations991

end

section

/- # Dyadic normalization of the index increases -/

namespace OMA.Weight257.Allocations991

def growth (j : ℕ) : ℚ := (257/256 : ℚ)^j

def level (j : ℕ) : ℕ := (257^j : ℕ).log2 - 8*j

theorem growth_mono {j k : ℕ} (le : j≤k) : growth j≤growth k :=
  pow_le_pow_right₀ (by norm_num) le

theorem phase_bounds (j : ℕ) : 1≤phase j ∧ phase j<2 := by
  have lo : (2:ℕ)^(257^j : ℕ).log2 ≤ 257^j := (Nat.le_log2 (by positivity)).mp le_rfl
  have up : (257:ℕ)^j < 2^((257^j : ℕ).log2+1) := Nat.lt_log2_self
  rw [pow_succ] at up
  unfold phase
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast lo
  · apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast up

theorem phase_scale (j : ℕ) : phase j * 2^(level j)=growth j := by
  have bot : 8*j ≤ (257^j : ℕ).log2 := by
    apply (Nat.le_log2 (by positivity)).mpr
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have eq : (257^j : ℕ).log2=8*j+level j := by unfold level; omega
  unfold phase growth
  rw [eq,pow_add,pow_mul,div_pow]
  norm_num
  field_simp

theorem level_of_range {j b : ℕ} (lo : (2:ℚ)^b≤growth j) (up : growth j < (2:ℚ)^(b+1)) :
    level j=b := by
  have bounds := phase_bounds j
  rw [←phase_scale] at lo up
  have lowpart := mul_le_mul_of_nonneg_right bounds.1 (by positivity : (0:ℚ)≤2^(level j))
  have highpart := mul_lt_mul_of_pos_right bounds.2 (by positivity : (0:ℚ)<2^(level j))
  rw [one_mul] at lowpart
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have hp : (2:ℚ)^(level j+1)≤2^b := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    linarith only [lo,highpart,hp]
  · have hp : (2:ℚ)^(b+1)≤2^(level j) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [up,lowpart,hp]

theorem level_small {j : ℕ} (small : j≤1000) : level j≤5 := by
  have limit : growth 1000 < 64 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^6 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

end OMA.Weight257.Allocations991

end

section

/- # Exact dyadic windows through 2000 for the 991 allocation -/

namespace OMA.Weight257.Allocations991

private theorem level2000 {j : ℕ} (small : j≤2000) : level j≤11 := by
  have limit : growth 2000 < 4096 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^12 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

def choices2000 : Finset (ℕ×(ℕ×ℕ)) := {
  (320,15,18829), (364,10,991), (569,11,1783), (845,5,19), (889,0,1), (933,21,1766953), (1209,15,18829), (1253,10,991), (1458,11,1783), (1600,26,33572107), (1778,0,1)}

private def windows : List (ℕ×(ℕ×ℕ)×ℕ) := [
  (0,(0,1),1), (0,(5,19),134), (0,(11,1783),36), (0,(10,991),9),
  (0,(16,33877),170), (0,(15,18829),143), (0,(21,1766953),44), (0,(26,33572107),178),
  (1,(0,1),178), (1,(5,19),312), (1,(11,1783),214), (1,(10,991),187),
  (1,(16,33877),348), (1,(15,18829),320), (1,(21,1766953),222), (1,(26,33572107),356),
  (2,(0,1),356), (2,(5,19),490), (2,(11,1783),392), (2,(10,991),364),
  (2,(16,33877),525), (2,(15,18829),498), (2,(21,1766953),400), (2,(26,33572107),534),
  (3,(0,1),534), (3,(5,19),668), (3,(11,1783),569), (3,(10,991),542),
  (3,(16,33877),703), (3,(15,18829),676), (3,(21,1766953),578), (3,(26,33572107),712),
  (4,(0,1),712), (4,(5,19),845), (4,(11,1783),747), (4,(10,991),720),
  (4,(16,33877),881), (4,(15,18829),854), (4,(21,1766953),756), (4,(26,33572107),889),
  (5,(0,1),889), (5,(5,19),1023), (5,(11,1783),925), (5,(10,991),898),
  (5,(16,33877),1059), (5,(15,18829),1032), (5,(21,1766953),933), (5,(26,33572107),1067),
  (6,(0,1),1067), (6,(5,19),1201), (6,(11,1783),1103), (6,(10,991),1076),
  (6,(16,33877),1237), (6,(15,18829),1209), (6,(21,1766953),1111), (6,(26,33572107),1245),
  (7,(0,1),1245), (7,(5,19),1379), (7,(11,1783),1281), (7,(10,991),1253),
  (7,(16,33877),1414), (7,(15,18829),1387), (7,(21,1766953),1289), (7,(26,33572107),1423),
  (8,(0,1),1423), (8,(5,19),1557), (8,(11,1783),1458), (8,(10,991),1431),
  (8,(16,33877),1592), (8,(15,18829),1565), (8,(21,1766953),1467), (8,(26,33572107),1600),
  (9,(0,1),1601), (9,(5,19),1734), (9,(11,1783),1636), (9,(10,991),1609),
  (9,(16,33877),1770), (9,(15,18829),1743), (9,(21,1766953),1645), (9,(26,33572107),1778),
  (10,(0,1),1778), (10,(5,19),1912), (10,(11,1783),1814), (10,(10,991),1787),
  (10,(16,33877),1948), (10,(15,18829),1921), (10,(21,1766953),1822), (10,(26,33572107),1956),
  (11,(0,1),1956), (11,(5,19),2090), (11,(11,1783),1992), (11,(10,991),1965),
  (11,(16,33877),2125), (11,(15,18829),2098), (11,(21,1766953),2000), (11,(26,33572107),2134)]

private def lowerTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  257^t*w.2≤2^(b+w.1)*256^t

private def upperTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  2^(b+w.1)*33572107*256^t≤257^t*w.2*33554432

private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (lowerTest b w t) := by unfold lowerTest; infer_instance
private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (upperTest b w t) := by unfold upperTest; infer_instance

private theorem cover : ∀ b∈Finset.range 12, ∀w∈blocks,
    ∃ row∈windows, row.1=b ∧ row.2.1=w := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 640000 in
private theorem checked : ∀r∈windows,
    lowerTest r.1 r.2.1 (r.2.2-1) ∧ upperTest r.1 r.2.1 (r.2.2+1) ∧
    (r.2.2<320 ∨ 2000<r.2.2 ∨ (r.2.2,r.2.1)∈choices2000 ∨ upperTest r.1 r.2.1 r.2.2) := by
  decide +kernel

private theorem below {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : lowerTest b w t) :
    growth t≤(2:ℚ)^b * anchor w := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold lowerTest at test
  rw [pow_add] at test
  have h : (257:ℚ)^t*w.2 ≤ 2^b*2^w.1*256^t := by exact_mod_cast test
  unfold growth anchor
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ quad den]
  exact h

private theorem above {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : upperTest b w t) :
    (2:ℚ)^b*(width*anchor w) ≤ growth t := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold upperTest at test
  rw [pow_add] at test
  have h : (2:ℚ)^b*2^w.1*33572107*256^t ≤ 257^t*w.2*33554432 := by exact_mod_cast test
  unfold growth anchor width
  rw [div_pow]
  field_simp
  linarith only [h]

theorem allocations2000 {j : ℕ} {w : ℕ×ℕ} (lower : 320≤j) (upper : j≤2000)
    (hw : Fits j w) : (j,w)∈choices2000 := by
  let b := level j
  have bl : b∈Finset.range 12 := Finset.mem_range.mpr (by have := level2000 upper; omega)
  obtain ⟨⟨z,v,c⟩,mem,rfl,rfl⟩ := cover b bl w hw.1
  obtain ⟨cl,cu,last⟩ := checked _ mem
  change lowerTest _ _ (c-1) at cl
  change upperTest _ _ (c+1) at cu
  change c<320 ∨ 2000<c ∨ (c,_)∈choices2000 ∨ upperTest _ _ c at last
  have positive : ∀x∈blocks,0<x.2 := by decide +kernel
  have pv := positive _ hw.1
  have bp : (0:ℚ)<2^(level j) := by positivity
  have low := mul_lt_mul_of_pos_right hw.2.1 bp
  have high := mul_lt_mul_of_pos_right hw.2.2 bp
  rw [phase_scale] at low high
  have forced : j=c := by
    rcases lt_trichotomy j c with jl|eq|jg
    · have h := (growth_mono (by omega : j≤c-1)).trans (below pv cl)
      linarith only [low,h]
    · exact eq
    · have h := (above pv cu).trans (growth_mono (by omega : c+1≤j))
      linarith only [high,h]
  subst c
  rcases last with early|late|pair|outside
  · omega
  · omega
  · exact pair
  · have h := above pv outside
    linarith only [high,h]

end OMA.Weight257.Allocations991

end

section

/- Mass intervals for arbitrary occupied subsets of the 991 residual record. -/
namespace OMA.Weight257.Seed991
open Finset

def blocks : Finset (ℕ×ℕ) := {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),
  (15,19*991),(21,1783*991),(26,33572107)}

def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/p

def mass (S : Finset ℕ) : ℚ := ∏p∈S,factor p

def width : ℚ := 33572107/33554432

def anchor (w : ℕ×ℕ) : ℚ := (2:ℚ)^w.1/w.2

def phase (j : ℕ) : ℚ := (257:ℚ)^j/2^(257^j:ℕ).log2

def relative (j : ℕ) (w : ℕ×ℕ) : ℚ :=
  (257:ℚ)^j*w.2/(2^(257^j:ℕ).log2*2^w.1)

def Admits (x : ℚ) (U V : Finset ℕ) : Prop :=
  (∀S⊆U,mass S< x) ∧ (∀T⊆V,mass T*x< width)

private theorem partial_strict {b c t : ℕ} {U S : Finset ℕ}
    (bp : 0< b) (cp : 0< c) (pos : ∀p∈U,0< p) (sub : S⊆U)
    (eq : (b+1)*c*(∏p∈U,(p+1))=t*(∏p∈U,p)) :
    mass S*((b:ℚ)*c)< t := by
  have Qpos : 0<∏p∈U,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast pos p hp
  have Ppos : 0<∏p∈U,((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  have bc : (0:ℚ)< b := by exact_mod_cast bp
  have cc : (0:ℚ)< c := by exact_mod_cast cp
  have cast := congrArg (fun z : ℕ => (z:ℚ)) eq
  push_cast at cast
  have whole : mass U*((b:ℚ)*c)< t := by
    unfold mass factor
    rw [prod_div_distrib,div_mul_eq_mul_div,div_lt_iff₀ Qpos]
    nlinarith only [cast,mul_pos cc Ppos]
  have mono : mass S≤ mass U := Finset.prod_le_prod_of_subset_of_one_le sub
    (fun p _ => by unfold factor; positivity)
    (fun p hp _ => by
      have non : (0:ℚ)< p := by exact_mod_cast pos p hp
      unfold factor
      apply (one_le_div non).mpr
      linarith)
  exact (mul_le_mul_of_nonneg_right mono (mul_nonneg bc.le cc.le)).trans_lt whole

/- The mass of every occupied binary subset lies strictly below the common
relative phase. The mass of every occupied companion subset times that same
phase lies strictly below the total width. -/
theorem subset_bounds {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (da : (257^j:ℕ).log2≤ a) (je : j≤ e) (wm : w∈blocks)
    (up : ∀p∈U,0< p) (vp : ∀p∈V,0< p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    Admits (relative j w) U V := by
  let d := (257^j:ℕ).log2
  change d≤ a at da
  have rows : ∀w∈blocks,w.1≤26 ∧ 0< w.2 ∧ w.2∣33572107 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := rows w wm
  have dim : (2:ℚ)^(a-d)*2^d=2^a := by rw [←pow_add,Nat.sub_add_cancel da]
  have jem : (257:ℚ)^(e-j)*257^j=257^e := by rw [←pow_add,Nat.sub_add_cancel je]
  have power : (2:ℚ)^(26-w.1)*2^w.1=2^26 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((33572107/w.2:ℕ):ℚ)*w.2=33572107 := by exact_mod_cast Nat.div_mul_cancel wd
  have wz : (0:ℚ)< w.2 := by exact_mod_cast wp
  constructor
  · intro S sub
    have strict := partial_strict (by positivity) (by positivity) up sub binary
    push_cast at strict
    change mass S<(257:ℚ)^j*w.2/(2^d*2^w.1)
    apply (lt_div_iff₀ (by positivity)).mpr
    refine lt_of_mul_lt_mul_left (a:=(2:ℚ)^(a-d)) ?_ (by positivity)
    calc
      _ = mass S*((2:ℚ)^a*2^w.1) := by rw [←dim]; ring
      _ < (2:ℚ)^(a-d)*257^j*w.2 := strict
      _ = _ := by ring
  · intro T sub
    have strict := partial_strict (by positivity) (by positivity) vp sub odd
    push_cast at strict
    have bound : mass T*((257:ℚ)^j*2^(26-w.1))<2^(d+1)*((33572107/w.2:ℕ):ℚ) := by
      refine lt_of_mul_lt_mul_left (a:=(257:ℚ)^(e-j)) ?_ (by positivity)
      calc
        _ = mass T*((257:ℚ)^e*2^(26-w.1)) := by rw [←jem]; ring
        _ < (2:ℚ)^(d+1)*257^(e-j)*((33572107/w.2:ℕ):ℚ) := strict
        _ = _ := by ring
    have final : mass T*((257:ℚ)^j*w.2)*2^26<2^d*2^w.1*(2*33572107) := calc
      _ = (mass T*((257:ℚ)^j*2^(26-w.1)))*((w.2:ℚ)*2^w.1) := by rw [←power]; ring
      _ < (2^(d+1)*((33572107/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
        mul_lt_mul_of_pos_right bound (by positivity)
      _ = 2^d*2^w.1*(2*(((33572107/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
      _ = _ := by rw [divD]
    change mass T*((257:ℚ)^j*w.2/(2^d*2^w.1)) < 33572107/33554432
    rw [←mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    norm_num at final
    linarith only [final]

/- The same strict bounds in the phase and anchor coordinates. -/
theorem phase_interval {j : ℕ} {w : ℕ×ℕ} {S T U V : Finset ℕ}
    (hc : Admits (relative j w) U V) (wp : 0< w.2)
    (s : S⊆U) (t : T⊆V) (pos : ∀p∈V,0< p) :
    anchor w*mass S< phase j ∧ phase j< width*anchor w/mass T := by
  have wa : (0:ℚ)< w.2 := by exact_mod_cast wp
  have ap : 0< anchor w := by unfold anchor; positivity
  have mp : 0< mass T := prod_pos fun p hp => by
    have pp : (0:ℚ)< p := by exact_mod_cast pos p (t hp)
    unfold factor; positivity
  have eq : relative j w*anchor w=phase j := by
    unfold relative anchor phase
    field_simp
  refine ⟨by rw [←eq,mul_comm]; exact mul_lt_mul_of_pos_right (hc.1 S s) ap,?_⟩
  apply (lt_div_iff₀ mp).mpr
  have h := mul_lt_mul_of_pos_right (hc.2 T t) ap
  rw [←eq]
  linarith only [h]

end OMA.Weight257.Seed991

end

section

/- Ownership of the 991 supplier, and uniqueness of its accompanying large roots. -/
namespace OMA.Weight257.Seed991
open Finset

private theorem supplier {b i j t : ℕ} {S : Finset ℕ}
    (pr : ∀p∈S,p.Prime) (off : 991∉S) (mem : 7927∈S)
    (eq : b*(∏p∈S,(p+1))=2^i*257^j*t*(∏p∈S,p)) : 991∣ t := by
  have prime : Nat.Prime 991 := by norm_num
  have dv : 991∣ b*(∏p∈S,(p+1)) := dvd_mul_of_dvd_right
    ((by decide : 991∣7927+1).trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) mem)) _
  rw [eq] at dv
  rcases prime.dvd_mul.mp dv with src|ordinary
  · rcases prime.dvd_mul.mp src with bad|good
    · rcases prime.dvd_mul.mp bad with two|heavy
      · exact False.elim ((by decide : ¬991∣2) (prime.dvd_of_dvd_pow two))
      · exact False.elim ((by decide : ¬991∣257) (prime.dvd_of_dvd_pow heavy))
    · exact good
  · obtain ⟨p,hp,edge⟩ := prime.prime.exists_mem_finset_dvd ordinary
    exact (off (((Nat.prime_dvd_prime_iff_eq prime (pr p hp)).mp edge) ▸ hp)).elim

/- If 7927 occurs, its source is exactly the block carrying the single 991. -/
theorem owner7927 {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (wm : w∈blocks) (pr : ∀p∈U∪V,p.Prime) (off : 991∉U∪V)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    (7927∈U → 991∣ w.2) ∧ (7927∈V → ¬991∣ w.2) := by
  have row : ∀w∈blocks,991∣33572107/w.2 → ¬991∣ w.2 := by decide +kernel
  exact ⟨fun hu => supplier (fun p hp => pr p (mem_union_left _ hp))
    (fun hu => off (mem_union_left _ hu)) hu binary,
    fun hv => row w wm (supplier (fun p hp => pr p (mem_union_right _ hp))
      (fun hv => off (mem_union_right _ hv)) hv odd)⟩

def lower4111 (w : ℕ×ℕ) : ℚ :=
  if 991∣ w.2 then mass {4111,7927} else mass {4111}

def upper4111 (w : ℕ×ℕ) : ℚ :=
  if 991∣ w.2 then width/mass {4111} else width/mass {4111,7927}

/- The two intervals for the location of 4111 are disjoint whenever
7927 occurs. This remains true for either possible status of 8191. -/
theorem locate4111 {x : ℚ} {w : ℕ×ℕ} {U V : Finset ℕ} (ad : Admits x U V)
    (has : 4111∈U∪V) (other : 7927∈U∪V)
    (own : (7927∈U → 991∣ w.2) ∧ (7927∈V → ¬991∣ w.2)) :
    (4111∈U ↔ lower4111 w< x) ∧ (4111∈V ↔ x< upper4111 w) ∧
    (x< upper4111 w ∨ lower4111 w< x) := by
  have separated : upper4111 w≤ lower4111 w := by
    unfold lower4111 upper4111
    split <;> decide +kernel
  have left (h : 4111∈U) : lower4111 w< x := by
    unfold lower4111
    split
    next hb =>
      have hu := (mem_union.mp other).resolve_right (fun v => own.2 v hb)
      exact ad.1 _ (insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr hu⟩)
    next _ => exact ad.1 _ (singleton_subset_iff.mpr h)
  have right (h : 4111∈V) : x< upper4111 w := by
    unfold upper4111
    split
    next _ =>
      have v := ad.2 _ (singleton_subset_iff.mpr h)
      exact (lt_div_iff₀ (by decide +kernel : 0< mass {4111})).mpr (by linarith only [v])
    next hb =>
      have hv := (mem_union.mp other).resolve_left (fun u => hb (own.1 u))
      have v := ad.2 _ (insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr hv⟩)
      exact (lt_div_iff₀ (by decide +kernel : 0< mass {4111,7927})).mpr (by linarith only [v])
  have su := mem_union.mp has
  exact ⟨⟨left,fun h => su.resolve_right (fun hv => (not_lt_of_ge separated) (h.trans (right hv)))⟩,
    ⟨right,fun h => su.resolve_left (fun hu => (not_lt_of_ge separated) ((left hu).trans h))⟩,
    su.elim (fun hu => Or.inr (left hu)) (fun hv => Or.inl (right hv))⟩

def seeds : Finset ℕ := {4111,7927,8191}

theorem seed_complement {S U V : Finset ℕ} (su : S⊆U∪V) (dis : Disjoint U V) :
    S\(S∩U) = S∩V := by
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  constructor
  · rintro ⟨hs,hn⟩
    exact ⟨hs,(Finset.mem_union.mp (su hs)).resolve_left (fun u => hn ⟨hs,u⟩)⟩
  · rintro ⟨hs,hv⟩
    exact ⟨hs,fun hu => Finset.disjoint_left.mp dis hu.2 hv⟩

/- At fixed phase and fixed 991 side, all three labelled allocations
are unique across every record in which the three primes occur. -/
theorem unique_triple {x : ℚ} {U V U' V' : Finset ℕ}
    (a : Admits x U V) (b : Admits x U' V') (dis : Disjoint U V) (dis' : Disjoint U' V')
    (sub : seeds⊆U∪V) (sub' : seeds⊆U'∪V') (same : 7927∈U ↔ 7927∈U') :
    seeds∩U=seeds∩U' ∧ seeds∩V=seeds∩V' := by
  let s := seeds∩U
  let t := seeds∩U'
  have s0 : s⊆seeds := inter_subset_left
  have t0 : t⊆seeds := inter_subset_left
  have ss : 7927∈s ↔ 7927∈t := by
    simpa only [s,t,Finset.mem_inter,show 7927∈seeds by decide,true_and] using same
  have sep : ∀s∈seeds.powerset,∀t∈seeds.powerset,(7927∈s ↔ 7927∈t) →
      s=t ∨ width≤ mass (seeds\s)*mass t ∨ width≤ mass (seeds\t)*mass s := by decide +kernel
  have ps : 0≤ mass (seeds\s) := prod_nonneg fun _ _ => by unfold factor; positivity
  have pt : 0≤ mass (seeds\t) := prod_nonneg fun _ _ => by unfold factor; positivity
  have cx : seeds\s=seeds∩V := seed_complement sub dis
  have cy : seeds\t=seeds∩V' := seed_complement sub' dis'
  have sv : seeds\s⊆V := cx ▸ inter_subset_right
  have tv : seeds\t⊆V' := cy ▸ inter_subset_right
  have eq : s=t := by
    rcases sep s (mem_powerset.mpr s0) t (mem_powerset.mpr t0) ss with good|j|j
    · exact good
    · exact ((not_lt_of_ge j) ((mul_le_mul_of_nonneg_left
        (b.1 t inter_subset_right).le ps).trans_lt (a.2 _ sv))).elim
    · exact ((not_lt_of_ge j) ((mul_le_mul_of_nonneg_left
        (a.1 s inter_subset_right).le pt).trans_lt (b.2 _ tv))).elim
  exact ⟨eq,by rw [←cx,←cy,eq]⟩

end OMA.Weight257.Seed991

end

section

/- Complete finite placement criteria for the mandatory 991-branch seeds. -/
namespace OMA.Weight257.Seed991
open Finset

/- On this whole interval 7927 cannot occur, so 8191 must occur
and the source of 4111 agrees with the source of the 991 block. -/
theorem missing7927 {x : ℚ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (a : Admits x U V) (hA : 4111∈U∪V) (hS : 7927∈U∪V ∨ 8191∈U∪V)
    (own : (7927∈U → 991∣ w.2) ∧ (7927∈V → ¬991∣ w.2))
    (lo : upper4111 w≤ x) (hi : x≤ lower4111 w) :
    7927∉U∪V ∧ 8191∈U∪V ∧ (4111∈U ↔ 991∣ w.2) ∧ (4111∈V ↔ ¬991∣ w.2) := by
  have no : 7927∉U∪V := by
    intro h
    rcases (locate4111 a hA h own).2.2 with low|high
    · exact (not_lt_of_ge lo) low
    · exact (not_lt_of_ge hi) high
  refine ⟨no,hS.resolve_left no,?_⟩
  by_cases paid : 991∣ w.2
  · have floor : width/mass {4111}≤ x := by simpa [upper4111,paid] using lo
    have nv : 4111∉V := fun v =>
      (not_lt_of_ge ((div_le_iff₀ (by decide +kernel : 0< mass {4111})).mp floor))
        (by have h := a.2 _ (singleton_subset_iff.mpr v); linarith only [h])
    exact ⟨iff_of_true ((mem_union.mp hA).resolve_right nv) paid,iff_of_false nv (not_not.mpr paid)⟩
  · have ceil : x≤ mass {4111} := by simpa [lower4111,paid] using hi
    have nu : 4111∉U := fun u => (not_lt_of_ge ceil) (a.1 _ (singleton_subset_iff.mpr u))
    exact ⟨iff_of_false nu paid,iff_of_true ((mem_union.mp hA).resolve_left nu) paid⟩

def TripleCandidate (x : ℚ) (w : ℕ×ℕ) (L : Finset ℕ) : Prop :=
  L⊆seeds ∧ (7927∈L ↔ 991∣ w.2) ∧ mass L< x ∧ mass (seeds\L)*x< width

/- When all three primes occur, the phase and the 991 block alone select
a unique subset for the binary source among the eight possible subsets. -/
theorem unique_triple_candidate {x : ℚ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (a : Admits x U V) (dis : Disjoint U V) (all : seeds⊆U∪V)
    (own : (7927∈U → 991∣ w.2) ∧ (7927∈V → ¬991∣ w.2)) :
    TripleCandidate x w (seeds∩U) ∧
      ∀L : Finset ℕ,TripleCandidate x w L → L=seeds∩U := by
  let s := seeds∩U
  have rest : seeds\s=seeds∩V := seed_complement all dis
  have here : 7927∈U ↔ 991∣ w.2 := ⟨own.1,fun hb =>
    (mem_union.mp (all (by decide : 7927∈seeds))).resolve_right (fun v => own.2 v hb)⟩
  have m : TripleCandidate x w s := ⟨inter_subset_left,
    by simpa only [s,mem_inter,show 7927∈seeds by decide,true_and] using here,
    a.1 s inter_subset_right, a.2 _ (rest ▸ inter_subset_right)⟩
  refine ⟨m,?_⟩
  intro t v
  have sep : ∀s∈seeds.powerset,∀t∈seeds.powerset,(7927∈s ↔ 7927∈t) →
      s=t ∨ width≤ mass (seeds\s)*mass t ∨ width≤ mass (seeds\t)*mass s := by decide +kernel
  have non (T : Finset ℕ) : 0≤ mass T := prod_nonneg fun _ _ => by unfold factor; positivity
  rcases sep s (mem_powerset.mpr m.1) t (mem_powerset.mpr v.1) (m.2.1.trans v.2.1.symm) with e|left|right
  · exact e.symm
  · exact ((not_lt_of_ge left) ((mul_le_mul_of_nonneg_left v.2.2.1.le
      (non _)).trans_lt m.2.2.2)).elim
  · exact ((not_lt_of_ge right) ((mul_le_mul_of_nonneg_left m.2.2.1.le
      (non _)).trans_lt v.2.2.2)).elim

end OMA.Weight257.Seed991

end

section

/- Complete placements of 4111, 7927, and 8191 through dyadic index 2000.
The three entries of a placement stand for the three primes in that order.
Zero means absent, one means present in U and two means present in V. -/
namespace OMA.Weight257.Seed991
open Finset

def side (U V : Finset ℕ) (p : ℕ) : ℕ := if p∈U then 1 else if p∈V then 2 else 0

def placement (U V : Finset ℕ) : ℕ×ℕ×ℕ := (side U V 4111,side U V 7927,side U V 8191)

def positions2000 : Finset (ℕ×(ℕ×ℕ×ℕ)) := {
  (320,1,0,2), (364,2,0,2), (569,1,2,0), (569,1,0,2), (845,1,0,1),
  (889,2,2,1), (889,2,2,0), (889,2,0,1), (889,2,0,2),
  (933,1,1,2), (933,1,1,0), (933,1,0,1), (933,1,0,2),
  (1209,1,1,1), (1209,1,1,0), (1209,1,0,1),
  (1253,2,1,0), (1253,2,0,1), (1458,1,0,1), (1600,2,0,2),
  (1778,1,2,0), (1778,1,0,2)}

private def ppm (m : ℕ) : ℚ := ((1000000:ℚ)+m)/1000000

private def rows : Finset ((ℕ×(ℕ×ℕ))×ℕ) := {
  ((320,15,18829),363), ((364,10,991),53), ((569,11,1783),318), ((845,5,19),465),
  ((889,0,1),155), ((933,21,1766953),372), ((1209,15,18829),519),
  ((1253,10,991),208), ((1458,11,1783),474), ((1600,26,33572107),26), ((1778,0,1),310)}

private theorem cover : OMA.Weight257.Allocations991.choices2000⊆rows.image Prod.fst := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem widths : ∀r∈rows,ppm r.2< relative r.1.1 r.1.2 ∧ relative r.1.1 r.1.2< ppm (r.2+1) := by
  decide +kernel

private def ValidRow (r : (ℕ×(ℕ×ℕ))×ℕ) (L R : Finset ℕ) : Prop :=
    L∩R=∅ → 4111∈L∪R → (7927∈L∪R ∨ 8191∈L∪R) →
    (7927∈L → 991∣r.1.2.2) → (7927∈R → ¬991∣r.1.2.2) →
    mass L<ppm (r.2+1) → mass R*ppm r.2<width →
    (r.1.1,placement L R)∈positions2000

private instance (r : (ℕ×(ℕ×ℕ))×ℕ) (L R : Finset ℕ) : Decidable (ValidRow r L R) := by
  unfold ValidRow
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀r∈rows,∀L∈seeds.powerset,∀R∈seeds.powerset,ValidRow r L R := by
  decide +kernel

theorem placed_from_window {j : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (choice : (j,w)∈OMA.Weight257.Allocations991.choices2000)
    (a : Admits (relative j w) U V) (dis : Disjoint U V)
    (hA : 4111∈U∪V) (hB : 7927∈U∪V ∨ 8191∈U∪V)
    (own : (7927∈U → 991∣ w.2) ∧ (7927∈V → ¬991∣ w.2)) :
    (j,placement U V)∈positions2000 := by
  obtain ⟨⟨⟨j',w'⟩,m⟩,hr,e⟩ := mem_image.mp (cover choice)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  let L := seeds∩U
  let R := seeds∩V
  have mem {p : ℕ} (hp : p∈seeds) (h : p∈U∪V) : p∈L∪R :=
    (mem_union.mp h).elim (fun u => mem_union_left _ (mem_inter.mpr ⟨hp,u⟩))
      (fun v => mem_union_right _ (mem_inter.mpr ⟨hp,v⟩))
  have ds : Disjoint L R := dis.mono inter_subset_right inter_subset_right
  have low := a.1 L inter_subset_right
  have hi := a.2 R inter_subset_right
  have pos : 0≤ mass R := prod_nonneg fun _ _ => by unfold factor; positivity
  obtain ⟨fl,fu⟩ := widths _ hr
  have all := checked _ hr L (mem_powerset.mpr inter_subset_left) R (mem_powerset.mpr inter_subset_left)
    (Finset.disjoint_iff_inter_eq_empty.mp ds) (mem (by decide) hA) (hB.elim (fun h => Or.inl (mem (by decide) h)) (fun h => Or.inr (mem (by decide) h)))
    (fun h => own.1 (mem_inter.mp h).2) (fun h => own.2 (mem_inter.mp h).2)
    (low.trans fu) ((mul_le_mul_of_nonneg_left fl.le pos).trans_lt hi)
  have pL : placement L R=placement U V := by
    simp only [placement,side,L,R,mem_inter,show 4111∈seeds by decide,show 7927∈seeds by decide,
      show 8191∈seeds by decide,true_and]
  simpa only [pL] using all

/- Literal 991 branch through 2000, combining its independently enumerated
dyadic windows and the two source masses. -/
theorem raw_placements2000 {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (jl : 320≤ j) (jh : j≤2000) (da : (257^j:ℕ).log2≤ a) (je : j≤ e)
    (wm : w∈blocks) (dis : Disjoint U V) (off : 991∉U∪V)
    (hA : 4111∈U∪V) (hB : 7927∈U∪V ∨ 8191∈U∪V)
    (pr : ∀p∈U∪V,p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    (j,placement U V)∈positions2000 := by
  have up (p : ℕ) (hp : p∈U) := (pr p (mem_union_left _ hp)).pos
  have vp (p : ℕ) (hp : p∈V) := (pr p (mem_union_right _ hp)).pos
  have win := OMA.Weight257.Allocations991.allocations2000 jl jh
    (OMA.Weight257.Allocations991.of_balances da je wm up vp binary odd)
  exact placed_from_window win (subset_bounds da je wm up vp binary odd) dis hA hB
    (owner7927 wm pr off binary odd)

theorem side4111_through2000 {j : ℕ} {U V : Finset ℕ} (dis : Disjoint U V)
    (fit : (j,placement U V)∈positions2000) :
    (4111∈V ↔ j∈({364,889,1253,1600}:Finset ℕ)) ∧
    (4111∈U ↔ j∉({364,889,1253,1600}:Finset ℕ)) := by
  have certificate : ∀z∈positions2000,
      (z.2.1=2 ↔ z.1∈({364,889,1253,1600}:Finset ℕ)) ∧
      (z.2.1=1 ↔ z.1∉({364,889,1253,1600}:Finset ℕ)) := by decide +kernel
  obtain ⟨v,u⟩ := certificate _ fit
  have sV : 4111∈V ↔ side U V 4111=2 := by
    by_cases hu : 4111∈U
    · have hv : 4111∉V := Finset.disjoint_left.mp dis hu
      simp [side,hu,hv]
    · by_cases hv : 4111∈V <;> simp [side,hu,hv]
  have sU : 4111∈U ↔ side U V 4111=1 := by
    by_cases hu : 4111∈U <;> by_cases hv : 4111∈V <;> simp [side,hu,hv]
  exact ⟨sV.trans v,sU.trans u⟩

end OMA.Weight257.Seed991

end

section

/- The 569 window forces at least one secondary prime into the odd source. -/
namespace OMA.Weight257.Seed991

theorem secondary569 {U V : Finset ℕ} (_dis : Disjoint U V)
    (fit : (569,placement U V)∈positions2000) : 7927∈V ∨ 8191∈V := by
  have all : ∀z∈positions2000,z.1=569 → z.2.2.1=2 ∨ z.2.2.2=2 := by decide +kernel
  have fromSide {p : ℕ} (s : side U V p=2) : p∈V := by
    by_cases hu : p∈U
    · simp [side,hu] at s
    · by_contra hv
      simp [side,hu,hv] at s
  have pair := all _ fit rfl
  exact pair.elim (fun h => Or.inl (fromSide h)) (fun h => Or.inr (fromSide h))

end OMA.Weight257.Seed991

end

section

/- A common raw source adapter for the four 607 indices above 1000. The restored
fixed factors control the initial spent children. The single-source estimate is
the argument from OMA.Weight257Raw577, applied to either dyadic or odd source. -/
namespace OMA.Weight257Finite991
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0<T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
    mass Y * (((T:ℚ)+1)/(T:ℚ)) = (K:ℚ)/(T:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eqn
  push_cast at numer
  have pos : 0<∏p∈Y,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have nz : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have split : mass Y=(∏p∈Y,((p:ℚ)+1))/(∏p∈Y,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
    unfold A
    field_simp
  rw [split]
  field_simp [pos.ne',nz]
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem window64 {Y : Finset ℕ} {T i k : ℕ} {g : ℚ}
    (pr : ∀p∈Y,p.Prime) (odd : ∀p∈Y,p≠2) (off : 257∉Y)
    (three : ∀p∈Y,¬3∣p+1 ∨ p=5)
    (large : 2^64≤T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0<T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤T := by exact_mod_cast large
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have factor := (factor_ratio pr tp eqn).trans scale
  have fLo : (1:ℚ)<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ tpos]; linarith
  have fHi : ((T:ℚ)+1)/(T:ℚ)≤(18446744073709551617/18446744073709551616:ℚ) := by
    rw [div_le_iff₀ tpos]
    linarith
  have pos : 0 < mass Y := prod_pos fun _ _ => by unfold A; positivity
  have low : g*((2:ℚ)^64/(2^64+1))≤ mass Y := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<18446744073709551617/18446744073709551616)).mp
    rw [mul_assoc, show (2:ℚ)^64/(2^64+1)*(18446744073709551617/18446744073709551616)=1 by norm_num,
      mul_one, ←factor]
    exact mul_le_mul_of_nonneg_left fHi pos.le
  have high : ∀S⊆Y,mass S<g := by
    intro S sub
    have mono : mass S≤ mass Y := prod_le_prod_of_subset_of_one_le sub
      (fun _ _ => by unfold A; positivity)
      (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine mono.trans_lt ?_
    rw [←factor]
    simpa using mul_lt_mul_of_pos_left fLo pos
  have only : ∀c : ℕ, c.Prime → c∣2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have eq2 : (2^0+1)*(T+1)*(∏p∈Y,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈Y,p) := by
    calc _ = 2*((T+1)*(∏p∈Y,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,odd p hp⟩) only eq2
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (high S hS).trans_le g2⟩,odd,low,high⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem dyadic_scale {a d j : ℕ} (da : d≤a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

/- Reinsert the exact fixed prime rows of one source. For an unknown prime,
the only usable fixed children are in O, since all the others already divide
some restored row. Any admissible mass-window certificate can then be used. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem exclude_with_subset {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, P⊆Y → Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤p) → False)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1) (off : 607∉P) (off991 : 991∉P) (off1783 : 1783∉P)
    (core : ∀p∈F,(p≤607 ∨ p=991 ∨ p=1783) ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False := by
  let Y := P ∪ F
  have dis : Disjoint P F := disjoint_left.mpr (by
    intro p px pf
    rcases (core p pf).1 with small|rfl|rfl
    · have same := le_antisymm small (pr p px).1
      exact off (same ▸ px)
    · exact off991 px
    · exact off1783 px)
  have eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_union dis,prod_union dis,shift,bare]
    calc _ = ((T+1)*2^u*(∏r∈P,(r+1)))*b := by ring
         _ = _ := (congrArg (fun n : ℕ => n*b) raw).trans (by ring)
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by
    rcases mem_union.mp hp with old|f
    · obtain ⟨n,prime,three⟩ := pr p old
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact (core p f).2
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p hp => (allp p hp).1) (fun p hp => (allp p hp).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p hp => (allp p hp).2.2.2)
      large eqn scale g2
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  apply cert (fun _ m => mem_union_left F m) model
  · refine ⟨sub,?_⟩
    intro p c hp hc dv
    rcases used c hc with done | ⟨q,hq,edge⟩
    · exact done
    · have cdata := (core c hc).2
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub hq) cdata.1 cdata.2.1 cdata.2.2.1 dv edge
      exact ((mem_sdiff.mp hp).2 (same ▸ hq)).elim
  · intro p hp
    obtain ⟨py,pf⟩ := mem_sdiff.mp hp
    have pp : p∈P := (mem_union.mp py).resolve_right pf
    have n := (pr p pp).1
    have ne : p≠607 := fun same => off (same ▸ pp)
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem exclude {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤p) → False)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1) (off : 607∉P) (off991 : 991∉P) (off1783 : 1783∉P)
    (core : ∀p∈F,(p≤607 ∨ p=991 ∨ p=1783) ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False :=
  exclude_with_subset (fun _ => cert) pr off off991 off1783 core used shift bare large scale g2 raw

end OMA.Weight257Finite991

end

section

/- At 257-weight 569 the companion source cannot contain either 7927 or 8191
with the ordinary block {3,5,19,31,991}. The two exhaustive source trees have
109 and 1089 states. They use the uniform source mass and candidate tests from
the public Weight257Window checker. -/
namespace OMA.Weight257Check569
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^569:ℕ).log2+1)/257^569
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 527876591/303262935
private def ceilMass : ℚ := 57379/32964

private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws)=true)
    (checked : ∀z∈cs, validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣z.1+1)) (z.1+1) z.2=true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs)=true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

private theorem sound_interval {Y : Finset ℕ} (model : Model Y need target) :
    Model Y floorMass ceilMass := by
  have lb : floorMass ≤ need := by decide +kernel
  have ub : target ≤ ceilMass := by decide +kernel
  exact ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩


namespace Seed7927

set_option maxRecDepth 12000 in
private noncomputable def node6 : Tree := (Tree.step 1048574 5793870 2 [3,7,3,29,3,13,3,0,3,3,11,3,163,3,7,0,3,3,1367,3,7,3,5,3,5,3,3,0,3,3,0,1747,3,5,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 6840010 2 [3,13,3,11,3,3,7,0,3,1367,3,3,5,3,0,3,0,1747,3,29,3,47] [(2499943,(Tree.step 2499944 7018141 2 [3,13,3,1367,3,0,3,29,3,47,5] [(4194271,(Tree.step 4194272 7447875 2 [3,13,3,3,29,3,47,5] []))])),(2509861,(Tree.step 2509862 7499282 2 [3,13,3,1367,3,3,0,3,29,3,47,7] [(4194271,(Tree.step 4194272 7958290 2 [3,13,3,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 7219818 2 [3,13,3,3,7,3,5,3,3,3,29,3,47] []))])),(2499943,(Tree.step 2499944 5862835 2 [3,13,3,1367,3,0,3,29,3,5] [(4194271,(Tree.step 4194272 6182931 2 [3,13,3,3,29,3,5] []))])),(2509861,(Tree.step 2509862 6294957 2 [3,13,3,1367,3,3,0,3,29,3,7] [(4194271,(Tree.step 4194272 6638522 2 [3,13,3,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 6083657 2 [3,13,3,3,7,3,5,3,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node5 : Tree := (Tree.step 528392 4866617 2 [3,7,3,29,3,13,3,0,3,17,3,11,3,163,3,0,5,3,1367,3,3,7,3,5,3,5,3,5,3,0,13,3,0,3,5,3,0,3,5,11,3,29] [(1048573,node6),(2113567,(Tree.step 2113568 5650920 2 [3,13,3,11,3,3,7,0,3,1367,3,3,5,3,0,3,0,1747,3,5,29,47] [(2499943,(Tree.step 2499944 5702125 2 [3,13,3,1367,3,0,3,5,29,47,5] [(4194271,(Tree.step 4194272 5982584 2 [3,13,3,3,5,29,47,5] []))])),(2509861,(Tree.step 2509862 6093480 2 [3,13,3,1367,3,3,0,3,5,29,47,7] [(4194271,(Tree.step 4194272 6393091 2 [3,13,3,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 5907674 2 [3,13,3,3,7,3,5,3,3,3,5,29,47] []))])),(2499943,(Tree.step 2499944 4857027 2 [3,13,3,1367,3,0,3,5,29] [(4194271,(Tree.step 4194272 5074677 2 [3,13,3,3,5,29,5] []))])),(2509861,(Tree.step 2509862 5215323 2 [3,13,3,1367,3,3,0,3,5,29,7] [(4194271,(Tree.step 4194272 5448959 2 [3,13,3,3,3,5,29,7] []))])),(4194271,(Tree.step 4194272 5069447 2 [3,13,3,3,7,3,5,3,3,3,5,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node4 : Tree := (Tree.step 524288 3438835 2 [3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,5,3,3,7,3,17,3,5,5,3,0,13,3,107,3,5,0,3] [(528391,node5),(1048573,(Tree.step 1048574 3914279 2 [3,7,29,3,3,0,3,11,163,3,0,3,7,3,3,5,3,0,3,3,5,5] [(2113567,(Tree.step 2113568 4513837 2 [3,13,3,11,3,0,1367,3,3,3,0,0,3,3,47] [(2499943,(Tree.step 2499944 4481565 2 [3,13,3,1367,3,0,3,3,47] [(4194271,(Tree.step 4194272 4666226 2 [3,13,3,3,3,47] []))])),(2509861,(Tree.step 2509862 4812270 2 [3,13,3,1367,3,3,0,3,3,47] [(4194271,(Tree.step 4194272 5010503 2 [3,13,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 4687801 2 [3,13,3,3,3,3,47] []))])),(2499943,(Tree.step 2499944 3847449 2 [] [])),(2509861,(Tree.step 2509862 4154233 2 [1367,3] []))])),(2113567,(Tree.step 2113568 3930410 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3869107 2 [] [])),(2509861,(Tree.step 2509862 4154765 2 [1367,3] []))])),(2499943,(Tree.step 2499944 3355035 2 [] [])),(2509861,(Tree.step 2509862 3622669 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node3 : Tree := (Tree.step 263168 2561780 2 [0,3,7,3,29,3,3,0,3,0,3,17,3,11,17,3,163,3,0,3,5,3,5,3,7,3,17,3,5,5,3,0,3,13,3,107,3,5] [(524287,node4),(528391,(Tree.step 528392 3432359 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,5,3,3,7,3,3,5,5,3,0,13,3,3,5,11,3] [(2113567,(Tree.step 2113568 3922535 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3860910 2 [] [])),(2509861,(Tree.step 2509862 4145966 2 [1367,3] []))])),(2499943,(Tree.step 2499944 3348379 2 [] [])),(2509861,(Tree.step 2509862 3615483 2 [] []))])),(2113567,(Tree.step 2113568 2907694 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 2813510 2 [] [])),(2509861,(Tree.step 2509862 3038050 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2670823 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node55 : Tree := (Tree.step 528392 2766729 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,5,3,3,7,3,3,5,5,3,0,13,3,0,3,11,3] [(1048573,(Tree.step 1048574 3066390 2 [3,7,29,3,3,0,3,11,163,3,0,3,7,3,3,5,3,0,3,11,3,5] [(2113567,(Tree.step 2113568 3480552 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3403933 2 [] [])),(2509861,(Tree.step 2509862 3655347 2 [] []))])),(2499943,(Tree.step 2499944 2974373 2 [] [])),(2509861,(Tree.step 2509862 3211718 2 [] []))])),(2113567,(Tree.step 2113568 3123087 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3038599 2 [] [])),(2509861,(Tree.step 2509862 3263099 2 [] []))])),(2499943,(Tree.step 2499944 2671281 2 [] [])),(2509861,(Tree.step 2509862 2884496 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node2 : Tree := (Tree.step 131072 1696331 2 [3,0,3,3,0,3,29,7,3,0,3,317,3,17,3,3,17,3,163,29,3,5,5,3,7,5,3,17,3,5,3,11,3,13] [(263167,node3),(524287,(Tree.step 524288 2145676 2 [3,7,3,29,3,0,3,0,17,3,3,163,5,3,3,7,17,3,5,5,3,13,3,0,3] [(528391,node55),(1048573,(Tree.step 1048574 2336958 2 [3,7,29,3,3,0,3,163,3,7,3,5,3,3,5] [(2113567,(Tree.step 2113568 2640706 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 2544651 2 [] [])),(2509861,(Tree.step 2509862 2747781 2 [] []))]))])),(2113567,(Tree.step 2113568 2415413 2 [3] []))])),(528391,(Tree.step 528392 2142951 2 [3,7,29,3,3,0,17,3,3,163,5,3,3,7,3,5,5,3,13,3,11,3] [(2113567,(Tree.step 2113568 2412216 2 [3] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node1 : Tree := (Tree.step 47196 991126 2 [3,0,3,0,11,3,0,3,7,3,0,3,317,3,17,7,3,17,3,5,3,29,3,5,3,3,5,3,17,5] [(131071,node2),(263167,(Tree.step 263168 1322735 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,3,5,5,3,7,17,3,5,3,107,3] [(524287,(Tree.step 524288 1614895 2 [3,3,29,0,3,17,3,3,163,5,3,7,17,3,5,3,107,3,0] [(528391,(Tree.step 528392 1986994 2 [3,29,3,17,3,3,163,5,3,7,3,5,3,3,0,11] [(1048573,(Tree.step 1048574 2136974 2 [3,7,29,3,3,0,3,163,3,7,3,5,3,3,5,11,3,5] [(2113567,(Tree.step 2113568 2384562 2 [] []))]))])),(1048573,(Tree.step 1048574 1720908 2 [3,29,3,3,163,7,3,3,3] []))])),(528391,(Tree.step 528392 1613351 2 [3,29,3,17,3,3,163,5,3,7,3,5,3,3,11] []))])),(524287,(Tree.step 524288 1192902 2 [3,3,29,0,3,17,3,5,3,17,3,5,0] [(528391,(Tree.step 528392 1437757 2 [3,29,3,17,3,3,163,5,3,7,3,5,3,0,11] [(1048573,(Tree.step 1048574 1521188 2 [3,29,3,3,163,7,3,3,11] []))])),(1048573,(Tree.step 1048574 1254977 2 [3,29,3,3,163,7,3,3] []))])),(528391,(Tree.step 528392 1191987 2 [3,29,3,17,3,5,3,3,5,11] []))])

set_option maxRecDepth 12000 in
private noncomputable def node87 : Tree := (Tree.step 131072 906785 2 [3,0,3,0,3,7,3,0,29,3,7,3,31,11,3] [(263167,(Tree.step 263168 1188082 2 [0,3,3,29,3,0,3,3,5,3,31,3,13,107,3] [(524287,(Tree.step 524288 1432532 2 [3,3,29,0,3,5,31,3,13,107,3,0] [(528391,(Tree.step 528392 1735319 2 [3,29,3,5,31,3,13,3,0,11] [(1048573,(Tree.step 1048574 1848628 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1515340 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1431317 2 [3,29,3,5,31,3,13,3,11] []))])),(524287,(Tree.step 524288 1082280 2 [3,3,29,0,3,5,31,13,0] [(528391,(Tree.step 528392 1291394 2 [3,29,3,5,31,3,13,0,11] [(1048573,(Tree.step 1048574 1358308 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1133130 2 [3,29,3] []))])),(528391,(Tree.step 528392 1081526 2 [3,29,3,5,31,13,11] []))])

set_option maxRecDepth 12000 in
private noncomputable def node86 : Tree := (Tree.step 32480 617124 2 [7,3,0,3,0,3,11,3,0,3,7,3,0,5,3,29,3,11,3,7,3] [(131071,node87),(263167,(Tree.step 263168 778117 2 [0,3,3,0,3,3,31,107] [(524287,(Tree.step 524288 917031 2 [3,0,31,107] [(528391,(Tree.step 528392 1078123 2 [3,29,3,5,31,3,0,11] [(1048573,(Tree.step 1048574 1124364 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 916489 2 [31] []))])),(524287,(Tree.step 524288 727128 2 [3,0,31] [(528391,(Tree.step 528392 852223 2 [31] []))])),(528391,(Tree.step 528392 726756 2 [31] []))])

set_option maxRecDepth 12000 in
private noncomputable def node0 : Tree := (Tree.step 12197 231749 2 [3,7,3,0,0,3,11,3,7,3,167,3,317,0,3,7,3,83,3,5,3] [(16447,node1),(19531,node86),(131071,(Tree.step 131072 282422 2 [3,3,0,7,3,317,3,29,11] [(263167,(Tree.step 263168 325977 2 [3,3,17,5] []))]))])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c4 : validate floorMass ceilMass 7 [524287,263167,131071,16447,7927,991,31,19,5,3] [524287,263167,131071,16447,7927,19] 524288 node4=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c3 : validate floorMass ceilMass 8 [263167,131071,16447,7927,991,31,19,5,3] [263167,131071,16447,7927,19] 263168 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c4
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c2 : validate floorMass ceilMass 9 [131071,16447,7927,991,31,19,5,3] [131071,16447,7927,19] 131072 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c3
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c1 : validate floorMass ceilMass 10 [16447,7927,991,31,19,5,3] [16447,7927,19] 16448 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact c2
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c0 : validate floorMass ceilMass 11 [7927,991,31,19,5,3] [7927,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c1
    · decide +kernel
    · decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {7927,991,31,19,5,3} {7927,19}) (after : ∀p∈Y\{7927,991,31,19,5,3},608≤p) : False := by
  apply sound (sound_interval model) 11 [7927,991,31,19,5,3] [7927,19] 608 node0 _ _ c0
  · simpa using state
  · simpa using after

end Seed7927

namespace Seed8191

set_option maxRecDepth 12000 in
private noncomputable def node8 : Tree := (Tree.step 1244954 4208222 2 [7,3,3,0,0,3,3,0,3,0,5,3,5,3,5] [(2029567,(Tree.step 2029568 4558272 2 [7,3,3,13,0,3,3,0,5,3,3,29,5,3,5,13] [(2113567,(Tree.step 2113568 5320940 2 [3,13,3,0,3,29,3,5,3,13,47] [(4194271,(Tree.step 4194272 5564355 2 [3,13,3,3,29,3,3,47] []))])),(4194271,(Tree.step 4194272 4749443 2 [3,13,3,3,29,3] []))])),(2113567,(Tree.step 2113568 4879789 2 [3,13,3,3,0,0,3,29,3,5,47] [(4074991,(Tree.step 4074992 5089969 2 [3,13,3,0,3,29,3,3,47] [(4194271,(Tree.step 4194272 5312269 2 [3,13,3,3,29,3,3,47] []))])),(4194271,(Tree.step 4194272 5083742 2 [3,13,3,3,29,3,3,47] []))])),(4074991,(Tree.step 4074992 4375578 2 [3,13,3,0,3,29,3] [(4194271,(Tree.step 4194272 4551437 2 [3,13,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4370635 2 [3,13,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node6 : Tree := (Tree.step 622478 3303590 2 [3,7,29,3,3,0,3,0,107,3,13,3,3,5,0,3,11,3,0,3] [(1048573,(Tree.step 1048574 3739999 2 [3,7,29,3,3,0,0,3,3,3,5,11,3,0,3,5] [(1244953,node8),(2029567,(Tree.step 2029568 4013952 2 [7,3,0,3,5,3,3,5] [(2113567,(Tree.step 2113568 4637473 2 [3,13,3,0,3,29,3,3,13,47] [(4194271,(Tree.step 4194272 4821291 2 [3,13,3,3,29,3,47] []))]))])),(2113567,(Tree.step 2113568 4298767 2 [3,13,3,3,0,0,3,29,3,3,47] [(4074991,(Tree.step 4074992 4461043 2 [3,13,3,0,3,29,3,47] [(4194271,(Tree.step 4194272 4630885 2 [3,13,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4456259 2 [3,13,3,3,29,3,47] []))]))])),(1244953,(Tree.step 1244954 3663657 2 [7,3,0,0,3,3,5,3,3,5] [(2029567,(Tree.step 2029568 3926147 2 [7,3,0,3,5,3,3,5] [(2113567,(Tree.step 2113568 4528533 2 [3,13,3,0,3,5,29,5,13,47] [(4194271,(Tree.step 4194272 4703654 2 [3,13,3,3,5,29,47] []))]))])),(2113567,(Tree.step 2113568 4204998 2 [3,3,0,0,5,5] [(4074991,(Tree.step 4074992 4360145 2 [3,13,3,0,3,5,29,47] [(4194271,(Tree.step 4194272 4522251 2 [3,13,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4355574 2 [3,13,3,3,5,29,47] []))]))])),(2029567,(Tree.step 2029568 3515528 2 [7,3,0,3,5,3,3,3] [(2113567,(Tree.step 2113568 4023821 2 [3] []))])),(2113567,(Tree.step 2113568 3766334 2 [3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node5 : Tree := (Tree.step 528392 2965415 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,3,233,0,3,23,13,3,3,5,0,3,11,3] [(622477,node6),(1048573,(Tree.step 1048574 3285846 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,233,3,23,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 3480131 2 [7,3,0,11,3,0,233,23,3,5,3,5] [(2113567,(Tree.step 2113568 3944077 2 [11,3,0,23] [(2509861,(Tree.step 2509862 4154683 2 [13] []))])),(2509861,(Tree.step 2509862 3654882 2 [] []))])),(2113567,(Tree.step 2113568 3711418 2 [11,3,0,11,23] [(2509861,(Tree.step 2509862 3897324 2 [] []))])),(2509861,(Tree.step 2509862 3441195 2 [] []))])),(2029567,(Tree.step 2029568 3122748 2 [7,3,0,11,3,0,233,23,3,5,3,3] [(2113567,(Tree.step 2113568 3517307 2 [11,3,0,23] [(2509861,(Tree.step 2509862 3683839 2 [] []))])),(2509861,(Tree.step 2509862 3262729 2 [] []))])),(2113567,(Tree.step 2113568 3331085 2 [11,3,0,11,23] [(2509861,(Tree.step 2509862 3480077 2 [] []))])),(2509861,(Tree.step 2509862 3091361 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node53 : Tree := (Tree.step 622478 2483743 2 [3,7,29,3,3,0,3,0,107,3,13,3,3,5,0,3,0] [(1048573,(Tree.step 1048574 2743701 2 [3,7,29,3,3,0,0,3,3,3,5,0,3,5] [(1244953,(Tree.step 1244954 3008952 2 [7,3,0,0,3,3,5,5,5] [(2029567,(Tree.step 2029568 3198638 2 [7,3,0,3,5,5,5] [(2113567,(Tree.step 2113568 3677124 2 [5] []))])),(2113567,(Tree.step 2113568 3445895 2 [5] []))])),(2029567,(Tree.step 2029568 2900546 2 [7,3,0,3,5,3,5] [(2113567,(Tree.step 2113568 3314536 2 [3] []))])),(2113567,(Tree.step 2113568 3125488 2 [3] []))])),(1244953,(Tree.step 1244954 2699139 2 [7,3,0,0,3,3,5,3,5] [(2029567,(Tree.step 2029568 2850790 2 [7,3,0,3,5,3,5] [(2113567,(Tree.step 2113568 3254435 2 [5] []))])),(2113567,(Tree.step 2113568 3071992 2 [5] []))])),(2029567,(Tree.step 2029568 2611582 2 [7,3,0,3,5,3,3] [(2113567,(Tree.step 2113568 2967160 2 [3] []))])),(2113567,(Tree.step 2113568 2814750 2 [3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node4 : Tree := (Tree.step 524288 2313241 2 [3,7,3,29,3,0,3,0,17,3,3,163,3,0,107,3,461,3,3,233,0,3,13,3,107,3,5,0,3] [(528391,node5),(622477,node53),(1048573,(Tree.step 1048574 2519065 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,233,3,23,3,3,5,5] [(2029567,(Tree.step 2029568 2640445 2 [7,3,0,11,3,0,233,23,3,5,5] [(2113567,(Tree.step 2113568 2973622 2 [11,3,0,23] [(2509861,(Tree.step 2509862 3100281 2 [] []))])),(2509861,(Tree.step 2509862 2747499 2 [] []))])),(2113567,(Tree.step 2113568 2830613 2 [11,3,0,11,23] [(2509861,(Tree.step 2509862 2945148 2 [] []))])),(2509861,(Tree.step 2509862 2616321 2 [] []))])),(2029567,(Tree.step 2029568 2415195 2 [7,3,0,233,3,5,3] [(2113567,(Tree.step 2113568 2708738 2 [11,3,0,23] [(2509861,(Tree.step 2509862 2813441 2 [] []))]))])),(2113567,(Tree.step 2113568 2589562 2 [11,3,0,11,23] [(2509861,(Tree.step 2509862 2685091 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node82 : Tree := (Tree.step 528392 2310309 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,3,233,0,3,13,3,3,5,11,3] [(622477,(Tree.step 622478 2480093 2 [3,7,29,3,3,0,3,0,107,3,13,3,3,5,11,3,0] [(1244953,(Tree.step 1244954 2694828 2 [7,3,0,0,3,3,5,3,5] [(2029567,(Tree.step 2029568 2845982 2 [7,3,0,3,5,3,5] [(2113567,(Tree.step 2113568 3248635 2 [5] []))])),(2113567,(Tree.step 2113568 3066823 2 [5] []))])),(2029567,(Tree.step 2029568 2607547 2 [7,3,0,3,5,3,3] [(2113567,(Tree.step 2113568 2962337 2 [3] []))])),(2113567,(Tree.step 2113568 2810410 2 [3] []))])),(2029567,(Tree.step 2029568 2411999 2 [7,3,0,233,3,5,3] [(2113567,(Tree.step 2113568 2704995 2 [11,3,0,23] [(2509861,(Tree.step 2509862 2809403 2 [] []))]))])),(2113567,(Tree.step 2113568 2586141 2 [11,3,0,11,23] [(2509861,(Tree.step 2509862 2681413 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node3 : Tree := (Tree.step 263168 1841041 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,19,3,0,3,3,13,107,3] [(524287,node4),(528391,node82),(622477,(Tree.step 622478 1921022 2 [3,29,3,3,107,13,3,0] [(1244953,(Tree.step 1244954 2059169 2 [0,3] [(2029567,(Tree.step 2029568 2154196 2 [7,3,0,3,5] [(2113567,(Tree.step 2113568 2450089 2 [] []))]))]))]))])

set_option maxRecDepth 12000 in
private noncomputable def node102 : Tree := (Tree.step 622478 2088071 2 [3,29,3,3,0,107,3,13,0,11,0] [(1048573,(Tree.step 1048574 2268788 2 [3,7,29,3,3,0,0,3,3,11,3,0,5] [(1244953,(Tree.step 1244954 2447175 2 [7,3,0,0,3,3,3,5] [(2029567,(Tree.step 2029568 2571184 2 [7,3,0,3,3,5,5] [(2113567,(Tree.step 2113568 2918914 2 [5] []))])),(2113567,(Tree.step 2113568 2771297 2 [5] []))])),(2029567,(Tree.step 2029568 2374984 2 [7,3,0,3,3,5] [(2113567,(Tree.step 2113568 2685697 2 [3] []))])),(2113567,(Tree.step 2113568 2560220 2 [3] []))])),(1244953,(Tree.step 1244954 2238232 2 [7,3,0,0,3,3,3,3] [(2029567,(Tree.step 2029568 2341522 2 [7,3,0,3,3,3] [(2113567,(Tree.step 2113568 2646102 2 [5] []))])),(2113567,(Tree.step 2113568 2524213 2 [5] []))])),(2029567,(Tree.step 2029568 2177689 2 [7,3,0,3,3,3] [(2113567,(Tree.step 2113568 2453000 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node100 : Tree := (Tree.step 524288 1615846 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,3,0,3,13,0] [(528391,(Tree.step 528392 1988328 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,3,13,0,11] [(622477,node102),(1048573,(Tree.step 1048574 2138516 2 [3,7,29,3,3,0,3,163,0,3,3,233,3,3,11,3,5] [(2029567,(Tree.step 2029568 2225361 2 [7,3,0,233,3,3,5] [(2113567,(Tree.step 2113568 2487192 2 [] []))])),(2113567,(Tree.step 2113568 2386350 2 [] []))]))])),(622477,(Tree.step 622478 1658818 2 [3,29,3,3,107,13,0,0] [(1048573,(Tree.step 1048574 1781341 2 [3,29,3,0] [(1244953,(Tree.step 1244954 1899511 2 [] []))])),(1244953,(Tree.step 1244954 1760826 2 [] []))])),(1048573,(Tree.step 1048574 1721988 2 [3,29,3,3,163,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node2 : Tree := (Tree.step 131072 1323429 2 [3,0,3,3,0,3,29,7,3,0,3,317,3,17,3,3,17,3,163,3,67,3,3,107,13,3,461,3,3,19,3,0,3,11,3,13] [(263167,node3),(524287,node100),(528391,(Tree.step 528392 1614300 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,3,13,11] [(622477,(Tree.step 622478 1657048 2 [3,29,3,3,107,13,11,0] [(1244953,(Tree.step 1244954 1758831 2 [] []))]))])),(622477,(Tree.step 622478 1331421 2 [3,29,3,3,107,13,0] [(1244953,(Tree.step 1244954 1402864 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node132 : Tree := (Tree.step 524288 1295249 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,3,0,3,107,3,0] [(528391,(Tree.step 528392 1550940 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,3,3,0,11] [(622477,(Tree.step 622478 1582047 2 [3,29,3,3,107,3,0,11,0] [(1048573,(Tree.step 1048574 1683656 2 [3,29,3,3,11,0] [(1244953,(Tree.step 1244954 1779942 2 [] []))])),(1244953,(Tree.step 1244954 1666770 2 [] []))])),(1048573,(Tree.step 1048574 1640826 2 [3,29,3,3,163,3,3,3,11] []))])),(622477,(Tree.step 622478 1299815 2 [3,29,3,3,107,3,0,0] [(1048573,(Tree.step 1048574 1373860 2 [3,29,3,3,0] [(1244953,(Tree.step 1244954 1443099 2 [] []))])),(1244953,(Tree.step 1244954 1361624 2 [] []))])),(1048573,(Tree.step 1048574 1362573 2 [3,29,3,3,163,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1 : Tree := (Tree.step 39986 839717 2 [3,0,3,0,11,3,0,3,7,3,0,3,317,3,17,7,3,17,3,3,7,3,67,3,3,13,3,461,3,7,3,19,0] [(131071,node2),(263167,(Tree.step 263168 1084464 2 [0,3,3,29,3,0,3,3,17,17,3,67,3,3,107,3,461,19,3,0,107,3] [(524287,node132),(528391,(Tree.step 528392 1294256 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,3,3,11] [(622477,(Tree.step 622478 1298728 2 [3,29,3,3,107,3,11,0] [(1244953,(Tree.step 1244954 1360431 2 [] []))]))])),(622477,(Tree.step 622478 1071312 2 [3,29,3,3,107,3] []))])),(524287,(Tree.step 524288 995623 2 [3,0,17,3,461,0] [(528391,(Tree.step 528392 1178766 2 [3,29,3,17,3,3,107,461,3,0,0,11] [(622477,(Tree.step 622478 1173342 2 [3,29,3,3,107,0,11] [(1048573,(Tree.step 1048574 1233345 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1234266 2 [3,29,3,3,11] []))])),(622477,(Tree.step 622478 976988 2 [] []))])),(528391,(Tree.step 528392 994985 2 [17,3,461,0] [(622477,(Tree.step 622478 976315 2 [] []))])),(622477,(Tree.step 622478 811899 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node166 : Tree := (Tree.step 2113568 13853372 2 [3,47,13,3,3,7,11,3,13,3,7,3,0,3,11,3,11,3,0,3,5,0,3,1747,3,3,7,5,41,3,29,3,3,7,13,3,47,3] [(2499943,(Tree.step 2499944 15640114 2 [3,47,13,3,3,7,0,3,3,7,41,3,29,3,3,7,13,3,47,3,5,3] [(4194271,(Tree.step 4194272 20072694 3 [3,47,3,13,3,0,3,7,3,3,7,3,3,1447,29,3,83,3,7,3,3,5,47,3,5,5,3,0,7,3] [(16842751,(Tree.step 16842752 21967718 3 [3,83,5,0] [(19999543,(Tree.step 19999544 22639821 3 [] []))])),(19999543,(Tree.step 19999544 20665290 3 [] []))]))])),(2509861,(Tree.step 2509862 16635887 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,13,3,5,47,3,7,3] [(4194271,(Tree.step 4194272 21200486 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,3,7,3,3,1447,29,3,83,3,7,3,3,5,47,3,5,7,3,17,7,3] [(16842751,(Tree.step 16842752 23133451 3 [3,5,83,5,17] []))]))])),(4194271,(Tree.step 4194272 15394151 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,3,7,5,3,29,3,3,7,3,47,3,7] []))])

set_option maxRecDepth 12000 in
private noncomputable def node181 : Tree := (Tree.step 2113568 11479031 2 [3,47,13,3,3,7,11,3,13,3,7,3,0,3,11,3,7,0,3,11,3,0,3,3,11,3,0,3,5,0,3,1747,3,3,7,5,41,3,29,3,3,7,47,3] [(2499943,(Tree.step 2499944 12526274 2 [3,47,13,3,3,7,3,7,0,3,0,3,3,7,41,3,29,3,3,7,47,3,5,3] [(4074991,(Tree.step 4074992 13905092 2 [3,47,13,3,3,7,0,3,3,7,41,3,29,3,3,7,47,3,5,3,7] [(4194271,(Tree.step 4194272 15570231 2 [3,47,13,3,3,7,3,7,3,29,3,3,7,47,3,5,3,7,7] []))])),(4194271,(Tree.step 4194272 13861700 2 [3,47,13,3,3,7,7,3,3,7,3,29,3,3,7,47,3,5,3,7] []))])),(2509861,(Tree.step 2509862 13325909 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3,7,3] [(4074991,(Tree.step 4074992 14791707 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3,7,3,7] [(4194271,(Tree.step 4194272 16561613 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,47,3,7,3,7,3,7] []))])),(4194271,(Tree.step 4194272 14745581 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,29,3,3,7,47,3,7,3,7] []))])),(4074991,(Tree.step 4074992 12550354 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,0,3,1747,3,3,7,5,41,3,29,3,3,7,47,3,7] [(4194271,(Tree.step 4194272 13801828 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,3,7,5,3,29,3,3,7,47,3,7,7] []))])),(4194271,(Tree.step 4194272 12517131 2 [3,47,13,3,3,7,3,13,7,3,3,11,7,3,3,0,3,3,11,3,3,5,3,7,5,3,29,3,3,7,47,3,7] [(9640447,(Tree.step 9640448 12240109 2 [] []))])),(9640447,(Tree.step 9640448 11186984 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node164 : Tree := (Tree.step 1048574 9259424 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,11,3,163,3,7,0,3,0,3,7,3,0,3,3,11,3,3,5,3,11,3,3,0,3,3,0,3,1747,3,5,3,7,3,41,3,11,3,29,3,5,3,7] [(2029567,(Tree.step 2029568 10857289 2 [7,3,47,3,13,3,0,3,7,11,3,13,3,7,3,0,3,11,5,3,11,3,0,3,5,3,0,3,1747,3,5,3,7,5,3,41,3,3,29,3,5,3,7,13,3] [(2113567,node166),(2499943,(Tree.step 2499944 11811588 2 [3,47,13,3,3,7,0,3,3,7,41,3,29,3,3,7,13,3,5,3] [(4194271,(Tree.step 4194272 13081945 2 [3,47,13,3,3,7,3,7,3,29,3,3,7,3,5,3,7] []))])),(2509861,(Tree.step 2509862 12618056 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,13,3,7,3] [(4194271,(Tree.step 4194272 13974183 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,3,7,3,7] []))])),(4194271,(Tree.step 4194272 11846509 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,3,7,5,3,29,3,3,7,3,7] []))])),(2113567,node181),(2499943,(Tree.step 2499944 9837407 2 [3,47,13,3,3,7,3,7,0,3,0,3,3,7,41,3,29,3,3,7,5] [(4074991,(Tree.step 4074992 10730676 2 [3,47,13,3,3,7,0,3,3,7,41,3,29,3,3,7,5,3,7] [(4194271,(Tree.step 4194272 11768945 2 [3,47,13,3,3,7,3,7,3,29,3,3,7,5,3,7,7] []))])),(4194271,(Tree.step 4194272 10703038 2 [3,47,13,3,3,7,7,3,3,7,3,29,3,3,7,5,3,7] []))])),(2509861,(Tree.step 2509862 10510212 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,0,3,3,7,41,3,29,3,3,7,7,3] [(4074991,(Tree.step 4074992 11464017 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,7,3,7] [(4194271,(Tree.step 4194272 12572531 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,7,3,7,7] []))])),(4194271,(Tree.step 4194272 11434507 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,29,3,3,7,7,3,7] []))])),(4074991,(Tree.step 4074992 9991809 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,3,0,3,1747,3,3,7,41,3,29,3,3,7,7] [(4194271,(Tree.step 4194272 10823565 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,3,7,5,3,29,3,3,7,7,7] []))])),(4194271,(Tree.step 4194272 9969384 2 [3,47,13,3,3,7,3,13,7,3,7,3,3,0,3,3,11,3,3,3,7,3,29,3,3,7,7] [(9640447,(Tree.step 9640448 9648045 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node207 : Tree := (Tree.step 2029568 8138831 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,5,3,3,41,3,5,3,29,13,3] [(2113567,(Tree.step 2113568 9892776 2 [3,47,13,3,3,7,11,3,3,7,0,3,3,11,3,0,3,0,3,1747,3,7,41,3,5,3,29,3,13,3,47,3] [(2499943,(Tree.step 2499944 10559451 2 [3,47,13,3,3,7,0,3,3,7,41,3,5,3,29,3,13,3,47,3,5,3] [(4194271,(Tree.step 4194272 11492811 2 [3,47,13,3,3,7,3,7,3,5,3,29,3,3,47,3,5,3,7] []))])),(2509861,(Tree.step 2509862 11234657 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,5,3,29,3,13,3,47,3,7,3] [(4194271,(Tree.step 4194272 12227117 2 [3,47,13,3,3,7,3,11,3,3,7,3,5,3,29,3,3,47,3,7,3,7] []))])),(4194271,(Tree.step 4194272 10654278 2 [3,47,13,3,3,7,3,13,7,3,3,11,3,11,3,3,5,3,7,5,3,5,3,29,3,3,47,3,7] []))])),(2499943,(Tree.step 2499944 8507164 2 [3,47,13,3,3,7,0,3,3,7,41,3,5,3,29,3,13,3,5] [(4194271,(Tree.step 4194272 9146904 2 [3,47,13,3,3,7,3,7,3,5,3,29,3,3,5,7] []))])),(2509861,(Tree.step 2509862 9089649 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,5,3,29,3,13,3,7] [(4194271,(Tree.step 4194272 9772852 2 [3,47,13,3,3,7,3,11,3,3,7,3,5,3,29,3,3,7,7] []))])),(4194271,(Tree.step 4194272 8682305 2 [3,47,13,3,3,7,3,7,3,3,11,3,3,3,7,3,5,3,29,3,3,7] []))])

set_option maxRecDepth 12000 in
private noncomputable def node219 : Tree := (Tree.step 2113568 8619602 2 [3,47,13,3,3,7,11,3,3,7,0,3,3,7,0,3,11,3,3,11,3,0,3,0,3,1747,3,7,41,3,5,3,29,3,47,3] [(2499943,(Tree.step 2499944 9041924 2 [3,47,13,3,3,7,3,7,0,3,0,3,3,7,41,3,5,3,29,3,47,3,5] [(4074991,(Tree.step 4074992 9739010 2 [3,47,13,3,3,7,0,3,3,7,41,3,5,3,29,3,47,3,5,7] [(4194271,(Tree.step 4194272 10527550 2 [3,47,13,3,3,7,3,7,3,5,3,29,3,47,3,5,3,7,7] []))])),(4194271,(Tree.step 4194272 9717704 2 [3,47,13,3,3,7,7,3,3,7,3,5,3,29,3,47,3,5,7] []))])),(2509861,(Tree.step 2509862 9620837 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,0,3,3,7,41,3,5,3,29,3,47,3,7] [(4074991,(Tree.step 4074992 10362187 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,5,3,29,3,47,3,7,3,7] [(4194271,(Tree.step 4194272 11200734 2 [3,47,13,3,3,7,3,11,3,3,7,3,5,3,29,3,47,3,7,3,7,7] []))])),(4194271,(Tree.step 4194272 10339529 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,5,3,29,3,47,3,7,3,7] []))])),(4074991,(Tree.step 4074992 9209944 2 [3,47,13,3,3,7,3,7,3,3,11,3,3,0,3,1747,3,7,41,3,5,3,29,3,47,3,7] [(4194271,(Tree.step 4194272 9866463 2 [3,47,13,3,3,7,3,7,3,3,11,3,3,3,7,3,5,3,29,3,47,3,7,7] []))])),(4194271,(Tree.step 4194272 9192040 2 [3,47,13,3,3,7,3,7,3,7,3,3,3,11,3,3,3,7,3,5,3,29,3,47,3,7] []))])

set_option maxRecDepth 12000 in
private noncomputable def node163 : Tree := (Tree.step 528392 7206594 2 [3,7,3,29,3,13,3,0,3,17,3,11,3,3,163,3,7,0,3,3,0,3,107,3,0,461,3,11,3,3,5,3,5,3,0,3,13,3,0,1747,3,5,3,17,3,41,0,3,5,11,3,29] [(1048573,node164),(2029567,node207),(2113567,node219),(2499943,(Tree.step 2499944 7432835 2 [3,13,3,3,0,0,3,41,5,29,5] [(4074991,(Tree.step 4074992 7931715 2 [3,13,3,0,3,41,5,29,5] [(4194271,(Tree.step 4194272 8485021 2 [3,47,13,3,3,7,3,7,3,5,3,29,3,5,7,7] []))])),(4194271,(Tree.step 4194272 7916604 2 [3,13,3,3,5,29,5] []))])),(2509861,(Tree.step 2509862 7942226 2 [3,13,3,3,0,3,0,3,41,5,29,7] [(4074991,(Tree.step 4074992 8475065 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,5,3,29,3,7,7] [(4194271,(Tree.step 4194272 9066001 2 [3,47,13,3,3,7,3,11,3,3,7,3,5,3,29,3,7,7,7] []))])),(4194271,(Tree.step 4194272 8458926 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,5,3,29,3,7,7] []))])),(4074991,(Tree.step 4074992 7642589 2 [3,13,3,3,7,3,3,3,0,1747,3,41,5,29] [(4194271,(Tree.step 4194272 8119867 2 [3,13,3,3,7,3,3,3,3,5,29] []))])),(4194271,(Tree.step 4194272 7629463 2 [3,13,3,3,7,3,3,3,3,3,5,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node243 : Tree := (Tree.step 2029568 6108145 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,5,3,3,41,5,3,13] [(2113567,(Tree.step 2113568 7252097 2 [3,13,3,11,3,3,7,0,3,3,0,3,0,1747,3,41,3,13,47] [(2499943,(Tree.step 2499944 7484611 2 [3,13,3,0,3,41,3,13,47,5] [(4194271,(Tree.step 4194272 7975366 2 [3,13,3,3,3,47,5] []))])),(2509861,(Tree.step 2509862 7997527 2 [3,13,3,3,0,3,41,3,13,47,7] [(4194271,(Tree.step 4194272 8521686 2 [3,47,13,3,3,7,3,11,3,3,7,3,3,7,3,47,3,7,7] []))])),(4194271,(Tree.step 4194272 7680481 2 [3,13,3,3,7,3,3,3,3,3,47] []))])),(2499943,(Tree.step 2499944 6210109 2 [3,13,3,0,3,41,3,13,5] [(4194271,(Tree.step 4194272 6570415 2 [3,13,3,3,3,5] []))])),(2509861,(Tree.step 2509862 6667692 2 [3,13,3,3,0,3,41,3,13,7] [(4194271,(Tree.step 4194272 7054398 2 [3,13,3,3,3,3,7] []))])),(4194271,(Tree.step 4194272 6431098 2 [3,13,3,3,7,3,3,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node255 : Tree := (Tree.step 2113568 6502576 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,3,0,3,0,1747,3,41,3,47] [(2499943,(Tree.step 2499944 6640209 2 [3,13,3,3,0,0,3,41,3,47,5] [(4074991,(Tree.step 4074992 7035534 2 [3,13,3,0,3,41,3,47,5] [(4194271,(Tree.step 4194272 7467465 2 [3,13,3,3,3,47,5] []))])),(4194271,(Tree.step 4194272 7023642 2 [3,13,3,3,3,47,5] []))])),(2509861,(Tree.step 2509862 7095586 2 [3,13,3,3,0,3,0,3,41,3,47,7] [(4074991,(Tree.step 4074992 7517859 2 [3,13,3,3,0,3,41,3,47,7] [(4194271,(Tree.step 4194272 7979215 2 [3,13,3,3,3,3,47,7] []))])),(4194271,(Tree.step 4194272 7505157 2 [3,13,3,3,3,3,47,7] []))])),(4074991,(Tree.step 4074992 6855461 2 [3,13,3,3,7,3,3,3,0,1747,3,41,3,47] [(4194271,(Tree.step 4194272 7237035 2 [3,13,3,3,7,3,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 6844897 2 [3,13,3,3,7,3,3,3,3,3,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node242 : Tree := (Tree.step 1048574 5533851 2 [3,7,3,29,3,13,3,0,3,3,11,3,163,3,7,0,3,0,3,3,0,3,11,3,3,5,3,3,0,3,3,0,1747,3,5,3,3,41,5,3] [(2029567,node243),(2113567,node255),(2499943,(Tree.step 2499944 5577977 2 [3,13,3,3,0,0,3,41,3,5] [(4074991,(Tree.step 4074992 5875868 2 [3,13,3,0,3,41,3,5] [(4194271,(Tree.step 4194272 6197428 2 [3,13,3,3,3,5] []))])),(4194271,(Tree.step 4194272 5866957 2 [3,13,3,3,3,5] []))])),(2509861,(Tree.step 2509862 5989204 2 [3,13,3,3,0,3,0,3,41,3,7] [(4074991,(Tree.step 4074992 6308946 2 [3,13,3,3,0,3,41,3,7] [(4194271,(Tree.step 4194272 6654082 2 [3,13,3,3,3,3,7] []))])),(4194271,(Tree.step 4194272 6299382 2 [3,13,3,3,3,3,7] []))])),(4074991,(Tree.step 4074992 5805719 2 [3,13,3,3,7,3,3,3,0,1747,3,41,3] [(4194271,(Tree.step 4194272 6096722 2 [3,13,3,3,7,3,3,3,3,3] []))])),(4194271,(Tree.step 4194272 5797619 2 [3,13,3,3,7,3,3,3,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node278 : Tree := (Tree.step 2029568 5086440 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,5,3,3,41,3,5,13] [(2113567,(Tree.step 2113568 5929268 2 [3,13,3,11,3,3,7,0,3,3,0,3,0,1747,3,41,5,13,47] [(2499943,(Tree.step 2499944 6006264 2 [3,13,3,0,3,41,5,13,47,5] [(4194271,(Tree.step 4194272 6318259 2 [3,13,3,3,5,47,5] []))])),(2509861,(Tree.step 2509862 6418388 2 [3,13,3,3,0,3,41,5,13,47,7] [(4194271,(Tree.step 4194272 6751675 2 [3,13,3,3,3,5,47,7] []))])),(4194271,(Tree.step 4194272 6212573 2 [3,13,3,3,7,3,3,3,3,5,47] []))])),(2499943,(Tree.step 2499944 5092971 2 [3,13,3,0,3,41,5,13,5] [(4194271,(Tree.step 4194272 5332802 2 [3,13,3,3,5,5] []))])),(2509861,(Tree.step 2509862 5468596 2 [3,13,3,3,0,3,41,5,13,7] [(4194271,(Tree.step 4194272 5726036 2 [3,13,3,3,3,5,7] []))])),(4194271,(Tree.step 4194272 5308425 2 [3,13,3,3,7,3,3,3,3,5] []))])

set_option maxRecDepth 12000 in
private noncomputable def node290 : Tree := (Tree.step 2113568 5418618 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,3,0,3,0,1747,3,41,5,47] [(2499943,(Tree.step 2499944 5450096 2 [3,13,3,3,0,0,3,41,5,47,5] [(4074991,(Tree.step 4074992 5713601 2 [3,13,3,0,3,41,5,47,5] [(4194271,(Tree.step 4194272 5995218 2 [3,13,3,3,5,47,5] []))])),(4194271,(Tree.step 4194272 5705755 2 [3,13,3,3,5,47,5] []))])),(2509861,(Tree.step 2509862 5824234 2 [3,13,3,3,0,3,0,3,41,5,47,7] [(4074991,(Tree.step 4074992 6105740 2 [3,13,3,3,0,3,41,5,47,7] [(4194271,(Tree.step 4194272 6406587 2 [3,13,3,3,3,5,47,7] []))])),(4194271,(Tree.step 4194272 6097359 2 [3,13,3,3,3,5,47,7] []))])),(4074991,(Tree.step 4074992 5661462 2 [3,13,3,3,7,3,3,3,0,1747,3,41,5,47] [(4194271,(Tree.step 4194272 5919196 2 [3,13,3,3,7,3,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 5654255 2 [3,13,3,3,7,3,3,3,3,3,5,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node162 : Tree := (Tree.step 524288 4681838 2 [3,7,3,3,29,3,13,0,3,0,3,17,3,11,3,163,3,0,3,0,3,107,3,0,461,3,11,17,3,5,3,5,3,0,13,3,0,107,3,5,3,17,3,41,0,3,5] [(528391,node163),(1048573,node242),(2029567,node278),(2113567,node290),(2499943,(Tree.step 2499944 4659881 2 [3,13,3,3,0,0,3,41,5] [(4074991,(Tree.step 4074992 4865969 2 [3,13,3,0,3,41,5] [(4194271,(Tree.step 4194272 5084439 2 [3,13,3,3,5,5] []))])),(4194271,(Tree.step 4194272 4859856 2 [3,13,3,3,5] []))])),(2509861,(Tree.step 2509862 5003691 2 [3,13,3,3,0,3,0,3,41,5] [(4074991,(Tree.step 4074992 5224922 2 [3,13,3,3,0,3,41,5,7] [(4194271,(Tree.step 4194272 5459438 2 [3,13,3,3,3,5,7] []))])),(4194271,(Tree.step 4194272 5218360 2 [3,13,3,3,3,5,7] []))])),(4074991,(Tree.step 4074992 4874974 2 [3,13,3,3,0,3,41,5] [(4194271,(Tree.step 4194272 5078516 2 [3,13,3,3,7,3,3,3,3,5] []))])),(4194271,(Tree.step 4194272 4869261 2 [3,13,3,3,3,3,5] []))])

set_option maxRecDepth 12000 in
private noncomputable def node314 : Tree := (Tree.step 2029568 5073258 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,5,3,3,41,3,29,13] [(2113567,(Tree.step 2113568 5912515 2 [3,13,3,11,3,3,7,0,3,3,0,3,0,1747,3,41,29,13,47] [(2499943,(Tree.step 2499944 5987892 2 [3,13,3,0,3,41,29,13,47,5] [(4194271,(Tree.step 4194272 6297931 2 [3,13,3,3,29,47,5] []))])),(2509861,(Tree.step 2509862 6398761 2 [3,13,3,3,0,3,41,29,13,47,7] [(4194271,(Tree.step 4194272 6729961 2 [3,13,3,3,3,29,47,7] []))])),(4194271,(Tree.step 4194272 6194183 2 [3,13,3,3,7,3,3,3,3,29,47] []))])),(2499943,(Tree.step 2499944 5078778 2 [3,13,3,0,3,41,29,13,5] [(4194271,(Tree.step 4194272 5317243 2 [3,13,3,3,29,5] []))])),(2509861,(Tree.step 2509862 5453362 2 [3,13,3,3,0,3,41,29,13,7] [(4194271,(Tree.step 4194272 5709335 2 [3,13,3,3,3,29,7] []))])),(4194271,(Tree.step 4194272 5294069 2 [3,13,3,3,7,3,3,3,3,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node326 : Tree := (Tree.step 2113568 5404623 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,3,0,3,0,1747,3,41,29,47] [(2499943,(Tree.step 2499944 5434964 2 [3,13,3,3,0,0,3,41,29,47,5] [(4074991,(Tree.step 4074992 5696973 2 [3,13,3,0,3,41,29,47,5] [(4194271,(Tree.step 4194272 5976913 2 [3,13,3,3,29,47,5] []))])),(4194271,(Tree.step 4194272 5689173 2 [3,13,3,3,29,47,5] []))])),(2509861,(Tree.step 2509862 5808068 2 [3,13,3,3,0,3,0,3,41,29,47,7] [(4074991,(Tree.step 4074992 6087976 2 [3,13,3,3,0,3,41,29,47,7] [(4194271,(Tree.step 4194272 6387033 2 [3,13,3,3,3,29,47,7] []))])),(4194271,(Tree.step 4194272 6079644 2 [3,13,3,3,3,29,47,7] []))])),(4074991,(Tree.step 4074992 5646186 2 [3,13,3,3,7,3,3,3,0,1747,3,41,29,47] [(4194271,(Tree.step 4194272 5902500 2 [3,13,3,3,7,3,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 5639018 2 [3,13,3,3,7,3,3,3,3,3,29,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node313 : Tree := (Tree.step 528392 4670667 2 [3,7,3,29,3,13,3,0,3,17,3,11,3,163,3,0,3,0,3,107,3,0,461,3,11,3,5,3,5,3,0,13,3,0,3,5,3,17,3,41,11,3,29] [(2029567,node314),(2113567,node326),(2499943,(Tree.step 2499944 4647997 2 [3,13,3,3,0,0,3,41,29] [(4074991,(Tree.step 4074992 4853012 2 [3,13,3,0,3,41,29] [(4194271,(Tree.step 4194272 5070294 2 [3,13,3,3,29,5] []))])),(4194271,(Tree.step 4194272 4846932 2 [3,13,3,3,29] []))])),(2509861,(Tree.step 2509862 4990934 2 [3,13,3,3,0,3,0,3,41,29] [(4074991,(Tree.step 4074992 5211013 2 [3,13,3,3,0,3,41,29,7] [(4194271,(Tree.step 4194272 5444255 2 [3,13,3,3,3,29,7] []))])),(4194271,(Tree.step 4194272 5204487 2 [3,13,3,3,3,29,7] []))])),(4074991,(Tree.step 4074992 4862864 2 [3,13,3,3,0,3,41,29] [(4194271,(Tree.step 4194272 5065375 2 [3,13,3,3,7,3,3,3,3,29] []))])),(4194271,(Tree.step 4194272 4857180 2 [3,13,3,3,3,3,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node161 : Tree := (Tree.step 524222 3332719 2 [0,3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,17,3,5,5,3,0,3,13,3,107,3,5,17,3] [(524287,node162),(528391,node313),(2029567,(Tree.step 2029568 3548533 2 [7,3,0,11,3,0,5,0,3,5,3] [(2113567,(Tree.step 2113568 4064102 2 [11,3,0,0,13] [(2499943,(Tree.step 2499944 4008529 2 [] [])),(2509861,(Tree.step 2509862 4304446 2 [3,13,3,3,0,3,41,13,47] [(4194271,(Tree.step 4194272 4462362 2 [3,13,3,3,3,47] []))]))])),(2499943,(Tree.step 2499944 3467998 2 [] [])),(2509861,(Tree.step 2509862 3744616 2 [] []))])),(2113567,(Tree.step 2113568 3801602 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3735291 2 [] [])),(2509861,(Tree.step 2509862 4011101 2 [] []))])),(2499943,(Tree.step 2499944 3246128 2 [] [])),(2509861,(Tree.step 2509862 3505098 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node364 : Tree := (Tree.step 2029568 6508758 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,13,3,5,3,3,29,5,3,13] [(2113567,(Tree.step 2113568 7692880 2 [3,13,3,11,3,3,7,0,3,3,0,3,0,1747,3,3,29,3,13,47] [(2499943,(Tree.step 2499944 7969824 2 [3,13,3,0,3,3,29,3,13,47,5] [(4194271,(Tree.step 4194272 8490239 2 [3,47,13,3,3,7,137,3,7,29,3,3,7,3,47,3,5,7] []))])),(2509861,(Tree.step 2509862 8480560 2 [3,47,13,3,3,7,3,11,3,0,3,3,137,3,7,29,3,3,7,13,3,47,3,7] [(4194271,(Tree.step 4194272 9034085 2 [3,47,13,3,3,7,3,11,3,137,3,7,29,3,3,7,3,47,3,7,7] []))])),(4194271,(Tree.step 4194272 8145613 2 [3,13,3,3,7,3,3,3,3,29,3,3,47] []))])),(2499943,(Tree.step 2499944 6647100 2 [3,13,3,0,3,3,29,3,13,5] [(4194271,(Tree.step 4194272 7031352 2 [3,13,3,3,29,3,5] []))])),(2509861,(Tree.step 2509862 7102947 2 [3,13,3,3,0,3,3,29,3,13,7] [(4194271,(Tree.step 4194272 7513393 2 [3,13,3,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 6851747 2 [3,13,3,3,7,3,3,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node376 : Tree := (Tree.step 2113568 6900307 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,3,0,3,0,1747,3,3,29,3,47] [(2499943,(Tree.step 2499944 7073770 2 [3,13,3,3,0,0,3,3,29,3,47,5] [(4074991,(Tree.step 4074992 7493374 2 [3,13,3,0,3,3,29,3,47,5] [(4194271,(Tree.step 4194272 7951638 2 [3,13,3,3,29,3,47,5] []))])),(4194271,(Tree.step 4194272 7480755 2 [3,13,3,3,29,3,47,5] []))])),(2509861,(Tree.step 2509862 7527427 2 [3,13,3,3,0,3,0,3,3,29,3,47,7] [(4074991,(Tree.step 4074992 7973771 2 [3,13,3,3,0,3,3,29,3,47,7] [(4194271,(Tree.step 4194272 8461216 2 [3,47,13,3,3,7,3,11,3,137,3,7,29,3,3,7,47,3,7,7,7] []))])),(4194271,(Tree.step 4194272 7960347 2 [3,13,3,3,3,29,3,47,7] []))])),(4074991,(Tree.step 4074992 7273534 2 [3,13,3,3,7,3,3,3,0,1747,3,3,29,3,47] [(4194271,(Tree.step 4194272 7676960 2 [3,13,3,3,7,3,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 7262363 2 [3,13,3,3,7,3,3,3,3,3,29,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node363 : Tree := (Tree.step 1048574 5898550 2 [3,7,3,29,3,13,3,0,3,3,11,3,163,3,7,0,3,0,3,3,0,3,11,3,3,5,3,3,0,3,3,0,1747,13,3,3,5,3,11,3,29,5,3] [(2029567,node364),(2113567,node376),(2499943,(Tree.step 2499944 5972584 2 [3,13,3,3,0,0,3,3,29,3,5] [(4074991,(Tree.step 4074992 6290508 2 [3,13,3,0,3,3,29,3,5] [(4194271,(Tree.step 4194272 6633574 2 [3,13,3,3,29,3,5] []))])),(4194271,(Tree.step 4194272 6280999 2 [3,13,3,3,29,3,5] []))])),(2509861,(Tree.step 2509862 6382408 2 [3,13,3,3,0,3,0,3,3,29,3,7] [(4074991,(Tree.step 4074992 6722030 2 [3,13,3,3,0,3,3,29,3,7] [(4194271,(Tree.step 4194272 7088498 2 [3,13,3,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 6711873 2 [3,13,3,3,3,29,3,7] []))])),(4074991,(Tree.step 4074992 6187465 2 [3,13,3,3,7,3,3,3,0,1747,3,3,29,3] [(4194271,(Tree.step 4194272 6496623 2 [3,13,3,3,7,3,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 6178858 2 [3,13,3,3,7,3,3,3,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node399 : Tree := (Tree.step 2029568 5422909 2 [7,3,3,13,0,3,11,3,3,7,0,3,5,3,0,3,3,0,1747,13,3,5,3,3,5,3,29,13] [(2113567,(Tree.step 2113568 6293679 2 [3,13,3,11,3,3,7,0,3,3,0,3,0,1747,3,3,5,29,13,47] [(2499943,(Tree.step 2499944 6400532 2 [3,13,3,0,3,3,5,29,13,47,5] [(4194271,(Tree.step 4194272 6731920 2 [3,13,3,3,5,29,47,5] []))])),(2509861,(Tree.step 2509862 6811246 2 [3,13,3,3,0,3,3,5,29,13,47,7] [(4194271,(Tree.step 4194272 7163778 2 [3,13,3,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 6593491 2 [3,13,3,3,7,3,3,3,3,5,29,47] []))])),(2499943,(Tree.step 2499944 5454737 2 [3,13,3,0,3,3,5,29,13,5] [(4194271,(Tree.step 4194272 5710843 2 [3,13,3,3,5,29,5] []))])),(2509861,(Tree.step 2509862 5829192 2 [3,13,3,3,0,3,3,5,29,13,7] [(4194271,(Tree.step 4194272 6102794 2 [3,13,3,3,3,5,29,7] []))])),(4194271,(Tree.step 4194272 5658929 2 [3,13,3,3,7,3,3,3,3,5,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node411 : Tree := (Tree.step 2113568 5753067 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,3,0,3,0,1747,3,3,5,29,47] [(2499943,(Tree.step 2499944 5809527 2 [3,13,3,3,0,0,3,3,5,29,47,5] [(4074991,(Tree.step 4074992 6089580 2 [3,13,3,0,3,3,5,29,47,5] [(4194271,(Tree.step 4194272 6388797 2 [3,13,3,3,5,29,47,5] []))])),(4194271,(Tree.step 4194272 6081243 2 [3,13,3,3,5,29,47,5] []))])),(2509861,(Tree.step 2509862 6182504 2 [3,13,3,3,0,3,0,3,3,5,29,47,7] [(4074991,(Tree.step 4074992 6480443 2 [3,13,3,3,0,3,3,5,29,47,7] [(4194271,(Tree.step 4194272 6798763 2 [3,13,3,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 6471574 2 [3,13,3,3,3,5,29,47,7] []))])),(4074991,(Tree.step 4074992 6010193 2 [3,13,3,3,7,3,3,3,0,1747,3,3,5,29,47] [(4194271,(Tree.step 4194272 6283019 2 [3,13,3,3,7,3,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 6002563 2 [3,13,3,3,7,3,3,3,3,3,5,29,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node362 : Tree := (Tree.step 528392 4992589 2 [3,7,3,29,3,13,3,0,3,17,3,11,3,3,163,3,0,3,0,3,107,3,0,461,3,11,3,3,5,3,5,3,0,13,3,0,1747,3,13,3,3,5,3,0,3,5,11,3,29] [(1048573,node363),(2029567,node399),(2113567,node411),(2499943,(Tree.step 2499944 4992086 2 [3,13,3,3,0,0,3,3,5,29] [(4074991,(Tree.step 4074992 5212269 2 [3,13,3,0,3,3,5,29,5] [(4194271,(Tree.step 4194272 5445625 2 [3,13,3,3,5,29,5] []))])),(4194271,(Tree.step 4194272 5205739 2 [3,13,3,3,5,29,5] []))])),(2509861,(Tree.step 2509862 5334916 2 [3,13,3,3,0,3,0,3,3,5,29,7] [(4074991,(Tree.step 4074992 5570153 2 [3,13,3,3,0,3,3,5,29,7] [(4194271,(Tree.step 4194272 5819457 2 [3,13,3,3,3,5,29,7] []))])),(4194271,(Tree.step 4194272 5563177 2 [3,13,3,3,3,5,29,7] []))])),(4074991,(Tree.step 4074992 5198024 2 [3,13,3,3,7,3,3,3,0,1747,3,3,5,29] [(4194271,(Tree.step 4194272 5414483 2 [3,13,3,3,7,3,3,3,3,5,29] []))])),(4194271,(Tree.step 4194272 5191948 2 [3,13,3,3,7,3,3,3,3,3,5,29] []))])

set_option maxRecDepth 12000 in
private noncomputable def node435 : Tree := (Tree.step 2029568 4357399 2 [7,3,3,13,0,3,11,3,0,5,3,0,3,0,13,3,5,3,5,3,13] [(2113567,(Tree.step 2113568 5014385 2 [3,13,3,11,3,3,7,0,3,0,3,0,1747,3,3,3,13,47] [(2499943,(Tree.step 2499944 5015388 2 [3,13,3,0,3,3,3,13,47,5] [(4194271,(Tree.step 4194272 5231083 2 [3,13,3,3,3,47,5] []))])),(2509861,(Tree.step 2509862 5359811 2 [3,13,3,3,0,3,3,3,13,47,7] [(4194271,(Tree.step 4194272 5590253 2 [3,13,3,3,3,3,47,7] []))])),(4194271,(Tree.step 4194272 5215524 2 [3,13,3,3,7,3,3,3,3,3,47] []))])),(2499943,(Tree.step 2499944 4316314 2 [3,13,3,0,3,3,3,13] [(4194271,(Tree.step 4194272 4487348 2 [3,13,3,3,3] []))])),(2509861,(Tree.step 2509862 4634869 2 [3,13,3,3,0,3,3,3,13] [(4194271,(Tree.step 4194272 4818478 2 [3,13,3,3,3,3] []))])),(4194271,(Tree.step 4194272 4519298 2 [3,13,3,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node447 : Tree := (Tree.step 2113568 4644244 2 [3,13,3,11,3,0,3,0,11,3,0,0,3,3,3,47] [(2499943,(Tree.step 2499944 4621573 2 [3,13,3,3,0,0,3,3,3,47] [(4074991,(Tree.step 4074992 4809669 2 [3,13,3,0,3,3,3,47] [(4194271,(Tree.step 4194272 5007683 2 [3,13,3,3,3,47,5] []))])),(4194271,(Tree.step 4194272 4804109 2 [3,13,3,3,3,47] []))])),(2509861,(Tree.step 2509862 4939057 2 [3,13,3,3,0,3,0,3,3,3,47] [(4074991,(Tree.step 4074992 5140022 2 [3,13,3,3,0,3,3,3,47,7] [(4194271,(Tree.step 4194272 5351580 2 [3,13,3,3,3,3,47,7] []))])),(4194271,(Tree.step 4194272 5134081 2 [3,13,3,3,3,3,47,7] []))])),(4074991,(Tree.step 4074992 4821503 2 [3,13,3,3,0,3,3,3,47] [(4194271,(Tree.step 4194272 5007180 2 [3,13,3,3,7,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 4816276 2 [3,13,3,3,3,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node361 : Tree := (Tree.step 524288 3579480 2 [3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,17,3,5,5,3,0,13,3,3,13,107,3,5,0,3] [(528391,node362),(1048573,(Tree.step 1048574 4057044 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,13,3,5,5] [(2029567,node435),(2113567,node447),(2499943,(Tree.step 2499944 4001155 2 [] [])),(2509861,(Tree.step 2509862 4296530 2 [3,13,3,3,0,3,0,3,3,3] [(4074991,(Tree.step 4074992 4458634 2 [3,13,3,3,0,3,3,3] [(4194271,(Tree.step 4194272 4628289 2 [3,13,3,3,3,3] []))])),(4194271,(Tree.step 4194272 4453855 2 [3,13,3,3,3,3] []))]))])),(2029567,(Tree.step 2029568 3811266 2 [7,3,0,11,3,0,5,0,3,13,5,3] [(2113567,(Tree.step 2113568 4344238 2 [3,13,3,11,3,0,3,0,0,3,3,5,13,47] [(2499943,(Tree.step 2499944 4305303 2 [3,13,3,0,3,3,5,13,47] [(4194271,(Tree.step 4194272 4463283 2 [3,13,3,3,5,47] []))])),(2509861,(Tree.step 2509862 4601140 2 [3,13,3,3,0,3,3,5,13,47] [(4194271,(Tree.step 4194272 4769934 2 [3,13,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 4494402 2 [3,13,3,3,3,5,47] []))])),(2499943,(Tree.step 2499944 3745313 2 [] [])),(2509861,(Tree.step 2509862 4021861 2 [] []))])),(2113567,(Tree.step 2113568 4063653 2 [11,3,0,3,11,0] [(2499943,(Tree.step 2499944 4011845 2 [] [])),(2509861,(Tree.step 2509862 4287586 2 [3,13,3,3,0,3,0,3,3,5,47] [(4074991,(Tree.step 4074992 4438223 2 [3,13,3,3,0,3,3,5,47] [(4194271,(Tree.step 4194272 4595072 2 [3,13,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 4433793 2 [3,13,3,3,3,5,47] []))]))])),(2499943,(Tree.step 2499944 3505708 2 [] [])),(2509861,(Tree.step 2509862 3764617 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node481 : Tree := (Tree.step 528392 3572947 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,3,5,5,3,0,13,3,3,13,3,5,11,3] [(2029567,(Tree.step 2029568 3803860 2 [7,3,0,11,3,0,5,0,3,13,5,3] [(2113567,(Tree.step 2113568 4335238 2 [3,13,3,11,3,0,3,0,0,3,3,29,13,47] [(2499943,(Tree.step 2499944 4295855 2 [3,13,3,0,3,3,29,13,47] [(4194271,(Tree.step 4194272 4453130 2 [3,13,3,3,29,47] []))])),(2509861,(Tree.step 2509862 4591045 2 [3,13,3,3,0,3,3,29,13,47] [(4194271,(Tree.step 4194272 4759086 2 [3,13,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 4484770 2 [3,13,3,3,3,29,47] []))])),(2499943,(Tree.step 2499944 3737632 2 [] [])),(2509861,(Tree.step 2509862 4013615 2 [] []))])),(2113567,(Tree.step 2113568 4055777 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 4003640 2 [] [])),(2509861,(Tree.step 2509862 4278819 2 [3,13,3,3,0,3,0,3,3,29,47] [(4074991,(Tree.step 4074992 4428830 2 [3,13,3,3,0,3,3,29,47] [(4194271,(Tree.step 4194272 4585004 2 [3,13,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 4424419 2 [3,13,3,3,3,29,47] []))]))])),(2499943,(Tree.step 2499944 3498977 2 [] [])),(2509861,(Tree.step 2509862 3757391 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node160 : Tree := (Tree.step 263168 2697551 2 [0,3,7,3,29,3,3,0,3,0,3,17,3,11,17,3,163,3,0,67,3,0,3,107,3,3,461,3,11,17,3,5,5,3,0,3,13,3,0,3,13,107,3,5] [(524221,node161),(524287,node361),(528391,node481),(2029567,(Tree.step 2029568 2837218 2 [7,3,0,11,3,0,5,0,3,13,5] [(2113567,(Tree.step 2113568 3206818 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3123834 2 [] [])),(2509861,(Tree.step 2509862 3354615 2 [] []))])),(2499943,(Tree.step 2499944 2742324 2 [] [])),(2509861,(Tree.step 2509862 2961196 2 [] []))])),(2113567,(Tree.step 2113568 3041124 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2955361 2 [] [])),(2509861,(Tree.step 2509862 3173727 2 [] []))])),(2499943,(Tree.step 2499944 2601709 2 [] [])),(2509861,(Tree.step 2509862 2809383 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node514 : Tree := (Tree.step 2029568 4357573 2 [7,3,3,13,0,3,11,3,0,5,3,0,3,0,3,41,3,29,5,3,13] [(2113567,(Tree.step 2113568 5014600 2 [3,13,3,11,3,3,7,0,3,0,3,0,1747,41,29,3,13,47] [(2499943,(Tree.step 2499944 5015618 2 [3,13,3,0,41,29,3,13,47,5] [(4194271,(Tree.step 4194272 5231334 2 [3,13,3,29,3,47,5] []))])),(2509861,(Tree.step 2509862 5360057 2 [3,13,3,3,0,41,29,3,13,47,7] [(4194271,(Tree.step 4194272 5590521 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 5215757 2 [3,13,3,3,7,3,3,3,29,3,47] []))])),(2499943,(Tree.step 2499944 4316497 2 [3,13,3,0,41,29,3,13] [(4194271,(Tree.step 4194272 4487546 2 [3,13,3,29,3] []))])),(2509861,(Tree.step 2509862 4635066 2 [3,13,3,3,0,41,29,3,13] [(4194271,(Tree.step 4194272 4818690 2 [3,13,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4519485 2 [3,13,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node526 : Tree := (Tree.step 2113568 4644429 2 [3,13,3,11,3,0,3,0,11,3,0,0,41,29,3,47] [(2499943,(Tree.step 2499944 4621769 2 [3,13,3,3,0,0,41,29,3,47] [(4074991,(Tree.step 4074992 4809881 2 [3,13,3,0,41,29,3,47] [(4194271,(Tree.step 4194272 5007913 2 [3,13,3,29,3,47,5] []))])),(4194271,(Tree.step 4194272 4804320 2 [3,13,3,29,3,47] []))])),(2509861,(Tree.step 2509862 4939266 2 [3,13,3,3,0,3,0,41,29,3,47] [(4074991,(Tree.step 4074992 5140248 2 [3,13,3,3,0,41,29,3,47,7] [(4194271,(Tree.step 4194272 5351825 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 5134307 2 [3,13,3,3,29,3,47,7] []))])),(4074991,(Tree.step 4074992 4821702 2 [3,13,3,3,0,41,29,3,47] [(4194271,(Tree.step 4194272 5007394 2 [3,13,3,3,7,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4816474 2 [3,13,3,3,29,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node512 : Tree := (Tree.step 528392 3579597 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,3,5,5,3,0,13,3,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 4057195 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,3,11,3,5] [(2029567,node514),(2113567,node526),(2499943,(Tree.step 2499944 4001312 2 [] [])),(2509861,(Tree.step 2509862 4296699 2 [3,13,3,3,0,3,0,41,29,3] [(4074991,(Tree.step 4074992 4458816 2 [3,13,3,3,0,41,29,3] [(4194271,(Tree.step 4194272 4628485 2 [3,13,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4454037 2 [3,13,3,3,29,3] []))]))])),(2029567,(Tree.step 2029568 3811399 2 [7,3,0,11,3,0,5,0,3,3,3,3] [(2113567,(Tree.step 2113568 4344400 2 [3,13,3,11,3,0,3,0,0,41,5,29,13,47] [(2499943,(Tree.step 2499944 4305472 2 [3,13,3,0,41,5,29,13,47] [(4194271,(Tree.step 4194272 4463465 2 [3,13,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4601321 2 [3,13,3,3,0,41,5,29,13,47] [(4194271,(Tree.step 4194272 4770129 2 [3,13,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4494575 2 [3,13,3,3,5,29,47] []))])),(2499943,(Tree.step 2499944 3745450 2 [] [])),(2509861,(Tree.step 2509862 4022009 2 [] []))])),(2113567,(Tree.step 2113568 4063795 2 [11,3,0,3,11,0] [(2499943,(Tree.step 2499944 4011992 2 [] [])),(2509861,(Tree.step 2509862 4287743 2 [3,13,3,3,0,3,0,41,5,29,47] [(4074991,(Tree.step 4074992 4438392 2 [3,13,3,3,0,41,5,29,47] [(4194271,(Tree.step 4194272 4595253 2 [3,13,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4433961 2 [3,13,3,3,5,29,47] []))]))])),(2499943,(Tree.step 2499944 3505829 2 [] [])),(2509861,(Tree.step 2509862 3764746 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node560 : Tree := (Tree.step 1048574 2986618 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,3,5] [(2029567,(Tree.step 2029568 3158777 2 [7,3,0,11,3,0,5,0,3,3,5] [(2113567,(Tree.step 2113568 3591563 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3518158 2 [] [])),(2509861,(Tree.step 2509862 3777984 2 [] []))])),(2499943,(Tree.step 2499944 3068388 2 [] [])),(2509861,(Tree.step 2509862 3313215 2 [] []))])),(2113567,(Tree.step 2113568 3385005 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3305913 2 [] [])),(2509861,(Tree.step 2509862 3550107 2 [] []))])),(2499943,(Tree.step 2499944 2893413 2 [] [])),(2509861,(Tree.step 2509862 3124314 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node511 : Tree := (Tree.step 524288 2701621 2 [3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,17,3,5,5,3,0,13,3,17,3,0,3] [(528391,node512),(1048573,node560),(2029567,(Tree.step 2029568 2841721 2 [7,3,0,11,3,0,5,0,3,3,3] [(2113567,(Tree.step 2113568 3212174 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3129294 2 [] [])),(2509861,(Tree.step 2509862 3360477 2 [] []))])),(2499943,(Tree.step 2499944 2746868 2 [] [])),(2509861,(Tree.step 2509862 2966102 2 [] []))])),(2113567,(Tree.step 2113568 3045941 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2960248 2 [] [])),(2509861,(Tree.step 2509862 3178974 2 [] []))])),(2499943,(Tree.step 2499944 2605798 2 [] [])),(2509861,(Tree.step 2509862 2813798 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node583 : Tree := (Tree.step 528392 2697623 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,3,5,5,3,0,13,3,17,3,11,3] [(2029567,(Tree.step 2029568 2837297 2 [7,3,0,11,3,0,5,0,3,3,3] [(2113567,(Tree.step 2113568 3206912 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3123930 2 [] [])),(2509861,(Tree.step 2509862 3354718 2 [] []))])),(2499943,(Tree.step 2499944 2742404 2 [] [])),(2509861,(Tree.step 2509862 2961282 2 [] []))])),(2113567,(Tree.step 2113568 3041209 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2955447 2 [] [])),(2509861,(Tree.step 2509862 3173820 2 [] []))])),(2499943,(Tree.step 2499944 2601781 2 [] [])),(2509861,(Tree.step 2509862 2809461 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node510 : Tree := (Tree.step 524222 2100604 2 [0,3,7,3,29,0,3,17,3,3,163,3,0,107,3,461,3,17,3,5,3,3,13,3,17,3] [(524287,node511),(528391,node583),(2029567,(Tree.step 2029568 2191325 2 [7,3,0,5,3,3] [(2113567,(Tree.step 2113568 2469024 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node599 : Tree := (Tree.step 1048574 3202516 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,13,11,3,5] [(2029567,(Tree.step 2029568 3386795 2 [7,3,0,11,3,0,5,0,3,13,3,5] [(2113567,(Tree.step 2113568 3832111 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3771364 2 [] [])),(2509861,(Tree.step 2509862 4030629 2 [] []))])),(2499943,(Tree.step 2499944 3307746 2 [] [])),(2509861,(Tree.step 2509862 3552076 2 [] []))])),(2113567,(Tree.step 2113568 3612106 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3544261 2 [] [])),(2509861,(Tree.step 2509862 3787961 2 [] []))])),(2499943,(Tree.step 2499944 3119450 2 [] [])),(2509861,(Tree.step 2509862 3349908 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node598 : Tree := (Tree.step 528392 2897376 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,3,5,5,3,0,13,3,3,13,0,3,11,3] [(1048573,node599),(2029567,(Tree.step 2029568 3047390 2 [7,3,0,11,3,0,5,0,3,13,3,3] [(2113567,(Tree.step 2113568 3427986 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3355239 2 [] [])),(2509861,(Tree.step 2509862 3585978 2 [] []))])),(2499943,(Tree.step 2499944 2961718 2 [] [])),(2509861,(Tree.step 2509862 3180552 2 [] []))])),(2113567,(Tree.step 2113568 3250865 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3174285 2 [] [])),(2509861,(Tree.step 2509862 3392614 2 [] []))])),(2499943,(Tree.step 2499944 2809853 2 [] [])),(2509861,(Tree.step 2509862 3017493 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node622 : Tree := (Tree.step 1048574 2466224 2 [3,7,29,3,3,0,3,163,0,3,3,11,3,5,3,3,13,5] [(2029567,(Tree.step 2029568 2582448 2 [7,3,0,11,3,0,5,0,3,13,5] [(2113567,(Tree.step 2113568 2905210 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2817767 2 [] [])),(2509861,(Tree.step 2509862 3025991 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2684759 2 [] []))])),(2113567,(Tree.step 2113568 2768555 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2679962 2 [] [])),(2509861,(Tree.step 2509862 2878026 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node597 : Tree := (Tree.step 524288 2268606 2 [3,7,3,29,3,0,3,0,17,3,3,163,3,0,107,3,461,3,17,3,5,5,3,13,3,3,13,0,3] [(528391,node598),(1048573,node622),(2029567,(Tree.step 2029568 2366580 2 [7,3,0,5,3,13,3] [(2113567,(Tree.step 2113568 2651856 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2562708 2 [] [])),(2509861,(Tree.step 2509862 2752125 2 [] []))]))])),(2113567,(Tree.step 2113568 2537526 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2629187 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node159 : Tree := (Tree.step 262112 1810424 2 [3,0,3,0,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,3,17,3,5,3,11,3,13,0,3] [(263167,node160),(524221,node510),(524287,node597),(528391,(Tree.step 528392 2265786 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,3,5,5,3,13,3,3,13,11,3] [(2029567,(Tree.step 2029568 2363511 2 [7,3,0,5,3,13,3] [(2113567,(Tree.step 2113568 2648268 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2559110 2 [] [])),(2509861,(Tree.step 2509862 2748261 2 [] []))]))])),(2113567,(Tree.step 2113568 2534241 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2625660 2 [] []))]))]))])

set_option maxRecDepth 12000 in
private noncomputable def node653 : Tree := (Tree.step 2096894 4337307 2 [7,3,3,13,0,3,11,3,0,5,3,0,3,0,5,3,3,29,5,3,13,5] [(2113567,(Tree.step 2113568 4944442 2 [3,13,3,11,3,0,3,0,0,3,29,3,13,5,47] [(2499943,(Tree.step 2499944 4940907 2 [3,13,3,0,3,29,3,13,5,47] [(4194271,(Tree.step 4194272 5136080 2 [3,13,3,3,29,3,47,5] []))])),(2509861,(Tree.step 2509862 5258350 2 [3,13,3,3,0,3,29,3,13,5,47,7] [(4194271,(Tree.step 4194272 5466008 2 [3,13,3,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 5127615 2 [3,13,3,3,7,3,3,3,3,29,3,47] []))])),(2499943,(Tree.step 2499944 4298026 2 [3,13,3,0,3,29,3,13,5] [(4194271,(Tree.step 4194272 4455463 2 [3,13,3,3,29,3] []))])),(2509861,(Tree.step 2509862 4593365 2 [3,13,3,3,0,3,29,3,13,5] [(4194271,(Tree.step 4194272 4761579 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4486984 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node652 : Tree := (Tree.step 2029568 4066007 2 [7,3,0,11,3,0,5,0,3,5,3,0,5,13] [(2096893,node653),(2113567,(Tree.step 2113568 4614703 2 [3,13,3,11,3,0,3,0,0,3,29,3,3,13,47] [(2499943,(Tree.step 2499944 4591880 2 [3,13,3,0,3,29,3,3,13,47] [(4194271,(Tree.step 4194272 4759984 2 [3,13,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 4886986 2 [3,13,3,3,0,3,29,3,3,13,47] [(4194271,(Tree.step 4194272 5065850 2 [3,13,3,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 4773866 2 [3,13,3,3,3,29,3,47] []))])),(2499943,(Tree.step 2499944 4014297 2 [] [])),(2509861,(Tree.step 2509862 4290206 2 [3,13,3,3,0,3,29,3,3,13] [(4194271,(Tree.step 4194272 4436595 2 [3,13,3,3,3,29,3] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node675 : Tree := (Tree.step 2113568 4604517 2 [3,13,3,11,3,0,3,0,11,3,0,0,3,29,3,5,47] [(2499943,(Tree.step 2499944 4581145 2 [3,13,3,3,0,0,3,29,3,5,47] [(4074991,(Tree.step 4074992 4753531 2 [3,13,3,0,3,29,3,5,47] [(4194271,(Tree.step 4194272 4933911 2 [3,13,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4748450 2 [3,13,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 4875564 2 [3,13,3,3,0,3,0,3,29,3,5,47] [(4074991,(Tree.step 4074992 5058984 2 [3,13,3,3,0,3,29,3,5,47,7] [(4194271,(Tree.step 4194272 5250907 2 [3,13,3,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 5053577 2 [3,13,3,3,3,29,3,47,7] []))])),(4074991,(Tree.step 4074992 4767769 2 [3,13,3,3,0,3,29,3,5,47] [(4194271,(Tree.step 4194272 4937860 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4762966 2 [3,13,3,3,3,29,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node692 : Tree := (Tree.step 2113568 4317241 2 [3,13,3,11,3,0,3,0,11,3,0,0,3,29,3,3,47] [(2499943,(Tree.step 2499944 4279544 2 [3,13,3,3,0,0,3,29,3,3,47] [(4074991,(Tree.step 4074992 4429607 2 [3,13,3,0,3,29,3,3,47] [(4194271,(Tree.step 4194272 4585838 2 [3,13,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4425195 2 [3,13,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 4554650 2 [3,13,3,3,0,3,0,3,29,3,3,47] [(4074991,(Tree.step 4074992 4714323 2 [3,13,3,3,0,3,29,3,3,47] [(4194271,(Tree.step 4194272 4880556 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4709628 2 [3,13,3,3,3,29,3,47] []))])),(4074991,(Tree.step 4074992 4460441 2 [3,13,3,3,0,3,29,3,3,47] [(4194271,(Tree.step 4194272 4608969 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4456237 2 [3,13,3,3,3,29,3,47] []))])

set_option maxRecDepth 12000 in
private noncomputable def node651 : Tree := (Tree.step 1048574 3819191 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,3,5,11,3,0,5] [(2029567,node652),(2096893,(Tree.step 2096894 4057588 2 [7,3,0,11,3,0,11,5,0,3,5,3,5] [(2113567,node675),(2499943,(Tree.step 2499944 4005526 2 [] [])),(2509861,(Tree.step 2509862 4280834 2 [3,13,3,3,0,3,0,3,29,3,5] [(4074991,(Tree.step 4074992 4430989 2 [3,13,3,3,0,3,29,3,5] [(4194271,(Tree.step 4194272 4587318 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4426573 2 [3,13,3,3,3,29,3] []))]))])),(2113567,node692),(2499943,(Tree.step 2499944 3757989 2 [] [])),(2509861,(Tree.step 2509862 4016337 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node706 : Tree := (Tree.step 2029568 3613954 2 [7,3,0,11,3,0,5,0,3,5,3,3,0] [(2096893,(Tree.step 2096894 3826703 2 [7,3,0,11,3,0,5,0,3,5,3,3] [(2113567,(Tree.step 2113568 4326260 2 [3,13,3,11,3,0,3,0,0,3,5,29,13,5,47] [(2499943,(Tree.step 2499944 4288980 2 [3,13,3,0,3,5,29,13,5,47] [(4194271,(Tree.step 4194272 4435284 2 [3,13,3,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4564689 2 [3,13,3,3,0,3,5,29,13,5,47] [(4194271,(Tree.step 4194272 4720363 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4465847 2 [3,13,3,3,3,5,29,47] []))])),(2499943,(Tree.step 2499944 3765765 2 [] [])),(2509861,(Tree.step 2509862 4024646 2 [] []))])),(2113567,(Tree.step 2113568 4071696 2 [11,3,0,0,13] [(2499943,(Tree.step 2499944 4023507 2 [] [])),(2509861,(Tree.step 2509862 4282209 2 [3,13,3,3,0,3,5,29,3,13,47] [(4194271,(Tree.step 4194272 4418923 2 [3,13,3,3,3,5,29,47] []))]))])),(2499943,(Tree.step 2499944 3546163 2 [] [])),(2509861,(Tree.step 2509862 3789993 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node650 : Tree := (Tree.step 1048448 3417644 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,13,3,3,5,0,3,11,3,0] [(1048573,node651),(2029567,node706),(2096893,(Tree.step 2096894 3607301 2 [7,3,0,11,3,0,11,5,0,3,5,3,3] [(2113567,(Tree.step 2113568 4063764 2 [11,3,0,3,11,0] [(2499943,(Tree.step 2499944 4015262 2 [] [])),(2509861,(Tree.step 2509862 4273436 2 [3,13,3,3,0,3,0,3,5,29,5,47] [(4074991,(Tree.step 4074992 4413698 2 [3,13,3,3,0,3,5,29,5,47] [(4194271,(Tree.step 4194272 4559079 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4409582 2 [3,13,3,3,3,5,29,47] []))]))])),(2499943,(Tree.step 2499944 3539316 2 [] [])),(2509861,(Tree.step 2509862 3782677 2 [] []))])),(2113567,(Tree.step 2113568 3838349 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3781670 2 [] [])),(2509861,(Tree.step 2509862 4024872 2 [] []))])),(2499943,(Tree.step 2499944 3344648 2 [] [])),(2509861,(Tree.step 2509862 3574662 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node736 : Tree := (Tree.step 1048574 3417600 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,353,3,3,5,3,0,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 3613906 2 [7,3,0,11,3,0,3,3,5,0,3,5,3,5] [(2113567,(Tree.step 2113568 4071638 2 [11,3,0,3,0,13] [(2499943,(Tree.step 2499944 4023447 2 [] [])),(2509861,(Tree.step 2509862 4282145 2 [3,13,3,7,3,3,0,3,29,3,13,47] [(4194271,(Tree.step 4194272 4418855 2 [3,13,3,3,3,3,29,3,47] []))]))])),(2499943,(Tree.step 2499944 3546113 2 [] [])),(2509861,(Tree.step 2509862 3789940 2 [] []))])),(2113567,(Tree.step 2113568 3838298 2 [11,3,0,11,3,0] [(2499943,(Tree.step 2499944 3781617 2 [] [])),(2509861,(Tree.step 2509862 4024816 2 [] []))])),(2499943,(Tree.step 2499944 3344604 2 [] [])),(2509861,(Tree.step 2509862 3574614 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node649 : Tree := (Tree.step 528392 3092465 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,0,3,3,353,3,3,5,5,3,0,13,3,3,5,0,3,11,3] [(1048447,node650),(1048573,node736),(2029567,(Tree.step 2029568 3252322 2 [7,3,0,11,3,0,3,3,5,0,3,5,3,3] [(2113567,(Tree.step 2113568 3642979 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3580292 2 [] [])),(2509861,(Tree.step 2509862 3810583 2 [] []))])),(2499943,(Tree.step 2499944 3175771 2 [] [])),(2509861,(Tree.step 2509862 3394201 2 [] []))])),(2113567,(Tree.step 2113568 3455051 2 [11,3,0,11,3,0] [(2499943,(Tree.step 2499944 3387525 2 [] [])),(2509861,(Tree.step 2509862 3605451 2 [] []))])),(2499943,(Tree.step 2499944 3013189 2 [] [])),(2509861,(Tree.step 2509862 3220465 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node762 : Tree := (Tree.step 2029568 3047269 2 [7,3,0,11,3,0,5,0,3,5,0,5] [(2096893,(Tree.step 2096894 3208027 2 [7,3,0,11,3,0,5,0,3,5,5] [(2113567,(Tree.step 2113568 3618666 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3551013 2 [] [])),(2509861,(Tree.step 2509862 3795176 2 [] []))])),(2499943,(Tree.step 2499944 3125067 2 [] [])),(2509861,(Tree.step 2509862 3355939 2 [] []))])),(2113567,(Tree.step 2113568 3427843 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3355092 2 [] [])),(2509861,(Tree.step 2509862 3585822 2 [] []))])),(2499943,(Tree.step 2499944 2961595 2 [] [])),(2509861,(Tree.step 2509862 3180421 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node761 : Tree := (Tree.step 1048574 2897267 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,3,5,0,5] [(2029567,node762),(2096893,(Tree.step 2096894 3042212 2 [7,3,0,11,3,0,11,5,0,3,5,5] [(2113567,(Tree.step 2113568 3421858 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3348963 2 [] [])),(2509861,(Tree.step 2509862 3579272 2 [] []))])),(2499943,(Tree.step 2499944 2956465 2 [] [])),(2509861,(Tree.step 2509862 3174912 2 [] []))])),(2113567,(Tree.step 2113568 3250736 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3174154 2 [] [])),(2509861,(Tree.step 2509862 3392474 2 [] []))])),(2499943,(Tree.step 2499944 2809742 2 [] [])),(2509861,(Tree.step 2509862 3017374 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node785 : Tree := (Tree.step 2029568 2769715 2 [7,3,0,11,3,0,5,0,3,5,3,0] [(2096893,(Tree.step 2096894 2901887 2 [7,3,0,11,3,0,5,0,3,5,3] [(2113567,(Tree.step 2113568 3256177 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3179700 2 [] [])),(2509861,(Tree.step 2509862 3398400 2 [] []))])),(2499943,(Tree.step 2499944 2814409 2 [] [])),(2509861,(Tree.step 2509862 3022385 2 [] []))])),(2113567,(Tree.step 2113568 3100849 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3021698 2 [] [])),(2509861,(Tree.step 2509862 3229559 2 [] []))])),(2499943,(Tree.step 2499944 2681130 2 [] [])),(2509861,(Tree.step 2509862 2879279 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node760 : Tree := (Tree.step 1048448 2645236 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,13,3,3,5,0,3,0] [(1048573,node761),(2029567,node785),(2096893,(Tree.step 2096894 2765536 2 [7,3,0,11,3,0,11,5,0,3,5,3] [(2113567,(Tree.step 2113568 3095950 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3016726 2 [] [])),(2509861,(Tree.step 2509862 3224245 2 [] []))])),(2499943,(Tree.step 2499944 2676924 2 [] [])),(2509861,(Tree.step 2509862 2874764 2 [] []))])),(2113567,(Tree.step 2113568 2955202 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2874142 2 [] [])),(2509861,(Tree.step 2509862 3071877 2 [] []))])),(2499943,(Tree.step 2499944 2556069 2 [] [])),(2509861,(Tree.step 2509862 2744996 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node808 : Tree := (Tree.step 1048574 2645208 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,353,3,3,5,3,0,3,3,5,5] [(2029567,(Tree.step 2029568 2769685 2 [7,3,0,11,3,0,3,3,5,0,3,5,5] [(2113567,(Tree.step 2113568 3100814 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 3021662 2 [] [])),(2509861,(Tree.step 2509862 3229520 2 [] []))])),(2499943,(Tree.step 2499944 2681099 2 [] [])),(2509861,(Tree.step 2509862 2879247 2 [] []))])),(2113567,(Tree.step 2113568 2955170 2 [11,3,0,11,3,0] [(2499943,(Tree.step 2499944 2874110 2 [] [])),(2509861,(Tree.step 2509862 3071843 2 [] []))])),(2499943,(Tree.step 2499944 2556041 2 [] [])),(2509861,(Tree.step 2509862 2744966 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node648 : Tree := (Tree.step 524288 2433520 2 [3,7,3,29,3,0,3,0,17,3,3,163,3,0,107,3,461,3,11,0,3,3,353,17,3,5,5,3,13,3,107,3,5,0,3] [(528391,node649),(1048447,node760),(1048573,node808),(2029567,(Tree.step 2029568 2538475 2 [7,3,0,11,3,0,3,3,5,0,3,5,3] [(2113567,(Tree.step 2113568 2830779 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 2748544 2 [] [])),(2509861,(Tree.step 2509862 2937658 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2630206 2 [] []))])),(2113567,(Tree.step 2113568 2708899 2 [11,3,0,11,3,0] [(2499943,(Tree.step 2499944 2625919 2 [] [])),(2509861,(Tree.step 2509862 2806614 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node831 : Tree := (Tree.step 2029568 2765802 2 [7,3,0,11,3,0,5,0,3,5,3,0] [(2096893,(Tree.step 2096894 2897592 2 [7,3,0,11,3,0,5,0,3,5,3] [(2113567,(Tree.step 2113568 3251118 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3174544 2 [] [])),(2509861,(Tree.step 2509862 3392890 2 [] []))])),(2499943,(Tree.step 2499944 2810070 2 [] [])),(2509861,(Tree.step 2509862 3017726 2 [] []))])),(2113567,(Tree.step 2113568 3096261 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3017041 2 [] [])),(2509861,(Tree.step 2509862 3224582 2 [] []))])),(2499943,(Tree.step 2499944 2677191 2 [] [])),(2509861,(Tree.step 2509862 2875051 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node830 : Tree := (Tree.step 1048448 2641666 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,13,3,3,5,11,3,0] [(2029567,node831),(2096893,(Tree.step 2096894 2761635 2 [7,3,0,11,3,0,11,5,0,3,5,3] [(2113567,(Tree.step 2113568 3091376 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 3012084 2 [] [])),(2509861,(Tree.step 2509862 3219285 2 [] []))])),(2499943,(Tree.step 2499944 2672998 2 [] [])),(2509861,(Tree.step 2509862 2870549 2 [] []))])),(2113567,(Tree.step 2113568 2951035 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2869929 2 [] [])),(2509861,(Tree.step 2509862 3067375 2 [] []))])),(2499943,(Tree.step 2499944 2552489 2 [] [])),(2509861,(Tree.step 2509862 2741152 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node829 : Tree := (Tree.step 528392 2430499 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,11,0,3,3,353,3,5,5,3,13,3,3,5,11,3] [(1048447,node830),(2029567,(Tree.step 2029568 2535188 2 [7,3,0,11,3,0,3,3,5,0,3,5,3] [(2113567,(Tree.step 2113568 2826955 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 2744691 2 [] [])),(2509861,(Tree.step 2509862 2933540 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2626677 2 [] []))])),(2113567,(Tree.step 2113568 2705397 2 [11,3,0,11,3,0] [(2499943,(Tree.step 2499944 2622401 2 [] [])),(2509861,(Tree.step 2509862 2802855 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node647 : Tree := (Tree.step 263168 1953092 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,3,0,29,3,353,17,3,5,3,3,13,107,3] [(524287,node648),(528391,node829),(1048447,(Tree.step 1048448 2097829 2 [3,7,29,3,3,163,0,3,3,3,3,13,3,3,0] [(2029567,(Tree.step 2029568 2181337 2 [7,3,0,5,3,5,0] [(2096893,(Tree.step 2096894 2268748 2 [7,3,0,5,3,5] [(2113567,(Tree.step 2113568 2537691 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2629364 2 [] []))]))])),(2113567,(Tree.step 2113568 2436032 2 [] []))])),(2096893,(Tree.step 2096894 2178552 2 [7,3,0,5,3,5] [(2113567,(Tree.step 2113568 2432799 2 [11] []))]))]))])

set_option maxRecDepth 12000 in
private noncomputable def node876 : Tree := (Tree.step 2029568 2538507 2 [7,3,0,11,3,0,5,0,3,3,0,5] [(2096893,(Tree.step 2096894 2649093 2 [7,3,0,11,3,0,5,0,3,3,5] [(2113567,(Tree.step 2113568 2959706 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2878697 2 [] [])),(2509861,(Tree.step 2509862 3076744 2 [] []))])),(2499943,(Tree.step 2499944 2559937 2 [] [])),(2509861,(Tree.step 2509862 2749150 2 [] []))])),(2113567,(Tree.step 2113568 2830816 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2748581 2 [] [])),(2509861,(Tree.step 2509862 2937698 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2630240 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node875 : Tree := (Tree.step 1048574 2433549 2 [3,7,29,3,3,0,3,163,0,3,3,11,3,5,3,3,11,3,0,5] [(2029567,node876),(2096893,(Tree.step 2096894 2534997 2 [7,3,0,11,3,0,11,5,0,3,3,5] [(2113567,(Tree.step 2113568 2826732 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2744466 2 [] [])),(2509861,(Tree.step 2509862 2933301 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2626471 2 [] []))])),(2113567,(Tree.step 2113568 2708933 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2625953 2 [] [])),(2509861,(Tree.step 2509862 2806650 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node874 : Tree := (Tree.step 1048448 2253228 2 [3,7,29,3,3,0,3,163,0,3,3,3,5,3,13,3,0,3,11,3,0] [(1048573,node875),(2029567,(Tree.step 2029568 2342921 2 [7,3,0,5,3,3,3,0] [(2096893,(Tree.step 2096894 2436808 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2712710 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2629747 2 [] [])),(2509861,(Tree.step 2509862 2810706 2 [] []))]))])),(2113567,(Tree.step 2113568 2604040 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2520737 2 [] [])),(2509861,(Tree.step 2509862 2694210 2 [] []))]))])),(2096893,(Tree.step 2096894 2339931 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2600584 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2517276 2 [] [])),(2509861,(Tree.step 2509862 2690511 2 [] []))]))])),(2113567,(Tree.step 2113568 2500545 2 [11,3,11,0] [(2499943,(Tree.step 2499944 2499944 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node873 : Tree := (Tree.step 528392 2097769 2 [3,7,29,3,17,3,3,163,3,0,107,3,461,3,0,3,3,353,3,5,3,13,3,0,3,11] [(1048447,node874),(1048573,(Tree.step 1048574 2253208 2 [3,7,29,3,3,0,3,163,0,3,3,3,353,3,5,3,3,11,3,5] [(2029567,(Tree.step 2029568 2342900 2 [7,3,0,3,5,3,3,5] [(2113567,(Tree.step 2113568 2604015 2 [11,3,0,3,0] [(2499943,(Tree.step 2499944 2520712 2 [] [])),(2509861,(Tree.step 2509862 2694184 2 [] []))]))])),(2113567,(Tree.step 2113568 2500522 2 [11,3,11,3,0] [(2499943,(Tree.step 2499944 2499944 2 [] []))]))])),(2029567,(Tree.step 2029568 2175299 2 [7,3,0,3,5,3,3,3] [(2113567,(Tree.step 2113568 2410881 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node872 : Tree := (Tree.step 524288 1717914 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,0,3,353,17,3,5,3,13,0] [(528391,node873),(1048447,(Tree.step 1048448 1828903 2 [3,29,3,3,163,3,3,3,13,0] [(1048573,(Tree.step 1048574 1955208 2 [3,29,3,3,163,3,3,3] []))])),(1048573,(Tree.step 1048574 1828889 2 [3,29,3,3,163,3,353,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node158 : Tree := (Tree.step 131072 1418515 2 [3,0,3,3,0,3,29,7,3,0,3,317,3,17,3,3,17,3,163,3,67,3,3,107,13,3,461,3,0,3,0,29,3,353,5,3,17,3,5,3,11,3,13] [(262111,node159),(263167,node647),(524287,node872),(528391,(Tree.step 528392 1716296 2 [3,29,3,17,3,3,163,3,107,461,3,0,3,353,3,5,3,13,11] [(1048447,(Tree.step 1048448 1827070 2 [3,29,3,3,163,3,3,3,13,11] []))])),(1048447,(Tree.step 1048448 1499675 2 [3,29,3,3,163,3,3,3,13] []))])

set_option maxRecDepth 12000 in
private noncomputable def node931 : Tree := (Tree.step 1048574 2641804 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,5,3,0,3,5,3,11,3,5] [(2029567,(Tree.step 2029568 2765953 2 [7,3,0,11,3,0,5,0,5,3,3,5] [(2113567,(Tree.step 2113568 3096438 2 [11,3,0,0] [(2499943,(Tree.step 2499944 3017221 2 [] [])),(2509861,(Tree.step 2509862 3224775 2 [] []))])),(2499943,(Tree.step 2499944 2677344 2 [] [])),(2509861,(Tree.step 2509862 2875214 2 [] []))])),(2113567,(Tree.step 2113568 2951196 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2870092 2 [] [])),(2509861,(Tree.step 2509862 3067548 2 [] []))])),(2499943,(Tree.step 2499944 2552627 2 [] [])),(2509861,(Tree.step 2509862 2741301 2 [] []))])

set_option maxRecDepth 12000 in
private noncomputable def node930 : Tree := (Tree.step 528392 2430639 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,11,3,5,5,3,3,5,17,3,0,3,11,3] [(1048573,node931),(2029567,(Tree.step 2029568 2535340 2 [7,3,0,11,3,0,5,0,5,3,3,3] [(2113567,(Tree.step 2113568 2827132 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2744869 2 [] [])),(2509861,(Tree.step 2509862 2933731 2 [] []))])),(2499943,(Tree.step 2499944 2499944 2 [] [])),(2509861,(Tree.step 2509862 2626840 2 [] []))])),(2113567,(Tree.step 2113568 2705559 2 [11,3,0,11,0] [(2499943,(Tree.step 2499944 2622564 2 [] [])),(2509861,(Tree.step 2509862 2803029 2 [] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node956 : Tree := (Tree.step 524288 1716343 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,17,3,5,3,3,107,3,0] [(528391,(Tree.step 528392 2095587 2 [3,29,3,17,3,3,163,3,0,107,3,461,3,3,5,3,3,3,0,11] [(1048573,(Tree.step 1048574 2250691 2 [3,7,29,3,3,0,3,163,0,3,3,3,5,3,13,3,5,11,3,5] [(2029567,(Tree.step 2029568 2340179 2 [7,3,0,5,13,5,3,5] [(2113567,(Tree.step 2113568 2600870 2 [11,3,0,0] [(2499943,(Tree.step 2499944 2517563 2 [] [])),(2509861,(Tree.step 2509862 2690818 2 [] []))]))])),(2113567,(Tree.step 2113568 2497623 2 [11,11] []))])),(2029567,(Tree.step 2029568 2172954 2 [7,3,0,5,13,5,3,3] [(2113567,(Tree.step 2113568 2408186 2 [] []))]))])),(1048573,(Tree.step 1048574 1827108 2 [3,29,3,3,163,3,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node927 : Tree := (Tree.step 263168 1417358 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,17,3,5,3,0,3,107,3] [(524221,(Tree.step 524222 1589231 2 [0,3,3,29,0,3,17,3,3,163,3,107,461,3,17,3,5,3,107,3,17] [(524287,(Tree.step 524288 1953189 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,17,3,5,3,107,3,17,0] [(528391,node930),(1048573,(Tree.step 1048574 2097923 2 [3,7,29,3,3,163,0,3,3,3,3,3,3,5] [(2029567,(Tree.step 2029568 2181438 2 [7,3,0,5,5,3,5] [(2113567,(Tree.step 2113568 2436150 2 [] []))]))]))])),(528391,(Tree.step 528392 1951098 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,3,17,11] []))])),(524287,node956),(528391,(Tree.step 528392 1714728 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,3,3,11] []))])

set_option maxRecDepth 12000 in
private noncomputable def node926 : Tree := (Tree.step 262112 1072848 2 [3,0,3,0,3,29,3,0,3,3,17,17,3,67,3,3,107,3,461,3,17,3,5,0,3] [(263167,node927),(524221,(Tree.step 524222 1177633 2 [0,3,3,29,0,3,17,3,3,107,461,17,3,5,17] [(524287,(Tree.step 524288 1418570 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,17,3,5,3,17,0] [(528391,(Tree.step 528392 1716371 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,17,0,11] [(1048573,(Tree.step 1048574 1827140 2 [3,29,3,3,163,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1499726 2 [3,29,3,3,163,3,3,3] []))])),(528391,(Tree.step 528392 1417379 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,17,11] []))])),(524287,(Tree.step 524288 1280019 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,17,3,5,3,3,0] [(528391,(Tree.step 528392 1530748 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,3,0,11] [(1048573,(Tree.step 1048574 1618242 2 [3,29,3,3,163,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1345730 2 [3,29,3,3,163,3,3,3] []))])),(528391,(Tree.step 528392 1279049 2 [3,29,3,17,3,3,163,3,107,461,3,3,5,3,3,11] []))])

set_option maxRecDepth 12000 in
private noncomputable def node979 : Tree := (Tree.step 263168 1165306 2 [0,3,3,29,3,0,3,3,17,17,3,67,3,3,107,3,461,3,0,29,3,17,3,5,107,3] [(524287,(Tree.step 524288 1381338 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,0,3,353,17,3,5,3,107,3,0] [(528391,(Tree.step 528392 1642710 2 [3,29,3,17,3,3,163,3,107,461,3,0,3,353,3,5,3,3,0,11] [(1048447,(Tree.step 1048448 1736530 2 [3,29,3,3,163,3,3,3,3,0,11] [(1048573,(Tree.step 1048574 1841703 2 [3,29,3,3,163,3,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1736518 2 [3,29,3,3,163,3,353,3,3,3,11] []))])),(1048447,(Tree.step 1048448 1452199 2 [3,29,3,3,163,3,3,3,3,0] [(1048573,(Tree.step 1048574 1530715 2 [3,29,3,3,163,3,3,3,3] []))])),(1048573,(Tree.step 1048574 1452190 2 [3,29,3,3,163,3,353,3,3,3] []))])),(528391,(Tree.step 528392 1380291 2 [3,29,3,17,3,3,163,3,107,461,3,0,3,353,3,5,3,3,11] [(1048447,(Tree.step 1048448 1451043 2 [3,29,3,3,163,3,3,3,3,11] []))])),(1048447,(Tree.step 1048448 1219523 2 [3,29,3,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node157 : Tree := (Tree.step 39598 910768 2 [3,0,3,0,11,3,0,3,7,3,0,3,317,3,17,7,3,17,3,3,7,3,67,3,3,13,3,461,7,3,0,3,29,3,3,5,3,17,5] [(131071,node158),(262111,node926),(263167,node979),(524287,(Tree.step 524288 1070843 2 [3,3,29,0,3,17,3,3,107,461,0,3,17,3,5,0] [(528391,(Tree.step 528392 1258531 2 [3,29,3,17,3,3,163,3,107,461,3,0,3,353,3,5,3,0,11] [(1048447,(Tree.step 1048448 1317086 2 [3,29,3,3,163,3,3,3,0,11] [(1048573,(Tree.step 1048574 1381348 2 [3,29,3,3,163,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1317079 2 [3,29,3,3,163,3,353,3,3,11] []))])),(1048447,(Tree.step 1048448 1116455 2 [3,29,3,3,0] [(1048573,(Tree.step 1048574 1166119 2 [3,29,3,3] []))])),(1048573,(Tree.step 1048574 1116449 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1070164 2 [3,29,3,17,3,3,107,461,0,3,3,5,11] [(1048447,(Tree.step 1048448 1115717 2 [3,29,3,3,11] []))]))])

set_option maxRecDepth 12000 in
private noncomputable def node1006 : Tree := (Tree.step 524288 1709480 2 [3,3,29,0,3,3,107,31,3,13,107,3,17,0] [(528391,(Tree.step 528392 2086067 2 [3,29,3,3,0,107,3,31,3,13,3,17,0,11] [(1048573,(Tree.step 1048574 2239713 2 [3,7,29,3,3,0,0,3,3,3,3,5,3,11,3,5] [(2029567,(Tree.step 2029568 2328313 2 [7,3,0,3,5,3,3,5] [(2113567,(Tree.step 2113568 2587162 2 [0] [(2499967,(Tree.step 2499968 2676512 2 [] []))]))])),(2113567,(Tree.step 2113568 2484979 2 [] []))])),(2029567,(Tree.step 2029568 2162719 2 [7,3,0,3,5,3,3,3] [(2113567,(Tree.step 2113568 2396429 2 [] []))]))])),(1048573,(Tree.step 1048574 1819332 2 [3,29,3,3,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1003 : Tree := (Tree.step 262112 982528 2 [3,0,0,3,3,0,67,3,3,31,11,3,0] [(263167,(Tree.step 263168 1274913 2 [0,3,3,29,3,0,3,67,3,3,107,3,31,3,3,13,0,3,107,3] [(524221,(Tree.step 524222 1412301 2 [0,3,3,29,0,3,3,107,31,3,3,13,107,3,17] [(524287,node1006),(528391,(Tree.step 528392 1707878 2 [3,29,3,3,107,31,3,13,3,17,11] []))])),(524287,(Tree.step 524288 1525263 2 [3,3,29,0,3,3,107,31,3,13,3,107,3,0] [(528391,(Tree.step 528392 1834359 2 [3,29,3,3,107,31,3,13,3,3,0,11] [(1048573,(Tree.step 1048574 1952117 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1612115 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1523988 2 [3,29,3,3,107,31,3,13,3,3,11] []))])),(524221,(Tree.step 524222 1069696 2 [0,3,3,29,0,3,3,107,31,3,13,17] [(524287,(Tree.step 524288 1275894 2 [3,3,29,0,3,3,107,31,3,13,17,0] [(528391,(Tree.step 528392 1525286 2 [3,29,3,3,107,31,3,13,17,0,11] [(1048573,(Tree.step 1048574 1612140 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1341170 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1274930 2 [3,29,3,3,107,31,3,13,17,11] []))])),(524287,(Tree.step 524288 1162700 2 [3,3,29,0,3,3,107,31,13,3,0] [(528391,(Tree.step 528392 1376907 2 [3,29,3,3,107,31,3,13,3,0,11] [(1048573,(Tree.step 1048574 1447294 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1216663 2 [3,29,3] []))])),(528391,(Tree.step 528392 1161899 2 [3,29,3,3,107,31,13,3,11] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1033 : Tree := (Tree.step 263168 1067267 2 [0,3,3,29,3,0,3,67,3,3,107,3,0,3,31,3,13,107,3] [(524287,(Tree.step 524288 1254822 2 [3,3,29,0,3,3,107,0,31,3,13,107,3,0] [(528391,(Tree.step 528392 1477745 2 [3,29,3,3,107,0,31,3,13,3,0,11] [(1048447,(Tree.step 1048448 1553235 2 [3,29,3,3,13,3,0,11] [(1048573,(Tree.step 1048574 1636843 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1553226 2 [3,29,3,3,3,11] []))])),(1048447,(Tree.step 1048448 1313024 2 [3,29,3,3,13,3,0] [(1048573,(Tree.step 1048574 1376880 2 [3,29,3,3,3] []))])),(1048573,(Tree.step 1048574 1313017 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1253958 2 [3,29,3,3,107,0,31,3,13,3,11] [(1048447,(Tree.step 1048448 1312079 2 [3,29,3,3,13,3,11] []))])),(1048447,(Tree.step 1048448 1112568 2 [3,29,3,13,3] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1002 : Tree := (Tree.step 131072 844839 2 [3,0,3,0,3,7,3,0,3,67,3,0,3,7,3,31,11,3] [(262111,node1003),(263167,node1033),(524287,(Tree.step 524288 987486 2 [3,0,31] [(528391,(Tree.step 528392 1152648 2 [3,29,3,3,107,0,31,13,0,11] [(1048447,(Tree.step 1048448 1201574 2 [3,29,3,13,0,11] [(1048573,(Tree.step 1048574 1254830 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1201568 2 [3,29,3,11] []))]))])),(528391,(Tree.step 528392 986908 2 [31] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1052 : Tree := (Tree.step 263168 844393 2 [0,3,3,0,67,3,3,31,0,107] [(524221,(Tree.step 524222 907980 2 [0,3,0,31,107] [(524287,(Tree.step 524288 1067298 2 [3,3,29,0,3,3,107,31,107,3,17,0] [(528391,(Tree.step 528392 1253998 2 [3,29,3,3,107,31,3,3,17,0,11] [(1048573,(Tree.step 1048574 1312115 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1112596 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1066623 2 [3,29,3,3,107,31,3,17,11] []))])),(524287,(Tree.step 524288 986925 2 [3,0,31,107] [(528391,(Tree.step 528392 1151941 2 [3,29,3,3,107,31,3,3,0,11] [(1048573,(Tree.step 1048574 1200799 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 986348 2 [31] []))])

set_option maxRecDepth 12000 in
private noncomputable def node1001 : Tree := (Tree.step 28691 602524 2 [7,3,0,3,0,3,11,3,0,3,7,3,0,19,3,7,3,67,3,3,7,3,0,3,11,3,7,3] [(131071,node1002),(262111,(Tree.step 262112 676584 2 [3,0,0,3,3,0,67,3,3,31,0] [(263167,node1052),(524221,(Tree.step 524222 720888 2 [0,3,0,31] [(524287,(Tree.step 524288 844860 2 [3,0,31] [(528391,(Tree.step 528392 986935 2 [31] []))])),(528391,(Tree.step 528392 844401 2 [31] []))])),(524287,(Tree.step 524288 789537 2 [3,0,31] [(528391,(Tree.step 528392 917818 2 [31] []))])),(528391,(Tree.step 528392 789136 2 [31] []))])),(263167,(Tree.step 263168 740654 2 [0,3,3,0,67,3,3,3,31,107] [(524287,(Tree.step 524288 857741 2 [3,0,31,107] [(528391,(Tree.step 528392 990686 2 [31] []))])),(528391,(Tree.step 528392 857305 2 [31] []))])),(524287,(Tree.step 524288 698110 2 [3,0,31] [(528391,(Tree.step 528392 805059 2 [31] []))])),(528391,(Tree.step 528392 697796 2 [31] []))])

set_option maxRecDepth 12000 in
private noncomputable def node0 : Tree := (Tree.step 11621 244041 2 [3,7,3,0,0,3,11,3,7,3,167,3,317,0,3,7,3,3,19,3,7,0,3,13,0,3,7,3] [(16381,node1),(16447,node157),(19531,node1001),(37657,(Tree.step 37658 319345 2 [3,0,3,11,3,0,7,3,7,3,0,7,3,5] [(131071,(Tree.step 131072 404876 2 [3,3,0,7,3,0,3,5,11] [(262111,(Tree.step 262112 437020 2 [3,0,3,5,11] [(263167,(Tree.step 263168 519739 2 [3,5] []))])),(263167,(Tree.step 263168 478488 2 [3,5] []))])),(262111,(Tree.step 262112 341225 2 [3,0,3,5] [(263167,(Tree.step 263168 404764 2 [3,5] []))])),(263167,(Tree.step 263168 377039 2 [3,5] []))])),(131071,(Tree.step 131072 293284 2 [3,3,0,7,3,317,3,3,13,0,11] [(262111,(Tree.step 262112 308281 2 [3,0,3,3,11] [(263167,(Tree.step 263168 353069 2 [3,3,17,3] []))])),(263167,(Tree.step 263168 335019 2 [3,3,17,3,29] []))]))])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c1002 : validate floorMass ceilMass 14 [131071,19531,8191,991,31,19,5,3] [131071,19531,8191,991] 131072 node1002=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c1001 : validate floorMass ceilMass 15 [19531,8191,991,31,19,5,3] [19531,8191,991] 19532 node1001=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c1002
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c927 : validate floorMass ceilMass 13 [263167,262111,16447,8191,991,31,19,5,3] [263167,262111,16447,991,19] 263168 node927=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c926 : validate floorMass ceilMass 14 [262111,16447,8191,991,31,19,5,3] [262111,16447,991,19] 262112 node926=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact c927
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c874 : validate floorMass ceilMass 11 [1048447,528391,524287,131071,16447,8191,991,31,19,5,3] [1048447,528391,524287,131071,16447,991,19] 1048448 node874=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c873 : validate floorMass ceilMass 12 [528391,524287,131071,16447,8191,991,31,19,5,3] [528391,524287,131071,16447,8191,991,19] 528392 node873=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c874
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c872 : validate floorMass ceilMass 13 [524287,131071,16447,8191,991,31,19,5,3] [524287,131071,16447,8191,991,19] 524288 node872=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c873
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c829 : validate floorMass ceilMass 12 [528391,263167,131071,16447,8191,991,31,19,5,3] [528391,263167,131071,16447,8191,991,19] 528392 node829=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c760 : validate floorMass ceilMass 11 [1048447,524287,263167,131071,16447,8191,991,31,19,5,3] [1048447,524287,263167,131071,16447,991,19] 1048448 node760=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c651 : validate floorMass ceilMass 9 [1048573,1048447,528391,524287,263167,131071,16447,8191,991,31,19,5,3] [1048573,1048447,528391,263167,131071,16447,991,19] 1048574 node651=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c650 : validate floorMass ceilMass 10 [1048447,528391,524287,263167,131071,16447,8191,991,31,19,5,3] [1048447,528391,524287,263167,131071,16447,991,19] 1048448 node650=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c651
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c649 : validate floorMass ceilMass 11 [528391,524287,263167,131071,16447,8191,991,31,19,5,3] [528391,524287,263167,131071,16447,8191,991,19] 528392 node649=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c650
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c648 : validate floorMass ceilMass 12 [524287,263167,131071,16447,8191,991,31,19,5,3] [524287,263167,131071,16447,8191,991,19] 524288 node648=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c649
    · exact c760
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c647 : validate floorMass ceilMass 13 [263167,131071,16447,8191,991,31,19,5,3] [263167,131071,16447,8191,991,19] 263168 node647=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c648
    · exact c829
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c597 : validate floorMass ceilMass 12 [524287,262111,131071,16447,8191,991,31,19,5,3] [524287,262111,131071,16447,991,19] 524288 node597=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c512 : validate floorMass ceilMass 10 [528391,524287,524221,262111,131071,16447,8191,991,31,19,5,3] [528391,524287,524221,131071,16447,991,19] 528392 node512=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c511 : validate floorMass ceilMass 11 [524287,524221,262111,131071,16447,8191,991,31,19,5,3] [524287,524221,131071,16447,991,19] 524288 node511=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c512
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c510 : validate floorMass ceilMass 12 [524221,262111,131071,16447,8191,991,31,19,5,3] [524221,131071,16447,991,19] 524222 node510=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c511
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c363 : validate floorMass ceilMass 9 [1048573,528391,524287,263167,262111,131071,16447,8191,991,31,19,5,3] [1048573,528391,263167,262111,131071,16447,991,19] 1048574 node363=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c362 : validate floorMass ceilMass 10 [528391,524287,263167,262111,131071,16447,8191,991,31,19,5,3] [528391,524287,263167,262111,131071,16447,991,19] 528392 node362=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c363
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c361 : validate floorMass ceilMass 11 [524287,263167,262111,131071,16447,8191,991,31,19,5,3] [524287,263167,262111,131071,16447,991,19] 524288 node361=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c362
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c313 : validate floorMass ceilMass 10 [528391,524221,263167,262111,131071,16447,8191,991,31,19,5,3] [528391,524221,263167,131071,16447,991,19] 528392 node313=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c242 : validate floorMass ceilMass 9 [1048573,524287,524221,263167,262111,131071,16447,8191,991,31,19,5,3] [1048573,524221,263167,131071,16447,991,19] 1048574 node242=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c164 : validate floorMass ceilMass 8 [1048573,528391,524287,524221,263167,262111,131071,16447,8191,991,31,19,5,3] [1048573,528391,524221,263167,131071,16447,991,19] 1048574 node164=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c163 : validate floorMass ceilMass 9 [528391,524287,524221,263167,262111,131071,16447,8191,991,31,19,5,3] [528391,524287,524221,263167,131071,16447,991,19] 528392 node163=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c164
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c162 : validate floorMass ceilMass 10 [524287,524221,263167,262111,131071,16447,8191,991,31,19,5,3] [524287,524221,263167,131071,16447,991,19] 524288 node162=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c163
    · exact c242
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c161 : validate floorMass ceilMass 11 [524221,263167,262111,131071,16447,8191,991,31,19,5,3] [524221,263167,131071,16447,991,19] 524222 node161=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c162
    · exact c313
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c160 : validate floorMass ceilMass 12 [263167,262111,131071,16447,8191,991,31,19,5,3] [263167,262111,131071,16447,991,19] 263168 node160=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact c161
    · exact c361
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c159 : validate floorMass ceilMass 13 [262111,131071,16447,8191,991,31,19,5,3] [262111,131071,16447,991,19] 262112 node159=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact c160
    · exact c510
    · exact c597
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c158 : validate floorMass ceilMass 14 [131071,16447,8191,991,31,19,5,3] [131071,16447,8191,991,19] 131072 node158=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c159
    · exact c647
    · exact c872
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c157 : validate floorMass ceilMass 15 [16447,8191,991,31,19,5,3] [16447,8191,991,19] 16448 node157=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c158
    · exact c926
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c5 : validate floorMass ceilMass 11 [528391,524287,263167,131071,16381,8191,991,31,19,5,3] [528391,524287,263167,131071,16381,991,19] 528392 node5=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c4 : validate floorMass ceilMass 12 [524287,263167,131071,16381,8191,991,31,19,5,3] [524287,263167,131071,16381,991,19] 524288 node4=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c5
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c3 : validate floorMass ceilMass 13 [263167,131071,16381,8191,991,31,19,5,3] [263167,131071,16381,991,19] 263168 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact c4
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c2 : validate floorMass ceilMass 14 [131071,16381,8191,991,31,19,5,3] [131071,16381,991,19] 131072 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact c3
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c1 : validate floorMass ceilMass 15 [16381,8191,991,31,19,5,3] [16381,991,19] 16382 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c2
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7500000 in
private theorem c0 : validate floorMass ceilMass 16 [8191,991,31,19,5,3] [8191,991,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact c1
    · exact c157
    · exact c1001
    · decide +kernel
    · decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {8191,991,31,19,5,3} {8191,991,19}) (after : ∀p∈Y\{8191,991,31,19,5,3},608≤p) : False := by
  apply sound (sound_interval model) 16 [8191,991,31,19,5,3] [8191,991,19] 608 node0 _ _ c0
  · simpa using state
  · simpa using after

end Seed8191

private theorem funded {Y S O : Finset ℕ} (model : Model Y need target) (sub : S⊆Y)
    (paid : ∀c∈S,c∈O ∨ ∃q∈S,c∣q+1) : Known Y S O := by
  refine ⟨sub,?_⟩
  intro p c hp hc dvd
  rcases paid c hc with done|⟨q,hq,edge⟩
  · exact done
  · have cy := sub hc
    have eq := model.rules.same (mem_sdiff.mp hp).1 (sub hq) (model.rules.prime c cy)
      (model.odd c cy) (fun e => model.rules.outside (e ▸ cy)) dvd edge
    exact ((mem_sdiff.mp hp).2 (eq ▸ hq)).elim

/- Either companion seed rules out 257-weight 569; each fixed child already used
by one of the supplied rows is covered by source uniqueness. -/
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (base : ({991,31,19,5,3}:Finset ℕ)⊆Y)
    (after : ∀p∈Y\{991,31,19,5,3},608≤p) (seed : 7927∈Y ∨ 8191∈Y) : False := by
  have fresh (z : ℕ) (p : ℕ) (hp : p∈Y\insert z {991,31,19,5,3}) : 608≤p :=
    after p (mem_sdiff.mpr ⟨(mem_sdiff.mp hp).1,fun h => (mem_sdiff.mp hp).2 (mem_insert_of_mem h)⟩)
  rcases seed with h|h
  · exact Seed7927.reject model (funded model (insert_subset_iff.mpr ⟨h,base⟩) (by decide +kernel))
      (fresh 7927)
  · exact Seed8191.reject model (funded model (insert_subset_iff.mpr ⟨h,base⟩) (by decide +kernel))
      (fresh 8191)

end OMA.Weight257Check569

end

section

/- The 569 companion certificate contradicts the literal H4 balance as soon as
one of the two ordinary residual seeds 7927 or 8191 lies in V. -/
namespace OMA.Weight257Check569
open Finset

set_option maxRecDepth 16000 in
theorem raw {e : ℕ} {V : Finset ℕ} (je : 569≤e)
    (no607 : 607∉V) (no991 : 991∉V) (no1783 : 1783∉V)
    (pr : ∀p∈V,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (seed : 7927∈V ∨ 8191∈V)
    (balance : (257^e+1)*2^(26-11)*(∏r∈V,(r+1))=
      2^((257^569:ℕ).log2+1)*257^(e-569)*(33572107/1783)*(∏r∈V,r)) : False := by
  refine Weight257Finite991.exclude_with_subset
    (P:=V) (F:={991,31,19,5,3}) (O:={991,19})
    (T:=257^e) (i:=(257^569:ℕ).log2+1) (k:=e-569)
    (u:=26-11) (v:=33572107/1783) (b:=465) (g:=target)
    ?_ pr no607 no991 no1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (show 8≤e by omega)))
    (Weight257Finite991.odd_scale (d:=(257^569:ℕ).log2) je) (by decide +kernel) balance
  intro Y inc model state after
  exact reject model state.sub after (seed.imp (fun h => inc h) (fun h => inc h))

/- The disjoint-set positivity and companion equation from the 991 branch
specialized to the record (11,1783). -/
set_option maxRecDepth 16000 in
theorem original {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (j569 : j=569) (record : w=(11,1783)) (je : j≤e)
    (no607 : 607∉U∪V) (no991 : 991∉U∪V) (no1783 : 1783∉U∪V)
    (pr : ∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)
    (seed : 7927∈V ∨ 8191∈V)
    (balance : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) : False := by
  subst j w
  apply raw je (fun h => no607 (mem_union_right _ h)) (fun h => no991 (mem_union_right _ h))
    (fun h => no1783 (mem_union_right _ h)) _ seed balance
  intro p hp
  obtain ⟨n,prime,nt,_,_⟩ := pr p (mem_union_right _ hp)
  exact ⟨n,prime,nt⟩

end OMA.Weight257Check569

end

section

/- The original 991 branch cannot have index 569. The dyadic bands give the
record, and the placement theorem puts one of the two necessary seeds in V. -/
namespace OMA.Weight257Check569
open Finset OMA.Weight257.Allocations991
open OMA.Weight257.Seed991 (raw_placements2000 secondary569)

theorem excluded_index {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (da : (257^j:ℕ).log2≤a) (je : j≤e) (wm : w∈blocks) (dis : Disjoint U V)
    (no607 : 607∉U∪V) (no991 : 991∉U∪V) (no1783 : 1783∉U∪V)
    (h4111 : 4111∈U∪V) (either : 7927∈U∪V ∨ 8191∈U∪V)
    (pr : ∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) : j≠569 := by
  rintro rfl
  have prime (r : ℕ) (h : r∈U∪V) := (pr r h).2.1
  have allocation := of_balances da je wm
    (fun r h => (prime r (mem_union_left _ h)).pos)
    (fun r h => (prime r (mem_union_right _ h)).pos) binary odd
  have table := allocations2000 (by decide : 320≤569) (by decide : 569≤2000) allocation
  have one : ∀t∈choices2000,t.1=569 → t.2=(11,1783) := by decide +kernel
  have record := one _ table rfl
  have placement := raw_placements2000 (by decide : 320≤569) (by decide : 569≤2000)
    da je wm dis no991 h4111 either prime binary odd
  exact original rfl record je no607 no991 no1783 pr (secondary569 dis placement) odd

end OMA.Weight257Check569

end

namespace OMA.Weight257.Low991
open Finset OMA.Weight257.Allocations991

/-- Eight allocations remain in the 991 residual equations between indices 320 and 2000. -/
theorem eight_possible {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (lower : 320≤j) (upper : j≤2000)
    (_h8 : a%16=8) (da : (257^j:ℕ).log2≤a) (_ha : 488≤a)
    (_ep : 0<e) (_div : 1024∣e) (je : j≤e)
    (wm : w∈blocks) (uv : Disjoint U V) (no607 : 607∉U∪V) (no991 : 991∉U∪V)
    (no1783 : 1783∉U∪V) (p4111 : 4111∈U∪V) (seed : 7927∈U∪V ∨ 8191∈U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) :
    (j,w)∈({(845,5,19),(889,0,1),(933,21,1783*991),(1209,15,19*991),
      (1253,10,991),(1458,11,1783),(1600,26,33572107),(1778,0,1)}:Finset (ℕ×(ℕ×ℕ))) := by
  have fit := of_balances da je wm
    (fun p m => (pr p (mem_union_left V m)).2.1.pos)
    (fun p m => (pr p (mem_union_right U m)).2.1.pos) binary odd
  have excluded := OMA.Weight257.SmallExclusions991.no_fixed_320_364 da je wm uv
    no607 no991 no1783 p4111 seed (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) binary odd
  have other := OMA.Weight257Check569.excluded_index da je wm uv no607 no991 no1783
    p4111 seed pr binary odd
  have table : ∀x∈choices2000, x≠(320,15,19*991) → x≠(364,10,991) → x.1≠569 →
      x∈({(845,5,19),(889,0,1),(933,21,1783*991),(1209,15,19*991),
        (1253,10,991),(1458,11,1783),(1600,26,33572107),(1778,0,1)}:Finset (ℕ×(ℕ×ℕ))) :=
    by decide +kernel
  exact table _ (allocations2000 lower upper fit) excluded.1 excluded.2 other

end OMA.Weight257.Low991

namespace OMA.Weight257.Low991

/-- Specialization to the literal assumptions of reduction 53043, H4. -/
theorem eight_possible_original :
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → j≤2000 → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) → (j,w)∈({(845,5,19),(889,0,1),(933,21,1783*991),(1209,15,19*991),
      (1253,10,991),(1458,11,1783),(1600,26,33572107),(1778,0,1)}:Finset (ℕ×(ℕ×ℕ))) := by
  intro j e V w a U
  dsimp only
  intro h8 da ha ep div je lower upper uv no607 no991 no1783 p4111 seed pr _ wm binary odd
  exact eight_possible lower upper h8 da ha ep div je wm uv no607 no991 no1783 p4111 seed pr binary odd

end OMA.Weight257.Low991

section

/- Arithmetic witnesses for the 991 source at index 845. -/

namespace OMA.Weight257.Foundation991J845
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^845:ℕ).log2+1)/257^845
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1123526096989/946567769395
private def ceilMass : ℚ := 203798469217/171699672068


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 15522893025 512255470249 4 [3,31,3,223,3,13,3,11,3,82549,3,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,3,5,3,17,3,5,3,11,3,5,3,17,3,5,3,3,5,3,11,3,17,3,5,3,17,3,5,3,7723,3,5,3,146801,3,3,23,3,29,3,7,3,0,3,373,3,7,3,154669,3,1913,3,30559,3,71,3,0,3,5,3,19,3,5,3,7,3,5,3,5,3,13,3,19,3,0,3] [(58125671623,(Tree.step 58125671624 656544878353 4 [3,223,3,7,11,3,82549,3,3,97,3,65537,241,3,11,3,3,7,3,0,3,5,3,7,5,3,7723,3,3,146801,3,5,3,7,3,5,3,3,5,3,13,3,0,3,7,5,3,41] [(137975824351,(Tree.step 137975824352 775596581470 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,3,7,3,7723,3,146801,3,5,3,5,3,5,3,13,3,41,0,3] [(275951648701,(Tree.step 275951648702 852927528905 4 [7,82549,3,3,65537,11,3,3,0,7,7723,3,3,5,3,3,3,13,41,113] [(558396211327,(Tree.step 558396211328 955011270102 4 [3] []))])),(558396211327,(Tree.step 558396211328 864363337916 4 [] []))])),(558396211327,(Tree.step 558396211328 726455642256 4 [] []))])),(120584404111,(Tree.step 120584404112 552308665900 4 [223,3,7,3,82549,3,97,3,3,11,7,3,154669,3,11,3,71,3,103,3,5,3,5,3,0,3,7,11,3] [(137975824351,(Tree.step 137975824352 634201181678 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,3,11,71,3,103,5,3,5,3,13,11,3,0,3] [(275951648701,(Tree.step 275951648702 684983493267 4 [7,82549,3,3,65537,11,3,3,0,11,3,103,3,3,13,3,113] [(558396211327,(Tree.step 558396211328 759218955538 4 [] []))])),(558396211327,(Tree.step 558396211328 700792498208 4 [] []))]))])),(137975824351,(Tree.step 137975824352 577192150711 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,17,3,3,5,5,3,3,11,3,7,3,7723,3,146801,3,5,3,29,3,3,373,3,11,71,3,103,5,3,3,5,5,3,5,3,13,13,0,3] [(275951648701,(Tree.step 275951648702 616252121177 4 [7,82549,3,3,65537,11,3,3,0,3,5,3,11,7,7723,3,3,5,3,3,373,11,3,103,3,5,3,3,13,13,113] [(558396211327,(Tree.step 558396211328 676215233776 4 [] []))])),(558396211327,(Tree.step 558396211328 631968678313 4 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node26 : Tree := (Tree.step 2164293632 16110446588 4 [3,7,0,3,3,102679,3,29,3,73,3,11,3,3,1951,3,0,3,9241,3,0,3] [(4172790781,(Tree.step 4172790782 18245021542 4 [3,7,3,0,3,13,3,102679,3,29,3,8353,73,3,3,11,3,3,105337,1951,3,9241,3,5,0,3,181,0,3] [(4311744511,(Tree.step 4311744512 22197024819 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,181,0,3,7,3] [(4328587261,(Tree.step 4328587262 26007500163 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,7,3,54151,3] [(8345581561,(Tree.step 8345581562 28549480388 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,7,3,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 24022556347 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,3,181,7,3,29] []))])),(4328587261,(Tree.step 4328587262 20916652339 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,54151,3] [(8345581561,(Tree.step 8345581562 22635818417 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 19539475909 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,3,181,29] []))])),(4311744511,(Tree.step 4311744512 19268505204 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 22076260929 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,7,3,54151,3] []))])),(4328587261,(Tree.step 4328587262 18158426405 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,54151,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node43 : Tree := (Tree.step 2164293632 12330840577 4 [3,7,0,3,3,102679,3,29,3,73,3,11,3,3,1951,0,3,0,3] [(4172790781,(Tree.step 4172790782 13630124951 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,0,3,0] [(4311744511,(Tree.step 4311744512 16157072754 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,3,0,7] [(4328587261,(Tree.step 4328587262 18217682193 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,0,3,7,3,54151,3] [(8345581561,(Tree.step 8345581562 19508122912 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,7,3,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 17164030906 4 [7,3,102679,3,73,11,3,3,3,7,29] []))])),(4328587261,(Tree.step 4328587262 15171153041 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,54151] [(8345581561,(Tree.step 8345581562 16116222072 4 [7,3,102679,3,73,11,3,3,54151] []))])),(8345581561,(Tree.step 8345581562 14388155410 4 [7,3,102679,3,73,11,3,3] []))])),(4311744511,(Tree.step 4311744512 14460384788 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,3,7] [(4328587261,(Tree.step 4328587262 16089126416 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,7,54151] []))])),(4328587261,(Tree.step 4328587262 13578628311 4 [7,3,3,102679,29,3,73,11,3,1951,3,54151] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node24 : Tree := (Tree.step 2086395392 9744407061 4 [0,3,7,3,0,3,0,3,102679,3,29,3,73,41,3,11,3,3,1951,0,3] [(2147483647,(Tree.step 2147483648 12348605780 4 [3,7,3,0,3,0,3,102679,3,29,3,73,41,3,11,3,3,1951,0,3,9241,3] [(2164293631,node26),(4172790781,(Tree.step 4172790782 13651834480 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,9241,3,0] [(4311744511,(Tree.step 4311744512 16185734485 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,0,7] [(8345581561,(Tree.step 8345581562 17196380113 4 [7,3,3,102679,3,73,11,3,3,3,5,7,29] []))])),(8345581561,(Tree.step 8345581562 14412348952 4 [7,3,102679,3,73,11,3,3] []))])),(4311744511,(Tree.step 4311744512 14483338655 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,7] []))])),(2164293631,node43),(4172790781,(Tree.step 4172790782 10597794621 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,0] [(4311744511,(Tree.step 4311744512 12377751270 4 [7,3,3,102679,29,3,73,11,3,1951,0,7] [(8345581561,(Tree.step 8345581562 12999703303 4 [7,3,102679,3,73,11,3,7] []))])),(8345581561,(Tree.step 8345581562 11083108229 4 [7,3,102679,3,73,11,3] []))])),(4311744511,(Tree.step 4311744512 11296793707 4 [7,3,3,102679,29,3,73,11,3,1951,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node23 : Tree := (Tree.step 289405304 8392753824 4 [233,3,0,3,3,239,3,0,7,3,0,3,3,13,3,29,7,3,0,3,79,3,149,3,7,3,41,3,47,3,5,3,1951] [(2086395391,node24),(2147483647,(Tree.step 2147483648 10368931953 4 [3,7,3,0,3,0,3,102679,3,29,3,73,3,79,149,3,41,3,11,3,3,1951,9241,3] [(2164293631,(Tree.step 2164293632 13055574607 4 [3,7,0,3,3,102679,3,29,3,73,3,79,149,3,3,11,3,3,1951,9241,3,0,3] [(4311744511,(Tree.step 4311744512 15245687310 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,3,0,3,7] [(4328587261,(Tree.step 4328587262 16951541836 4 [7,3,3,102679,29,3,73,79,3,3,1913,11,3,1951,3,3,7,54151] []))])),(4328587261,(Tree.step 4328587262 14368856915 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,54151] []))])),(4311744511,(Tree.step 4311744512 11966165289 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,7] []))])),(2164293631,(Tree.step 2164293632 10356403353 4 [3,7,0,3,3,102679,3,29,3,73,3,79,149,3,3,11,3,3,1951,0,3] [(4311744511,(Tree.step 4311744512 11950492434 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,0,3,7] [(4328587261,(Tree.step 4328587262 13041569820 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,7,54151] []))])),(4328587261,(Tree.step 4328587262 11222552605 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,54151] []))])),(4311744511,(Tree.step 4311744512 9617064027 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node72 : Tree := (Tree.step 2147483648 4281719855 3 [3,0,3,5,3,107,9403,3,5,53593,41,0] [(2164293631,(Tree.step 2164293632 5545929582 4 [3,0,3,3,29,5,3,107,3,5,5,3,53593,3,0,9241,0] [(4172790781,(Tree.step 4172790782 5764840275 4 [3,0,3,29,3,5,3,3,9241,0] [(4311744511,(Tree.step 4311744512 6336308283 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 6597317462 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5992878978 4 [3,29,3] []))])),(4311744511,(Tree.step 4311744512 6086517263 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 6326962522 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5756661753 4 [3,29,3] []))])),(4172790781,(Tree.step 4172790782 5051021792 4 [3,0,3,29,3,5,3,3,9241] [(4311744511,(Tree.step 4311744512 5554315217 4 [3,29,5,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 129568317 3498344575 3 [7,3,233,3,0,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,5,3,17,3,3,7,3,5,17,3,5,3,7,3,5,3,9403,3,5,3,23,3,5,0,3,37,3,13,3,7,3,0,3,0,3,7,3,41] [(134742007,(Tree.step 3374437707 104607568937 4 [3,7,3,31,3,0,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,5,3,13,3,5,3,0,3,5,3,107,3,5,3,17,3,3,5,3,17,3,5,3,17,3,5,3,13,3,5,3,53593,3,11,3,23,3,7,3,3,79,3,7,3,149,3,1913,3,30559,5,3,0,157,3,5,3,7,3] [(4311744511,node5),(7507656703,(Tree.step 7507656704 190011155196 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,5,3,17,3,5,3,17,3,5,3,13,3,5,3,146801,79,3,7,3,154669,3,1913,3,30559,3,19,3,5,3,7,3,3,5,5,3,7,3] [])),(58125671623,(Tree.step 58125671624 103889937785 4 [3,11,3,241,3,3,5,3,7,3] []))])),(234600007,node23),(2086395391,(Tree.step 2086395392 3729982120 3 [0,3,0,3,9403,3,5,41] [(2147483647,node72),(2164293631,(Tree.step 2164293632 4279434635 3 [3,5,3,107,5,53593,0] [(4172790781,(Tree.step 4172790782 5048227154 4 [3,0,3,29,3,5,3,3,0] [(4311744511,(Tree.step 4311744512 5551129076 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 5762264090 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5233172683 4 [3,29,3] []))]))]))])),(2147483647,(Tree.step 2147483648 3998745305 3 [3,0,3,5,3,107,9403,3,5,53593,41] [(2164293631,(Tree.step 2164293632 5154464321 4 [3,0,3,3,29,5,3,107,3,5,5,3,53593,3,149,3,9241,0] [(4311744511,(Tree.step 4311744512 5641701070 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 5847691292 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5336010015 4 [3,29,3] []))]))])),(2164293631,(Tree.step 2164293632 3996752090 3 [3,5,3,107,5,53593] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 14905205 372630129 3 [3,31,3,7,3,0,3,11,3,23,3,41,3,743,3,3,223,3,11,3,29,3,5,0,3,5,3,17,3,5,3,7,3,5,3,17,3,5,241,3,0,3,443,3,13,3] [(16842751,node3),(29326783,(Tree.step 30310254 757756363 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,7,3,5,3,17,3,5,3,443,3,13,3,7,5,3,13,3] [])),(234600007,(Tree.step 234600008 366078340 3 [3,23,3,11,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 3200103 80002582 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,3,7,3,37,3,0,3,19,3,11,13,3,5,3,29,3,5,3,0,3,5,3,467,3,5,3,11,3,5,3,3,5,3,17,727,3,241] [(4074991,node2),(16842751,(Tree.step 16842752 106669952 3 [31,3,3,11,3,41,3,3,223,37,3,3,11,3,29,0,3,3,5,5,3,5,3,17,727,3,241,23,3] [(29326783,(Tree.step 29326784 123277153 3 [31,3,3,11,41,3,3,223,37,3,3,11,5,3,3,17,727,3,23,3,5,3] []))])),(29326783,(Tree.step 29326784 89801626 3 [31,3,3,11,41,3,3,223,37,3,3,11,5,3,3,17,727,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 16363 310911 2 [3,7,3,0,3,0,3,11,3,0,7,3,19,3,7,3,3,5,3,0] [(16447,node1),(131071,(Tree.step 131072 392657 2 [3,3,0,7,3,3,0,11] [(228223,(Tree.step 228224 427697 2 [3,0,3,3,11] [(263167,(Tree.step 263168 507720 2 [3,67,5] []))])),(263167,(Tree.step 263168 462943 2 [3,3] []))])),(228223,(Tree.step 228224 334924 2 [3,0,3,3] [(263167,(Tree.step 263168 396753 2 [3] []))])),(263167,(Tree.step 263168 366420 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : validate floorMass ceilMass 8 [2086395391,234600007,16842751,4074991,16447,1783,991,223,31,7] [2086395391,234600007,16842751] 2086395392 node24=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked23 : validate floorMass ceilMass 9 [234600007,16842751,4074991,16447,1783,991,223,31,7] [234600007,16842751,4074991] 234600008 node23=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked24
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 10 [16842751,4074991,16447,1783,991,223,31,7] [16842751,4074991,16447,1783] 16842752 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact checked23
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 11 [4074991,16447,1783,991,223,31,7] [4074991,16447,1783] 4074992 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 12 [16447,1783,991,223,31,7] [16447,1783,991] 16448 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 13 [1783,991,223,31,7] [1783,991] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,991,223,31,7} {1783,991}) (after : ∀p∈Y\{1783,991,223,31,7},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 13 [1783,991,223,31,7] [1783,991] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J845

end

section

/- Arithmetic witnesses for the 991 source at index 889. -/

namespace OMA.Weight257.Foundation991J889
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^889/2^((257^889:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 6543785/6542768
private def ceilMass : ℚ := 32172/32167


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 263168 1159938 2 [0,3,3,29,3,0,3,3,13,0,3,107,3] [(524221,(Tree.step 524222 1296549 2 [0,3,3,29,0,3,3,13,107,3,17] [(524287,(Tree.step 524288 1609572 2 [3,3,29,0,3,13,107,3,17,0] [(528391,(Tree.step 528392 2016618 2 [3,29,3,13,3,17,0,11] [(1048573,(Tree.step 1048574 2184681 2 [3,7,29,3,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2461215 2 [] []))]))])),(1048573,(Tree.step 1048574 1724676 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1607905 2 [3,29,3,13,3,17,11] []))])),(524287,(Tree.step 524288 1420008 2 [3,3,29,0,3,13,3,107,3,0] [(528391,(Tree.step 528392 1747693 2 [3,29,3,13,3,3,0,11] [(1048573,(Tree.step 1048574 1872533 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1508848 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1418711 2 [3,29,3,13,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 262112 867414 2 [3,0,0,3,3,0,11,3,0] [(263167,node4),(524221,(Tree.step 524222 950160 2 [0,3,0,3] [(524287,(Tree.step 524288 1160905 2 [3,3,29,0,3,13,17,0] [(528391,(Tree.step 528392 1420032 2 [3,29,3,13,17,0,11] [(1048573,(Tree.step 1048574 1508874 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1225514 2 [3,29,3] []))])),(528391,(Tree.step 528392 1159955 2 [3,29,3,13,17,11] []))])),(524287,(Tree.step 524288 1050163 2 [3,3,0,13,3,0] [(528391,(Tree.step 528392 1270409 2 [3,29,3,13,3,0,11] [(1048573,(Tree.step 1048574 1341051 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1102754 2 [3,29,3] []))])),(528391,(Tree.step 528392 1049385 2 [3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node28 : Tree := (Tree.step 263168 958049 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 1149297 2 [3,3,29,0,3,0,13,107,3,0] [(528391,(Tree.step 528392 1379712 2 [3,29,3,0,13,3,0,11] [(1048447,(Tree.step 1048448 1456373 2 [3,29,3,13,3,0,11] [(1048573,(Tree.step 1048574 1542042 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1456363 2 [3,29,3,3,11] []))])),(1048447,(Tree.step 1048448 1206814 2 [3,29,3,13,3,0] [(1048573,(Tree.step 1048574 1270383 2 [3,29,3,3] []))])),(1048573,(Tree.step 1048574 1206807 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1148447 2 [3,29,3,0,13,3,11] [(1048447,(Tree.step 1048448 1205877 2 [3,29,3,13,3,11] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 131072 738745 2 [3,0,3,0,3,7,3,0,0,3,11,3] [(262111,node3),(263167,node28),(524287,(Tree.step 524288 881907 2 [3,0] [(528391,(Tree.step 528392 1049292 2 [3,0,13,0] [(1048447,(Tree.step 1048448 1097027 2 [3,29,3,13,0,11] [(1048573,(Tree.step 1048574 1149306 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1097021 2 [3,29,3,11] []))]))])),(528391,(Tree.step 528392 881359 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node46 : Tree := (Tree.step 263168 738331 2 [0,3,3,0,0,107] [(524221,(Tree.step 524222 797443 2 [0,3,0,107] [(524287,(Tree.step 524288 958079 2 [3,0,107] [(528391,(Tree.step 528392 1148487 2 [3,29,3,3,17,0,11] [(1048573,(Tree.step 1048574 1205913 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 957432 2 [] []))])),(524287,(Tree.step 524288 881375 2 [3,0,107] [(528391,(Tree.step 528392 1048604 2 [3,3,0] [(1048573,(Tree.step 1048574 1096269 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 880827 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 29986 509768 2 [7,3,0,3,3,11,3,0,7,3,3,7,3,0] [(131071,node2),(262111,(Tree.step 262112 575619 2 [3,0,0,3,3,0,0] [(263167,node46),(524221,(Tree.step 524222 615365 2 [0,3,0] [(524287,(Tree.step 524288 738764 2 [3,0] [(528391,(Tree.step 528392 881385 2 [] []))])),(528391,(Tree.step 528392 738339 2 [] []))])),(524287,(Tree.step 524288 687753 2 [3,0] [(528391,(Tree.step 528392 816050 2 [] []))])),(528391,(Tree.step 528392 687385 2 [] []))])),(263167,(Tree.step 263168 643004 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 759726 2 [3,0,107] [(528391,(Tree.step 528392 893237 2 [] []))])),(528391,(Tree.step 528392 759319 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 6434 96517 2 [0,3,7,3,3,0,3,11] [(8191,node1),(16447,(Tree.step 16448 179659 2 [7,3,0,3,11,3,7,7,3,5] [(131071,(Tree.step 131072 218403 2 [3,7,5] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 9 [131071,8191] [131071,8191] 131072 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 10 [8191] [8191] 8192 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 11 [] [] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J889

end

section

/- Arithmetic witnesses for the 991 source at index 933. -/

namespace OMA.Weight257.Foundation991J933
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^933:ℕ).log2+1)/257^933
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 6885944/4087897
private def ceilMass : ℚ := 60582/35965


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 524222 1491371 2 [0,3,3,29,0,3,17,3,3,163,3,13,107,3,17] [(524287,(Tree.step 524288 1849835 2 [3,3,29,0,3,17,3,3,163,13,107,3,17,0] [(528391,(Tree.step 528392 2323140 2 [3,7,29,3,3,0,17,3,3,163,13,3,3,5,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 2530809 2 [3,7,29,3,3,0,3,11,163,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2844421 2 [11,3,0] [(2509861,(Tree.step 2509862 2960099 2 [] []))])),(2509861,(Tree.step 2509862 2628991 2 [] []))])),(2113567,(Tree.step 2113568 2601114 2 [11,3,0] [(2509861,(Tree.step 2509862 2697513 2 [] []))]))])),(1048573,(Tree.step 1048574 1990279 2 [3,29,3,3,163,3] []))])),(528391,(Tree.step 528392 1847809 2 [3,29,3,17,3,3,163,13,3,17,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 262112 993874 2 [3,0,0,3,3,0,3,17,17,3,11,3,0] [(263167,(Tree.step 263168 1327207 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,3,13,0,3,107,3] [(524221,node5),(524287,(Tree.step 524288 1621029 2 [3,3,29,0,3,17,3,3,163,13,3,107,3,0] [(528391,(Tree.step 528392 1995598 2 [3,29,3,17,3,3,163,13,3,3,0,11] [(1048573,(Tree.step 1048574 2146928 2 [3,7,29,3,3,0,3,163,3,13,3,5,11,3,5] [(2113567,(Tree.step 2113568 2396104 2 [] []))]))])),(1048573,(Tree.step 1048574 1727876 2 [3,29,3,3,163,3] []))])),(528391,(Tree.step 528392 1619474 2 [3,29,3,17,3,3,163,13,3,3,11] []))])),(524221,(Tree.step 524222 1092506 2 [0,3,3,29,0,3,17,3,3,13,17] [(524287,(Tree.step 524288 1328363 2 [3,3,29,0,3,17,3,3,163,13,17,0] [(528391,(Tree.step 528392 1621057 2 [3,29,3,17,3,3,163,13,17,0,11] [(1048573,(Tree.step 1048574 1727908 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1405792 2 [3,29,3,3,163] []))])),(528391,(Tree.step 528392 1327227 2 [3,29,3,17,3,3,163,13,17,11] []))])),(524287,(Tree.step 524288 1196538 2 [3,3,29,0,3,17,3,13,3,0] [(528391,(Tree.step 528392 1442617 2 [3,29,3,17,3,3,163,13,3,0,11] [(1048573,(Tree.step 1048574 1526630 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1259001 2 [3,29,3,3,163] []))])),(528391,(Tree.step 528392 1195616 2 [3,29,3,17,3,13,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node33 : Tree := (Tree.step 263168 1087740 2 [0,3,3,29,3,0,3,3,17,17,3,3,0,29,3,3,13,107,3] [(524287,(Tree.step 524288 1299549 2 [3,3,29,0,3,17,3,3,163,0,3,353,13,107,3,0] [(528391,(Tree.step 528392 1556651 2 [3,29,3,17,3,3,163,0,3,353,13,3,0,11] [(1048447,(Tree.step 1048448 1647231 2 [3,29,3,3,163,13,3,0,11] [(1048573,(Tree.step 1048574 1748991 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1647219 2 [3,29,3,3,163,353,3,11] []))])),(1048447,(Tree.step 1048448 1367341 2 [3,29,3,3,163,13,3,0] [(1048573,(Tree.step 1048574 1442586 2 [3,29,3,3,163,3] []))])),(1048573,(Tree.step 1048574 1367332 2 [3,29,3,3,163,353,3] []))])),(528391,(Tree.step 528392 1298549 2 [3,29,3,17,3,3,163,0,3,353,13,3,11] [(1048447,(Tree.step 1048448 1366234 2 [3,29,3,3,163,13,3,11] []))])),(1048447,(Tree.step 1048448 1139122 2 [3,29,3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 131072 841867 2 [3,0,3,0,3,7,3,0,317,3,17,3,17,3,0,3,29,3,11,3] [(262111,node3),(263167,node33),(524287,(Tree.step 524288 998383 2 [3,0,17,3,3] [(528391,(Tree.step 528392 1182326 2 [3,29,3,17,3,0,3,13,0,11] [(1048447,(Tree.step 1048448 1238177 2 [3,29,3,13,0,11] [(1048573,(Tree.step 1048574 1299559 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1238170 2 [3,29,3,11] []))]))])),(528391,(Tree.step 528392 997741 2 [17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node52 : Tree := (Tree.step 263168 841382 2 [0,3,3,0,3,17,17,3,0,107] [(524221,(Tree.step 524222 911008 2 [0,3,0,17,3,107] [(524287,(Tree.step 524288 1087775 2 [3,3,29,0,3,17,3,107,3,17,0] [(528391,(Tree.step 528392 1298595 2 [3,29,3,17,3,3,163,3,17,0,11] [(1048573,(Tree.step 1048574 1366277 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1139155 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1087013 2 [3,29,3,17,3,3,17,11] []))])),(524287,(Tree.step 524288 997759 2 [3,0,17,3,107] [(528391,(Tree.step 528392 1181522 2 [3,29,3,17,3,3,3,0,11] [(1048573,(Tree.step 1048574 1237288 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 997119 2 [17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 30699 583291 2 [7,3,0,3,0,3,11,3,0,3,7,3,0,167,3,317,3,3,7,3,17,3,7,3,0,3,29] [(131071,node2),(262111,(Tree.step 262112 660670 2 [3,0,0,3,3,0,3,17,17,3,0] [(263167,node52),(524221,(Tree.step 524222 707605 2 [0,3,0,17,3] [(524287,(Tree.step 524288 841890 2 [3,0,17,3] [(528391,(Tree.step 528392 997771 2 [17,3] []))])),(528391,(Tree.step 528392 841391 2 [17,3] []))])),(524287,(Tree.step 524288 782081 2 [3,0,17,3] [(528391,(Tree.step 528392 921513 2 [17,3] []))])),(528391,(Tree.step 528392 781650 2 [17,3] []))])),(263167,(Tree.step 263168 729824 2 [0,3,3,0,3,17,17,3,3,29,3,107] [(524287,(Tree.step 524288 856076 2 [3,0,17,3,3,107] [(528391,(Tree.step 528392 1001030 2 [17,3,3] []))])),(528391,(Tree.step 528392 855604 2 [17,3,3] []))])),(524287,(Tree.step 524288 684785 2 [3,0,17,3,3] [(528391,(Tree.step 528392 799331 2 [17,3,3] []))])),(528391,(Tree.step 528392 684455 2 [17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node78 : Tree := (Tree.step 23445 445461 2 [7,3,0,3,3,11,3,0,7,3,7,3,5,3,11,3,7,3] [(131071,(Tree.step 131072 599601 2 [3,0,3,0,3,7,3,0,5,3,17,7,3,11,3] [(263167,(Tree.step 263168 736624 2 [0,3,3,0,17,3,31,3,107] [(524287,(Tree.step 524288 852769 2 [3,0,17,31,107] [(528391,(Tree.step 528392 984548 2 [31] []))])),(528391,(Tree.step 528392 852339 2 [31] []))])),(524287,(Tree.step 524288 694528 2 [3,0,17,31] [(528391,(Tree.step 528392 800678 2 [31] []))])),(528391,(Tree.step 528392 694217 2 [31] []))])),(263167,(Tree.step 263168 540502 2 [0,3,3,0,17,3,107] [(524287,(Tree.step 524288 622538 2 [3,0,17,107] [(528391,(Tree.step 528392 713204 2 [31] []))])),(528391,(Tree.step 528392 622289 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 6466 109931 2 [0,3,7,3,3,0,3,11,71,3,167,3,3,0,3,7] [(8191,node1),(16447,(Tree.step 16448 202452 2 [7,3,0,3,11,3,7,3,167,3,317,0,3,7,3,7,3,5] [(19531,node78),(131071,(Tree.step 131072 243560 2 [3,7,317,3,5] []))])),(19531,(Tree.step 19532 164334 2 [7,3,0,3,11,3,7,11,3,7] [(131071,(Tree.step 131072 198288 2 [3,7,7] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 10 [131071,8191,19,5,3] [131071,8191,19] 131072 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 11 [8191,19,5,3] [8191,19] 8192 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 12 [19,5,3] [19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {19,5,3} {19}) (after : ∀p∈Y\{19,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 12 [19,5,3] [19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J933

end

section

/- Arithmetic witnesses for the 991 source at index 1209. -/

namespace OMA.Weight257.Foundation991J1209
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^1209:ℕ).log2+1)/257^1209
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 9206414207/8015093376
private def ceilMass : ℚ := 272708749/237419916


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 2147483648 9050171609 4 [3,7,3,0,3,0,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,7,3,163,3,5,9241,3] [(2164293631,(Tree.step 2164293632 11304319293 4 [3,7,0,3,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,3,163,3,5,9241,3,0,3] [(4311744511,(Tree.step 4311744512 13145368234 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,0,3,7] [(4328587261,(Tree.step 4328587262 14477699424 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,7,54151] [(7507656703,(Tree.step 7507656704 15376226080 4 [7,3,102679,3,73,3,163,3,7,54151,5] []))])),(7507656703,(Tree.step 7507656704 13881921204 4 [7,3,102679,3,73,3,163,3,3,7] []))])),(4328587261,(Tree.step 4328587262 12344241765 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,54151] [(7507656703,(Tree.step 7507656704 13035644052 4 [7,3,102679,3,73,3,163,3,54151] []))])),(7507656703,(Tree.step 7507656704 11881413097 4 [7,3,102679,3,73,3,163,3,3] []))])),(4311744511,(Tree.step 4311744512 10429161895 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,7] [(7507656703,(Tree.step 7507656704 10918425987 4 [7,3,102679,3,73,3,163,3,7] []))])),(7507656703,(Tree.step 7507656704 9442680695 4 [7,3,102679,3,73,3,163,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 272478048 7356907309 4 [233,3,0,3,3,239,3,0,7,3,0,3,3,13,3,29,3,17,3,5,7,3,5,3,3,5,3,107,3,8941,3,13,1499,3,7,3,5,3,7,3] [(2147483647,node2),(2164293631,(Tree.step 2164293632 9039968161 4 [3,7,0,3,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,3,163,3,5,0,3] [(4311744511,(Tree.step 4311744512 10416487412 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,0,3,7] [(4328587261,(Tree.step 4328587262 11293141345 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,7,54151] [(7507656703,(Tree.step 7507656704 11869065355 4 [7,3,102679,3,73,3,163,7,54151] []))])),(7507656703,(Tree.step 7507656704 10904535203 4 [7,3,102679,3,73,3,163,3,7] []))])),(4328587261,(Tree.step 4328587262 9741502043 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,54151] [(7507656703,(Tree.step 7507656704 10197779639 4 [7,3,102679,3,73,3,163,54151] []))])),(7507656703,(Tree.step 7507656704 9431573543 4 [7,3,102679,3,73,3,163,3] []))])),(4311744511,(Tree.step 4311744512 8434901849 4 [3,29,3,0,3,5] [(7507656703,(Tree.step 7507656704 8774853784 4 [7,3,102679,3,73,3,163,7] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node25 : Tree := (Tree.step 744007 14136138 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,17,3,5,0,3,5,3] [(1048573,(Tree.step 2561496 58914412 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,5,3,0,3,3,7,3,5] [(16842751,(Tree.step 16842752 75523194 3 [31,3,3,11,3,41,3,3,223,0,3,5,3,23,3] [(29212543,(Tree.step 29212544 84233999 3 [31,3,3,11,41,3,3,223,5,3,23,3,5] []))])),(29212543,(Tree.step 29212544 64576816 3 [31,3,41,3,5,5] []))])),(2113567,(Tree.step 2113568 28704633 3 [3,47,3,13,3,0,3,7,3,3,5,3,5,3,0,47,3,5] [(16777183,(Tree.step 16777184 30813419 3 [3,0,3,0,5] [(16842751,(Tree.step 16842752 35906062 3 [31,3,3,41,3,0,5,3,5,23] [(29212543,(Tree.step 29212544 37618588 3 [31,3,41,3,3,5,23] []))])),(29212543,(Tree.step 29212544 32170769 3 [] []))])),(16842751,(Tree.step 16842752 33268977 3 [3,0,5] [(29212543,(Tree.step 29212544 34734058 3 [31,3,41,3,3,3,23] []))]))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node43 : Tree := (Tree.step 524288 10904101 2 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,5,3,13,3,3,17,3,5,107,3,5,3,7,0,3,5,3] [(528391,(Tree.step 29988805 809697730 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,29,3,5,3,3,5,3,7,17,3,5,3,13,3,5,3,5,3,3,5,3,7,3,3,5,3,13,3,3257,3,3,83] [])),(1048573,(Tree.step 1048574 25714741 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,13,3,5,17,3,5,3,3,5,3,7,3,5,3,7,3] [(2113567,(Tree.step 2113568 54100459 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,13,3,5,3,3,5,3,0,3,7,3,5,3,7,3,5,47,3,5,3] [(16842751,(Tree.step 16842752 65954232 3 [31,3,3,41,3,3,29,0,3,5,5,5,3,23] [(29326783,(Tree.step 29326784 71498955 3 [31,3,3,11,41,3,3,223,5,3,5,3,3,17,23,3,5] []))])),(29326783,(Tree.step 29326784 58067884 3 [31,3,41,3,5,5,3] []))])),(16842751,(Tree.step 16842752 29578268 3 [3,3,0] [(29326783,(Tree.step 29326784 30726027 3 [] []))]))])),(2113567,(Tree.step 2113568 15832068 2 [3,47,13,3,3,7,13,3,5,3,5,3,3,7,5,3,47,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 131008 2227151 2 [0,3,0,3,7,3,0,3,29,3,7,3,0,3,0,0,3,5,3,3,17] [(131071,node1),(228223,(Tree.step 307558 5228486 2 [0,3,7,3,3,29,3,13,0,3,0,3,5,3,17,3] [(524287,node25),(528391,(Tree.step 735896 13982029 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,17,3,5,11,3,29,3] [(2113567,(Tree.step 2113568 28224545 3 [3,47,3,13,3,0,3,7,3,3,5,3,29,3,83,47,3,5] [(16842751,(Tree.step 16842752 32672572 3 [3,0,83,5] [(29212543,(Tree.step 29212544 34084481 3 [31,3,41,3,3,3,23] []))]))]))])),(2113567,(Tree.step 2113568 6838745 2 [3,13,3,3,47] []))])),(263167,(Tree.step 263168 4956659 2 [0,3,7,3,3,29,3,13,3,0,3,0,3,3,5,3,13,3,17,3,107,3,5,3] [(524287,node43),(528391,(Tree.step 528392 10820865 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,13,3,3,17,3,5,3,5,3,7,11,3,29,3] [(2113567,(Tree.step 2113568 15672251 2 [3,47,13,3,3,7,13,3,5,3,5,3,3,7,29,3,47,3] []))])),(2113567,(Tree.step 2113568 6249822 2 [3,13,3,13,3,3,47] []))])),(524287,(Tree.step 524288 3318353 2 [3,7,3,29,3,0,3,0,5,3,3,17,0,3] [(528391,(Tree.step 528392 5478447 2 [3,7,3,29,3,13,3,0,3,5,3,13,3,17,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 7292861 2 [3,7,3,29,3,13,3,0,3,3,13,17,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 9557864 2 [3,47,13,3,3,7,13,3,3,5,29,3,3,7,47,3] []))])),(2113567,(Tree.step 2113568 6845094 2 [3,13,3,13,3,5,29,47] []))])),(1048573,(Tree.step 1048574 3981510 2 [3,7,29,3,3,0,3,13,17,3,5] [(2113567,(Tree.step 2113568 4884939 2 [3,13,3,13,3,3,47] []))])),(2113567,(Tree.step 2113568 3998019 2 [13,3] []))])),(528391,(Tree.step 528392 3309789 2 [3,7,29,3,3,0,5,3,3,17,11,3] [(2113567,(Tree.step 2113568 3986774 2 [13,3] []))])),(2113567,(Tree.step 2113568 2653653 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 8 [1783,223,7] [1783] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,223,7} {1783}) (after : ∀p∈Y\{1783,223,7},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 8 [1783,223,7] [1783] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1209

end

section

/- Arithmetic witnesses for the 991 source at index 1253. -/

namespace OMA.Weight257.Foundation991J1253
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1253/2^((257^1253:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 17931608/17350109
private def ceilMass : ℚ := 193378/187107


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 524288 2898116 2 [3,7,3,29,3,0,3,0,5,3,17,3,5,13,3,107,3,5,0,3] [(528391,(Tree.step 528392 4009645 2 [3,7,29,3,3,0,5,3,3,5,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 4671208 2 [3,7,3,29,3,13,3,0,3,3,1367,3,3,5,3,3,0,3,5,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 5464525 2 [3,13,3,1367,3,3,0,3,29,3,47] [(4194271,(Tree.step 4194272 5721572 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4872178 2 [3,13,3,3,3,29,3] []))])),(2113567,(Tree.step 2113568 4632120 2 [3,13,3,1367,3,3,0,3,5,29,47] [(4194271,(Tree.step 4194272 4815506 2 [3,13,3,3,3,5,29,47] []))]))])),(1048573,(Tree.step 1048574 3258340 2 [3,7,29,3,3,0,3,3,5,3,3,5,5] [(2113567,(Tree.step 2113568 3750266 2 [] []))])),(2113567,(Tree.step 2113568 3311598 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 131072 1465103 2 [3,0,3,3,0,3,29,7,3,0,3,29,3,5,5,3,17,3,11,3,13] [(263167,(Tree.step 263168 2183482 2 [0,3,7,3,29,3,3,0,3,0,3,5,3,17,3,5,3,13,3,107,3,5] [(524287,node5),(528391,(Tree.step 528392 2893148 2 [3,7,29,3,3,0,5,3,3,5,13,3,3,5,11,3] [(2113567,(Tree.step 2113568 3305592 2 [] []))])),(2113567,(Tree.step 2113568 2484965 2 [] []))])),(524287,(Tree.step 524288 1850938 2 [3,3,29,0,3,5,17,3,13,0] [(528391,(Tree.step 528392 2373355 2 [3,7,29,3,3,0,5,3,3,5,13,3,0,3,11,3] [(1048573,(Tree.step 1048574 2609620 2 [3,7,29,3,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2964815 2 [] []))])),(2113567,(Tree.step 2113568 2683768 2 [] []))])),(1048573,(Tree.step 1048574 2004801 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1848734 2 [3,29,3,5,3,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 45531 865100 2 [3,0,3,0,11,3,0,3,7,3,0,5,3,29,3,3,5,3,17] [(131071,node3),(263167,(Tree.step 263168 1156197 2 [0,3,3,29,3,0,3,3,5,17,3,107,3] [(524287,(Tree.step 524288 1414891 2 [3,3,29,0,3,5,17,3,107,3,0] [(528391,(Tree.step 528392 1740565 2 [3,29,3,5,3,3,0,11] [(1048573,(Tree.step 1048574 1864352 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1503071 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1413603 2 [3,29,3,5,3,3,11] []))])),(524287,(Tree.step 524288 1047095 2 [3,0,5,17] [(528391,(Tree.step 528392 1266312 2 [3,29,3,5,3,0,11] [(1048573,(Tree.step 1048574 1336486 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 1046322 2 [5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 12083 205414 2 [3,7,3,0,0,3,11,3,7,83,3,5,3] [(16447,node2),(131071,(Tree.step 131072 252891 2 [3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node41 : Tree := (Tree.step 524288 2008560 2 [3,3,29,0,3,3,107,3,13,107,3,0] [(528391,(Tree.step 528392 2558222 2 [3,7,29,3,3,0,3,0,107,3,3,233,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2812344 2 [3,7,29,3,3,0,0,3,233,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 2964487 2 [7,3,0,233,3,5,3,5] [(2113567,(Tree.step 2113568 3358547 2 [] []))])),(2113567,(Tree.step 2113568 3177246 2 [] []))])),(2029567,(Tree.step 2029568 2683499 2 [7,3,0,233,3,5,3,3] [(2113567,(Tree.step 2113568 3024501 2 [] []))])),(2113567,(Tree.step 2113568 2876678 2 [] []))])),(1048573,(Tree.step 1048574 2175226 2 [3,7,29,3,3,0,0,3,233,3,3,5,5] [(2029567,(Tree.step 2029568 2272656 2 [7,3,0,233,3,5,5] [(2113567,(Tree.step 2113568 2564781 2 [] []))])),(2113567,(Tree.step 2113568 2450107 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node38 : Tree := (Tree.step 38785 736915 2 [3,0,3,0,11,3,0,3,7,3,0,3,7,3,67,3,3,7,3,19] [(131071,(Tree.step 131072 1156778 2 [3,0,3,3,0,3,29,7,3,0,3,3,67,3,3,107,3,19,3,11,3,13] [(263167,(Tree.step 263168 1602334 2 [0,3,3,29,3,0,3,67,3,3,107,19,3,3,13,107,3] [(524287,node41),(528391,(Tree.step 528392 2006172 2 [3,29,3,3,107,3,13,3,11] []))])),(524287,(Tree.step 524288 1415684 2 [3,3,29,0,3,3,107,3,13,0] [(528391,(Tree.step 528392 1741670 2 [3,29,3,3,107,3,13,0,11] [(1048573,(Tree.step 1048574 1865620 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1503967 2 [3,29,3] []))])),(528391,(Tree.step 528392 1414395 2 [3,29,3,3,107,3,13,11] []))])),(263167,(Tree.step 263168 955266 2 [0,3,3,0,67,3,19,107] [(524287,(Tree.step 524288 1145641 2 [3,3,29,0,3,3,107,3,107,3,0] [(528391,(Tree.step 528392 1374867 2 [3,29,3,3,107,3,3,0,11] [(1048573,(Tree.step 1048574 1450965 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1202777 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1144797 2 [3,29,3,3,107,3,3,11] []))])),(524287,(Tree.step 524288 879549 2 [3,0] [(528391,(Tree.step 528392 1046244 2 [3,107] []))])),(528391,(Tree.step 528392 879003 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node76 : Tree := (Tree.step 1048574 7034156 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,3,5,3,3,41,11,3,29,5,3] [(2029567,(Tree.step 2029568 7988925 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,3,29,5,3,13] [(2113567,(Tree.step 2113568 9819783 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,13,3,47,3] [(4194271,(Tree.step 4194272 10621996 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,3,47,3,7] []))])),(4194271,(Tree.step 4194272 8550523 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,3,7] []))])),(2113567,(Tree.step 2113568 8494063 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3] [(4074991,(Tree.step 4074992 9106375 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3,7] [(4194271,(Tree.step 4194272 9792189 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,47,3,7,7] []))])),(4194271,(Tree.step 4194272 9087744 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,29,3,3,7,47,3,7] []))])),(4074991,(Tree.step 4074992 7479351 2 [3,13,3,3,0,3,41,29,3] [(4194271,(Tree.step 4194272 7969394 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 7465913 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node75 : Tree := (Tree.step 528392 5712692 2 [3,7,3,29,3,13,3,0,3,3,0,3,107,3,0,3,5,3,13,3,0,3,5,3,17,3,41,0,3,5,11,3,29] [(1048573,node76),(2029567,(Tree.step 2029568 6326765 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,3,5,3,29,13] [(2113567,(Tree.step 2113568 7541537 2 [3,13,3,3,0,3,41,5,29,13,47] [(4194271,(Tree.step 4194272 8005892 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 6673907 2 [3,13,3,3,3,5,29] []))])),(2113567,(Tree.step 2113568 6734324 2 [3,13,3,3,0,3,0,3,41,5,29,47] [(4074991,(Tree.step 4074992 7113544 2 [3,13,3,3,0,3,41,5,29,47] [(4194271,(Tree.step 4194272 7525250 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 7102170 2 [3,13,3,3,3,5,29,47] []))])),(4074991,(Tree.step 4074992 6002877 2 [3,13,3,3,0,3,41,5,29] [(4194271,(Tree.step 4194272 6314510 2 [3,13,3,3,3,5,29] []))])),(4194271,(Tree.step 4194272 5994218 2 [3,13,3,3,3,5,29] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node99 : Tree := (Tree.step 1048574 4488574 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,3,5,3,3,41,5,3] [(2029567,(Tree.step 2029568 4889038 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,5,3,13] [(2113567,(Tree.step 2113568 5743227 2 [3,13,3,3,0,3,41,3,13,47] [(4194271,(Tree.step 4194272 6027845 2 [3,13,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 5109632 2 [3,13,3,3,3,3] []))])),(2113567,(Tree.step 2113568 5232635 2 [3,13,3,3,0,3,0,3,41,3,47] [(4074991,(Tree.step 4074992 5475064 2 [3,13,3,3,0,3,41,3,47] [(4194271,(Tree.step 4194272 5733126 2 [3,13,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 5467859 2 [3,13,3,3,3,3,47] []))])),(4074991,(Tree.step 4074992 4679478 2 [3,13,3,3,0,3,41,3] [(4194271,(Tree.step 4194272 4881176 2 [3,13,3,3,3,3] []))])),(4194271,(Tree.step 4194272 4673825 2 [3,13,3,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node74 : Tree := (Tree.step 524288 3874330 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,107,3,5,17,3,0,3] [(528391,node75),(1048573,node99),(2029567,(Tree.step 2029568 4169090 2 [7,3,0,5,3,5,3,3,13] [(2113567,(Tree.step 2113568 4830837 2 [3,13,3,3,0,3,41,5,13,47] [(4194271,(Tree.step 4194272 5030634 2 [3,13,3,3,3,5,47] []))]))])),(2113567,(Tree.step 2113568 4464412 2 [3,13,3,3,0,3,0,3,41,5,47] [(4074991,(Tree.step 4074992 4639690 2 [3,13,3,3,0,3,41,5,47] [(4194271,(Tree.step 4194272 4823688 2 [3,13,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 4634516 2 [3,13,3,3,3,5,47] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node73 : Tree := (Tree.step 524222 2816492 2 [0,3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,3,13,3,107,3,5,17,3] [(524287,node74),(528391,(Tree.step 528392 3866111 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,5,17,3,11,3] [(2029567,(Tree.step 2029568 4159575 2 [7,3,0,5,3,5,3,3,13] [(2113567,(Tree.step 2113568 4818944 2 [3,13,3,3,0,3,41,29,13,47] [(4194271,(Tree.step 4194272 5017739 2 [3,13,3,3,3,29,47] []))]))])),(2113567,(Tree.step 2113568 4454254 2 [3,13,3,3,0,3,0,3,41,29,47] [(4074991,(Tree.step 4074992 4628720 2 [3,13,3,3,0,3,41,29,47] [(4194271,(Tree.step 4194272 4811831 2 [3,13,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 4623569 2 [3,13,3,3,3,29,47] []))]))])),(2029567,(Tree.step 2029568 2982021 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 3413208 2 [] []))])),(2113567,(Tree.step 2113568 3213077 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node131 : Tree := (Tree.step 1048574 4809025 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,13,3,3,5,3,11,3,29,5,3] [(2029567,(Tree.step 2029568 5236913 2 [7,3,3,13,0,3,5,3,3,0,13,3,5,3,3,29,5,3,13] [(2113567,(Tree.step 2113568 6121062 2 [3,13,3,3,0,3,3,29,3,13,47] [(4194271,(Tree.step 4194272 6423458 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5472531 2 [3,13,3,3,3,29,3] []))])),(2113567,(Tree.step 2113568 5578353 2 [3,13,3,3,0,3,0,3,3,29,3,47] [(4074991,(Tree.step 4074992 5836066 2 [3,13,3,3,0,3,3,29,3,47] [(4194271,(Tree.step 4194272 6110328 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5828409 2 [3,13,3,3,3,29,3,47] []))])),(4074991,(Tree.step 4074992 5013026 2 [3,13,3,3,0,3,3,29,3] [(4194271,(Tree.step 4194272 5228514 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 5006985 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node130 : Tree := (Tree.step 528392 4152346 2 [3,7,29,3,3,0,3,0,3,107,3,0,3,5,13,3,3,13,3,5,0,3,11,3] [(1048573,node131),(2029567,(Tree.step 2029568 4467526 2 [7,3,3,13,0,3,5,3,3,0,13,3,5,3,3,5,3,29,13] [(2113567,(Tree.step 2113568 5151079 2 [3,13,3,3,0,3,3,5,29,13,47] [(4194271,(Tree.step 4194272 5363567 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4637872 2 [3,13,3,3,3,5,29] []))])),(2113567,(Tree.step 2113568 4761268 2 [3,13,3,3,0,3,0,3,3,5,29,47] [(4074991,(Tree.step 4074992 4947752 2 [3,13,3,3,0,3,3,5,29,47] [(4194271,(Tree.step 4194272 5143476 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4942247 2 [3,13,3,3,3,5,29,47] []))])),(4074991,(Tree.step 4074992 4303562 2 [3,13,3,3,0,3,3,5,29] [(4194271,(Tree.step 4194272 4461412 2 [3,13,3,3,3,5,29] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node72 : Tree := (Tree.step 263168 2318276 2 [0,3,7,3,29,3,3,0,3,0,67,3,0,3,107,3,17,3,5,3,13,3,0,3,13,107,3,5] [(524221,node73),(524287,(Tree.step 524288 3041728 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,3,13,107,3,5,0,3] [(528391,node130),(1048573,(Tree.step 1048574 3407861 2 [3,7,29,3,3,0,0,3,3,5,3,13,3,5,5] [(2029567,(Tree.step 2029568 3633846 2 [7,3,0,5,3,13,5,5] [(2113567,(Tree.step 2113568 4168456 2 [13] []))])),(2113567,(Tree.step 2113568 3892760 2 [] []))])),(2029567,(Tree.step 2029568 3220490 2 [7,3,0,5,3,13,5,3] [(2113567,(Tree.step 2113568 3665927 2 [] []))])),(2113567,(Tree.step 2113568 3450983 2 [] []))])),(528391,(Tree.step 528392 3036660 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,13,3,5,11,3] [(2029567,(Tree.step 2029568 3214809 2 [7,3,0,5,3,13,5,3] [(2113567,(Tree.step 2113568 3659074 2 [] []))])),(2113567,(Tree.step 2113568 3444910 2 [] []))])),(2029567,(Tree.step 2029568 2429269 2 [7,3,0,5,3,13,5] [(2113567,(Tree.step 2113568 2750042 2 [] []))])),(2113567,(Tree.step 2113568 2618627 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node168 : Tree := (Tree.step 524288 2321523 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,17,3,0,3] [(528391,(Tree.step 528392 3041819 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 3407975 2 [3,7,29,3,3,0,0,3,3,5,3,3,11,3,5] [(2029567,(Tree.step 2029568 3633976 2 [7,3,0,5,3,3,3,5] [(2113567,(Tree.step 2113568 4168615 2 [13] []))])),(2113567,(Tree.step 2113568 3892898 2 [] []))])),(2029567,(Tree.step 2029568 3220591 2 [7,3,0,5,3,3,3,3] [(2113567,(Tree.step 2113568 3666050 2 [] []))])),(2113567,(Tree.step 2113568 3451092 2 [] []))])),(1048573,(Tree.step 1048574 2547090 2 [3,7,29,3,3,0,0,3,3,5,3,3,5] [(2029567,(Tree.step 2029568 2681711 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 3051096 2 [] []))])),(2113567,(Tree.step 2113568 2890176 2 [] []))])),(2029567,(Tree.step 2029568 2432834 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2754273 2 [] []))])),(2113567,(Tree.step 2113568 2622463 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node188 : Tree := (Tree.step 524288 1972173 2 [3,3,29,0,3,3,107,17,3,13,3,0] [(528391,(Tree.step 528392 2503744 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,13,0,3,11,3] [(1048573,(Tree.step 1048574 2746644 2 [3,7,29,3,3,0,0,3,3,5,3,13,11,3,5] [(2029567,(Tree.step 2029568 2891577 2 [7,3,0,5,3,13,3,5] [(2113567,(Tree.step 2113568 3271537 2 [] []))])),(2113567,(Tree.step 2113568 3099268 2 [] []))])),(2029567,(Tree.step 2029568 2623617 2 [7,3,0,5,3,13,3,3] [(2113567,(Tree.step 2113568 2953756 2 [] []))])),(2113567,(Tree.step 2113568 2812606 2 [] []))])),(1048573,(Tree.step 1048574 2132614 2 [3,7,29,3,3,0,0,3,3,5,3,13,5] [(2029567,(Tree.step 2029568 2226182 2 [7,3,0,5,3,13,5] [(2113567,(Tree.step 2113568 2510026 2 [] []))])),(2113567,(Tree.step 2113568 2400091 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node71 : Tree := (Tree.step 262112 1577102 2 [3,0,3,0,3,29,3,0,3,67,3,3,107,3,17,3,11,3,13,0,3] [(263167,node72),(524221,(Tree.step 524222 1814434 2 [0,3,3,29,0,3,3,107,17,3,3,13,17] [(524287,node168),(528391,(Tree.step 528392 2318333 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,17,3,11,3] [(2029567,(Tree.step 2029568 2429332 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2750117 2 [] []))])),(2113567,(Tree.step 2113568 2618695 2 [] []))]))])),(524287,node188),(528391,(Tree.step 528392 1969870 2 [3,29,3,3,107,3,13,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node205 : Tree := (Tree.step 1048448 2945546 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,0,3,11,3,0] [(1048573,(Tree.step 1048574 3261468 2 [3,7,29,3,3,0,0,3,3,5,3,3,5,11,3,0,5] [(2029567,(Tree.step 2029568 3452798 2 [7,3,0,5,3,5,3,0,5] [(2096893,(Tree.step 2096894 3660649 2 [7,3,0,5,3,5,3,5] [(2113567,(Tree.step 2113568 4161655 2 [13] []))])),(2113567,(Tree.step 2113568 3911250 2 [] []))])),(2096893,(Tree.step 2096894 3446306 2 [7,3,0,5,3,5,3,5] [(2113567,(Tree.step 2113568 3903459 2 [] []))])),(2113567,(Tree.step 2113568 3682336 2 [] []))])),(2029567,(Tree.step 2029568 3100722 2 [7,3,0,5,3,5,3,3,0] [(2096893,(Tree.step 2096894 3267324 2 [7,3,0,5,3,5,3,3] [(2113567,(Tree.step 2113568 3689319 2 [] []))])),(2113567,(Tree.step 2113568 3491176 2 [] []))])),(2096893,(Tree.step 2096894 3095486 2 [7,3,0,5,3,5,3,3] [(2113567,(Tree.step 2113568 3484967 2 [] []))])),(2113567,(Tree.step 2113568 3307639 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node228 : Tree := (Tree.step 1048448 2300241 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,0,3,0] [(1048573,(Tree.step 1048574 2503656 2 [3,7,29,3,3,0,0,3,3,5,3,3,5,0,5] [(2029567,(Tree.step 2029568 2623520 2 [7,3,0,5,3,5,0,5] [(2096893,(Tree.step 2096894 2750998 2 [7,3,0,5,3,5,5] [(2113567,(Tree.step 2113568 3104430 2 [] []))])),(2113567,(Tree.step 2113568 2953643 2 [] []))])),(2096893,(Tree.step 2096894 2619494 2 [7,3,0,5,3,5,5] [(2113567,(Tree.step 2113568 2948891 2 [] []))])),(2113567,(Tree.step 2113568 2812503 2 [] []))])),(2029567,(Tree.step 2029568 2401027 2 [7,3,0,5,3,5,3,0] [(2096893,(Tree.step 2096894 2507361 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2816856 2 [] []))])),(2113567,(Tree.step 2113568 2692150 2 [] []))])),(2096893,(Tree.step 2096894 2397654 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2688202 2 [] []))])),(2113567,(Tree.step 2113568 2574397 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node203 : Tree := (Tree.step 524288 2127376 2 [3,7,3,29,3,0,3,0,3,0,107,3,0,3,17,3,5,13,3,107,3,5,0,3] [(528391,(Tree.step 528392 2685393 2 [3,7,29,3,3,0,3,0,107,3,0,3,3,5,13,3,3,5,0,3,11,3] [(1048447,node205),(1048573,(Tree.step 1048574 2945511 2 [3,7,29,3,3,0,0,3,3,3,5,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 3100684 2 [7,3,0,3,5,3,5,3,5] [(2113567,(Tree.step 2113568 3491131 2 [] []))])),(2113567,(Tree.step 2113568 3307599 2 [] []))])),(2029567,(Tree.step 2029568 2813772 2 [7,3,0,3,5,3,5,3,3] [(2113567,(Tree.step 2113568 3152547 2 [] []))])),(2113567,(Tree.step 2113568 3002121 2 [] []))])),(1048447,node228),(1048573,(Tree.step 1048574 2300218 2 [3,7,29,3,3,0,0,3,3,3,5,3,3,5,5] [(2029567,(Tree.step 2029568 2401003 2 [7,3,0,3,5,3,5,5] [(2113567,(Tree.step 2113568 2692122 2 [] []))])),(2113567,(Tree.step 2113568 2574371 2 [] []))])),(2029567,(Tree.step 2029568 2213301 2 [7,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 2473169 2 [] []))])),(2113567,(Tree.step 2113568 2373438 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node251 : Tree := (Tree.step 528392 2124896 2 [3,7,29,3,3,0,3,0,107,3,0,3,3,5,13,3,3,5,11,3] [(1048447,(Tree.step 1048448 2297341 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,11,3,0] [(2029567,(Tree.step 2029568 2397868 2 [7,3,0,5,3,5,3,0] [(2096893,(Tree.step 2096894 2503916 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2812809 2 [] []))])),(2113567,(Tree.step 2113568 2688453 2 [] []))])),(2096893,(Tree.step 2096894 2394504 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2684516 2 [] []))])),(2113567,(Tree.step 2113568 2571016 2 [] []))])),(2029567,(Tree.step 2029568 2210616 2 [7,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 2470048 2 [] []))])),(2113567,(Tree.step 2113568 2370564 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node202 : Tree := (Tree.step 263168 1712443 2 [0,3,3,29,3,0,3,67,3,3,107,3,0,17,3,3,13,107,3] [(524287,node203),(528391,node251),(1048447,(Tree.step 1048448 1832141 2 [3,29,3,3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node265 : Tree := (Tree.step 528392 1849441 2 [3,29,3,3,107,0,3,13,0,11] [(1048447,(Tree.step 1048448 1978715 2 [3,29,3,3,13,0,11] [(1048573,(Tree.step 1048574 2127400 2 [3,7,29,3,3,0,0,3,3,5,3,11,3,0,5] [(2029567,(Tree.step 2029568 2213327 2 [7,3,0,5,3,3,0,5] [(2096893,(Tree.step 2096894 2303373 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 2578051 2 [] []))])),(2113567,(Tree.step 2113568 2473199 2 [] []))])),(2096893,(Tree.step 2096894 2210460 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 2469867 2 [] []))])),(2113567,(Tree.step 2113568 2373466 2 [] []))]))])),(1048573,(Tree.step 1048574 1978698 2 [3,29,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node70 : Tree := (Tree.step 131072 1250078 2 [3,0,3,3,0,3,29,7,3,0,3,3,67,3,3,107,0,3,0,5,3,17,3,11,3,13] [(262111,node71),(263167,node202),(524287,(Tree.step 524288 1515930 2 [3,3,29,0,3,3,107,0,17,3,13,0] [(528391,node265),(1048447,(Tree.step 1048448 1608986 2 [3,29,3,3,13,0] [(1048573,(Tree.step 1048574 1714199 2 [3,29,3,3] []))])),(1048573,(Tree.step 1048574 1608974 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1514570 2 [3,29,3,3,107,0,3,13,11] [(1048447,(Tree.step 1048448 1607453 2 [3,29,3,3,13,11] []))])),(1048447,(Tree.step 1048448 1318424 2 [3,29,3,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node285 : Tree := (Tree.step 524288 1712524 2 [3,3,29,0,3,3,107,17,3,107,3,17,0] [(528391,(Tree.step 528392 2125011 2 [3,7,29,3,3,0,3,0,107,3,3,5,3,5,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 2297453 2 [3,7,29,3,3,0,0,3,3,5,3,5,3,11,3,5] [(2029567,(Tree.step 2029568 2397990 2 [7,3,0,5,5,3,3,5] [(2113567,(Tree.step 2113568 2688596 2 [] []))])),(2113567,(Tree.step 2113568 2571147 2 [] []))])),(2029567,(Tree.step 2029568 2210741 2 [7,3,0,5,5,3,3,3] [(2113567,(Tree.step 2113568 2470193 2 [] []))])),(2113567,(Tree.step 2113568 2370697 2 [] []))])),(1048573,(Tree.step 1048574 1832218 2 [3,29,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node282 : Tree := (Tree.step 262112 945390 2 [3,0,0,3,3,0,67,3,3,17,0] [(263167,(Tree.step 263168 1249101 2 [0,3,3,29,3,0,3,67,3,3,107,17,3,0,3,107,3] [(524221,(Tree.step 524222 1393461 2 [0,3,3,29,0,3,3,107,17,3,107,3,17] [(524287,node285),(528391,(Tree.step 528392 1710788 2 [3,29,3,3,107,3,3,17,11] []))])),(524287,(Tree.step 524288 1514608 2 [3,3,29,0,3,3,107,17,3,3,107,3,0] [(528391,(Tree.step 528392 1847620 2 [3,29,3,3,107,3,3,3,0,11] [(1048573,(Tree.step 1048574 1976614 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1607485 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1513250 2 [3,29,3,3,107,3,3,3,11] []))])),(524221,(Tree.step 524222 1034204 2 [0,3,0,3,107,17] [(524287,(Tree.step 524288 1250125 2 [3,3,29,0,3,3,107,17,3,17,0] [(528391,(Tree.step 528392 1514633 2 [3,29,3,3,107,3,17,0,11] [(1048573,(Tree.step 1048574 1607512 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1318468 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1249119 2 [3,29,3,3,107,3,17,11] []))])),(524287,(Tree.step 524288 1132685 2 [3,3,29,0,3,3,107,17,3,3,0] [(528391,(Tree.step 528392 1357720 2 [3,29,3,3,107,3,3,0,11] [(1048573,(Tree.step 1048574 1431880 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1188504 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1131859 2 [3,29,3,3,107,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node312 : Tree := (Tree.step 263168 1034714 2 [0,3,3,0,67,3,3,107,3,17,107] [(524287,(Tree.step 524288 1230251 2 [3,3,29,0,3,3,107,0,17,3,107,3,0] [(528391,(Tree.step 528392 1465118 2 [3,29,3,3,107,0,3,3,0,11] [(1048447,(Tree.step 1048448 1545086 2 [3,29,3,3,3,0,11] [(1048573,(Tree.step 1048574 1634275 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1545075 2 [3,29,3,3,3,11] []))])),(1048447,(Tree.step 1048448 1290837 2 [3,29,3,3,3,0] [(1048573,(Tree.step 1048574 1357692 2 [3,29,3,3,3] []))])),(1048573,(Tree.step 1048574 1290830 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1229355 2 [3,29,3,3,107,0,3,3,11] [(1048447,(Tree.step 1048448 1289851 2 [3,29,3,3,3,11] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node69 : Tree := (Tree.step 38420 806818 2 [3,0,3,0,11,3,0,3,7,3,0,3,7,3,67,3,7,3,0,3,3,5,3,17] [(131071,node70),(262111,node282),(263167,node312),(524287,(Tree.step 524288 953531 2 [3,0,17] [(528391,(Tree.step 528392 1124689 2 [3,29,3,3,107,0,3,0,11] [(1048447,(Tree.step 1048448 1175111 2 [3,29,3,3,0,11] [(1048573,(Tree.step 1048574 1230260 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1175105 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 952946 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node37 : Tree := (Tree.step 11517 218830 2 [3,7,3,0,0,3,11,3,7,3,19,3,7,0,3,7,3] [(16381,node38),(16447,node69),(131071,(Tree.step 131072 265163 2 [3,3,0,7,3,3,0,11] [(262111,(Tree.step 262112 278582 2 [3,0,3,11] [(263167,(Tree.step 263168 321309 2 [3] []))])),(263167,(Tree.step 263168 305051 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 4787 62234 1 [0,3,7,3,0,3,0,3,19] [(7927,node1),(8191,node37),(16447,(Tree.step 16448 128293 2 [7,3,3,11,19,3,7,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked203 : validate floorMass ceilMass 9 [524287,263167,131071,16447,8191,991,31] [524287,263167,131071,16447,8191,991] 524288 node203=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked202 : validate floorMass ceilMass 10 [263167,131071,16447,8191,991,31] [263167,131071,16447,8191,991] 263168 node202=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked203
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked74 : validate floorMass ceilMass 7 [524287,524221,263167,262111,131071,16447,8191,991,31] [524287,524221,263167,131071,16447,991] 524288 node74=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked73 : validate floorMass ceilMass 8 [524221,263167,262111,131071,16447,8191,991,31] [524221,263167,131071,16447,991] 524222 node73=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked74
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked72 : validate floorMass ceilMass 9 [263167,262111,131071,16447,8191,991,31] [263167,262111,131071,16447,991] 263168 node72=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked73
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked71 : validate floorMass ceilMass 10 [262111,131071,16447,8191,991,31] [262111,131071,16447,991] 262112 node71=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked72
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked70 : validate floorMass ceilMass 11 [131071,16447,8191,991,31] [131071,16447,8191,991] 131072 node70=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked71
    · exact checked202
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked69 : validate floorMass ceilMass 12 [16447,8191,991,31] [16447,8191,991] 16448 node69=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked70
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked37 : validate floorMass ceilMass 13 [8191,991,31] [8191,991] 8192 node37=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact checked69
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 12 [16447,7927,991,31] [16447,7927] 16448 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 13 [7927,991,31] [7927] 7928 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 14 [991,31] [991] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · exact checked37
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {991,31} {991}) (after : ∀p∈Y\{991,31},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 14 [991,31] [991] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1253

end

section

/- Arithmetic witnesses for the 991 source at index 1458. -/

namespace OMA.Weight257.Foundation991J1458
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^1458:ℕ).log2+1)/257^1458
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 455375348/261651933
private def ceilMass : ℚ := 5128129/2946547


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 2113568 46389580 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,0,3,7,3,11,3,17,3,13,3,5,3,47,3,5,3] [(2499967,(Tree.step 7198957 179973931 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,3,5,3,0,3,3,5,3,17,3,3,5,3,967,3] [(16842751,(Tree.step 16842752 339467685 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,3,0,3,5,5,3,17,3,5,5,3,967,3,5,23,3,0,3] [(64946143,(Tree.step 64946144 420961272 3 [3,7,3,11,3,23,3,743,3,223,3,11,17,3,5,967,3,5,3,0,3,5,3] [(134742007,(Tree.step 134742008 476045005 3 [3,3,23,743,3,3,11,3,5,3,5,3,0] [(269484013,(Tree.step 269484014 509371190 3 [23,3,11,5,5] []))]))])),(134742007,(Tree.step 134742008 374403559 3 [3,3,23,743,3,3,11,5,3,5,3,5,0] [(269484013,(Tree.step 269484014 394714313 3 [23,3,11,5,5] []))]))])),(64946143,(Tree.step 64946144 202410081 3 [3,7,11,3,3,743,223,3,17,3,967,3,5] []))])),(16842751,(Tree.step 16842752 56303790 3 [31,3,3,41,3,3,11,17,3,3,5,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node19 : Tree := (Tree.step 2113568 24233502 3 [3,47,3,13,3,0,3,7,3,3,7,3,0,3,19,0,3,7,3,3,17,47,3,5] [(2499967,(Tree.step 2499968 39580466 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,37,0,3,19,3,47,3,5,3,0,3,5] [(4074991,(Tree.step 4074992 64729026 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,47,3,5,3,0,3,5,3,7,3,443] [(4999933,(Tree.step 5369909 134247743 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,3,5,3,17,7,3,443,3,13,5,3,7,3] [(16842751,(Tree.step 16842752 212849564 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,17,3,443,3,13,3,7,3,5,23,3,0] [(134742007,(Tree.step 134742008 226076568 3 [3,743,3,3,5] []))]))])),(16842751,(Tree.step 16842752 82605995 3 [31,3,3,11,3,41,3,3,223,5,3,17,5,3,967,443,3,23,3] []))])),(4999933,(Tree.step 4999934 57921037 3 [47,3,31,3,0,3,7,3,41,3,7,3,37,3,19,3,3,5,3,5,3,7] [(16842751,(Tree.step 16842752 72532016 3 [31,3,3,11,3,41,3,3,223,37,3,3,11,5,3,17,3,7,23,3] []))])),(16842751,(Tree.step 16842752 47182009 3 [31,3,3,41,3,37,3,5,3,5,3,23] []))])),(4074991,(Tree.step 4074992 31797289 3 [3,47,3,13,3,0,3,7,3,3,7,3,3,17,47,3,5,7,3] [(16842751,(Tree.step 16842752 37146189 3 [31,3,3,41,3,3,17,5,3,443,23] []))])),(16842751,(Tree.step 16842752 27770434 3 [3,3,17,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 664556 12626573 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,0,3,7,107,3,0,3,3,0,3,7,3] [(2029567,(Tree.step 2029568 22726205 3 [7,3,47,3,3,13,3,0,0,3,7,3,0,3,7,3,3,17,13,3,5] [(2113567,node3),(2499967,(Tree.step 2499968 37579085 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,13,3,5,3,0,3,5] [(4999933,(Tree.step 4999934 55819825 3 [47,3,31,3,0,3,7,3,41,3,3,5,3,5,3,7] [(16842751,(Tree.step 16842752 70888344 3 [31,3,3,11,3,41,3,3,223,3,0,3,7,23,3] [(64946143,(Tree.step 64946144 74124607 3 [3,11,3,223,3] []))]))])),(16842751,(Tree.step 16842752 45234959 3 [31,3,3,41,3,3,5,3,23] []))])),(16842751,(Tree.step 16842752 26241900 3 [3,3,17] []))])),(2113567,node19),(2499967,(Tree.step 2499968 20819038 3 [3,47,3,13,3,0,3,7,3,3,7,3,0,3,19,0,3,5] [(4074991,(Tree.step 4074992 26764136 3 [3,47,3,13,3,0,3,7,3,0,3,5,7,3] [(4999933,(Tree.step 4999934 34882500 3 [47,3,31,3,0,3,7,3,41,3,7,3,443,5,3] [(16842751,(Tree.step 16842752 41667796 3 [31,3,3,41,3,443,3,7,23] []))])),(16842751,(Tree.step 16842752 31250535 3 [3,5] []))])),(4999933,(Tree.step 4999934 25421231 3 [47,3,3,0,7,3,7,3,3,19,5,3] [(16842751,(Tree.step 16842752 29572398 3 [3,3] []))])),(16842751,(Tree.step 16842752 23914624 3 [3,5] []))])),(4074991,(Tree.step 4074992 15086982 2 [3,47,13,3,3,7,3,7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node42 : Tree := (Tree.step 131072 1025949 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 1426666 2 [0,3,3,29,3,0,3,5,3,769,3,13,107,3] [(524287,(Tree.step 524288 1795150 2 [3,3,29,0,3,3,769,13,107,3,0] [(528391,(Tree.step 528392 2289424 2 [3,7,29,3,3,0,3,769,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2508502 2 [3,7,29,3,3,0,769,3,3,3,5,11,3,5] [(2113567,(Tree.step 2113568 2844208 2 [3] []))])),(2113567,(Tree.step 2113568 2584561 2 [3] []))])),(1048573,(Tree.step 1048574 1939516 2 [3,29,3,769,3] []))])),(528391,(Tree.step 528392 1793077 2 [3,29,3,3,769,13,3,11] []))])),(524287,(Tree.step 524288 1264137 2 [3,3,29,0,3,3,769,13,0] [(528391,(Tree.step 528392 1562541 2 [3,29,3,3,769,13,0,11] [(1048573,(Tree.step 1048574 1670790 2 [3,29,3,769,11] []))])),(1048573,(Tree.step 1048574 1341129 2 [3,29,3,769] []))])),(528391,(Tree.step 528392 1263011 2 [3,29,3,3,769,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node41 : Tree := (Tree.step 38242 650128 2 [3,0,3,0,11,3,0,3,7,3,0,7,3,5,3] [(131071,node42),(263167,(Tree.step 263168 850152 2 [0,3,3,0,5,3,107] [(524287,(Tree.step 524288 1027315 2 [3,0,3,107] [(528391,(Tree.step 528392 1239949 2 [3,29,3,3,769,3,0,11] [(1048573,(Tree.step 1048574 1307154 2 [3,29,3,769,3,11] []))]))])),(528391,(Tree.step 528392 1026571 2 [3] []))])),(524287,(Tree.step 524288 783782 2 [3,0,3] [(528391,(Tree.step 528392 939642 2 [3] []))])),(528391,(Tree.step 528392 783304 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 18974 360510 2 [7,3,0,3,3,11,3,0,7,3,3,167,3,317,3,0,3,7,3,17,19,3,7,3,0,3,13,3] [(19531,node1),(37657,node41),(131071,(Tree.step 131072 465899 2 [3,3,0,7,3,317,3,3,17,3,13,3,11] [(263167,(Tree.step 263168 557246 2 [0,3,3,0,3,17,67,3,3,3,107] [(524287,(Tree.step 524288 635047 2 [3,0,17,3,461,107] [(528391,(Tree.step 528392 720486 2 [17,3,461] []))])),(528391,(Tree.step 528392 634808 2 [17,3,461] []))]))])),(263167,(Tree.step 263168 429416 2 [3,3,17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 9 [19531,991,31,19,5,3] [19531,991] 19532 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 10 [991,31,19,5,3] [991,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {991,31,19,5,3} {991,19}) (after : ∀p∈Y\{991,31,19,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 10 [991,31,19,5,3] [991,19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1458

end

section

/- Arithmetic witnesses for the 991 source at index 1600. -/

namespace OMA.Weight257.Foundation991J1600
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1600/2^((257^1600:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1048297655265/524410946593
private def ceilMass : ℚ := 83226775343/41634197902


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node6 : Tree := (Tree.step 2395190784 79041295881 4 [3,7,3,31,3,0,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,3,0,3,5,3,33773,109,3,5,3,0,5,3,0,3,31,3,5,3,17,3,17,3,157,3,5,3,7,3,9241,3,5,3,17,0,3,181,3,720703] [(4311744511,(Tree.step 5388552675 188599343671 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,33773,3,5,3,0,3,5,3,0,3,5,3,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,3,181,3,720703,3,7,3,19,3,0] [(19897657543,(Tree.step 19897657544 258643464744 4 [31,3,223,3,11,3,7,3,97,3,241,3,23,3,7,3,17,3,5,17,3,5,3,3,7,3,3,5,3,17,3,3,720703,3,19,3,0,5,3,7] [(137975824351,(Tree.step 137975824352 273280001188 4 [3,97,3,7,5,3,5,3,7] []))])),(39640469503,(Tree.step 39640469504 218270018837 4 [3,223,11,3,3,97,241,3,3,7,17,3,3,5,7,3,3,5,17,3,720703,3,3,0,5,3] [(137975824351,(Tree.step 137975824352 228602484985 4 [3,97,3,7,5,3,3] []))])),(137975824351,(Tree.step 137975824352 196264313959 4 [3,97,3,7,3,5,3,5,3] []))])),(4328587261,(Tree.step 5362476054 176961709846 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,33773,3,5,3,0,3,5,3,0,3,5,3,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,54151,3,23,3,13] [(19897657543,(Tree.step 19897657544 242248334067 4 [31,3,223,3,11,3,7,3,97,3,241,3,23,3,7,3,17,3,5,17,3,5,3,3,7,3,3,5,3,17,3,23,3,13,5,3,7] [])),(39640469503,(Tree.step 39640469504 204645737887 4 [3,223,11,3,3,97,241,3,3,7,17,3,3,5,7,3,3,5,17,3,3,13,5,3] []))])),(4935778303,(Tree.step 4935778304 153559092250 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,3,181,3,720703,3,5,3,7,3] [])),(19897657543,(Tree.step 19897657544 89857998809 4 [31,3,3,11,7,3,3,241,23,3,3,17,17,3,3,7,3,3,17,3,720703,5,3] [])),(39640469503,(Tree.step 39640469504 84124328951 4 [3,11,3,241,3,17,3,7,3,17,720703,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node25 : Tree := (Tree.step 2164293632 35101046031 4 [3,7,3,31,0,3,13,3,3,102679,3,7,3,29,3,8353,3,73,3,23,3,0,3,5,109,3,5,3,5,3,0,31,3,5,3,3,17,157,3,5,3,0,3,181,3] [(4311744511,(Tree.step 4311744512 50672572769 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 78530738683 4 [7,3,31,3,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,17,3,17,3,3,5,3,7,3,7,3,19,3,54151,3,23,3] [(4935778303,(Tree.step 4935778304 151643731133 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,7,3,19,3,0,54151,3,23,3,13,5,3,7,3] [(137975824351,(Tree.step 137975824352 156868203631 4 [3,97,3,7,5,13] []))])),(19897657543,(Tree.step 19897657544 89198724645 4 [31,3,3,11,7,3,3,241,23,3,3,17,17,3,3,7,3,19,3,23,3,5,3] [])),(39640469503,(Tree.step 39640469504 83546234022 4 [3,11,3,241,3,17,3,7,3,3,3,5] []))])),(4935778303,(Tree.step 4935778304 73556031028 4 [7,3,31,3,3,13,3,11,102679,3,7,3,3,8353,3,241,73,3,23,3,3,5,3,17,3,17,3,3,5,3,7,3,3,181,3,720703,7,3,19,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 54910066119 4 [31,3,7,3,23,3,17,3,3,19,5] [])),(39640469503,(Tree.step 39640469504 52714549187 4 [] []))])),(4328587261,(Tree.step 4328587262 47535637075 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,54151,3,23] [(4935778303,(Tree.step 4935778304 68959378566 4 [7,3,31,3,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,17,3,17,3,3,5,3,54151,3,23,5,3,7] [])),(19897657543,(Tree.step 19897657544 51504844084 4 [31,3,7,3,23,3,17,3,23,5] [])),(39640469503,(Tree.step 39640469504 49448445511 4 [] []))])),(4935778303,(Tree.step 4935778304 45550570926 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,3,17,3,5,3,3,181,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 37219023766 4 [31,3,7,3,23,3,17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 743378867 21557987143 4 [3,0,3,7,3,239,3,0,3,13,3,0,3,102679,3,13,3,29,3,8353,73,3,5,3,0,3,5,3,109,3,5,3,5,3,0,5,3,31,3,5,3,5,3,157,3,5] [(2147483647,(Tree.step 2147483648 35245384425 4 [3,7,3,31,3,0,3,13,3,0,3,102679,3,7,3,29,3,8353,3,73,3,23,3,0,3,5,109,3,5,3,5,3,0,31,3,5,3,3,17,3,157,3,5,3,9241,3,5,3] [(2164293631,node6),(4311744511,(Tree.step 4311744512 50955563281 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,3,5,3,7,3,19] [(4935778303,(Tree.step 4935778304 74153835583 4 [7,3,31,3,3,13,3,11,102679,3,7,3,3,8353,3,241,73,3,23,3,3,5,3,17,3,17,3,3,5,3,7,3,3,5,3,17,7,3,19,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 55242521043 4 [31,3,7,3,23,3,17,3,3,19,5] [])),(39640469503,(Tree.step 39640469504 53020875784 4 [] []))])),(4935778303,(Tree.step 4935778304 45793937749 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,3,17,3,5,3,3,5,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 37381346549 4 [31,3,7,3,23,3,17,3,3] []))])),(2164293631,node25),(4311744511,(Tree.step 4311744512 27845535496 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,0,3,5,3,5,3,5,3,0,3,5,3,3,5,7,3] [(4935778303,(Tree.step 4935778304 34040418806 4 [7,3,3,13,102679,3,3,8353,73,3,3,5,3,3,17,3,5,7,3,5,3] [])),(19897657543,(Tree.step 19897657544 29162000255 4 [] []))])),(4935778303,(Tree.step 4935778304 25380559940 4 [7,3,3,13,102679,3,3,8353,73,3,3,5,3,3,5,5,3] [])),(19897657543,(Tree.step 19897657544 22394654099 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 114066712 2851667807 3 [7,3,233,3,0,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,3,7,3,5,3,139,3,5,3,109,0,3,7,3,41,3,13,3,5,3] [(134742007,node4),(2147483647,(Tree.step 2147483648 3252565995 3 [3,0,3,3,109,41] [(2164293631,(Tree.step 2164293632 3699407222 3 [3,3,109] []))])),(2164293631,(Tree.step 2164293632 3251149482 3 [3,3,109] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 23328881 583222028 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,29,3,5,3,0,3,5,3,7,17,3,3,5,3,7,5,3,139,3,10211,3,13,23,3,0,3,7] [(29326783,node3),(134742007,(Tree.step 134742008 705343339 3 [3,233,3,23,3,743,3,7,3,11,3,5,3,3,7,17,3,3,7,3,139,3,5,3,13,0,3] [(269484013,(Tree.step 269484014 787824979 3 [233,23,3,3,7,11,3,3,7,3,7,3,3,5,13,5] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 9781095 224965188 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,5,3,29,3,3,0,3,5,19,3,5,3,3,5,3,139,10211] [(16842751,node2),(29326783,(Tree.step 29326784 337542737 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,3,5,3,7,5,3,139,3,5,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node57 : Tree := (Tree.step 1048574 4759678 2 [3,7,3,29,3,13,3,0,3,3,11,163,3,0,0,3,3,0,3,11,3,0,17,3,3,5,3,11,3,29,5,3] [(2029567,(Tree.step 2029568 5178447 2 [7,3,3,13,0,3,11,3,3,7,0,3,3,0,1747,3,5,3,3,29,5,3,13] [(2113567,(Tree.step 2113568 6046418 2 [3,13,3,11,3,3,7,0,3,0,1747,3,3,29,3,13,47] [(2509861,(Tree.step 2509862 6555887 2 [3,13,3,0,3,3,29,3,13,47,7] [(4194271,(Tree.step 4194272 6903994 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 6341307 2 [3,13,3,3,7,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 5575093 2 [3,13,3,0,3,3,29,3,13,7] [(4194271,(Tree.step 4194272 5842902 2 [3,13,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 5408717 2 [3,13,3,3,7,3,3,29,3] []))])),(2113567,(Tree.step 2113568 5516292 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,0,1747,3,3,29,3,47] [(2509861,(Tree.step 2509862 5937230 2 [3,13,3,3,0,0,3,3,29,3,47,7] [(4074991,(Tree.step 4074992 6230040 2 [3,13,3,0,3,29,3,47,7] [(4194271,(Tree.step 4194272 6543576 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 6221315 2 [3,13,3,3,29,3,47,7] []))])),(4074991,(Tree.step 4074992 5768173 2 [3,13,3,3,7,3,0,1747,3,29,3,47] [(4194271,(Tree.step 4194272 6035945 2 [3,13,3,3,7,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5760693 2 [3,13,3,3,7,3,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 5092703 2 [3,13,3,3,0,0,3,3,29,3,7] [(4074991,(Tree.step 4074992 5322055 2 [3,13,3,0,3,29,3,7] [(4194271,(Tree.step 4194272 5565574 2 [3,13,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 5315247 2 [3,13,3,3,29,3,7] []))])),(4074991,(Tree.step 4074992 4959426 2 [3,13,3,0,3,29,3] [(4194271,(Tree.step 4194272 5170234 2 [3,13,3,3,7,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4953514 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node56 : Tree := (Tree.step 528392 4115504 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,3,107,3,0,461,3,11,13,3,3,17,3,3,5,0,3,11,3] [(1048573,node57),(2029567,(Tree.step 2029568 4424907 2 [7,3,3,13,0,3,11,3,0,3,0,3,5,3,3,5,3,29,13] [(2113567,(Tree.step 2113568 5098116 2 [3,13,3,11,3,3,7,0,3,0,1747,3,3,5,29,13,47] [(2509861,(Tree.step 2509862 5455586 2 [3,13,3,0,3,3,5,29,13,47,7] [(4194271,(Tree.step 4194272 5694521 2 [3,13,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 5306168 2 [3,13,3,3,7,3,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4711324 2 [3,13,3,0,3,3,5,29,13] [(4194271,(Tree.step 4194272 4901164 2 [3,13,3,3,5,29] []))])),(4194271,(Tree.step 4194272 4591957 2 [3,13,3,3,5,29] []))])),(2113567,(Tree.step 2113568 4715982 2 [3,13,3,11,3,0,3,0,11,0,3,3,5,29,47] [(2509861,(Tree.step 2509862 5020272 2 [3,13,3,3,0,0,3,3,5,29,47,7] [(4074991,(Tree.step 4074992 5228039 2 [3,13,3,0,3,5,29,47,7] [(4194271,(Tree.step 4194272 5447058 2 [3,13,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 5221893 2 [3,13,3,3,5,29,47,7] []))])),(4074991,(Tree.step 4074992 4898867 2 [3,13,3,0,3,5,29,47] [(4194271,(Tree.step 4194272 5090668 2 [3,13,3,3,7,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4893470 2 [3,13,3,3,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4362151 2 [3,13,3,3,0,0,3,3,5,29] [(4074991,(Tree.step 4074992 4529341 2 [3,13,3,0,3,5,29] [(4194271,(Tree.step 4194272 4704525 2 [3,13,3,3,5,29] []))])),(4194271,(Tree.step 4194272 4524409 2 [3,13,3,3,5,29] []))])),(4074991,(Tree.step 4074992 4264000 2 [3,13,3,0,3,5,29] [(4194271,(Tree.step 4194272 4418909 2 [3,13,3,3,5,29] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node103 : Tree := (Tree.step 1048574 3381179 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,3,5,5] [(2029567,(Tree.step 2029568 3603524 2 [7,3,0,11,3,0,3,5,5] [(2113567,(Tree.step 2113568 4131328 2 [11,3,0,3,13] [(2509861,(Tree.step 2509862 4379932 2 [3,13,3,0,3,3,3,13,47] [(4194271,(Tree.step 4194272 4543541 2 [3,13,3,3,3,47] []))]))])),(2509861,(Tree.step 2509862 3805905 2 [3] []))])),(2113567,(Tree.step 2113568 3860362 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 4076571 2 [3,0,3] [(4074991,(Tree.step 4074992 4222221 2 [3,13,0,3,3] [(4194271,(Tree.step 4194272 4374055 2 [3,13,3,3,3,47] []))]))]))])),(2509861,(Tree.step 2509862 3558741 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node55 : Tree := (Tree.step 524288 3020454 2 [3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,13,3,3,17,107,3,5,0,3] [(528391,node56),(1048573,node103),(2029567,(Tree.step 2029568 3196651 2 [7,3,0,11,3,0,3,5,3] [(2113567,(Tree.step 2113568 3637180 2 [11,3,0] [(2509861,(Tree.step 2509862 3828493 2 [3] []))])),(2509861,(Tree.step 2509862 3354907 2 [] []))])),(2113567,(Tree.step 2113568 3425498 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3594672 2 [] []))])),(2509861,(Tree.step 2509862 3161360 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node54 : Tree := (Tree.step 263168 2304913 2 [0,3,7,3,29,3,3,0,3,0,3,17,3,17,3,163,67,3,0,3,107,3,3,461,3,3,13,3,5,3,17,107,3,5] [(524287,node55),(528391,(Tree.step 528392 3015456 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,13,3,3,17,3,5,11,3] [(2029567,(Tree.step 2029568 3191054 2 [7,3,0,11,3,0,3,5,3] [(2113567,(Tree.step 2113568 3630435 2 [11,3,0] [(2509861,(Tree.step 2509862 3821020 2 [3] []))])),(2509861,(Tree.step 2509862 3348743 2 [] []))])),(2113567,(Tree.step 2113568 3419514 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3588083 2 [] []))])),(2509861,(Tree.step 2509862 3155886 2 [] []))])),(2029567,(Tree.step 2029568 2414600 2 [7,3,0,3,5] [(2113567,(Tree.step 2113568 2732641 2 [11,3,0] [(2509861,(Tree.step 2509862 2847463 2 [] []))]))])),(2113567,(Tree.step 2113568 2602845 2 [11,3,0,11] [(2509861,(Tree.step 2509862 2706811 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node135 : Tree := (Tree.step 528392 2489311 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,11,13,3,3,17,0,3,11,3] [(1048573,(Tree.step 1048574 2729285 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,11,3,5] [(2029567,(Tree.step 2029568 2872345 2 [7,3,0,11,3,0,3,3,5] [(2113567,(Tree.step 2113568 3248624 2 [11,3,0] [(2509861,(Tree.step 2509862 3400392 2 [] []))])),(2509861,(Tree.step 2509862 2999481 2 [] []))])),(2113567,(Tree.step 2113568 3078697 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3214671 2 [] []))])),(2509861,(Tree.step 2509862 2843820 2 [] []))])),(2029567,(Tree.step 2029568 2607774 2 [7,3,0,11,3,0,3,3,3] [(2113567,(Tree.step 2113568 2935066 2 [11,3,0] [(2509861,(Tree.step 2509862 3058394 2 [] []))])),(2509861,(Tree.step 2509862 2712142 2 [] []))])),(2113567,(Tree.step 2113568 2795654 2 [11,3,0,11] [(2509861,(Tree.step 2509862 2907322 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node53 : Tree := (Tree.step 228224 1570370 2 [3,0,3,0,3,29,3,0,3,3,17,3,17,3,163,3,67,3,3,107,3,461,3,11,3,13,5,3] [(263167,node54),(524287,(Tree.step 524288 1962493 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,13,3,17,0] [(528391,node135),(1048573,(Tree.step 1048574 2121300 2 [3,7,29,3,3,0,3,163,0,3,3,3,17,5] [(2029567,(Tree.step 2029568 2213857 2 [7,3,0,3,5] [(2113567,(Tree.step 2113568 2495521 2 [11] []))])),(2113567,(Tree.step 2113568 2386825 2 [] []))]))])),(528391,(Tree.step 528392 1960214 2 [3,29,3,17,3,3,163,3,107,461,3,13,3,17,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node157 : Tree := (Tree.step 528392 2537586 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,5,3,3,17,3,37,3,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2768626 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,37,3,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 2905289 2 [7,3,0,11,3,0,3,3,5,3,5] [(2113567,(Tree.step 2113568 3260185 2 [11,3,0,3] [(2509861,(Tree.step 2509862 3402766 2 [] []))])),(2509861,(Tree.step 2509862 3026076 2 [] []))])),(2113567,(Tree.step 2113568 3099573 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 3228174 2 [] []))])),(2509861,(Tree.step 2509862 2878103 2 [] []))])),(2029567,(Tree.step 2029568 2651921 2 [7,3,0,11,3,0,3,3,5,3,3] [(2113567,(Tree.step 2113568 2963009 2 [11,3,0,3] [(2509861,(Tree.step 2509862 3080314 2 [] []))])),(2509861,(Tree.step 2509862 2752196 2 [] []))])),(2113567,(Tree.step 2113568 2829745 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 2936545 2 [] []))])),(2509861,(Tree.step 2509862 2629252 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node52 : Tree := (Tree.step 131072 1208754 2 [3,0,3,3,0,3,29,7,3,0,3,317,3,17,3,17,3,3,67,3,3,107,13,3,461,3,0,3,5,3,3,5,3,37,11,3,13] [(228223,node53),(263167,(Tree.step 263168 1641708 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,3,5,3,5,3,37,3,13,107,3] [(524287,(Tree.step 524288 2026919 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,5,3,3,17,3,37,13,107,3,0] [(528391,node157),(1048573,(Tree.step 1048574 2183223 2 [3,7,29,3,3,0,3,163,0,3,3,3,17,37,3,3,3,5,5] [(2029567,(Tree.step 2029568 2273814 2 [7,3,0,3,3,5,5] [(2113567,(Tree.step 2113568 2543594 2 [11,3,0,3] [(2509861,(Tree.step 2509862 2635701 2 [] []))]))])),(2113567,(Tree.step 2113568 2438223 2 [11,3] []))]))])),(528391,(Tree.step 528392 2024668 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,17,3,37,13,3,11] []))])),(524287,(Tree.step 524288 1460234 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,5,3,3,37,13,0] [(528391,(Tree.step 528392 1773047 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,13,0,11] [(1048573,(Tree.step 1048574 1891505 2 [3,29,3,3,163,3,3,17,37,11] []))])),(1048573,(Tree.step 1048574 1546372 2 [3,29,3,3,163,3,37] []))])),(528391,(Tree.step 528392 1458972 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node184 : Tree := (Tree.step 228224 942737 2 [3,0,0,3,3,0,3,17,17,3,3,67,3,3,461,5,3] [(263167,(Tree.step 263168 1244874 2 [0,3,3,29,3,0,3,3,17,17,3,67,3,3,107,3,461,3,5,3,107,3] [(524287,(Tree.step 524288 1508893 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,3,107,3,0] [(528391,(Tree.step 528392 1839749 2 [3,29,3,17,3,3,163,3,107,461,3,3,17,3,0,11] [(1048573,(Tree.step 1048574 1967608 2 [3,29,3,3,163,3,17,3,11] []))])),(1048573,(Tree.step 1048574 1601049 2 [3,29,3,3,163,3,3] []))])),(528391,(Tree.step 528392 1507545 2 [3,29,3,17,3,3,163,3,107,461,3,3,3,11] []))])),(524287,(Tree.step 524288 1129208 2 [3,3,29,0,3,17,3,3,107,461,3,0] [(528391,(Tree.step 528392 1353125 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,11] [(1048573,(Tree.step 1048574 1426771 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1184676 2 [3,29,3] []))])),(528391,(Tree.step 528392 1128387 2 [3,29,3,17,3,3,107,461,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 37513 787780 2 [3,0,3,0,11,3,0,3,7,3,0,167,3,317,3,17,3,7,3,17,3,3,7,3,67,3,0,3,13,3,461,5,3,0,3,7,3,5,3] [(37657,node1),(131071,node52),(228223,node184),(263167,(Tree.step 263168 1006239 2 [0,3,3,0,3,17,17,3,67,3,3,461,3,5,3,5,3,107] [(524287,(Tree.step 524288 1193313 2 [3,3,29,0,3,17,3,3,107,461,5,3,3,37,107,3,0] [(528391,(Tree.step 528392 1416760 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,3,0,11] [(1048573,(Tree.step 1048574 1491392 2 [3,29,3,3,163,3,37,3,11] []))])),(1048573,(Tree.step 1048574 1250225 2 [3,29,3,3,163,3,37,3] []))])),(528391,(Tree.step 528392 1192470 2 [3,29,3,17,3,3,107,461,5,3,3,37,3,11] []))])),(524287,(Tree.step 524288 929297 2 [3,0,17,3,461,5,3,3] [(528391,(Tree.step 528392 1093739 2 [3,29,3,17,3,3,107,461,5,3,3,37,0,11] [(1048573,(Tree.step 1048574 1141359 2 [3,29,3,37,11] []))]))])),(528391,(Tree.step 528392 928742 2 [17,3,461,5,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked56 : validate floorMass ceilMass 7 [528391,524287,263167,228223,131071,1783,991,223,31,19,7,5,3] [528391,524287,263167,228223,131071,991,19] 528392 node56=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked55 : validate floorMass ceilMass 8 [524287,263167,228223,131071,1783,991,223,31,19,7,5,3] [524287,263167,228223,131071,991,19] 524288 node55=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked56
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked54 : validate floorMass ceilMass 9 [263167,228223,131071,1783,991,223,31,19,7,5,3] [263167,228223,131071,991,19] 263168 node54=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked55
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked53 : validate floorMass ceilMass 10 [228223,131071,1783,991,223,31,19,7,5,3] [228223,131071,991,19] 228224 node53=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked54
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked52 : validate floorMass ceilMass 11 [131071,1783,991,223,31,19,7,5,3] [131071,1783,991,19] 131072 node52=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked53
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : validate floorMass ceilMass 8 [134742007,29326783,16842751,37657,1783,991,223,31,19,7,5,3] [134742007,29326783,37657] 134742008 node4=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 9 [29326783,16842751,37657,1783,991,223,31,19,7,5,3] [29326783,16842751,37657] 29326784 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked4
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 10 [16842751,37657,1783,991,223,31,19,7,5,3] [16842751,37657,1783] 16842752 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 11 [37657,1783,991,223,31,19,7,5,3] [37657,1783] 37658 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 12 [1783,991,223,31,19,7,5,3] [1783,991,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · exact checked52
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,991,223,31,19,7,5,3} {1783,991,19}) (after : ∀p∈Y\{1783,991,223,31,19,7,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 12 [1783,991,223,31,19,7,5,3] [1783,991,19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1600

end

section

/- Arithmetic witnesses for the 991 source at index 1778. -/

namespace OMA.Weight257.Foundation991J1778
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1778/2^((257^1778:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 206306119/206241998
private def ceilMass : ℚ := 25961605/25953536


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node13 : Tree := (Tree.step 2113568 44387100 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,5,3,0,3,47,3,5,3] [(4226107,(Tree.step 4226108 69591315 3 [47,3,31,3,3,0,3,11,3,7,3,41,3,3,223,11,3,5,3,3,5,3,17,7,3,5,3,3,0,3,5,47,3,5,3,17,7,3,5,3] [(16777183,(Tree.step 16777184 81206580 3 [3,31,3,0,3,11,3,41,3,3,223,3,5,3,5,3,17,3,5,3,5,3,17,3,5,3,5,3] [(16842751,(Tree.step 16842752 104117265 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,5,3,17,3,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 86750666 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,3,5,5,3,17,3,5,3,23,3] []))])),(16777183,(Tree.step 16777184 48843074 3 [3,31,0,3,3,41,3,3,191,0,3,3,5,5,3,3,5,5,3,5] [(16842751,(Tree.step 16842752 58012724 3 [31,3,3,41,3,191,0,3,5,5,3,5,5,3,5,23] [(16904431,(Tree.step 16904432 65234392 3 [31,3,3,41,3,5,5,3,5,5,3,5,23,37] []))])),(16904431,(Tree.step 16904432 54247976 3 [31,3,3,41,3,5,5,3,5,5,3,5,37] []))])),(16842751,(Tree.step 16842752 52191164 3 [31,3,3,41,3,191,0,3,5,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 57964055 3 [31,3,3,41,3,5,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 48806192 3 [31,3,3,41,3,5,5,3,5,3,5,3,37] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 887724 23968544 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,0,3,5,3,0] [(1048573,(Tree.step 5787031 156249849 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,11,3,5,3,7,3,5,3,17,3,59,7,3,5,3,13,3,7,3,5,3,13] [(16842751,(Tree.step 16842752 255670034 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,5,3,7,5,3,17,3,59,5,3,13,3,5,3,13,23,3,0] [(16904431,(Tree.step 18425922 534351755 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,5,3,7,3,3,17,3,5,5,3,13,3,3,5,5,3,13,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 618999753 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,3,5,3,3,5,3,5,3,3,5,3,1489,3,13,0,3] [(269484013,(Tree.step 269484014 672245826 3 [233,23,3,3,7,11,3,5,5,3,5,5,3,5,3,3,13,5] []))]))])),(134742007,(Tree.step 134742008 273569782 3 [3,3,23,743,3,3,11,3,3,89,3,3,5,59,3,3,3,5,3,0] [(269484013,(Tree.step 269484014 283493637 3 [23,3,11,89,5,3,5] []))]))])),(16904431,(Tree.step 16904432 237583855 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,7,5,3,17,3,5,3,13,3,5,3,13,37,3,1489] []))])),(2113567,node13),(4226107,(Tree.step 4226108 30342118 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,3,0,7,3] [(16777183,(Tree.step 16777184 32520425 3 [3,0,3,3,5,3,3] [(16842751,(Tree.step 16842752 37619599 3 [31,3,3,41,3,5,5,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 34919585 3 [31,3,3,41,3,5,5,3,5,3,3,5,23] []))])),(16777183,(Tree.step 16777184 25307635 3 [3,0,3,3,0,3,5,3] [(16842751,(Tree.step 16842752 28784146 3 [3,0,5] [(16904431,(Tree.step 16904432 30579654 3 [3,5] []))])),(16904431,(Tree.step 16904432 26793273 3 [3,5] []))])),(16842751,(Tree.step 16842752 27176363 3 [3,0,5] [(16904431,(Tree.step 16904432 28771333 3 [3,5] []))])),(16904431,(Tree.step 16904432 25296997 3 [3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node36 : Tree := (Tree.step 876201 23657425 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,11,3,29,3,83] [(2113567,(Tree.step 2113568 43402953 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,29,3,83,3,47,3,5,3] [(4226107,(Tree.step 4226108 67202278 3 [47,3,31,3,3,0,3,3,7,3,41,3,11,3,5,3,5,3,7,3,5,29,3,83,3,47,3,5,3,7,3,5] [(16842751,(Tree.step 16842752 83297442 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,83,3,13,5,3,17,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 50921130 3 [31,3,3,41,3,191,0,3,5,5,3,5,83,3,5,3,23] [(16904431,(Tree.step 16904432 56401730 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 47618952 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,37] []))])),(4226107,(Tree.step 4226108 29845252 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,29,3,83,7,3] [(16842751,(Tree.step 16842752 34307596 3 [31,3,3,41,3,5,5,3,5,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 26804247 3 [3,0,5,83] [(16904431,(Tree.step 16904432 28354592 3 [3,5,83] []))])),(16904431,(Tree.step 16904432 24950683 3 [3,5,83] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 329617 6921956 2 [0,3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,107,3,5,3] [(524287,node4),(528391,node36),(2113567,(Tree.step 2113568 8981947 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,3,7,47,3] [(4226107,(Tree.step 4226108 9896441 2 [47,3,3,7,11,3,7,47,3,7] []))])),(4226107,(Tree.step 4226108 7507506 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node51 : Tree := (Tree.step 524288 4262807 2 [3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,0,3,5] [(528391,(Tree.step 528392 7581252 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 11057031 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,3,5,3,11,3,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 15557024 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,29,3,3,7,47,3] [(4226107,(Tree.step 4226108 21162216 3 [47,3,3,0,3,7,3,11,3,3,5,29,3,83,7,3,47,3,5,7,3] [(16842751,(Tree.step 16842752 23646176 3 [3,5,83,5,3] []))]))])),(4226107,(Tree.step 4226108 12476267 2 [47,3,3,7,11,3,29,3,7,7] []))])),(2113567,(Tree.step 2113568 9763081 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,5,3,29,3,47,3] [(4226107,(Tree.step 4226108 10757117 2 [47,3,3,7,11,3,3,29,3,47,3,7] []))])),(4226107,(Tree.step 4226108 8222580 2 [3,29] []))])),(1048573,(Tree.step 1048574 5286135 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 6572321 2 [3,13,3,3,0,3,3,47] [(4226107,(Tree.step 4226108 7048942 2 [3,47] []))])),(4226107,(Tree.step 4226108 5620935 2 [3] []))])),(2113567,(Tree.step 2113568 5164826 2 [3,13,3,3,0,3,5,47] [(4226107,(Tree.step 4226108 5454663 2 [3,47] []))])),(4226107,(Tree.step 4226108 4477891 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 146334 2780350 2 [3,0,3,7,0,3,29,3,3,0,3,0,3,11,3,829,3,3,17,3,5] [(263167,node3),(524287,node51),(528391,(Tree.step 528392 4250027 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 5147701 2 [3,13,3,3,0,3,29,47] [(4226107,(Tree.step 4226108 5435566 2 [3,29,47] []))])),(4226107,(Tree.step 4226108 4463790 2 [3,29] []))])),(2113567,(Tree.step 2113568 3301605 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node73 : Tree := (Tree.step 32888 456671 2 [3,0,3,3,11,3,0,7,3,17,3,5] [(131071,(Tree.step 131072 641961 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 814047 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 962756 2 [3,0,3,107] [(528391,(Tree.step 528392 1136506 2 [3,29,3,59,13,3,0,11] [(1048573,(Tree.step 1048574 1188011 2 [3,29,3,59,3,11] []))]))])),(528391,(Tree.step 528392 962160 2 [] []))])),(524287,(Tree.step 524288 758410 2 [3,0,3] [(528391,(Tree.step 528392 891575 2 [] []))])),(528391,(Tree.step 528392 758004 2 [] []))])),(263167,(Tree.step 263168 568415 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 666264 2 [3,0,3,107] [(528391,(Tree.step 528392 776330 2 [] []))])),(528391,(Tree.step 528392 665951 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 14786 251363 2 [3,7,3,0,0,3,11,3,7,3,0,3,7] [(16447,node2),(32887,node73),(131071,(Tree.step 131072 316653 2 [3,3,0,7,3,7,3,11] [(263167,(Tree.step 263168 373645 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 3217 35392 1 [3,0,3,7,0,3,0,3] [(4111,node1),(8191,(Tree.step 8192 90061 2 [3,7,3,3,0,3,11,0,3,7] [(16381,(Tree.step 16382 133099 2 [3,7,3,0,0,3,11,3,7,181,3,7] [(16447,(Tree.step 16448 283878 2 [7,3,0,3,3,11,3,0,7,3,181,3,7,3,7,3,5,3] [(131071,(Tree.step 131072 354124 2 [3,3,0,7,3,3,5,3,11] [(263167,(Tree.step 263168 414402 2 [3] []))])),(263167,(Tree.step 263168 332643 2 [3] []))])),(131071,(Tree.step 131072 158206 2 [3,7] []))])),(16447,(Tree.step 16448 148472 2 [7,3,0,3,11,3,7,3,7,3,7,3,5] [(131071,(Tree.step 131072 174502 2 [3,7,5] []))]))])),(16447,(Tree.step 16448 51994 1 [7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 8 [263167,16447,4111] [263167,16447,4111] 263168 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 9 [16447,4111] [16447,4111] 16448 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 10 [4111] [4111] 4112 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 11 [] [] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1778

end

section

/- Eight 991 source windows are incompatible with their ordinary prime support. -/

namespace OMA.Weight257.Eight991
open Finset OMA.Weight257Finite991

theorem no845 {e : ℕ} (je : 845≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^21*(∏r∈P,(r+1))=2^((257^845:ℕ).log2+1)*257^(e-845)*1766953*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,991,223,31,7}) (O:={1783,991}) (T:=257^e) (i:=(257^845:ℕ).log2+1) (k:=e-845)
    (u:=21) (v:=1766953) (b:=48391) (g:=Foundation991J845.target)
    (@Foundation991J845.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^845:ℕ).log2) je) (by decide +kernel) bal

theorem no889 {a : ℕ} (ha : 64≤ a) (da : (257^889:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=2^(a-(257^889:ℕ).log2)*257^(889)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-(257^889:ℕ).log2) (k:=889)
    (u:=0) (v:=1) (b:=1) (g:=Foundation991J889.target)
    (@Foundation991J889.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=889) da) (by decide +kernel) bal

theorem no933 {e : ℕ} (je : 933≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^5*(∏r∈P,(r+1))=2^((257^933:ℕ).log2+1)*257^(e-933)*19*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={19,5,3}) (O:={19}) (T:=257^e) (i:=(257^933:ℕ).log2+1) (k:=e-933)
    (u:=5) (v:=19) (b:=15) (g:=Foundation991J933.target)
    (@Foundation991J933.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^933:ℕ).log2) je) (by decide +kernel) bal

theorem no1209 {e : ℕ} (je : 1209≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^11*(∏r∈P,(r+1))=2^((257^1209:ℕ).log2+1)*257^(e-1209)*1783*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,223,7}) (O:={1783}) (T:=257^e) (i:=(257^1209:ℕ).log2+1) (k:=e-1209)
    (u:=11) (v:=1783) (b:=1561) (g:=Foundation991J1209.target)
    (@Foundation991J1209.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^1209:ℕ).log2) je) (by decide +kernel) bal

theorem no1253 {a : ℕ} (ha : 64≤ a) (da : (257^1253:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^10*(∏r∈P,(r+1))=2^(a-(257^1253:ℕ).log2)*257^(1253)*991*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={991,31}) (O:={991}) (T:=2^a) (i:=a-(257^1253:ℕ).log2) (k:=1253)
    (u:=10) (v:=991) (b:=31) (g:=Foundation991J1253.target)
    (@Foundation991J1253.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1253) da) (by decide +kernel) bal

theorem no1458 {e : ℕ} (je : 1458≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^15*(∏r∈P,(r+1))=2^((257^1458:ℕ).log2+1)*257^(e-1458)*18829*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={991,31,19,5,3}) (O:={991,19}) (T:=257^e) (i:=(257^1458:ℕ).log2+1) (k:=e-1458)
    (u:=15) (v:=18829) (b:=465) (g:=Foundation991J1458.target)
    (@Foundation991J1458.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^1458:ℕ).log2) je) (by decide +kernel) bal

theorem no1600 {a : ℕ} (ha : 64≤ a) (da : (257^1600:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^26*(∏r∈P,(r+1))=2^(a-(257^1600:ℕ).log2)*257^(1600)*33572107*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,991,223,31,19,7,5,3}) (O:={1783,991,19}) (T:=2^a) (i:=a-(257^1600:ℕ).log2) (k:=1600)
    (u:=26) (v:=33572107) (b:=725865) (g:=Foundation991J1600.target)
    (@Foundation991J1600.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1600) da) (by decide +kernel) bal

theorem no1778 {a : ℕ} (ha : 64≤ a) (da : (257^1778:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=2^(a-(257^1778:ℕ).log2)*257^(1778)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-(257^1778:ℕ).log2) (k:=1778)
    (u:=0) (v:=1) (b:=1) (g:=Foundation991J1778.target)
    (@Foundation991J1778.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1778) da) (by decide +kernel) bal

def records : Finset (ℕ×(ℕ×ℕ)) := {(845,5,19), (889,0,1), (933,21,1766953), (1209,15,18829), (1253,10,991), (1458,11,1783), (1600,26,33572107), (1778,0,1)}

theorem reject {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (row : (j,w)∈records) (da : (257^j:ℕ).log2≤ a) (ha : 64≤ a) (je : j≤ e)
    (off : 607∉U∪V) (o991 : 991∉U∪V) (o1783 : 1783∉U∪V)
    (pr : ∀p∈U∪V,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) : False := by
  have lu {p : ℕ} (h : p∉U∪V) : p∉U := fun m => h (mem_union_left _ m)
  have rv {p : ℕ} (h : p∉U∪V) : p∉V := fun m => h (mem_union_right _ m)
  have up (p : ℕ) (m : p∈U) := pr p (mem_union_left _ m)
  have vp (p : ℕ) (m : p∈V) := pr p (mem_union_right _ m)
  simp only [records, mem_insert, mem_singleton, Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no845 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no889 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no933 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1209 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1253 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no1458 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1600 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no1778 ha da (lu off) (lu o991) (lu o1783) up binary

end OMA.Weight257.Eight991

end

namespace OMA.Weight257.Allocations991

/-- In the 991 residual equations of reduction 53043, H4, the dyadic index exceeds 2000. -/
theorem original_index_gt_2000 :
  ∀ (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ), ∀ (a : ℕ) (U : Finset ℕ),
    let d := (257^j).log2
    let R := U∪V
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    320≤j → Disjoint U V → 607∉R → 991∉R →
    1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)} : Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r) → 2000<j := by
  intro j e V w a U
  dsimp only
  intro h8 da ha ep div je lower uv no607 no991 no1783 p4111 seed pr _ wm binary odd
  by_contra! upper
  have possible := OMA.Weight257.Low991.eight_possible lower upper h8 da ha ep div je wm
    uv no607 no991 no1783 p4111 seed pr binary odd
  have prime (p : ℕ) (m : p∈U∪V) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨size, pp, three, _, _⟩ := pr p m
    exact ⟨size,pp,three⟩
  exact OMA.Weight257.Eight991.reject possible da (by omega) je no607 no991 no1783 prime binary odd

end OMA.Weight257.Allocations991
