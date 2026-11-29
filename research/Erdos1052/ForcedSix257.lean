import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Six forced simple primes for the repeated-257 balance

Let P be a finite set of odd primes, with 5 in P and 257 outside P.
Assume its unitary-perfect balance has dyadic exponent a and exponent e
at 257. For a,e at least 32, the set P contains 3, 5, 7, 19, 31 and 223.

The argument uses the accepted ancestor's finite prime-path and Mersenne
estimates of @studer. A second bound sums all roots supported on 2 and 257
above a threshold. Below that threshold, nine disjoint cases use explicit
rational path weights. Every finite exclusion and rational comparison is
verified by the kernel. Only six auxiliary binary decisions are needed
to exclude a missing 19, 31 or 223.
-/

/- Tail estimates for the finite prime forests in the repeated-257 branch.
They hold for arbitrarily large finite sets and for all exponents in the
specified ranges. No bound on the power of 257 is required. -/

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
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

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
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
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤z.1 ∧ L≤z.2) :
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

/-- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤k ∧ L≤l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → K≤z.1 ∧ L≤z.2 ∧ p+1=2^z.1*257^z.2 := by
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

/-- A uniform bound requiring no primality tests. -/
theorem mixed_bound (s : Finset ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 128/127 := by
  have low (p : ℕ) (hp : p∈s) : 2≤p := by
    obtain ⟨k,l,hk,hl,e⟩ := repr p hp
    have ak : 2≤2^k := Nat.le_pow hk (a:=2)
    have al : 257≤257^l := Nat.le_pow hl (a:=257)
    nlinarith [Nat.mul_le_mul ak al]
  have mass := mixed_sum_from s 1 1 repr
  norm_num at mass
  have result := product_bound s low (b:=(1/128:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

/-- Primality excludes the three smallest first-power-257 roots. -/
theorem mixed_prime_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l) :
    ∏ p∈s,beta p ≤ 263168/262903 := by
  classical
  let u := s.filter fun p => ∃ k : ℕ, 4≤k ∧ p+1=2^k*257
  have sub : u ⊆ s := filter_subset _ _
  have first : ∀p∈u,∃ k l : ℕ, 4≤k ∧ 1≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨k,hk,eq⟩ := (mem_filter.mp hp).2
    exact ⟨k,1,hk,by decide,by simpa using eq⟩
  have second : ∀p∈s\u,∃ k l : ℕ, 1≤k ∧ 2≤l ∧ p+1=2^k*257^l := by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    obtain ⟨k,l,hk,hl,eq⟩ := repr p hs
    by_cases l2 : 2≤l
    · exact ⟨k,l,hk,l2,eq⟩
    have l1 : l=1 := by omega
    subst l
    rw [pow_one] at eq
    have k4 : 4≤k := by
      by_contra! short
      have word : ∀ t : Fin 4, 1≤t.val → ¬Nat.Prime (2^t.val*257-1) := by decide +kernel
      exact word ⟨k,short⟩ hk (by simpa only [← eq,Nat.add_sub_cancel] using pr p hs)
    exact (hu (mem_filter.mpr ⟨hs,k,k4,eq⟩)).elim
  have a := mixed_sum_from u 4 1 first
  have b := mixed_sum_from (s\u) 1 2 second
  norm_num at a b
  have split := sum_sdiff sub (f:=deficit)
  have mass : ∑ p∈s,deficit p ≤ 265/263168 := by linarith
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(265/263168:ℚ)) (by norm_num) mass
  norm_num at result
  exact result

private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/-- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result

/-- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0<D) (hm : 0<M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k*D := by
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

/-- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → 1≤z.1 ∧ 1≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤L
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

/-- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤p)
    (large : ∀p∈s,M≤p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤k ∧ 1≤l ∧ p+1=2^k*257^l)) :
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
  have w : (4:ℚ)*L+7<M := by exact_mod_cast room
  have pos : (0:ℚ)<M := by exact_mod_cast hm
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

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/

namespace OMA.Weight257Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def weight (p : ℕ) : ℚ :=
  if p=3 then 16/9 else if p=5 then 4/3 else if p=7 then 1
  else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  simpa only [weight,if_neg h3,if_neg h5,if_neg h7] using
    And.intro (one_add_le_B hp.two_le) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem weight_pos {p : ℕ} (hp : p.Prime) (h7 : p≠7) : 0 < weight p := by
  have := (weight_bounds hp h7).1
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  linarith

/-- Without 7 the Mersenne roots and the roots using 257 give a uniform
bound, valid for all exponents and all finite leaf sets. -/
theorem leaf_product {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ)
    (hL : ∀ p∈L, p.Prime ∧ p≠2 ∧ p≠7)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ)) :
    (∏ p∈L, weight p) ≤ (16/9*(16/15)*(64/63)*(2048/2047)) * ((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (h : p∈M) := (Finset.mem_filter.mp h).1
  have hzmem (p : ℕ) (h : p∈Z) := (Finset.mem_filter.mp h).1
  have m : (∏ p∈M, weight p) ≤ 16/9*(16/15)*(64/63)*(2048/2047) := by
    have bound := mersenne_bound weight M (fun p hp => (hL p (hm p hp)).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => ⟨weight_pos (hL p (hm p hp)).1 (hL p (hm p hp)).2.2,
        (weight_bounds (hL p (hm p hp)).1 (hL p (hm p hp)).2.2).2⟩)
      (by norm_num [weight])
    norm_num [weight] at bound ⊢
    exact bound
  have zbound : (∏ p∈Z, weight p) ≤ ((z:ℚ)/(z-3)) := by
    calc
      _ ≤ ∏ p∈Z, (((p:ℚ)+1)/((p:ℚ)-1)) :=
        Finset.prod_le_prod (fun p hp => (weight_pos (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).le) (fun p hp => (weight_bounds (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).2)
      _ ≤ _ := by
        have bound := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
          zleaf_form hz (by omega) (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.1
            (leaf p (hzmem p hp)) (Finset.mem_filter.mp hp).2)
        simpa using bound
  have e : (∏ p∈M,weight p) * (∏ p∈Z,weight p) = ∏ p∈L,weight p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [← e]
  exact mul_le_mul m zbound
    (Finset.prod_nonneg fun p hp => (weight_pos (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.2).le)
    (by norm_num)

set_option maxRecDepth 3000 in
/-- Every such simple-prime support contains 7, independently of the allocation
of the simple primes between its dyadic and odd source equations. -/
theorem seven_mem {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) : 7∈P := by
  classical
  by_contra h7
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have ne7 {p : ℕ} (hp : p∈P) : p≠7 := fun eq => h7 (eq ▸ hp)
  have hweight : ∀ p∈P, 1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/((p:ℚ)-1) :=
    fun p hp => weight_bounds (pr p hp).1 (ne7 hp)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance weight hweight
    (fun p hp c hc edge _ hmod => by
      rcases eq_or_ne c 3 with rfl|h3
      · have eq : p=5 := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 edge (by decide)
        rw [eq]
        norm_num [weight]
      rcases eq_or_ne c 5 with rfl|h5c
      · have floor : 19≤p := by
          by_contra! small
          have possibilities : p=4 ∨ p=9 ∨ p=14 := by omega
          have prime := (pr p hp).1
          rcases possibilities with rfl|rfl|rfl <;> norm_num at prime
        have lb := ((hweight p hp).2).trans (B_anti (a:=19) (by decide) floor)
        rw [show weight 5=(4/3:ℚ) by norm_num [weight]]
        norm_num at lb ⊢
        linarith
      · exfalso
        exact hmod (by simp only [weight,if_neg h3,if_neg h5c,if_neg (ne7 hc)]))
  have cap := leaf_product (z:=257) (by decide) (by decide) L
    (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2,ne7 (sub hp)⟩) leaf
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  have pos : 0 ≤ ∏p∈L,weight p :=
    Finset.prod_nonneg fun p hp => (weight_pos (pr p (sub hp)).1 (ne7 (sub hp))).le
  have all := mul_le_mul left cap pos (by norm_num)
  have rat : (257/256 * (258/257) : ℚ)*
      ((16/9*(16/15)*(64/63)*(2048/2047)) * (257/(257-3))) < 2 := by norm_num
  exact (not_lt_of_ge ineq) (all.trans_lt rat)

end OMA.Weight257Forest

/- Finite path certificates with the dyadic and 257-root tails bounded above a common threshold. -/

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p : ℕ} (hp : 2≤p) : A p≤W t p ∧ W t p≤B p := by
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
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∣q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣p+1
  three : ∀{p}, p∈P → 3∣p+1 → p=5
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
    have hn : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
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
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣p+1) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣p+1 ∧ d<c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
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
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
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
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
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
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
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

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch0

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,79] [19]

private def tbl : List (ℕ×ℚ) := [(3,(16228338771/10000000000)),
  (5,(6085627039/5000000000)),
  (7,(12315191539/10000000000)),
  (13,(2693948149/2500000000)),
  (79,(10142711731/10000000000)),
  (631,(5007963917/5000000000)),
  (1663,(2501523281/2500000000)),
  (2053,(1250618851/1250000000)),
  (4111,(2500932267/2500000000)),
  (8191,(10001911253/10000000000)),
  (8221,(5000648127/5000000000)),
  (16381,(2500172579/2500000000)),
  (16447,(10000687867/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad103 {P} (h : H P) : 103∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,79,103}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact (h.has 79 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad337 {P} (h : H P) : 337∉P := by
  intro hp
  exact h.r.square (c:=13) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad17 {P} (h : H P) : 17∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad883 {P} (h : H P) : 883∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1117 {P} (h : H P) : 1117∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad67 {P} (h : H P) : 67∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1741 {P} (h : H P) : 1741∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad41 {P} (h : H P) : 41∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad2131 {P} (h : H P) : 2131∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad2521 {P} (h : H P) : 2521∉P := by
  intro hp
  exact (bad97 h) (h.r.child (c:=97) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2677 {P} (h : H P) : 2677∉P := by
  intro hp
  exact (bad103 h) (h.r.child (c:=103) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad109 {P} (h : H P) : 109∉P := by
  intro hp
  have eq := h.r.same (c:=5) hp (h.has 79 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad2833 {P} (h : H P) : 2833∉P := by
  intro hp
  exact (bad109 h) (h.r.child (c:=109) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad59 {P} (h : H P) : 59∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad3067 {P} (h : H P) : 3067∉P := by
  intro hp
  exact (bad59 h) (h.r.child (c:=59) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad157 {P} (h : H P) : 157∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,79,157}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact (h.has 79 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,79,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact (h.has 79 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 79 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 13∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→13≤d) :
    A 13*W tbl p ≤ W tbl 13 := by
  by_cases far : 13*253 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3288) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 13)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,11,1,3,2,1,2,11,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,47,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,23,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,41,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1]
    have tabulated : (List.range 253).all (fun j => decide (optionOK 13 j (hints[j]?.getD 1) [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833,3067]))=true := by decide +kernel
    have small := window h.r [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833,3067] hints hp edge least (by omega : p+1<13*253) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad103 h) hp).elim
    · exact ((bad337 h) hp).elim
    · exact ((bad883 h) hp).elim
    · exact ((bad1117 h) hp).elim
    · decide +kernel
    · exact ((bad1741 h) hp).elim
    · decide +kernel
    · exact ((bad2131 h) hp).elim
    · exact ((bad2521 h) hp).elim
    · exact ((bad2677 h) hp).elim
    · exact ((bad2833 h) hp).elim
    · exact ((bad3067 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step79 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 79∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→79≤d) :
    A 79*W tbl p ≤ W tbl 79 := by
  by_cases far : 79*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1263) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 79)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 79 j (hints[j]?.getD 1) [157,631]))=true := by decide +kernel
    have small := window h.r [157,631] hints hp edge least (by omega : p+1<79*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad157 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step631 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 631∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→631≤d) :
    A 631*W tbl p ≤ W tbl 631 := by
  by_cases far : 631*397 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=250506) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 631)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,13,1,3,2,1,2,7,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,61,1,3,2,1,2,19,1,3,2,1,2,11,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,107,1,3,2,1,2,53,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,7,1,3,2,1,2,137,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,23,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,13,1,3,2,1,2,41,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,41,1,3,2,1,2,313,1,3,2,1,2,163,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,7,1,3,2,1,2,281,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,311,1,3,2,1,2,31,1,3,2,1,2,83,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,59,1,3,2,1,2,11,1,3,2,1,2,71,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,109,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,271,1,3,2,1,2,7,1,3,2,1,2,269,1,3,2,1,2,5,1,3,2,1,2,181,1,3,2,1,2,23,1,3,2,1,2,409,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1]
    have tabulated : (List.range 397).all (fun j => decide (optionOK 631 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<631*397) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1663 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1663∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1663≤d) :
    A 1663*W tbl p ≤ W tbl 1663 := by
  by_cases far : 1663*151 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=251112) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1663)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,53,1,3,2,1,2,31,1,3,2,1,2,79,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,7,1,3,2,1,2,11,1,3,2,1,2,23,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,109,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,97,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,67,1,3,2,1,2,5,1,3,2,1,2,73,1,3,2,1]
    have tabulated : (List.range 151).all (fun j => decide (optionOK 1663 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1663*151) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2053 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2053∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2053≤d) :
    A 2053*W tbl p ≤ W tbl 2053 := by
  by_cases far : 2053*123 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=252518) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2053)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,11,1,3,2,1,2,41,1,3,2,1,2,19,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,103,1,3,2,1,2,23,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,137,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,43,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,89,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5]
    have tabulated : (List.range 123).all (fun j => decide (optionOK 2053 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<2053*123) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=16443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=32763) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8191 j (hints[j]?.getD 1) [16381]))=true := by decide +kernel
    have small := window h.r [16381] hints hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*31 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=254850) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1,3,2,1,2,13,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1]
    have tabulated : (List.range 31).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*31) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=262095) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,181,1,3,2,1,2,7,1,3,2,1,2,13,1]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16381 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16381*16) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=263151) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3,2,1,2,5,1,3,2,1,2,7,1]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16447 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16447*16) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,79,631,1663,2053,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step79 h hp edge least
      · exact step631 h hp edge least
      · exact step1663 h hp edge least
      · exact step2053 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch0

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch1

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,103] [19,79]

private def tbl : List (ℕ×ℚ) := [(3,(3204618321/2000000000)),
  (5,(12017318703/10000000000)),
  (7,(6221450827/5000000000)),
  (13,(10887538947/10000000000)),
  (103,(10109857593/10000000000)),
  (823,(10012647423/10000000000)),
  (1279,(2503608063/2500000000)),
  (2557,(2501652119/2500000000)),
  (4111,(5002072763/5000000000)),
  (5113,(2500674147/2500000000)),
  (8191,(5001163817/5000000000)),
  (8221,(10001712611/10000000000)),
  (16381,(5000553323/5000000000)),
  (16447,(10001104197/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
private theorem bad79 {P} (h : H P) : 79∉P := by
  exact h.lacks 79 (by decide)
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad109 {P} (h : H P) : 109∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad139 {P} (h : H P) : 139∉P := by
  intro hp
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad199 {P} (h : H P) : 199∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad23 {P} (h : H P) : 23∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad229 {P} (h : H P) : 229∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad349 {P} (h : H P) : 349∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad379 {P} (h : H P) : 379∉P := by
  intro hp
  exact (bad19 h) (h.r.child (c:=19) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad41 {P} (h : H P) : 41∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad409 {P} (h : H P) : 409∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad439 {P} (h : H P) : 439∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad499 {P} (h : H P) : 499∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad619 {P} (h : H P) : 619∉P := by
  intro hp
  exact (bad31 h) (h.r.child (c:=31) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad71 {P} (h : H P) : 71∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad709 {P} (h : H P) : 709∉P := by
  intro hp
  exact (bad71 h) (h.r.child (c:=71) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad37 {P} (h : H P) : 37∉P := by
  intro hp
  exact (bad19 h) (h.r.child (c:=19) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad739 {P} (h : H P) : 739∉P := by
  intro hp
  exact (bad37 h) (h.r.child (c:=37) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad769 {P} (h : H P) : 769∉P := by
  intro hp
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad83 {P} (h : H P) : 83∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad829 {P} (h : H P) : 829∉P := by
  intro hp
  exact (bad83 h) (h.r.child (c:=83) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad859 {P} (h : H P) : 859∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad919 {P} (h : H P) : 919∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad101 {P} (h : H P) : 101∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1009 {P} (h : H P) : 1009∉P := by
  intro hp
  exact (bad101 h) (h.r.child (c:=101) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1039 {P} (h : H P) : 1039∉P := by
  intro hp
  have eq := h.r.same (c:=13) hp (h.has 103 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad107 {P} (h : H P) : 107∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1069 {P} (h : H P) : 1069∉P := by
  intro hp
  exact (bad107 h) (h.r.child (c:=107) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad113 {P} (h : H P) : 113∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1129 {P} (h : H P) : 1129∉P := by
  intro hp
  exact (bad113 h) (h.r.child (c:=113) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1249 {P} (h : H P) : 1249∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,103,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact (h.has 103 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  by_cases far : 5*278 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1389) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 5)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2,1,2,3,1,37,2,1,2]
    have tabulated : (List.range 278).all (fun j => decide (optionOK 5 j (hints[j]?.getD 1) [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]))=true := by decide +kernel
    have small := window h.r [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279] hints hp edge least (by omega : p+1<5*278) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad19 h) hp).elim
    · exact ((bad79 h) hp).elim
    · exact ((bad109 h) hp).elim
    · exact ((bad139 h) hp).elim
    · exact ((bad199 h) hp).elim
    · exact ((bad229 h) hp).elim
    · exact ((bad349 h) hp).elim
    · exact ((bad379 h) hp).elim
    · exact ((bad409 h) hp).elim
    · exact ((bad439 h) hp).elim
    · exact ((bad499 h) hp).elim
    · exact ((bad619 h) hp).elim
    · exact ((bad709 h) hp).elim
    · exact ((bad739 h) hp).elim
    · exact ((bad769 h) hp).elim
    · exact ((bad829 h) hp).elim
    · exact ((bad859 h) hp).elim
    · exact ((bad919 h) hp).elim
    · exact ((bad1009 h) hp).elim
    · exact ((bad1039 h) hp).elim
    · exact ((bad1069 h) hp).elim
    · exact ((bad1129 h) hp).elim
    · exact ((bad1249 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 13∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→13≤d) :
    A 13*W tbl p ≤ W tbl 13 := by
  have eq := h.r.same (c:=13) hp (h.has 103 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step103 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 103∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→103≤d) :
    A 103*W tbl p ≤ W tbl 103 := by
  by_cases far : 103*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1647) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 103)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2,11,1]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 103 j (hints[j]?.getD 1) [823]))=true := by decide +kernel
    have small := window h.r [823] hints hp edge least (by omega : p+1<103*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step823 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 823∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→823≤d) :
    A 823*W tbl p ≤ W tbl 823 := by
  by_cases far : 823*49 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=40326) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 823)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,29,1,3,2,1,2,41,1,3,2,1,2,109,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,7,1,3,2,1]
    have tabulated : (List.range 49).all (fun j => decide (optionOK 823 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<823*49) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1279 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1279∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1279≤d) :
    A 1279*W tbl p ≤ W tbl 1279 := by
  by_cases far : 1279*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3836) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1279)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 1279 j (hints[j]?.getD 1) [2557]))=true := by decide +kernel
    have small := window h.r [2557] hints hp edge least (by omega : p+1<1279*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2557 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2557∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2557≤d) :
    A 2557*W tbl p ≤ W tbl 2557 := by
  by_cases far : 2557*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=7670) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2557)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 2557 j (hints[j]?.getD 1) [5113]))=true := by decide +kernel
    have small := window h.r [5113] hints hp edge least (by omega : p+1<2557*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5113 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5113∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5113≤d) :
    A 5113*W tbl p ≤ W tbl 5113 := by
  by_cases far : 5113*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=30677) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 5113)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2]
    have tabulated : (List.range 6).all (fun j => decide (optionOK 5113 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<5113*6) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24572) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (hints[j]?.getD 1) [16381]))=true := by decide +kernel
    have small := window h.r [16381] hints hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=41104) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1,3]
    have tabulated : (List.range 5).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*5) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=49142) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,181]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16381 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16381*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=49340) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16447 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16447*3) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,103,823,1279,2557,4111,5113,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step103 h hp edge least
      · exact step823 h hp edge least
      · exact step1279 h hp edge least
      · exact step2557 h hp edge least
      · exact step4111 h hp edge least
      · exact step5113 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch1

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch2

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13] [19,79,103]

private def tbl : List (ℕ×ℚ) := [(3,(16023741407/10000000000)),
  (5,(2403561211/2000000000)),
  (7,(492648147/400000000)),
  (13,(2155335643/2000000000)),
  (127,(2519912243/2500000000)),
  (1039,(10011731713/10000000000)),
  (1279,(10014838379/10000000000)),
  (1663,(2001383097/2000000000)),
  (2557,(5003507143/5000000000)),
  (4111,(5002275617/5000000000)),
  (5113,(10003102239/10000000000)),
  (8221,(500105911/500000000)),
  (8311,(10002105047/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
private theorem bad79 {P} (h : H P) : 79∉P := by
  exact h.lacks 79 (by decide)
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad109 {P} (h : H P) : 109∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad139 {P} (h : H P) : 139∉P := by
  intro hp
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad199 {P} (h : H P) : 199∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad23 {P} (h : H P) : 23∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad229 {P} (h : H P) : 229∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad349 {P} (h : H P) : 349∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad379 {P} (h : H P) : 379∉P := by
  intro hp
  exact (bad19 h) (h.r.child (c:=19) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad41 {P} (h : H P) : 41∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad409 {P} (h : H P) : 409∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad439 {P} (h : H P) : 439∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad499 {P} (h : H P) : 499∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 13 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad619 {P} (h : H P) : 619∉P := by
  intro hp
  exact (bad31 h) (h.r.child (c:=31) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad71 {P} (h : H P) : 71∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad709 {P} (h : H P) : 709∉P := by
  intro hp
  exact (bad71 h) (h.r.child (c:=71) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad37 {P} (h : H P) : 37∉P := by
  intro hp
  exact (bad19 h) (h.r.child (c:=19) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad739 {P} (h : H P) : 739∉P := by
  intro hp
  exact (bad37 h) (h.r.child (c:=37) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad769 {P} (h : H P) : 769∉P := by
  intro hp
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad83 {P} (h : H P) : 83∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad829 {P} (h : H P) : 829∉P := by
  intro hp
  exact (bad83 h) (h.r.child (c:=83) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad859 {P} (h : H P) : 859∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad919 {P} (h : H P) : 919∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad101 {P} (h : H P) : 101∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1009 {P} (h : H P) : 1009∉P := by
  intro hp
  exact (bad101 h) (h.r.child (c:=101) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad107 {P} (h : H P) : 107∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1069 {P} (h : H P) : 1069∉P := by
  intro hp
  exact (bad107 h) (h.r.child (c:=107) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad113 {P} (h : H P) : 113∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1129 {P} (h : H P) : 1129∉P := by
  intro hp
  exact (bad113 h) (h.r.child (c:=113) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1249 {P} (h : H P) : 1249∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad103 {P} (h : H P) : 103∉P := by
  exact h.lacks 103 (by decide)
private theorem bad337 {P} (h : H P) : 337∉P := by
  intro hp
  exact h.r.square (c:=13) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad17 {P} (h : H P) : 17∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad883 {P} (h : H P) : 883∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1117 {P} (h : H P) : 1117∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad67 {P} (h : H P) : 67∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1741 {P} (h : H P) : 1741∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2053 {P} (h : H P) : 2053∉P := by
  intro hp
  exact (bad79 h) (h.r.child (c:=79) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2131 {P} (h : H P) : 2131∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad2521 {P} (h : H P) : 2521∉P := by
  intro hp
  exact (bad97 h) (h.r.child (c:=97) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2677 {P} (h : H P) : 2677∉P := by
  intro hp
  exact (bad103 h) (h.r.child (c:=103) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2833 {P} (h : H P) : 2833∉P := by
  intro hp
  exact (bad109 h) (h.r.child (c:=109) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  by_cases far : 5*270 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1349) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 5)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2]
    have tabulated : (List.range 270).all (fun j => decide (optionOK 5 j (hints[j]?.getD 1) [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279]))=true := by decide +kernel
    have small := window h.r [19,79,109,139,199,229,349,379,409,439,499,619,709,739,769,829,859,919,1009,1039,1069,1129,1249,1279] hints hp edge least (by omega : p+1<5*270) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad19 h) hp).elim
    · exact ((bad79 h) hp).elim
    · exact ((bad109 h) hp).elim
    · exact ((bad139 h) hp).elim
    · exact ((bad199 h) hp).elim
    · exact ((bad229 h) hp).elim
    · exact ((bad349 h) hp).elim
    · exact ((bad379 h) hp).elim
    · exact ((bad409 h) hp).elim
    · exact ((bad439 h) hp).elim
    · exact ((bad499 h) hp).elim
    · exact ((bad619 h) hp).elim
    · exact ((bad709 h) hp).elim
    · exact ((bad739 h) hp).elim
    · exact ((bad769 h) hp).elim
    · exact ((bad829 h) hp).elim
    · exact ((bad859 h) hp).elim
    · exact ((bad919 h) hp).elim
    · exact ((bad1009 h) hp).elim
    · decide +kernel
    · exact ((bad1069 h) hp).elim
    · exact ((bad1129 h) hp).elim
    · exact ((bad1249 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 13 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step13 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 13∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→13≤d) :
    A 13*W tbl p ≤ W tbl 13 := by
  by_cases far : 13*223 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2898) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 13)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,11,1,3,2,1,2,11,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,47,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,23,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1]
    have tabulated : (List.range 223).all (fun j => decide (optionOK 13 j (hints[j]?.getD 1) [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833]))=true := by decide +kernel
    have small := window h.r [103,337,883,1117,1663,1741,2053,2131,2521,2677,2833] hints hp edge least (by omega : p+1<13*223) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad103 h) hp).elim
    · exact ((bad337 h) hp).elim
    · exact ((bad883 h) hp).elim
    · exact ((bad1117 h) hp).elim
    · decide +kernel
    · exact ((bad1741 h) hp).elim
    · exact ((bad2053 h) hp).elim
    · exact ((bad2131 h) hp).elim
    · exact ((bad2521 h) hp).elim
    · exact ((bad2677 h) hp).elim
    · exact ((bad2833 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 127∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→127≤d) :
    A 127*W tbl p ≤ W tbl 127 := by
  by_cases far : 127*175 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=22224) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 127)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,7,1,3,2,1,2,13,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,5,1,3,2,1,2,67,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,47,1,3,2,1,2,61,1,3,2,1,2,29,1,3,2,1,2,61,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,23,1,3,2,1,2,73,1,3,2,1,2,97,1,3,2,1,2,5,1,3,2,1,2,59,1,3,2,1,2,5,1,3,2,1]
    have tabulated : (List.range 175).all (fun j => decide (optionOK 127 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<127*175) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1039 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1039∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1039≤d) :
    A 1039*W tbl p ≤ W tbl 1039 := by
  by_cases far : 1039*10 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=10389) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1039)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,31,1,3,2,1,2,1,1]
    have tabulated : (List.range 10).all (fun j => decide (optionOK 1039 j (hints[j]?.getD 1) [8311]))=true := by decide +kernel
    have small := window h.r [8311] hints hp edge least (by omega : p+1<1039*10) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1279 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1279∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1279≤d) :
    A 1279*W tbl p ≤ W tbl 1279 := by
  by_cases far : 1279*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3836) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1279)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 1279 j (hints[j]?.getD 1) [2557]))=true := by decide +kernel
    have small := window h.r [2557] hints hp edge least (by omega : p+1<1279*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1663 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1663∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1663≤d) :
    A 1663*W tbl p ≤ W tbl 1663 := by
  by_cases far : 1663*14 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=23281) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1663)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,53,1,3,2,1,2]
    have tabulated : (List.range 14).all (fun j => decide (optionOK 1663 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1663*14) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2557 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2557∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2557≤d) :
    A 2557*W tbl p ≤ W tbl 2557 := by
  by_cases far : 2557*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=7670) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2557)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 2557 j (hints[j]?.getD 1) [5113]))=true := by decide +kernel
    have small := window h.r [5113] hints hp edge least (by omega : p+1<2557*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5113 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5113∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5113≤d) :
    A 5113*W tbl p ≤ W tbl 5113 := by
  by_cases far : 5113*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=20451) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 5113)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 5113 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<5113*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24662) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8311 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8311∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8311≤d) :
    A 8311*W tbl p ≤ W tbl 8311 := by
  by_cases far : 8311*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24932) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8311)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8311 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8311*3) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,13,127,1039,1279,1663,2557,4111,5113,8221,8311] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step13 h hp edge least
      · exact step127 h hp edge least
      · exact step1039 h hp edge least
      · exact step1279 h hp edge least
      · exact step1663 h hp edge least
      · exact step2557 h hp edge least
      · exact step4111 h hp edge least
      · exact step5113 h hp edge least
      · exact step8221 h hp edge least
      · exact step8311 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch2

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch3

private abbrev H (P : Finset ℕ) := Known P [3,5,7] [13,19]

private def tbl : List (ℕ×ℚ) := [(3,(1022892469/625000000)),
  (5,(3068677407/2500000000)),
  (7,(2871747009/2500000000)),
  (31,(1051467699/1000000000)),
  (61,(5093046667/5000000000)),
  (79,(1022892469/1000000000)),
  (127,(10079621089/10000000000)),
  (157,(10101063131/10000000000)),
  (223,(10051114531/10000000000)),
  (313,(10037132351/10000000000)),
  (487,(5010900753/5000000000)),
  (1783,(10006243483/10000000000)),
  (2503,(10005166961/10000000000)),
  (4111,(10004272681/10000000000)),
  (8221,(2000367947/2000000000)),
  (15583,(10001265027/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad19 {P} (h : H P) : 19∉P := by
  exact h.lacks 19 (by decide)
private theorem bad13 {P} (h : H P) : 13∉P := by
  exact h.lacks 13 (by decide)
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad181 {P} (h : H P) : 181∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad307 {P} (h : H P) : 307∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  by_cases far : 5*18 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=89) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 5)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2]
    have tabulated : (List.range 18).all (fun j => decide (optionOK 5 j (hints[j]?.getD 1) [19,79]))=true := by decide +kernel
    have small := window h.r [19,79] hints hp edge least (by omega : p+1<5*18) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad19 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  by_cases far : 7*57 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=398) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17]
    have tabulated : (List.range 57).all (fun j => decide (optionOK 7 j (hints[j]?.getD 1) [13,97,181,223,307]))=true := by decide +kernel
    have small := window h.r [13,97,181,223,307] hints hp edge least (by omega : p+1<7*57) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=123) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 31 j (hints[j]?.getD 1) [61]))=true := by decide +kernel
    have small := window h.r [61] hints hp edge least (by omega : p+1<31*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step61 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 61∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→61≤d) :
    A 61*W tbl p ≤ W tbl 61 := by
  by_cases far : 61*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=975) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 61)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,1,1,3,2,1,2,7,1]
    have tabulated : (List.range 16).all (fun j => decide (optionOK 61 j (hints[j]?.getD 1) [487]))=true := by decide +kernel
    have small := window h.r [487] hints hp edge least (by omega : p+1<61*16) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step79 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 79∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→79≤d) :
    A 79*W tbl p ≤ W tbl 79 := by
  by_cases far : 79*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=236) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 79)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 79 j (hints[j]?.getD 1) [157]))=true := by decide +kernel
    have small := window h.r [157] hints hp edge least (by omega : p+1<79*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 127∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→127≤d) :
    A 127*W tbl p ≤ W tbl 127 := by
  by_cases far : 127*181 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=22986) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 127)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,7,1,3,2,1,2,13,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,5,1,3,2,1,2,67,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,47,1,3,2,1,2,61,1,3,2,1,2,29,1,3,2,1,2,61,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,23,1,3,2,1,2,73,1,3,2,1,2,97,1,3,2,1,2,5,1,3,2,1,2,59,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1]
    have tabulated : (List.range 181).all (fun j => decide (optionOK 127 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<127*181) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step157 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 157∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→157≤d) :
    A 157*W tbl p ≤ W tbl 157 := by
  by_cases far : 157*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=627) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 157)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 157 j (hints[j]?.getD 1) [313]))=true := by decide +kernel
    have small := window h.r [313] hints hp edge least (by omega : p+1<157*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*15 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3344) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2,7]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 223 j (hints[j]?.getD 1) [1783]))=true := by decide +kernel
    have small := window h.r [1783] hints hp edge least (by omega : p+1<223*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step313 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 313∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→313≤d) :
    A 313*W tbl p ≤ W tbl 313 := by
  by_cases far : 313*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4068) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 313)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1]
    have tabulated : (List.range 13).all (fun j => decide (optionOK 313 j (hints[j]?.getD 1) [2503]))=true := by decide +kernel
    have small := window h.r [2503] hints hp edge least (by omega : p+1<313*13) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 487∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→487≤d) :
    A 487*W tbl p ≤ W tbl 487 := by
  by_cases far : 487*33 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=16070) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 487)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,1]
    have tabulated : (List.range 33).all (fun j => decide (optionOK 487 j (hints[j]?.getD 1) [15583]))=true := by decide +kernel
    have small := window h.r [15583] hints hp edge least (by omega : p+1<487*33) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*18 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=32093) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,17,1,3,2,1,2,109,1,3,2]
    have tabulated : (List.range 18).all (fun j => decide (optionOK 1783 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1783*18) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2503 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2503∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2503≤d) :
    A 2503*W tbl p ≤ W tbl 2503 := by
  by_cases far : 2503*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=17520) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2503)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1]
    have tabulated : (List.range 7).all (fun j => decide (optionOK 2503 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<2503*7) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=32883) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step15583 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 15583∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→15583≤d) :
    A 15583*W tbl p ≤ W tbl 15583 := by
  by_cases far : 15583*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=46748) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 15583)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 15583 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<15583*3) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,31,61,79,127,157,223,313,487,1783,2503,4111,8221,15583] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step61 h hp edge least
      · exact step79 h hp edge least
      · exact step127 h hp edge least
      · exact step157 h hp edge least
      · exact step223 h hp edge least
      · exact step313 h hp edge least
      · exact step487 h hp edge least
      · exact step1783 h hp edge least
      · exact step2503 h hp edge least
      · exact step4111 h hp edge least
      · exact step8221 h hp edge least
      · exact step15583 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch3

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch4

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37,127] [31]

private def tbl : List (ℕ×ℚ) := [(3,(4325241949/2500000000)),
  (5,(12975725847/10000000000)),
  (7,(11435538939/10000000000)),
  (19,(1351638109/1250000000)),
  (37,(2568112407/2500000000)),
  (127,(2015842539/2000000000)),
  (1777,(10006096571/10000000000)),
  (4111,(156314347/156250000)),
  (8191,(10002300321/10000000000)),
  (8221,(10001685299/10000000000)),
  (9397,(5001061003/5000000000)),
  (16381,(10001079337/10000000000)),
  (16447,(1250134611/1250000000)),
  (18793,(2500264431/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad13 {P} (h : H P) : 13∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,19}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact hp
    · exact (h.has 19 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad181 {P} (h : H P) : 181∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad223 {P} (h : H P) : 223∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,37,127,223}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 37 (by decide))
    · exact (h.has 127 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad307 {P} (h : H P) : 307∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
private theorem bad433 {P} (h : H P) : 433∉P := by
  intro hp
  exact (bad31 h) (h.r.child (c:=31) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad601 {P} (h : H P) : 601∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad23 {P} (h : H P) : 23∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad643 {P} (h : H P) : 643∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad727 {P} (h : H P) : 727∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad29 {P} (h : H P) : 29∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad811 {P} (h : H P) : 811∉P := by
  intro hp
  exact (bad29 h) (h.r.child (c:=29) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  exact (bad31 h) (h.r.child (c:=31) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad853 {P} (h : H P) : 853∉P := by
  intro hp
  exact (bad61 h) (h.r.child (c:=61) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad17 {P} (h : H P) : 17∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad67 {P} (h : H P) : 67∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad937 {P} (h : H P) : 937∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad73 {P} (h : H P) : 73∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,37,73}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 37 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad1021 {P} (h : H P) : 1021∉P := by
  intro hp
  exact (bad73 h) (h.r.child (c:=73) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1063 {P} (h : H P) : 1063∉P := by
  intro hp
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad1231 {P} (h : H P) : 1231∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad53 {P} (h : H P) : 53∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1483 {P} (h : H P) : 1483∉P := by
  intro hp
  exact (bad53 h) (h.r.child (c:=53) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1567 {P} (h : H P) : 1567∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad1693 {P} (h : H P) : 1693∉P := by
  intro hp
  exact h.r.square (c:=11) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad1861 {P} (h : H P) : 1861∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad71 {P} (h : H P) : 71∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1987 {P} (h : H P) : 1987∉P := by
  intro hp
  exact (bad71 h) (h.r.child (c:=71) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad151 {P} (h : H P) : 151∉P := by
  intro hp
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad2113 {P} (h : H P) : 2113∉P := by
  intro hp
  exact (bad151 h) (h.r.child (c:=151) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad41 {P} (h : H P) : 41∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad163 {P} (h : H P) : 163∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2281 {P} (h : H P) : 2281∉P := by
  intro hp
  exact (bad163 h) (h.r.child (c:=163) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2617 {P} (h : H P) : 2617∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad211 {P} (h : H P) : 211∉P := by
  intro hp
  exact (bad53 h) (h.r.child (c:=53) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad2953 {P} (h : H P) : 2953∉P := by
  intro hp
  exact (bad211 h) (h.r.child (c:=211) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad3037 {P} (h : H P) : 3037∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad3121 {P} (h : H P) : 3121∉P := by
  intro hp
  exact (bad223 h) (h.r.child (c:=223) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad113 {P} (h : H P) : 113∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad3163 {P} (h : H P) : 3163∉P := by
  intro hp
  exact (bad113 h) (h.r.child (c:=113) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad3181 {P} (h : H P) : 3181∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad4513 {P} (h : H P) : 4513∉P := by
  intro hp
  exact (bad61 h) (h.r.child (c:=61) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad4957 {P} (h : H P) : 4957∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad6067 {P} (h : H P) : 6067∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad7177 {P} (h : H P) : 7177∉P := by
  intro hp
  exact (bad97 h) (h.r.child (c:=97) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad103 {P} (h : H P) : 103∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad7621 {P} (h : H P) : 7621∉P := by
  intro hp
  exact (bad103 h) (h.r.child (c:=103) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad59 {P} (h : H P) : 59∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad8731 {P} (h : H P) : 8731∉P := by
  intro hp
  exact (bad59 h) (h.r.child (c:=59) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad32257 {P} (h : H P) : 32257∉P := by
  intro hp
  exact h.r.square (c:=127) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad79 {P} (h : H P) : 79∉P := by
  intro hp
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad157 {P} (h : H P) : 157∉P := by
  intro hp
  exact (bad79 h) (h.r.child (c:=79) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad39877 {P} (h : H P) : 39877∉P := by
  intro hp
  exact (bad157 h) (h.r.child (c:=157) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  by_cases far : 7*469 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3282) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,13,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,31,1,3,2,1,2,29,1,3,2,1,2,1,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,23,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,23,1,3,2,1,2,5,1,3,2,1,2,29,1,3,2,1,2,31,1,3,2,1,2,47,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,19,1,3,2,1,2,41,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1]
    have tabulated : (List.range 469).all (fun j => decide (optionOK 7 j (hints[j]?.getD 1) [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987,2113,2281,2617,2953,3037,3121,3163]))=true := by decide +kernel
    have small := window h.r [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987,2113,2281,2617,2953,3037,3121,3163] hints hp edge least (by omega : p+1<7*469) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · exact ((bad223 h) hp).elim
    · exact ((bad307 h) hp).elim
    · exact ((bad433 h) hp).elim
    · exact ((bad601 h) hp).elim
    · exact ((bad643 h) hp).elim
    · exact ((bad727 h) hp).elim
    · exact ((bad811 h) hp).elim
    · exact ((bad853 h) hp).elim
    · exact ((bad937 h) hp).elim
    · exact ((bad1021 h) hp).elim
    · exact ((bad1063 h) hp).elim
    · exact ((bad1231 h) hp).elim
    · exact ((bad1483 h) hp).elim
    · exact ((bad1567 h) hp).elim
    · exact ((bad1693 h) hp).elim
    · decide +kernel
    · exact ((bad1861 h) hp).elim
    · exact ((bad1987 h) hp).elim
    · exact ((bad2113 h) hp).elim
    · exact ((bad2281 h) hp).elim
    · exact ((bad2617 h) hp).elim
    · exact ((bad2953 h) hp).elim
    · exact ((bad3037 h) hp).elim
    · exact ((bad3121 h) hp).elim
    · exact ((bad3163 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 19∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→19≤d) :
    A 19*W tbl p ≤ W tbl 19 := by
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step37 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 37∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→37≤d) :
    A 37*W tbl p ≤ W tbl 37 := by
  by_cases far : 37*255 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=9434) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 37)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,31,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,43,1,3,2,1,2,19,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,41,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,13,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,19,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,67,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1]
    have tabulated : (List.range 255).all (fun j => decide (optionOK 37 j (hints[j]?.getD 1) [73,3181,4513,4957,6067,7177,7621,8731,9397]))=true := by decide +kernel
    have small := window h.r [73,3181,4513,4957,6067,7177,7621,8731,9397] hints hp edge least (by omega : p+1<37*255) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad73 h) hp).elim
    · exact ((bad3181 h) hp).elim
    · exact ((bad4513 h) hp).elim
    · exact ((bad4957 h) hp).elim
    · exact ((bad6067 h) hp).elim
    · exact ((bad7177 h) hp).elim
    · exact ((bad7621 h) hp).elim
    · exact ((bad8731 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 127∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→127≤d) :
    A 127*W tbl p ≤ W tbl 127 := by
  by_cases far : 127*336 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=42671) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 127)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,7,1,3,2,1,2,13,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,5,1,3,2,1,2,67,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,47,1,3,2,1,2,61,1,3,2,1,2,29,1,3,2,1,2,61,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,23,1,3,2,1,2,73,1,3,2,1,2,97,1,3,2,1,2,5,1,3,2,1,2,59,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,29,1,3,2,1,2,5,1,3,2,1,2,71,1,3,2,1,2,11,1,3,2,1,2,103,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,73,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,11,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,71,1,3,2,1,2,13,1,3,2,1,2,37,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,11,1,3,2]
    have tabulated : (List.range 336).all (fun j => decide (optionOK 127 j (hints[j]?.getD 1) [32257,39877]))=true := by decide +kernel
    have small := window h.r [32257,39877] hints hp edge least (by omega : p+1<127*336) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad32257 h) hp).elim
    · exact ((bad39877 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1777 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1777∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1777≤d) :
    A 1777*W tbl p ≤ W tbl 1777 := by
  by_cases far : 1777*25 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=44424) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1777)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,7,1,3,2,1]
    have tabulated : (List.range 25).all (fun j => decide (optionOK 1777 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1777*25) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24572) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (hints[j]?.getD 1) [16381]))=true := by decide +kernel
    have small := window h.r [16381] hints hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=49325) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1,3,2]
    have tabulated : (List.range 6).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*6) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step9397 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 9397∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→9397≤d) :
    A 9397*W tbl p ≤ W tbl 9397 := by
  by_cases far : 9397*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=28190) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 9397)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 9397 j (hints[j]?.getD 1) [18793]))=true := by decide +kernel
    have small := window h.r [18793] hints hp edge least (by omega : p+1<9397*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=49142) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,181]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16381 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16381*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=49340) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 16447 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16447*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step18793 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 18793∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→18793≤d) :
    A 18793*W tbl p ≤ W tbl 18793 := by
  by_cases far : 18793*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=56378) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 18793)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 18793 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<18793*3) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,127,1777,4111,8191,8221,9397,16381,16447,18793] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step37 h hp edge least
      · exact step127 h hp edge least
      · exact step1777 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step9397 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least
      · exact step18793 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch4

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch5

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37] [31,127]

private def tbl : List (ℕ×ℚ) := [(3,(2162407731/1250000000)),
  (5,(6487223193/5000000000)),
  (7,(1148749021/1000000000)),
  (19,(2162407731/2000000000)),
  (37,(5135718361/5000000000)),
  (223,(10051553933/10000000000)),
  (1783,(2501670231/2500000000)),
  (4111,(2501177509/2500000000)),
  (8221,(10002276983/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad13 {P} (h : H P) : 13∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,19}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact hp
    · exact (h.has 19 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad181 {P} (h : H P) : 181∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad307 {P} (h : H P) : 307∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad73 {P} (h : H P) : 73∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,37,73}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 37 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad3181 {P} (h : H P) : 3181∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  exact (bad31 h) (h.r.child (c:=31) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad4513 {P} (h : H P) : 4513∉P := by
  intro hp
  exact (bad61 h) (h.r.child (c:=61) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad17 {P} (h : H P) : 17∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad67 {P} (h : H P) : 67∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad4957 {P} (h : H P) : 4957∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad41 {P} (h : H P) : 41∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad6067 {P} (h : H P) : 6067∉P := by
  intro hp
  exact (bad41 h) (h.r.child (c:=41) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad7177 {P} (h : H P) : 7177∉P := by
  intro hp
  exact (bad97 h) (h.r.child (c:=97) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad103 {P} (h : H P) : 103∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad7621 {P} (h : H P) : 7621∉P := by
  intro hp
  exact (bad103 h) (h.r.child (c:=103) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad59 {P} (h : H P) : 59∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad8731 {P} (h : H P) : 8731∉P := by
  intro hp
  exact (bad59 h) (h.r.child (c:=59) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad127 {P} (h : H P) : 127∉P := by
  exact h.lacks 127 (by decide)
private theorem bad9397 {P} (h : H P) : 9397∉P := by
  intro hp
  exact (bad127 h) (h.r.child (c:=127) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad151 {P} (h : H P) : 151∉P := by
  intro hp
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad11173 {P} (h : H P) : 11173∉P := by
  intro hp
  exact (bad151 h) (h.r.child (c:=151) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad79 {P} (h : H P) : 79∉P := by
  intro hp
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  omega
private theorem bad157 {P} (h : H P) : 157∉P := by
  intro hp
  exact (bad79 h) (h.r.child (c:=79) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad11617 {P} (h : H P) : 11617∉P := by
  intro hp
  exact (bad157 h) (h.r.child (c:=157) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad89 {P} (h : H P) : 89∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad13171 {P} (h : H P) : 13171∉P := by
  intro hp
  exact (bad89 h) (h.r.child (c:=89) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad193 {P} (h : H P) : 193∉P := by
  intro hp
  exact (bad97 h) (h.r.child (c:=97) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad14281 {P} (h : H P) : 14281∉P := by
  intro hp
  exact (bad193 h) (h.r.child (c:=193) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad101 {P} (h : H P) : 101∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad14947 {P} (h : H P) : 14947∉P := by
  intro hp
  exact (bad101 h) (h.r.child (c:=101) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  by_cases far : 7*56 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=391) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2]
    have tabulated : (List.range 56).all (fun j => decide (optionOK 7 j (hints[j]?.getD 1) [13,97,181,223,307]))=true := by decide +kernel
    have small := window h.r [13,97,181,223,307] hints hp edge least (by omega : p+1<7*56) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 19∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→19≤d) :
    A 19*W tbl p ≤ W tbl 19 := by
  have eq := h.r.same (c:=19) hp (h.has 37 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step37 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 37∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→37≤d) :
    A 37*W tbl p ≤ W tbl 37 := by
  by_cases far : 37*476 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=17611) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 37)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,31,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,43,1,3,2,1,2,19,1,3,2,1,2,31,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,41,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,13,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,19,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,67,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,29,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,47,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,71,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,23,1,3,2,1,2,1,1,3,2,1,2,59,1,3,2,1,2,5,1,3,2,1,2,101,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1,2,13,1,3,2,1,2,13,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,73,1,3,2,1,2,29,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,29,1,3,2,1,2,5,1,3,2,1,2]
    have tabulated : (List.range 476).all (fun j => decide (optionOK 37 j (hints[j]?.getD 1) [73,3181,4513,4957,6067,7177,7621,8731,9397,11173,11617,13171,14281,14947]))=true := by decide +kernel
    have small := window h.r [73,3181,4513,4957,6067,7177,7621,8731,9397,11173,11617,13171,14281,14947] hints hp edge least (by omega : p+1<37*476) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad73 h) hp).elim
    · exact ((bad3181 h) hp).elim
    · exact ((bad4513 h) hp).elim
    · exact ((bad4957 h) hp).elim
    · exact ((bad6067 h) hp).elim
    · exact ((bad7177 h) hp).elim
    · exact ((bad7621 h) hp).elim
    · exact ((bad8731 h) hp).elim
    · exact ((bad9397 h) hp).elim
    · exact ((bad11173 h) hp).elim
    · exact ((bad11617 h) hp).elim
    · exact ((bad13171 h) hp).elim
    · exact ((bad14281 h) hp).elim
    · exact ((bad14947 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*14 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3121) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2]
    have tabulated : (List.range 14).all (fun j => decide (optionOK 223 j (hints[j]?.getD 1) [1783]))=true := by decide +kernel
    have small := window h.r [1783] hints hp edge least (by omega : p+1<223*14) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=19612) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,17,1,3]
    have tabulated : (List.range 11).all (fun j => decide (optionOK 1783 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1783*11) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24662) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*3) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,37,223,1783,4111,8221] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step37 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least
      · exact step4111 h hp edge least
      · exact step8221 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch5

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch6

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19] [31,37]

private def tbl : List (ℕ×ℚ) := [(3,(8482056477/5000000000)),
  (5,(2544616943/2000000000)),
  (7,(1148979817/1000000000)),
  (19,(2120514119/2000000000)),
  (127,(10081834107/10000000000)),
  (151,(2014488413/2000000000)),
  (223,(5026786699/5000000000)),
  (1783,(10008691373/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad13 {P} (h : H P) : 13∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,19}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact hp
    · exact (h.has 19 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad181 {P} (h : H P) : 181∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad307 {P} (h : H P) : 307∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad37 {P} (h : H P) : 37∉P := by
  exact h.lacks 37 (by decide)
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  by_cases far : 7*54 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=377) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2]
    have tabulated : (List.range 54).all (fun j => decide (optionOK 7 j (hints[j]?.getD 1) [13,97,181,223,307]))=true := by decide +kernel
    have small := window h.r [13,97,181,223,307] hints hp edge least (by omega : p+1<7*54) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · decide +kernel
    · exact ((bad307 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 19∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→19≤d) :
    A 19*W tbl p ≤ W tbl 19 := by
  by_cases far : 19*15 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=284) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 19)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,1,1,3,2,1,2,5]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 19 j (hints[j]?.getD 1) [37,151]))=true := by decide +kernel
    have small := window h.r [37,151] hints hp edge least (by omega : p+1<19*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad37 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step127 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 127∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→127≤d) :
    A 127*W tbl p ≤ W tbl 127 := by
  by_cases far : 127*52 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6603) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 127)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,11,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,17,1,3,2,1,2,5,1,3,2,1,2,37,1,3,2,1,2,7,1]
    have tabulated : (List.range 52).all (fun j => decide (optionOK 127 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<127*52) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step151 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 151∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→151≤d) :
    A 151*W tbl p ≤ W tbl 151 := by
  by_cases far : 151*22 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3321) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 151)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2,5,1]
    have tabulated : (List.range 22).all (fun j => decide (optionOK 151 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<151*22) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2452) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3]
    have tabulated : (List.range 11).all (fun j => decide (optionOK 223 j (hints[j]?.getD 1) [1783]))=true := by decide +kernel
    have small := window h.r [1783] hints hp edge least (by omega : p+1<223*11) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=7131) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 1783 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1783*4) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,127,151,223,1783] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step127 h hp edge least
      · exact step151 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch6

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch7

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,433] [223]

private def tbl : List (ℕ×ℚ) := [(3,(16884109093/10000000000)),
  (5,(12663081819/10000000000)),
  (7,(572925529/500000000)),
  (19,(5276284091/5000000000)),
  (31,(2064543153/2000000000)),
  (433,(10026196757/10000000000)),
  (607,(2506234943/2500000000)),
  (1213,(1251056423/1250000000)),
  (3463,(10003094921/10000000000)),
  (4111,(10003856459/10000000000)),
  (8191,(500101931/500000000)),
  (8221,(5000711807/5000000000)),
  (16381,(2500204417/2500000000)),
  (16447,(5000407609/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad37 {P} (h : H P) : 37∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,37}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad151 {P} (h : H P) : 151∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,151}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 19∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→19≤d) :
    A 19*W tbl p ≤ W tbl 19 := by
  by_cases far : 19*43 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=816) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 19)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1]
    have tabulated : (List.range 43).all (fun j => decide (optionOK 19 j (hints[j]?.getD 1) [37,151,607]))=true := by decide +kernel
    have small := window h.r [37,151,607] hints hp edge least (by omega : p+1<19*43) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  have := least 7 (by norm_num) (by decide) (by decide) (by decide)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step433 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 433∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→433≤d) :
    A 433*W tbl p ≤ W tbl 433 := by
  by_cases far : 433*15 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6494) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 433)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,1,1,3,2,1,2,11]
    have tabulated : (List.range 15).all (fun j => decide (optionOK 433 j (hints[j]?.getD 1) [3463]))=true := by decide +kernel
    have small := window h.r [3463] hints hp edge least (by omega : p+1<433*15) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step607 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 607∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→607≤d) :
    A 607*W tbl p ≤ W tbl 607 := by
  by_cases far : 607*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2427) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 607)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 607 j (hints[j]?.getD 1) [1213]))=true := by decide +kernel
    have small := window h.r [1213] hints hp edge least (by omega : p+1<607*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1213 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1213∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1213≤d) :
    A 1213*W tbl p ≤ W tbl 1213 := by
  by_cases far : 1213*80 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=97039) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1213)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,31,1,3,2,1,2,7,1,3,2,1,2,17,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,7,1,3,2,1,2]
    have tabulated : (List.range 80).all (fun j => decide (optionOK 1213 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1213*80) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3463 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3463∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3463≤d) :
    A 3463*W tbl p ≤ W tbl 3463 := by
  by_cases far : 3463*28 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=96963) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 3463)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,13,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,179,1]
    have tabulated : (List.range 28).all (fun j => decide (optionOK 3463 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<3463*28) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=16443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24572) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (hints[j]?.getD 1) [16381]))=true := by decide +kernel
    have small := window h.r [16381] hints hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*12 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=98651) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1,3,2,1,2,13,1,3,2]
    have tabulated : (List.range 12).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*12) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=98285) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,181,1,3,2]
    have tabulated : (List.range 6).all (fun j => decide (optionOK 16381 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16381*6) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=98681) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3,2]
    have tabulated : (List.range 6).all (fun j => decide (optionOK 16447 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16447*6) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,433,607,1213,3463,4111,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step433 h hp edge least
      · exact step607 h hp edge least
      · exact step1213 h hp edge least
      · exact step3463 h hp edge least
      · exact step4111 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch7

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch8

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31] [223,433]

private def tbl : List (ℕ×ℚ) := [(3,(16884253571/10000000000)),
  (5,(6331595089/5000000000)),
  (7,(5719828787/5000000000)),
  (19,(10552658481/10000000000)),
  (31,(10334603043/10000000000)),
  (607,(2506256389/2500000000)),
  (991,(10011646697/10000000000)),
  (1063,(10009700377/10000000000)),
  (1213,(10008537027/10000000000)),
  (4111,(5001971031/5000000000)),
  (7927,(10001554311/10000000000)),
  (8191,(625132763/625000000)),
  (8221,(2500377299/2500000000)),
  (16381,(2000180649/2000000000)),
  (16447,(2500225199/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad13 {P} (h : H P) : 13∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,13,19}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact hp
    · exact (h.has 19 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad97 {P} (h : H P) : 97∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad181 {P} (h : H P) : 181∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad223 {P} (h : H P) : 223∉P := by
  exact h.lacks 223 (by decide)
private theorem bad11 {P} (h : H P) : 11∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad307 {P} (h : H P) : 307∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad433 {P} (h : H P) : 433∉P := by
  exact h.lacks 433 (by decide)
private theorem bad43 {P} (h : H P) : 43∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad601 {P} (h : H P) : 601∉P := by
  intro hp
  exact (bad43 h) (h.r.child (c:=43) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad23 {P} (h : H P) : 23∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad643 {P} (h : H P) : 643∉P := by
  intro hp
  exact (bad23 h) (h.r.child (c:=23) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad727 {P} (h : H P) : 727∉P := by
  intro hp
  exact (bad13 h) (h.r.child (c:=13) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad29 {P} (h : H P) : 29∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad811 {P} (h : H P) : 811∉P := by
  intro hp
  exact (bad29 h) (h.r.child (c:=29) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad853 {P} (h : H P) : 853∉P := by
  intro hp
  exact (bad61 h) (h.r.child (c:=61) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad17 {P} (h : H P) : 17∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad67 {P} (h : H P) : 67∉P := by
  intro hp
  exact (bad17 h) (h.r.child (c:=17) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad937 {P} (h : H P) : 937∉P := by
  intro hp
  exact (bad67 h) (h.r.child (c:=67) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad37 {P} (h : H P) : 37∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,37}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad73 {P} (h : H P) : 73∉P := by
  intro hp
  exact (bad37 h) (h.r.child (c:=37) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1021 {P} (h : H P) : 1021∉P := by
  intro hp
  exact (bad73 h) (h.r.child (c:=73) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1231 {P} (h : H P) : 1231∉P := by
  intro hp
  exact (bad11 h) (h.r.child (c:=11) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad53 {P} (h : H P) : 53∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1483 {P} (h : H P) : 1483∉P := by
  intro hp
  exact (bad53 h) (h.r.child (c:=53) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1567 {P} (h : H P) : 1567∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad1693 {P} (h : H P) : 1693∉P := by
  intro hp
  exact h.r.square (c:=11) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad1777 {P} (h : H P) : 1777∉P := by
  intro hp
  exact (bad127 h) (h.r.child (c:=127) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad1861 {P} (h : H P) : 1861∉P := by
  intro hp
  exact h.r.square (c:=7) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad71 {P} (h : H P) : 71∉P := by
  intro hp
  have h5 := h.r.three hp (by decide)
  omega
private theorem bad1987 {P} (h : H P) : 1987∉P := by
  intro hp
  exact (bad71 h) (h.r.child (c:=71) hp (by norm_num) (by decide) (by decide) (by decide))
private theorem bad151 {P} (h : H P) : 151∉P := by
  intro hp
  have cap := h.r.light ({3,5,7,19,31,151}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 3 (by decide))
    · exact (h.has 5 (by decide))
    · exact (h.has 7 (by decide))
    · exact (h.has 19 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 3∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→3≤d) :
    A 3*W tbl p ≤ W tbl 3 := by
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 5∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→5≤d) :
    A 5*W tbl p ≤ W tbl 5 := by
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  by_cases far : 7*295 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2064) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,13,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,31,1,3,2,1,2,29,1,3,2,1,2,1,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,23,1,3,2,1,2,5,1,3,2,1,2,11,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1]
    have tabulated : (List.range 295).all (fun j => decide (optionOK 7 j (hints[j]?.getD 1) [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987]))=true := by decide +kernel
    have small := window h.r [13,97,181,223,307,433,601,643,727,811,853,937,1021,1063,1231,1483,1567,1693,1777,1861,1987] hints hp edge least (by omega : p+1<7*295) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad13 h) hp).elim
    · exact ((bad97 h) hp).elim
    · exact ((bad181 h) hp).elim
    · exact ((bad223 h) hp).elim
    · exact ((bad307 h) hp).elim
    · exact ((bad433 h) hp).elim
    · exact ((bad601 h) hp).elim
    · exact ((bad643 h) hp).elim
    · exact ((bad727 h) hp).elim
    · exact ((bad811 h) hp).elim
    · exact ((bad853 h) hp).elim
    · exact ((bad937 h) hp).elim
    · exact ((bad1021 h) hp).elim
    · decide +kernel
    · exact ((bad1231 h) hp).elim
    · exact ((bad1483 h) hp).elim
    · exact ((bad1567 h) hp).elim
    · exact ((bad1693 h) hp).elim
    · exact ((bad1777 h) hp).elim
    · exact ((bad1861 h) hp).elim
    · exact ((bad1987 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 19∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→19≤d) :
    A 19*W tbl p ≤ W tbl 19 := by
  by_cases far : 19*43 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=816) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 19)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,1,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,17,1,3,2,1,2,1,1,3,2,1,2,7,1,3,2,1]
    have tabulated : (List.range 43).all (fun j => decide (optionOK 19 j (hints[j]?.getD 1) [37,151,607]))=true := by decide +kernel
    have small := window h.r [37,151,607] hints hp edge least (by omega : p+1<19*43) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad37 h) hp).elim
    · exact ((bad151 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*56 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1735) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1,3,2,1,2,13,1,3,2,1,2,7,1,3,2,1,2,5,1,3,2,1,2,5,1,3,2,1,2,1,1,3,2,1,2,11,1,3,2,1,2,29,1,3,2,1,2,5,1,3,2,1,2]
    have tabulated : (List.range 56).all (fun j => decide (optionOK 31 j (hints[j]?.getD 1) [61,991]))=true := by decide +kernel
    have small := window h.r [61,991] hints hp edge least (by omega : p+1<31*56) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad61 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step607 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 607∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→607≤d) :
    A 607*W tbl p ≤ W tbl 607 := by
  by_cases far : 607*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2427) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 607)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 607 j (hints[j]?.getD 1) [1213]))=true := by decide +kernel
    have small := window h.r [1213] hints hp edge least (by omega : p+1<607*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=12882) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3,2,1,2,1,1,3,2,1]
    have tabulated : (List.range 13).all (fun j => decide (optionOK 991 j (hints[j]?.getD 1) [7927]))=true := by decide +kernel
    have small := window h.r [7927] hints hp edge least (by omega : p+1<991*13) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1063 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1063∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1063≤d) :
    A 1063*W tbl p ≤ W tbl 1063 := by
  by_cases far : 1063*65 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=69094) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1063)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,11,1,3,2,1,2,23,1,3,2,1,2,7,1,3,2,1,2,29,1,3,2,1,2,5,1,3,2,1,2,31,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,13,1,3,2,1,2,5,1,3]
    have tabulated : (List.range 65).all (fun j => decide (optionOK 1063 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1063*65) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1213 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1213∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1213≤d) :
    A 1213*W tbl p ≤ W tbl 1213 := by
  by_cases far : 1213*57 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=69140) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1213)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,5,1,3,2,1,2,31,1,3,2,1,2,7,1,3,2,1,2,17,1,3,2,1,2,11,1,3,2,1,2,5,1,3,2,1,2,19,1,3,2,1,2,19,1,3,2,1,2,5,1,3,2,1,2,7]
    have tabulated : (List.range 57).all (fun j => decide (optionOK 1213 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<1213*57) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4111≤d) :
    A 4111*W tbl p ≤ W tbl 4111 := by
  by_cases far : 4111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=16443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4111)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1,1]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 4111 j (hints[j]?.getD 1) [8221]))=true := by decide +kernel
    have small := window h.r [8221] hints hp edge least (by omega : p+1<4111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7927 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7927∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7927≤d) :
    A 7927*W tbl p ≤ W tbl 7927 := by
  by_cases far : 7927*9 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=71342) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7927)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,83,1,3,2,1,2,5]
    have tabulated : (List.range 9).all (fun j => decide (optionOK 7927 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<7927*9) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=24572) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,1]
    have tabulated : (List.range 3).all (fun j => decide (optionOK 8191 j (hints[j]?.getD 1) [16381]))=true := by decide +kernel
    have small := window h.r [16381] hints hp edge least (by omega : p+1<8191*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8221≤d) :
    A 8221*W tbl p ≤ W tbl 8221 := by
  by_cases far : 8221*9 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=73988) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8221)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,41,1,3,2,1,2,13]
    have tabulated : (List.range 9).all (fun j => decide (optionOK 8221 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<8221*9) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=81904) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,181,1,3]
    have tabulated : (List.range 5).all (fun j => decide (optionOK 16381 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16381*5) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=82234) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · let hints : List ℕ := [1,2,7,1,3]
    have tabulated : (List.range 5).all (fun j => decide (optionOK 16447 j (hints[j]?.getD 1) []))=true := by decide +kernel
    have small := window h.r [] hints hp edge least (by omega : p+1<16447*5) (by decide) tabulated
    simp at small
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,607,991,1063,1213,4111,7927,8191,8221,16381,16447] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step607 h hp edge least
      · exact step991 h hp edge least
      · exact step1063 h hp edge least
      · exact step1213 h hp edge least
      · exact step4111 h hp edge least
      · exact step7927 h hp edge least
      · exact step8191 h hp edge least
      · exact step8221 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch8

/- The mandatory small simple prime factors at large dyadic and 257 exponents. -/
namespace OMA.Weight257Strong
open Finset

set_option maxRecDepth 10000 in
theorem forced_support {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
  classical
  have rules := buildRules pr no257 five balance
  have m3 := rules.child (c:=3) five (by decide) (by decide) (by decide) (by decide)
  have m7 := OMA.Weight257Forest.seven_mem pr five (by omega) (by omega) balance
  have m5 := five
  have m19 : 19∈P := by
    by_contra n19
    by_cases m13 : 13∈P
    ·
      by_cases m79 : 79∈P
      ·
        apply OMA.Weight257Branch0.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        by_cases m103 : 103∈P
        ·
          apply OMA.Weight257Branch1.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl <;> assumption
        ·
          apply OMA.Weight257Branch2.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch3.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m31 : 31∈P := by
    by_contra n31
    by_cases m37 : 37∈P
    ·
      by_cases m127 : 127∈P
      ·
        apply OMA.Weight257Branch4.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        apply OMA.Weight257Branch5.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch6.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m223 : 223∈P := by
    by_contra n223
    by_cases m433 : 433∈P
    ·
      apply OMA.Weight257Branch7.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl
        assumption
    ·
      apply OMA.Weight257Branch8.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OMA.Weight257Strong

#print axioms OMA.Weight257Strong.forced_support
