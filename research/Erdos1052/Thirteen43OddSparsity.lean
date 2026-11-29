import Thirteen43OddRootBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Large primitive factors of the odd 257 and 773 residuals

The distinct clean terminal classes require distinct prime exponents of Mersenne
leaves. Their sum fits into the dyadic valuation of the shifted numerators.
Chebyshev's bound makes their number little-o of the square root of the index.
Consequently every fixed multiplier of that square root can appear in the
exponent of a lower bound on some primitive factor of the binary source.
-/

section
/- The finite allocation of prime exponents to clean terminals. -/
namespace OMA.Thirteen43OddDensity
open Finset Thirteen43Odd Thirteen43ResidualPhases

private inductive root_path (V : Finset ℕ) : ℕ → ℕ → Prop where
  | nil (c : ℕ) : root_path V c c
  | cons {c x r : ℕ} (m : x∈V) (edge : c∣x+1) (tail : root_path V x r) : root_path V c r

private theorem root_path.extend {V : Finset ℕ} {c s r : ℕ} (w : root_path V c s)
    (m : r∈V) (edge : s∣r+1) : root_path V c r := by
  induction w with
  | nil => exact .cons m edge (.nil _)
  | cons sm e _ ih => exact .cons sm e (ih edge)

private theorem no_shared_leaf {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) {c r s : ℕ}
    (x : root_path V c r) (y : root_path V c s) (cm : c∈V)
    (rx : ∀v∈V,¬r∣v+1) (sx : ∀v∈V,¬s∣v+1) : r=s := by
  induction x generalizing s with
  | nil =>
    cases y with
    | nil => rfl
    | cons m e _ => exact (rx _ m e).elim
  | cons m e _ ih =>
    cases y with
    | nil => exact (sx _ m e).elim
    | cons n f w =>
      have same := unique_supported_shift sup pr eqn (mem_insert_of_mem cm) m n e f
      subst_vars
      exact ih w m rx sx

private theorem root_of_clean {a k q r : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) (m : r∈V) (clean : ¬charged_history q r) :
    ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have rp := (pr r m).1
    have r2 : r≠2 := by rintro rfl;exact (pr _ m).2 (by decide)
    obtain ⟨h,y,oddY,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*y at shape
    by_cases one : y=1
    · have val : r+1=2^h := by simpa only [one,mul_one] using shape
      have e : 2^h-1=r := by omega
      have big : 19<r := by
        by_contra! small
        have table : ∀i:Fin 20,¬permitted i.val := by decide +kernel
        exact table ⟨r,by omega⟩ (pr r m)
      have five : 5≤h := by
        by_contra! small
        have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h≤4)
        omega
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) (e ▸ rp)).2
      exact ⟨h,five,hp.odd_of_ne_two (by omega),e ▸ m,e ▸ .nil _⟩
    · obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd one
      have s2 : s≠2 := by rintro rfl; obtain ⟨n,hn⟩ := oddY;omega
      have edge : s∣r+1 := sd.trans (shape ▸ dvd_mul_left y _)
      obtain ⟨s3,sq,sc⟩ := clean_predecessor clean sp s2 edge
      have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
      have sm : s∈V := by
        by_contra off
        exact forbidden_shift qp (fun p w => (pr p w).1) eqn sp s2 s3 sq off m edge
      have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le sp s2 rp r2 edge
      have low := sp.two_le
      obtain ⟨n,nb,odd,mm,path⟩ := ih s (by omega) sm sc
      exact ⟨n,nb,odd,mm,path.extend m edge⟩

theorem prime_leaf_allocation {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    ∃H : Finset ℕ, H.card=(clean_source_factors a q).card ∧
      (∀h∈H, h.Prime ∧ 2^h-1∈V) ∧
      (∑h∈H,h)+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  let T := clean_source_factors a q
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have roots (r : ℕ) (m : r∈T) :
      ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
    obtain ⟨rm,noc⟩ := mem_sdiff.mp m
    have inside := (wagstaff_terminal route lower odd pr eqn rm).1
    have clean : ¬charged_history q r := fun h => noc (mem_filter.mpr ⟨rm,h⟩)
    exact root_of_clean sup pr eqn inside clean
  let g (r:ℕ) := if h : r∈T then (roots r h).choose else 0
  have ok {r:ℕ} (m:r∈T) :
      5≤g r ∧ Odd (g r) ∧ 2^(g r)-1∈V ∧ root_path V (2^(g r)-1) r := by
    simpa only [g,dif_pos m] using (roots r m).choose_spec
  have inj : Set.InjOn g T := by
    intro r rm s sm same
    have ro := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp rm).1).2.2.2
    have so := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp sm).1).2.2.2
    have w := (ok sm).2.2.2
    rw [←same] at w
    exact no_shared_leaf sup pr eqn (ok rm).2.2.2 w (ok rm).2.2.1 ro so
  let H := T.image g
  have hc : H.card=T.card := card_image_of_injOn inj
  have hex {h:ℕ} (m : h∈H) : 5≤h ∧ Odd h ∧ 2^h-1∈V := by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact ⟨(ok mr).1,(ok mr).2.1,(ok mr).2.2.1⟩
  let leaf (h:ℕ) := 2^h-1
  have leaves : H.image leaf⊆V := by
    intro w m
    obtain ⟨h,hm,rfl⟩ := mem_image.mp m
    exact (hex hm).2.2
  have li : Set.InjOn leaf H := by
    intro x _ y _ eq
    have xp := Nat.two_pow_pos x
    have yp := Nat.two_pow_pos y
    dsimp [leaf] at eq
    exact Nat.pow_right_injective (by decide : 2≤2) (show 2^x=2^y by omega)
  have sum : (∑r∈H.image leaf,(r+1).factorization 2)=∑h∈H,h := by
    rw [sum_image (fun x hx y hy h => li hx hy h)]
    apply sum_congr rfl
    intro h _
    have positive := Nat.two_pow_pos h
    rw [show leaf h+1=2^h by dsimp [leaf];omega,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  let P := (wagstaff a).primeFactors
  have separated : Disjoint (H.image leaf) P := by
    apply disjoint_left.mpr
    intro u hm pm
    obtain ⟨h,mh,rfl⟩ := mem_image.mp hm
    have dv : 8∣2^h := pow_dvd_pow 2 (by have := (hex mh).1;omega : 3≤h)
    have high := Nat.two_pow_pos h
    have residues := (wagstaff_terminal route lower odd pr eqn pm).2.2.1
    dsimp only [leaf] at residues
    omega
  have members : P⊆V := fun _ m => (wagstaff_terminal route lower odd pr eqn m).1
  have small : P.card≤∑p∈P,(p+1).factorization 2 := by
    calc P.card = ∑_p∈P,1 := by simp
         _ ≤ _ := by
           apply sum_le_sum
           intro p pm
           have allowed := pr p (members pm)
           have p2 : p≠2 := by rintro rfl;exact allowed.2 (by decide)
           have op := Nat.odd_iff.mp (allowed.1.odd_of_ne_two p2)
           exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  have smaller := sum_le_sum_of_subset_of_nonneg (union_subset leaves members) (f:=fun r:ℕ=>(r+1).factorization 2)
    (fun _ _ _=>Nat.zero_le _)
  rw [sum_union separated,sum] at smaller
  change (wagstaff a).primeFactors.card≤_ at small
  have budget := dyadic_budget sup (by omega) pr eqn
  refine ⟨H,hc,?_,?_⟩
  · intro h hm
    have m := (hex hm).2.2
    exact ⟨(Nat.prime_of_pow_sub_one_prime (by have := (hex hm).1;omega) (pr _ m).1).2, m⟩
  · omega

end OMA.Thirteen43OddDensity
end

section
/- A natural-number version of the zero density of the primes. -/
namespace OMA.Thirteen43OddDensity
open Filter

/-- Every fixed positive multiple of the prime-counting function is eventually at most the identity. -/
theorem prime_density_bound (D : ℕ) : ∃n₀ : ℕ, ∀n≥n₀, D*Nat.primeCounting n≤n := by
  have cheb := Filter.Tendsto.eventually (tendsto_natCast_atTop_atTop (R:=ℝ))
    (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have growth := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    ((D:ℝ)*(Real.log 4+1))
  apply eventually_atTop.mp
  filter_upwards [cheb,growth,eventually_ge_atTop (2:ℕ)] with n hn high big
  have cn : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
  have lp := Real.log_pos cn
  have hπ : (Nat.primeCounting n:ℝ) ≤ (Real.log 4+1)*(n:ℝ)/Real.log n := by simpa using hn
  have up := (le_div_iff₀ lp).mp hπ
  change (D:ℝ)*(Real.log 4+1) ≤ Real.log n at high
  have cpos : 0 < Real.log 4+1 := by have := Real.log_pos (by norm_num : (1:ℝ)<4);linarith
  have p0 : 0≤(Nat.primeCounting n:ℝ) := by positivity
  have driven := mul_le_mul_of_nonneg_right high p0
  have gate : ((D:ℝ)*(Nat.primeCounting n:ℝ))*(Real.log 4+1)≤(n:ℝ)*(Real.log 4+1) := by nlinarith only [up,driven]
  have claim := (le_of_mul_le_mul_right gate cpos)
  exact_mod_cast claim

end OMA.Thirteen43OddDensity
end

section
/- Prime exponents of disjoint Mersenne leaves control the number of primitive terminals. -/
namespace OMA.Thirteen43OddDensity
open Finset Thirteen43Odd Thirteen43ResidualPhases

private theorem prime_partition (H : Finset ℕ) (t : ℕ) (pr : ∀h∈H,h.Prime) :
    t*(H.card-Nat.primeCounting t)≤∑h∈H,h := by
  classical
  let P := H.filter (·≤t)
  have sub : P⊆H := filter_subset _ _
  have ps : P⊆Nat.primesLE t := by
    intro h m
    obtain ⟨hm,lt⟩ := mem_filter.mp m
    exact Nat.mem_primesLE.mpr ⟨lt,pr h hm⟩
  have cnt : P.card≤Nat.primeCounting t := by simpa using card_le_card ps
  have low : t*(H.card-Nat.primeCounting t)≤t*(H\P).card := by
    rw [card_sdiff_of_subset sub]
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left cnt _)
  calc
    _ ≤ _ := low
    _ = ∑_h∈H\P,t := by simp [Nat.mul_comm]
    _ ≤ ∑h∈H\P,h := by
      apply sum_le_sum
      intro h m
      obtain ⟨hm,off⟩ := mem_sdiff.mp m
      by_contra! less
      exact off (mem_filter.mpr ⟨hm,le_of_lt less⟩)
    _ ≤ ∑h∈H,h := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=>Nat.zero_le _)

/-- At most π(t) clean terminals use leaves of exponent at most t; all remaining leaves cost at least t. -/
theorem prime_counting_cut {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (t : ℕ) :
    t*((wagstaff a).primeFactors.card-(k+1+Nat.primeCounting t))+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  obtain ⟨H,hc,hp,cost⟩ := prime_leaf_allocation route lower odd pr eqn
  have separate := complete_history_bound route lower odd pr eqn
  have sub : terminals_with_charge a q⊆(wagstaff a).primeFactors := filter_subset _ _
  unfold clean_source_factors at hc
  rw [card_sdiff_of_subset sub] at hc
  have diff : (wagstaff a).primeFactors.card-(k+1+Nat.primeCounting t)≤H.card-Nat.primeCounting t := by omega
  have weighted := Nat.mul_le_mul_left t diff
  have split := prime_partition H t (fun h m=>(hp h m).1)
  omega

/-- On either odd supplier branch, every fixed multiple of the number of prime factors
of the primitive source is eventually at most the square root of the index. -/
theorem small_factor_count (C : ℕ) : ∃A : ℕ, ∀{a k q : ℕ} {V : Finset ℕ}, A≤a →
    ((q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) → 16≤a → Odd a →
    (∀p∈V,permitted p) → residual a (k+1) q V → C*(wagstaff a).primeFactors.card≤Nat.sqrt a := by
  by_cases c0 : C=0
  · exact ⟨0,by simp [c0]⟩
  obtain ⟨n₀,sparse⟩ := prime_density_bound (16*C*C)
  refine ⟨(n₀+28*C+2)^2,?_⟩
  intro a k q V a0 route lower odd pr eqn
  let z := Nat.sqrt a+1
  let t := 4*C*z
  let N := (wagstaff a).primeFactors.card
  let P := Nat.primeCounting t
  let B := N-(k+1+P)
  have base := Nat.le_sqrt'.mpr a0
  have zp : 0<z := by dsimp [z];omega
  have cp : 0<4*C := by omega
  have t0 : n₀≤t := by
    have rising := Nat.le_mul_of_pos_left z cp
    dsimp only [t,z] at *
    omega
  have cnt : (4*C)*(4*C*P)≤(4*C)*z := by
    simpa only [t,P,show (4*C)*(4*C*Nat.primeCounting (4*C*z))=(16*C*C)*(Nat.primeCounting (4*C*z)) by ring] using sparse t t0
  have cheap : 4*C*P≤z := Nat.le_of_mul_le_mul_left cnt cp
  have cut := prime_counting_cut route lower odd pr eqn t
  change t*B+N≤a-19 at cut
  have hi : a<z*z := by
    simpa only [z,pow_two] using (Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt a)))
  have gross : (4*C*B)*z<z*z := by
    rw [show (4*C*B)*z=t*B by dsimp only [t];ring]
    omega
  have expensive : 4*C*B<z := Nat.lt_of_mul_lt_mul_right gross
  have kcap : k≤6 := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have total : N≤B+7+P := by dsimp only [B];omega
  have extcap : 28*C<z := by dsimp only [z];omega
  have scaled := Nat.mul_le_mul_left (4*C) total
  have done : C*N<z := by nlinarith only [scaled,cheap,expensive,extcap]
  dsimp only [N,z] at done
  omega

end OMA.Thirteen43OddDensity
end

section
/- Every fixed exponential square-root threshold is eventually exceeded by a primitive source prime. -/
namespace OMA.Thirteen43OddDensity
open Finset Thirteen43Odd Thirteen43ResidualPhases

/-- For every fixed multiplier C, all sufficiently large odd solution indices have a
primitive divisor exceeding 2 to the power C times the integral square root. -/
theorem large_primitive_factor (C : ℕ) : ∃A : ℕ, ∀{a k q : ℕ} {V : Finset ℕ}, A≤a →
    ((q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) → 16≤a → Odd a →
    (∀p∈V,permitted p) → residual a (k+1) q V →
    ∃p∈V,p.Prime ∧ p∣wagstaff a ∧ 2*a∣p-1 ∧ 2^(C*Nat.sqrt a)<p := by
  obtain ⟨A,census⟩ := small_factor_count (2*C)
  refine ⟨A,?_⟩
  intro a k q V ha route floor odd pr bal
  let z := Nat.sqrt a
  let s := C*z
  let N := (wagstaff a).primeFactors.card
  have cap : 2*C*N≤z := census ha route floor odd pr bal
  by_contra! missing
  have small : ∀r∈(wagstaff a).primeFactors,r≤2^s := by
    intro r rm
    obtain ⟨inside,period,_,_⟩ := wagstaff_terminal route floor odd pr bal rm
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
    exact missing r inside rp rd period
  have sf := wagstaff_squarefree route floor odd pr bal
  have product : wagstaff a≤(2^s)^N := by
    calc wagstaff a = ∏r∈(wagstaff a).primeFactors,r := (Nat.prod_primeFactors_of_squarefree sf).symm
         _ ≤ ∏_r∈(wagstaff a).primeFactors,2^s := prod_le_prod' small
         _ = _ := by simp [N]
  rw [←pow_mul] at product
  have three : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' three
  have expo : a<s*N+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    have pos := Nat.two_pow_pos (s*N)
    omega
  have square : z*z≤a := Nat.sqrt_le a
  have drive := Nat.mul_le_mul_right z cap
  have too : 2*(s*N)≤a := by dsimp only [s];nlinarith only [drive,square]
  omega

end OMA.Thirteen43OddDensity
end
