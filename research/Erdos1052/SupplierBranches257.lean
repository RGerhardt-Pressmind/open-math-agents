import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

/-!
# The two sources and forced suppliers in the 257 branch of Erdős 1052

For a unitary-perfect integer with sole repeated odd prime 257, each simple odd
prime belongs to exactly one of the two sources. For large a, the weight allocated
to the dyadic source is at least 44, at least 186 in the 607 branch, and at least
391 in its 3967 subfamily. The 607 branch contains exactly one of 3967 and 4111.
The other branch requires 4111 and at least one of 7927 and 8191. For a full
statement including both source equations, see `Tree257.source_profile` at the end.
A bounded allocated weight also bounds the entire odd-source block.

The finite prefix and its first split are due to @physbuzz (c733c467 and 1b30b0ad),
with @Jakeybakeypants, @ayutaz and @aroth01. The terminal weights use @jaredwilder's
160d235e refinement. The odd-component bound uses @justusklocke-cloud's merged
PR #19978. Comments in the constituent proofs retain their original credits.
This file contains the cited helpers so it can be checked directly in the public
Left to Solve checkout with its pinned Lean toolchain and merged reduction modules.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

/- The 223 prefix, @physbuzz, 1b30b0ad. -/
/-
# The 223 family with repeated prime 257

For an even unitary-perfect number whose only repeated odd prime is 257,
let P be its simple odd prime divisors. Suppose the exponent of 257 is even,
256 ≤ v₂(n), and {3,5,7,19,31,223} ⊆ P. Then P contains 607 or it
contains both 991 and 1783. These alternatives are disjoint.

The path bound uses the ancestor's Graham path estimate and an explicit
dyadic sum for leaves with q+1 = 2^i 257^j. Thirty candidate primes cover
the interval up to 131072. Finite rational inequalities eliminate the
remaining prefix possibilities. All computations are kernel-reduced.

Credits: @Jakeybakeypants isolated the six-prime residual and the two
example branches. @ayutaz proved the stronger 1024-divisibility sieve.
The subproduct lemmas are from @aroth01's 5²/23 proof. The path machinery
and prime-ownership facts are from the imported Left to Solve reduction.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
/-
A uniform tail weight for possible terminal simple primes in a unitary-perfect
number with sole repeated odd prime 257. This sharpens the fixed-leaf mass
estimates in the assigned branch by allowing the frontier K to increase.
The shell counting results also apply to any base z at least 2^b.
Credit: @physbuzz. -/
namespace UnitaryLeaves
open Finset

/-- Once the exponent of z is given, a dyadic interval allows only one
power of 2 multiplying it. -/
theorem fixed_odd_power {a b c k : ℕ}
    (ha : 2^k ≤ 2^a*c) (ha' : 2^a*c < 2^(k+1))
    (hb : 2^k ≤ 2^b*c) (hb' : 2^b*c < 2^(k+1)) : a=b := by
  have upper (a b : ℕ) (lo : 2^k ≤ 2^a*c) (up : 2^b*c < 2^(k+1)) : b ≤ a := by
    by_contra! h
    have bigger:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
    rw [pow_succ 2 a,pow_succ 2 k] at *
    nlinarith
  exact Nat.le_antisymm (upper b a hb ha') (upper a b ha hb')

theorem shell_card {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    b*Q.card ≤ k+b := by
  classical
  choose i j eq using (fun q : Q => shape q.val q.property)
  have bound (q : Q) : b*j q ≤ k := by
    have small : 2^(b*j q) < 2^(k+1) := calc
      _ = (2^b)^(j q) := pow_mul .. 
      _ ≤ z^(j q) := Nat.pow_le_pow_left hz _
      _ ≤ 2^(i q)*z^(j q) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = q.val+1 := (eq q).symm
      _ < _ := hi q q.property
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small)
  let f : Q → Fin (k/b+1) := fun q => ⟨j q,Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm] using bound q))⟩
  have inj : Function.Injective f := by
    intro q r e
    have ej : j q=j r := congrArg Fin.val e
    have Lq:=lo q q.property
    have Lr:=lo r r.property
    have Uq:=hi q q.property
    have Ur:=hi r r.property
    rw [eq q,ej] at Lq Uq
    rw [eq r] at Lr Ur
    have ei:=fixed_odd_power Lq Uq Lr Ur
    apply Subtype.ext
    have er:=eq r
    have eq':=eq q
    rw [ej,ei,←er] at eq'
    omega
  have size : Q.card ≤ k/b+1 := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have scaled:=Nat.mul_le_mul_right b size
  have rem:=Nat.div_mul_le_self k b
  nlinarith only [scaled,rem]

/-- The reciprocal mass in one shell. -/
theorem shell_weight {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ ((k:ℚ)+b)/2^k := by
  have count:=shell_card hb hz Q shape lo hi
  have m : (∑ q ∈ Q, (1:ℚ)/((q:ℚ)+1)) ≤ (Q.card:ℚ)/2^k := calc
    _ ≤ ∑ _q ∈ Q, (1:ℚ)/2^k := sum_le_sum (fun q hq => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lo q hq)
    _ = _ := by simp [div_eq_mul_inv]
  have bq : 0 ≤ (b:ℚ) := by positivity
  have scale:=mul_le_mul_of_nonneg_left m bq
  have cap : (b:ℚ)*Q.card ≤ k+b := by exact_mod_cast count
  calc
    _ ≤ b*((Q.card:ℚ)/2^k) := scale
    _ = ((b:ℚ)*Q.card)/2^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right cap (by positivity)


/-- Exact geometric majorant; the estimate is uniform in the upper shell. -/
theorem dyadic_partial {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (l k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+l)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  induction l generalizing k Q with
  | zero =>
    have empty : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q h =>
      (not_lt_of_ge (lo q h)) (by simpa using hi q h))
    rw [empty,sum_empty,mul_zero]
    positivity
  | succ l ih =>
    classical
    let L:=Q.filter (fun q => q+1<2^(k+1))
    let H:=Q.filter (fun q => ¬q+1<2^(k+1))
    have low:=shell_weight hb hz L (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => lo q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)
    have high:=ih (k+1) H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => le_of_not_gt (mem_filter.mp h).2)
      (fun q h => by simpa only [show k+1+l=k+(l+1) by omega] using hi q (mem_filter.mp h).1)
    have total := sum_filter_add_sum_filter_not (s:=Q) (p:=fun q => q+1<2^(k+1))
      (f:=fun q => (1:ℚ)/((q:ℚ)+1))
    change (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) + (∑ q ∈ H, (1:ℚ)/((q:ℚ)+1)) = _ at total
    rw [←total,mul_add]
    apply (add_le_add low high).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem dyadic_tail {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j) (lo : ∀ q ∈ Q, 2^k ≤ q+1) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  apply dyadic_partial hb hz (Q.sup (fun q => q+2)) k Q shape lo
  intro q h
  have sup:=le_sup (f:=fun q : ℕ => q+2) h
  have strict:=Nat.lt_two_pow_self (n:=k+Q.sup (fun q => q+2))
  omega

/-- Union bound for products, with no assumption that the total is small. -/
theorem union_product (Q : Finset ℕ) (u : ℕ → ℚ) (bounds : ∀ q ∈ Q, 0 ≤ u q ∧ u q ≤ 1) :
    1-(∑ q ∈ Q, u q) ≤ ∏ q ∈ Q, (1-u q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q nq ih =>
    obtain ⟨zero,one⟩:=bounds q (mem_insert_self ..)
    have small := mul_le_mul_of_nonneg_left (ih (fun r h => bounds r (mem_insert_of_mem h))) (by linarith : 0 ≤ 1-u q)
    have pos : 0 ≤ ∑ r ∈ Q, u r := sum_nonneg (fun r h => (bounds r (mem_insert_of_mem h)).1)
    simp only [sum_insert nq,prod_insert nq]
    nlinarith only [small,mul_nonneg zero pos]

theorem mass257 (K : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, 2^K ≤ q+1) (oddSize : ∀ q ∈ Q, 2 ≤ q)
    (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
  let u:=fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have sum:=dyadic_tail (b:=8) (by decide) (by decide : 2^8 ≤ 257) K Q shape lo
  have lower:=union_product Q u (fun q h => by
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
  have form : (∑ q ∈ Q, u q)=2*(∑ q ∈ Q, 1/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    dsimp [u];ring
  rw [form] at lower
  have denom : (0:ℚ) < 2*2^K := by positivity
  have room : 0 < 2*2^K-((K:ℚ)+9) := by linarith
  have main : (2*2^K-((K:ℚ)+9))/(2*2^K) ≤ ∏ q ∈ Q, (1-u q) := by
    apply le_trans _ lower
    apply (div_le_iff₀ denom).mpr
    have s := (le_div_iff₀ (by positivity)).mp sum
    norm_num only [Nat.cast_ofNat] at s
    nlinarith only [s]
  have inv : (∏ q ∈ Q, (1-u q))*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith]
    ring
  have nonneg : 0 ≤ ∏ q ∈ Q, ((q:ℚ)+1)/(q-1) :=
    prod_nonneg (fun q h => by have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
                               exact div_nonneg (by positivity) (by linarith))
  have both:=mul_le_mul_of_nonneg_right main nonneg
  rw [inv] at both
  apply (le_div_iff₀ room).mpr
  calc
    _ = ((2*2^K-((K:ℚ)+9))/(2*2^K)*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1)))*(2*2^K) := by field_simp
    _ ≤ 1*(2*2^K) := mul_le_mul_of_nonneg_right both denom.le
    _ = _ := one_mul _


end UnitaryLeaves

namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B)

theorem two_prime_shape (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p=2 ∨ p=257) : ∃ i j : ℕ, n=2^i*257^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,by simp [one]⟩
    let p:=n.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ n := Nat.minFac_dvd n
    let k:=n/p
    have eqn : k*p=n := Nat.div_mul_cancel dvd
    have pos : 0<k := Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos
    obtain ⟨i,j,hij⟩:=ih k (Nat.div_lt_self hn prime.one_lt) pos
      (fun r hr rd => h r hr (rd.trans ⟨p,eqn.symm⟩))
    rcases h p prime dvd with hp|hp
    · exact ⟨i+1,j,by rw [←eqn,hij,hp,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [←eqn,hij,hp,pow_succ]; ring⟩

/-- Unknown primes lie on disjoint paths. Each path either reaches a free
small prime or terminates at a dyadically sparse, 257-smooth successor. -/
theorem frontier (P S F : Finset ℕ) (N K : ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r)
    (small : ∀ q ∈ P, q ∉ S → N ≤ q)
    (free : ∀ q ∈ P, q ∉ S → ∀ c ∈ P, c ∈ S → c ∣ q+1 → c ∈ F)
    (hN : 2 ≤ N) (hK : 2^K ≤ N+1) (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ P.filter (fun q => q ∉ S), (1+1/(q:ℚ))) ≤
      (((N:ℚ)+1)/(N-1))^F.card * ((2*2^K)/(2*2^K-((K:ℚ)+9))) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ({257}:Finset ℕ)
  let U:=P.filter (fun q => q ∉ S)
  let R:=U.filter (fun q => g q ∉ U)
  let β:=fun q : ℕ => ((q:ℚ)+1)/(q-1)
  have up {q} (hq : q ∈ U) := (mem_filter.mp hq).1
  have outside {q} (hq : q ∈ U) := (mem_filter.mp hq).2
  have ru {q} (hq : q ∈ R) := (mem_filter.mp hq).1
  have child {q} (hq : q ∈ P) (hne : g q ≠ 1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠257 ∧ g q ∈ P ∧ 2*g q ≤ q+1 := by
    obtain ⟨pr,ne2,ne⟩:=(hg q).2.2.1 hne
    have nz : g q ≠ 257 := by simpa using ne
    exact ⟨pr,ne2,nz,closure _ pr ne2 nz _ hq (hg q).1,
      two_mul_le pr ne2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have neone {q} (hq : g q ∈ U) : g q ≠ 1 := (hP _ (up hq)).1.ne_one
  have inj {q r} (hq : q ∈ U) (hr : r ∈ U) (hne : g q ≠ 1) (eq : g q=g r) : q=r := by
    obtain ⟨pr,n2,nz,-⟩:=child (up hq) hne
    exact unique _ pr n2 nz _ (up hq) _ (up hr) (hg q).1 (eq ▸ (hg r).1)
  have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
    apply path_bound g β U.card U rfl (fun q hq => (hP q (up hq)).1.pos)
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      have := pr.two_le
      omega
    · exact fun _ hq _ hr hgu eq => inj hq hr (neone hgu) eq
    · exact fun q hq => one_add_le_B (hP q (up hq)).1.two_le
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      exact B_step pr.two_le hh
  let A:=R.filter (fun q => g q≠1)
  let T:=R.filter (fun q => ¬g q≠1)
  have cardA : A.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp (show q ∈ A from hq)
      have cp:=(child (up (ru hr)) h1).2.2.2.1
      have cs : g q ∈ S := by
        by_contra no
        exact (mem_filter.mp hr).2 (mem_filter.mpr ⟨cp,no⟩)
      exact free q (up (ru hr)) (outside (ru hr)) _ cp cs (hg q).1
    · intro q hq r hr eq
      exact inj (ru (mem_filter.mp hq).1) (ru (mem_filter.mp hr).1) (mem_filter.mp hq).2 eq
  have posB {q} (hq : q ∈ R) : 0 ≤ β q := B_nonneg (hP _ (up (ru hq))).1.pos
  have hnq : (2:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ β N := by dsimp [β]; rw [le_div_iff₀ (by linarith)]; linarith
  have boundA : ∏ q ∈ A, β q ≤ (β N)^F.card := by
    calc
      _ ≤ ∏ _q ∈ A, β N := Finset.prod_le_prod (fun q h => posB (mem_filter.mp h).1)
        (fun q h => B_anti hN (small q (up (ru (mem_filter.mp h).1)) (outside (ru (mem_filter.mp h).1))))
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ b1 cardA
  have boundT : (∏ q ∈ T, β q) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
    apply mass257 K T _ _ _ good
    · intro q hq
      obtain ⟨hr,h1⟩:=mem_filter.mp hq
      apply two_prime_shape _ (by omega)
      intro p pr dv
      by_cases h2 : p=2
      · exact Or.inl h2
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 (not_not.mp h1) p pr h2 dv))
    · intro q hq
      have hh:=small q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
      omega
    · exact fun q hq => (hP q (up (ru (mem_filter.mp hq).1))).1.two_le
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
  exact mul_le_mul boundA boundT (prod_nonneg fun q h => posB (mem_filter.mp h).1) (pow_nonneg (by linarith : 0 ≤ β N) _)
end UnitaryLeaves

/- A finite upper certificate for the 257 branch of the unitary-perfect problem. -/
namespace UnitaryLeaves
open Finset

def wt (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q:ℚ))
lemma wt_mono {S T : Finset ℕ} (h : S ⊆ T) : wt S ≤ wt T := by
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun x _ _ => le_add_of_nonneg_right (by positivity))

structure Kernel (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257
  closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P
  unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r
  square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1
  lower : 2 ≤ (1+(1:ℚ)/2^256)^2 * wt P
  upper : wt P < 2

theorem incompatible {P W : Finset ℕ} (C : Kernel P) (hw : W ⊆ P)
    (check : 2 ≤ wt W) : False := (not_le_of_gt C.upper) (check.trans (wt_mono hw))

theorem eliminate {P G F : Finset ℕ} (C : Kernel P)
    (all : ∀ q ∈ P, q ≤ 131072 → q ∈ G)
    (free : ∀ q ∈ P, q ∉ G → ∀ c ∈ P, c ∈ G → c ∣ q+1 → c ∈ F)
    (test : (1+(1:ℚ)/2^256)^2 * (wt G *
      (((131072:ℚ)+1)/(131072-1))^F.card * ((2*2^17)/(2*2^17-(17+9)))) < 2) : False := by
  classical
  have t:=frontier P G F 131072 17 (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
    C.closure C.unique (fun q h out => by by_contra! lt; exact out (all q h lt.le))
    free (by decide) (by decide) (by norm_num)
  have wt0 : 0 ≤ wt G := prod_nonneg (fun q _ => by positivity)
  have ts : 0 ≤ wt (P.filter (fun p => p ∉ G)) := prod_nonneg (fun q _ => by positivity)
  have pr:=Finset.prod_filter_mul_prod_filter_not P (fun q => q ∈ G) (fun q => 1+1/(q:ℚ))
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at pr
  have subset : P.filter (fun p => p ∈ G) ⊆ G := fun q hq => (mem_filter.mp hq).2
  have bound:=mul_le_mul (wt_mono subset) t ts wt0
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) ≤ _ at bound
  rw [pr] at bound
  apply (not_le_of_gt test)
  apply C.lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc] using bound

end UnitaryLeaves

/- Recover the certificate hypotheses directly from the unitary-perfect equation. -/
set_option maxRecDepth 8192
namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
-- From reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)



def simple257 (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))

theorem rat_balance (P : Finset ℕ) (a e : ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1))=2^(a+1)*257^e*∏ p ∈ P,p) :
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*wt P=2 := by
  have den : (0:ℚ)<∏ p ∈ P,(p:ℚ) := prod_pos (fun p h => by exact_mod_cast (hp p h).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have ratio : wt P = (∏ p ∈ P, ((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have : (0:ℚ)<p := by exact_mod_cast (hp p h).1.pos
    field_simp
  rw [ratio]
  field_simp
  rw [pow_succ] at hcast
  linarith only [hcast]

theorem actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) : Kernel (simple257 n) := by
  obtain ⟨hz,hs⟩:=simple_of_unique_repeated perf.2.ne' rep
  have zpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perf.2.ne'⟩
  obtain ⟨hp,E⟩:=kernel_balance_one perf zpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨s1,-,s3,-,-,s6,-⟩:=facts hp (prime_dvd_prime_pow (z:=257) (e:=n.factorization 257) (by norm_num)) E
  have hn {c : ℕ} (h : c≠257) : c ∉ ({257}:Finset ℕ) := by simpa using h
  have bal:=rat_balance _ _ _ hp E
  let x:=(1:ℚ)/2^(padicValNat 2 n)
  let y:=(1:ℚ)/257^(n.factorization 257)
  let cap:=(1:ℚ)/2^256
  change (1+x)*(1+y)*wt (simple257 n)=2 at bal
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have wtpos : 0<wt (simple257 n) := prod_pos (fun _ _ => by positivity)
  have xl : x ≤ cap := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have yl : y ≤ cap := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (2:ℚ)^256 ≤ 257^32 := by norm_num
      _ ≤ 257^(n.factorization 257) := pow_le_pow_right₀ (by norm_num) he
  refine ⟨fun q h => ⟨(hp q h).1,(hp q h).2,fun eq => (mem_filter.mp h).2 (mem_singleton.mpr eq)⟩,
    fun c pr ne nz => s1 c pr ne (hn nz),fun c pr ne nz => s3 c pr ne (hn nz),
    fun c pr ne nz => s6 c pr ne (hn nz),?_,?_⟩
  · change 2 ≤ (1+cap)^2*wt (simple257 n)
    apply bal.symm.le.trans
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ wtpos.le
    exact mul_le_mul (add_le_add_right xl 1) (add_le_add_right yl 1) (by linarith only [yp]) (by linarith only [xp,xl])
  · have factor : 1<(1+x)*(1+y) := by nlinarith only [xp,yp,mul_pos xp yp]
    exact bal ▸ (by simpa only [one_mul] using (mul_lt_mul_of_pos_right factor wtpos))
end UnitaryLeaves

/- A short form of @ayutaz's valuation sieve (team notes 197603 and
200051). Only the first four cases of the 1024-divisibility result are
needed for the finite-prime certificate. -/
set_option maxRecDepth 8192
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

theorem exponent_floor {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257) (even : Even (n.factorization 257)) :
    32 ≤ n.factorization 257 := by
  obtain ⟨zd,simple⟩:=simple_of_unique_repeated h.2.ne' rep
  let e:=n.factorization 257
  have positive : 2 ≤ e := ((show Nat.Prime 257 by norm_num).pow_dvd_iff_le_factorization h.2.ne').mp
    ((rep 257).mpr rfl).2.2
  have transfer {p d : ℕ} (pr : p.Prime) (div : p ∣ n) (core : d ∣ 1+p^n.factorization p)
      (odd : d.Coprime 2) : d ∣ n := by
    have member := Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩
    have all:=core.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) member)
    rw [prod_eq_two_mul h] at all
    exact odd.dvd_of_dvd_mul_left all
  have down {p d : ℕ} (pr : p.Prime) (p2 : p≠2) (pz : p≠257) (div : p ∣ n)
      (core : d ∣ 1+p) (odd : d.Coprime 2) : d ∣ n := by
    apply transfer pr div _ odd
    rwa [simple p (Nat.mem_primeFactors.mpr ⟨pr,div,h.2.ne'⟩) p2 pz,pow_one]
  have force {v d : ℕ} (class_ : e%(2*v)=v) (factor : d ∣ 1+257^v) (odd : d.Coprime 2) : d ∣ n :=
    transfer (by norm_num : Nat.Prime 257) zd (factor.trans (one_add_pow_dvd_of_odd_mul class_)) odd
  have bad {p : ℕ} (pr : p.Prime) (n2 : p≠2) (nz : p≠257) (sq : p^2 ∣ n) : False :=
    nz ((rep p).mp ⟨pr,n2,sq⟩)
  change 32 ≤ e
  by_contra! low
  obtain ⟨t,ht⟩:=even
  change e=t+t at ht
  by_cases e2 : e%4=2
  · exact bad (p:=5) (by decide) (by decide) (by decide) (force (v:=2) e2 (by decide) (by decide))
  by_cases e4 : e%8=4
  · have m:=force (v:=4) (d:=17) e4 (by decide +kernel) (by decide)
    exact bad (p:=3) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  have from97 (m : 97 ∣ n) : False :=
    bad (p:=7) (by decide) (by decide) (by decide) (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  by_cases e8 : e%16=8
  · have m:=force (v:=8) (d:=193) e8 (by decide +kernel) (by decide)
    exact from97 (down (by decide) (by decide) (by decide) m (by decide) (by decide))
  exact from97 (force (v:=16) (by omega) (by decide +kernel) (by decide))
end UnitaryLeaves

/- Necessary conditions for the six specified small primes. -/
namespace UnitaryLeaves
open Finset
def seed : Finset ℕ := {3,5,7,19,31,223}

theorem small_seed {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∈ seed ∨ 476 < q := by
  intro q h
  by_cases qs : q ∈ seed
  · exact Or.inl qs
  right
  by_contra! low
  apply incompatible (W:=insert q seed) C (insert_subset h sub)
  have hq : (0:ℚ)<q := by exact_mod_cast (C.prime q h).1.pos
  have w : wt seed=(262144:ℚ)/131347 := by decide +kernel
  have frac := one_div_le_one_div_of_le hq (show (q:ℚ)≤476 by exact_mod_cast low)
  calc
    (2:ℚ) ≤ (1+1/476)*((262144:ℚ)/131347) := by norm_num
    _ ≤ (1+1/(q:ℚ))*wt seed := by rw [w]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ = wt (insert q seed) := by simp only [wt,prod_insert qs]

theorem spent_seed {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∉ seed → ∀ c : ℕ, c=3 ∨ c=5 ∨ c=7 → ¬c ∣ q+1 := by
  intro q hq out c choice cd
  rcases choice with rfl|rfl|rfl
  · have mem : 5 ∈ seed := by decide
    exact out ((C.unique 3 (by decide) (by decide) (by decide) q hq 5 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 19 ∈ seed := by decide
    exact out ((C.unique 5 (by decide) (by decide) (by decide) q hq 19 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 223 ∈ seed := by decide
    exact out ((C.unique 7 (by decide) (by decide) (by decide) q hq 223 (sub mem) cd (by decide)) ▸ mem)
end UnitaryLeaves

/- Finite successor sieve for the 223 case. The sublist divisibility lemmas
are from @aroth01's checked proof for the repeated-prime-5 case. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)


def base223 : List ℕ := [3,5,7,19,31,223]
def available : List ℕ := [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071]
def covered : List ℕ := 3::5::7::available

end UnitaryLeaves

namespace UnitaryLeaves
theorem ps0 : subProdsLe 131073 [] = [1] := rfl
theorem ps1 : subProdsLe 131073 [131071] = [1,131071] := by
  rw [subProdsLe,ps0]; decide +kernel
theorem ps2 : subProdsLe 131073 [126943,131071] = [1,131071,126943] := by
  rw [subProdsLe,ps1]; decide +kernel
theorem ps3 : subProdsLe 131073 [75391,126943,131071] = [1,131071,126943,75391] := by
  rw [subProdsLe,ps2]; decide +kernel
theorem ps4 : subProdsLe 131073 [63487,75391,126943,131071] = [1,131071,126943,75391,63487] := by
  rw [subProdsLe,ps3]; decide +kernel
theorem ps5 : subProdsLe 131073 [63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463] := by
  rw [subProdsLe,ps4]; decide +kernel
theorem ps6 : subProdsLe 131073 [61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441] := by
  rw [subProdsLe,ps5]; decide +kernel
theorem ps7 : subProdsLe 131073 [46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093] := by
  rw [subProdsLe,ps6]; decide +kernel
theorem ps8 : subProdsLe 131073 [37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657] := by
  rw [subProdsLe,ps7]; decide +kernel
theorem ps9 : subProdsLe 131073 [37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633] := by
  rw [subProdsLe,ps8]; decide +kernel
theorem ps10 : subProdsLe 131073 [32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887] := by
  rw [subProdsLe,ps9]; decide +kernel
theorem ps11 : subProdsLe 131073 [19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531] := by
  rw [subProdsLe,ps10]; decide +kernel
theorem ps12 : subProdsLe 131073 [19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423] := by
  rw [subProdsLe,ps11]; decide +kernel
theorem ps13 : subProdsLe 131073 [16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447] := by
  rw [subProdsLe,ps12]; decide +kernel
theorem ps14 : subProdsLe 131073 [16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381] := by
  rw [subProdsLe,ps13]; decide +kernel
theorem ps15 : subProdsLe 131073 [8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221] := by
  rw [subProdsLe,ps14]; decide +kernel
theorem ps16 : subProdsLe 131073 [8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191] := by
  rw [subProdsLe,ps15]; decide +kernel
theorem ps17 : subProdsLe 131073 [7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933] := by
  rw [subProdsLe,ps16]; decide +kernel
theorem ps18 : subProdsLe 131073 [7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927] := by
  rw [subProdsLe,ps17]; decide +kernel
theorem ps19 : subProdsLe 131073 [4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111] := by
  rw [subProdsLe,ps18]; decide +kernel
theorem ps20 : subProdsLe 131073 [3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967] := by
  rw [subProdsLe,ps19]; decide +kernel
theorem ps21 : subProdsLe 131073 [1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783] := by
  rw [subProdsLe,ps20]; decide +kernel
theorem ps22 : subProdsLe 131073 [1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213] := by
  rw [subProdsLe,ps21]; decide +kernel
theorem ps23 : subProdsLe 131073 [991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991] := by
  rw [subProdsLe,ps22]; decide +kernel
theorem ps24 : subProdsLe 131073 [607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607] := by
  rw [subProdsLe,ps23]; decide +kernel
theorem ps25 : subProdsLe 131073 [223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223] := by
  rw [subProdsLe,ps24]; decide +kernel
theorem ps26 : subProdsLe 131073 [31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223,31,127441,122977,55273,37603,30721,18817,6913] := by
  rw [subProdsLe,ps25]; decide +kernel
theorem ps27 : subProdsLe 131073 [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071] = [1,131071,126943,75391,63487,63463,61441,46093,37657,37633,32887,19531,19423,16447,16381,8221,8191,7933,7927,4111,3967,1783,1213,991,607,223,31,127441,122977,55273,37603,30721,18817,6913,19,78109,75373,33877,23047,18829,11533,4237,589] := by
  rw [subProdsLe,ps26]; decide +kernel
end UnitaryLeaves

set_option maxRecDepth 9000
namespace UnitaryLeaves
def composites (q : ℕ) : Bool := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 71, 83, 167, 181, 257]:List ℕ).any (fun r => decide (1<r ∧ r<q) && (q%r==0))

lemma false_of_composite {q : ℕ} (hp : q.Prime) (h : composites q=true) : False := by
  obtain ⟨r,_,hr⟩:=List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
  obtain ⟨⟨hh,hlt⟩,hz⟩:=hr
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with e|e <;> omega

def testD (d : ℕ) : Bool := (List.range 18).all (fun i => (List.range 3).all (fun j =>
      let q:=2^i*257^j*d-1
      if q ≤ 131072 ∧ 476 < q ∧ q ≠ 257 ∧ q ∉ covered then composites q else true))
theorem sd1 : testD 1=true := by decide +kernel
theorem sd131071 : testD 131071=true := by decide +kernel
theorem sd126943 : testD 126943=true := by decide +kernel
theorem sd75391 : testD 75391=true := by decide +kernel
theorem sd63487 : testD 63487=true := by decide +kernel
theorem sd63463 : testD 63463=true := by decide +kernel
theorem sd61441 : testD 61441=true := by decide +kernel
theorem sd46093 : testD 46093=true := by decide +kernel
theorem sd37657 : testD 37657=true := by decide +kernel
theorem sd37633 : testD 37633=true := by decide +kernel
theorem sd32887 : testD 32887=true := by decide +kernel
theorem sd19531 : testD 19531=true := by decide +kernel
theorem sd19423 : testD 19423=true := by decide +kernel
theorem sd16447 : testD 16447=true := by decide +kernel
theorem sd16381 : testD 16381=true := by decide +kernel
theorem sd8221 : testD 8221=true := by decide +kernel
theorem sd8191 : testD 8191=true := by decide +kernel
theorem sd7933 : testD 7933=true := by decide +kernel
theorem sd7927 : testD 7927=true := by decide +kernel
theorem sd4111 : testD 4111=true := by decide +kernel
theorem sd3967 : testD 3967=true := by decide +kernel
theorem sd1783 : testD 1783=true := by decide +kernel
theorem sd1213 : testD 1213=true := by decide +kernel
theorem sd991 : testD 991=true := by decide +kernel
theorem sd607 : testD 607=true := by decide +kernel
theorem sd223 : testD 223=true := by decide +kernel
theorem sd31 : testD 31=true := by decide +kernel
theorem sd127441 : testD 127441=true := by decide +kernel
theorem sd122977 : testD 122977=true := by decide +kernel
theorem sd55273 : testD 55273=true := by decide +kernel
theorem sd37603 : testD 37603=true := by decide +kernel
theorem sd30721 : testD 30721=true := by decide +kernel
theorem sd18817 : testD 18817=true := by decide +kernel
theorem sd6913 : testD 6913=true := by decide +kernel
theorem sd19 : testD 19=true := by decide +kernel
theorem sd78109 : testD 78109=true := by decide +kernel
theorem sd75373 : testD 75373=true := by decide +kernel
theorem sd33877 : testD 33877=true := by decide +kernel
theorem sd23047 : testD 23047=true := by decide +kernel
theorem sd18829 : testD 18829=true := by decide +kernel
theorem sd11533 : testD 11533=true := by decide +kernel
theorem sd4237 : testD 4237=true := by decide +kernel
theorem sd589 : testD 589=true := by decide +kernel
theorem sieve_test : (subProdsLe 131073 available).all testD = true := by
  rw [available,ps27]
  simp only [List.all_cons,List.all_nil,sd1,sd131071,sd126943,sd75391,sd63487,sd63463,sd61441,sd46093,sd37657,sd37633,sd32887,sd19531,sd19423,sd16447,sd16381,sd8221,sd8191,sd7933,sd7927,sd4111,sd3967,sd1783,sd1213,sd991,sd607,sd223,sd31,sd127441,sd122977,sd55273,sd37603,sd30721,sd18817,sd6913,sd19,sd78109,sd75373,sd33877,sd23047,sd18829,sd11533,sd4237,sd589,Bool.and_self]

end UnitaryLeaves

set_option maxRecDepth 16000
namespace UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
theorem cover223 {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257)
    (small : ∀ q ∈ P, q ∈ base223 ∨ 476<q)
    (spent : ∀ q ∈ P, q ∉ base223 → ∀ c, c=3 ∨ c=5 ∨ c=7 → ¬c ∣ q+1)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1) :
    ∀ q ∈ P, q ≤ 131072 → q ∈ covered := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hB
    have pr:=(hP q hq).1
    by_cases base : q ∈ base223
    · have incl : ∀ x ∈ base223, x ∈ covered := by decide +kernel
      exact incl q base
    have lq := (small q hq).resolve_left base
    obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have u0 : u ≠ 0 := by rintro rfl; simp at e1
    obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 257 (by decide)
    have eqn : q+1=2^i*257^j*d := by rw [e1,e2]; ring
    have dd : d ∣ q+1 := ⟨2^i*257^j,by rw [eqn]; ring⟩
    have exclusive (c : ℕ) (hcd : c ∣ d) : c≠2 ∧ c≠257 :=
      ⟨fun h => hu (by rw [e2];exact (h ▸ hcd).mul_left _),fun h => hd (h ▸ hcd)⟩
    have candidates (c : ℕ) (hc : c.Prime) (hcd : c ∣ d) : c ∈ available := by
      obtain ⟨h2,hz⟩:=exclusive c hcd
      have hcp:=hcd.trans dd
      have leq:=two_mul_le hc h2 pr (hP q hq).2.1 hcp
      have := hc.two_le
      have cv:=ih c (by omega) (closure c hc h2 hz q hq hcp) (by omega)
      change c ∈ 3::5::7::available at cv
      simp only [List.mem_cons] at cv
      rcases cv with a|a|a|a
      · exact False.elim (spent q hq base c (Or.inl a) hcp)
      · exact False.elim (spent q hq base c (Or.inr (Or.inl a)) hcp)
      · exact False.elim (spent q hq base c (Or.inr (Or.inr a)) hcp)
      · exact a
    have dt:=dvd_of_primes (D:=available.prod) (d:=d)
      (fun c hc cc => by
        obtain ⟨h2,hz⟩:=exclusive c ((Dvd.intro c rfl : c ∣ c*c).trans cc)
        exact square c hc h2 hz q hq (cc.trans dd))
      (fun c hc cd => List.dvd_prod (candidates c hc cd))
    have inD:=mem_subProdsLe 131073 available (by
        intro c hc
        simp [available] at hc
        rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) d dt
      ((Nat.le_of_dvd (by omega) dd).trans (by omega))
    have idvd : 2^i ∣ q+1 := ⟨257^j*d,by rw [eqn];ring⟩
    have jdvd : 257^j ∣ q+1 := ⟨2^i*d,by rw [eqn];ring⟩
    have ile : i<18 := by
      by_contra! hi
      have := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans (Nat.le_of_dvd (by omega) idvd)
      norm_num at this
      omega
    have jle : j<3 := by
      by_contra! hj
      have := (Nat.pow_le_pow_right (by decide : 0<257) hj).trans (Nat.le_of_dvd (by omega) jdvd)
      norm_num at this
      omega
    have cert:= List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sieve_test d inD)
      i (List.mem_range.mpr ile)) j (List.mem_range.mpr jle)
    have form : 2^i*257^j*d-1=q := by omega
    by_contra no
    change (if _ then composites _ else true) = true at cert
    rw [form, if_pos ⟨hB,lq,(hP q hq).2.2,no⟩] at cert
    exact false_of_composite pr cert
end UnitaryLeaves

/- A finite, two-sided elimination certificate in the 223 family. -/
namespace UnitaryLeaves.PrefixFast
open Finset
def nodes (l : List ℕ) (h : l.Nodup) : Finset ℕ := ⟨l,h⟩
lemma mem_nodes {l : List ℕ} {h : l.Nodup} {q : ℕ} : q ∈ nodes l h ↔ q ∈ l := Iff.rfl
def available : List ℕ := [19,31,223,607,991,1213,1783,3967,4111,7927,7933,8191,8221,16381,16447,19423,19531,32887,37633,37657,46093,61441,63463,63487,75391,126943,131071]
def covered : List ℕ := 3::5::7::available

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000
private def set0 : Finset ℕ := nodes [3,5,7,19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set1 : Finset ℕ := nodes [19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set2 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8191,8221,16381,16447,19531,131071] (by decide +kernel)
private def set3 : Finset ℕ := nodes [19,223,7927,8191,8221,16381,16447,19531,131071] (by decide +kernel)
private def set4 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8191,16381,16447,19531,32887,131071] (by decide +kernel)
private def set5 : Finset ℕ := nodes [19,223,4111,7927,8191,16381,16447,19531,32887,131071] (by decide +kernel)
private def set6 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,7927,8221,16447,19531,32887,131071] (by decide +kernel)
private def set7 : Finset ℕ := nodes [19,223,4111,7927,8221,16447,19531,32887,131071] (by decide +kernel)
private def set8 : Finset ℕ := nodes [3,5,7,19,31,223,991,4111,8191,8221,16381,16447,19531,32887,37657,131071] (by decide +kernel)
private def set9 : Finset ℕ := nodes [19,223,991,4111,8191,8221,16381,16447,19531,32887,37657,131071] (by decide +kernel)
private def set10 : Finset ℕ := nodes [3,5,7,19,31,223,991,7927,8191,16381,16447,19531,37657,131071] (by decide +kernel)
private def set11 : Finset ℕ := nodes [19,223,991,7927,8191,16381,16447,19531,37657,131071] (by decide +kernel)
private def set12 : Finset ℕ := nodes [3,5,7,19,31,223,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
private def set13 : Finset ℕ := nodes [19,31,223,3967,4111,7933,8191,8221,16381,16447,19531,32887,63463,63487,75391,126943,131071] (by decide +kernel)
theorem c1 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n991 : 991 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n7927 (p7927 : 7927 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 7927 p7927 (by decide)
    exact n991 p991
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 37657 p37657 (by decide)
    exact n991 p991
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 61441 p61441 (by decide)
    exact n991 p991
  apply eliminate (G:=set0) (F:=set1) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · exact False.elim (n991 hq)
    · exact False.elim (n1213 hq)
    · decide
    · decide
    · decide
    · exact False.elim (n7927 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set0)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set0)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set0)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c7 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (p8221 : 8221 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n32887 (p32887 : 32887 ∈ P) : False := by
    have bad := C.unique 4111 (by norm_num) (by decide) (by decide) 32887 p32887 8221 p8221 (by decide) (by decide)
    omega
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set2) (F:=set3) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · exact False.elim (n32887 hq)
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set2)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set2)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set2)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set2)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set2)))
    · have eq := C.unique 4111 (by norm_num) (by decide) (by decide) q hq 8221 p8221 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 8221 ∈ set2)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c8 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n8221 : 8221 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set4) (F:=set5) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · exact False.elim (n8221 hq)
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set4)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set4)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set4)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set4)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set4)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c6 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (p8191 : 8191 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p8221 : 8221 ∈ P
  · have _root_mem := p8221
    exact c7 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 p8221 n607 n1783
  · exact c8 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 n607 n1783 p8221

theorem c9 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n8191 : 8191 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n16381 (p16381 : 16381 ∈ P) : False := by
    have p8191 := C.closure 8191 (by norm_num) (by decide) (by decide) 16381 p16381 (by decide)
    exact n8191 p8191
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have bad := C.unique 991 (by norm_num) (by decide) (by decide) 37657 p37657 7927 p7927 (by decide) (by decide)
    omega
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set6) (F:=set7) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · decide
    · exact False.elim (n7933 hq)
    · exact False.elim (n8191 hq)
    · decide
    · exact False.elim (n16381 hq)
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set6)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set6)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set6)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set6)))
    · decide
    · have eq := C.unique 991 (by norm_num) (by decide) (by decide) q hq 7927 p7927 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 7927 ∈ set6)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c5 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (p7927 : 7927 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p8191 : 8191 ∈ P
  · have _root_mem := p8191
    exact c6 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 p8191 n607 n1783
  · exact c9 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 n607 n1783 p8191

theorem c10 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n7927 : 7927 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set8) (F:=set9) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · decide
    · exact False.elim (n7927 hq)
    · exact False.elim (n7933 hq)
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · decide
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set8)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set8)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set8)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set8)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c4 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (p4111 : 4111 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p7927 : 7927 ∈ P
  · have _root_mem := p7927
    exact c5 C cv p3 p5 p7 p19 p31 p223 p991 p4111 p7927 n607 n1783
  · exact c10 C cv p3 p5 p7 p19 p31 p223 p991 p4111 n607 n1783 p7927

theorem c11 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) (n4111 : 4111 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n3967 (p3967 : 3967 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n7933 (p7933 : 7933 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n8221 (p8221 : 8221 ∈ P) : False := by
    have p4111 := C.closure 4111 (by norm_num) (by decide) (by decide) 8221 p8221 (by decide)
    exact n4111 p4111
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n32887 (p32887 : 32887 ∈ P) : False := by
    have p4111 := C.closure 4111 (by norm_num) (by decide) (by decide) 32887 p32887 (by decide)
    exact n4111 p4111
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 61441 p61441 991 p991 (by decide) (by decide)
    omega
  have n63463 (p63463 : 63463 ∈ P) : False := by
    have p7933 := C.closure 7933 (by norm_num) (by decide) (by decide) 63463 p63463 (by decide)
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 7933 p7933 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  have n63487 (p63487 : 63487 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 63487 p63487 991 p991 (by decide) (by decide)
    omega
  have n75391 (p75391 : 75391 ∈ P) : False := by
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 75391 p75391 991 p991 (by decide) (by decide)
    omega
  have n126943 (p126943 : 126943 ∈ P) : False := by
    have p3967 := C.closure 3967 (by norm_num) (by decide) (by decide) 126943 p126943 (by decide)
    have bad := C.unique 31 (by norm_num) (by decide) (by decide) 3967 p3967 991 p991 (by decide) (by decide)
    omega
  apply eliminate (G:=set10) (F:=set11) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · decide
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · exact False.elim (n3967 hq)
    · exact False.elim (n4111 hq)
    · decide
    · exact False.elim (n7933 hq)
    · decide
    · exact False.elim (n8221 hq)
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · exact False.elim (n32887 hq)
    · exact False.elim (n37633 hq)
    · decide
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · exact False.elim (n63463 hq)
    · exact False.elim (n63487 hq)
    · exact False.elim (n75391 hq)
    · exact False.elim (n126943 hq)
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set10)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set10)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set10)))
    · decide
    · have eq := C.unique 31 (by norm_num) (by decide) (by decide) q hq 991 p991 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 991 ∈ set10)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c3 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (p991 : 991 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p4111 : 4111 ∈ P
  · have _root_mem := p4111
    exact c4 C cv p3 p5 p7 p19 p31 p223 p991 p4111 n607 n1783
  · exact c11 C cv p3 p5 p7 p19 p31 p223 p991 n607 n1783 p4111

theorem c12 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n991 : 991 ∉ P) (n1783 : 1783 ∉ P) : False := by
  have n1213 (p1213 : 1213 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n7927 (p7927 : 7927 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 7927 p7927 (by decide)
    exact n991 p991
  have n19423 (p19423 : 19423 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 19423 p19423 (by decide)
    exact n607 p607
  have n37633 (p37633 : 37633 ∈ P) : False := by
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 37633 p37633 (by decide)
    exact n607 p607
  have n37657 (p37657 : 37657 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 37657 p37657 (by decide)
    exact n991 p991
  have n46093 (p46093 : 46093 ∈ P) : False := by
    have p1213 := C.closure 1213 (by norm_num) (by decide) (by decide) 46093 p46093 (by decide)
    have p607 := C.closure 607 (by norm_num) (by decide) (by decide) 1213 p1213 (by decide)
    exact n607 p607
  have n61441 (p61441 : 61441 ∈ P) : False := by
    have p991 := C.closure 991 (by norm_num) (by decide) (by decide) 61441 p61441 (by decide)
    exact n991 p991
  apply eliminate (G:=set12) (F:=set13) C
  · intro q hq hb
    have qc := cv q hq hb
    simp only [covered,available,List.mem_cons,List.not_mem_nil,or_false] at qc
    rcases qc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n607 hq)
    · exact False.elim (n991 hq)
    · exact False.elim (n1213 hq)
    · exact False.elim (n1783 hq)
    · decide
    · decide
    · exact False.elim (n7927 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n19423 hq)
    · decide
    · decide
    · exact False.elim (n37633 hq)
    · exact False.elim (n37657 hq)
    · exact False.elim (n46093 hq)
    · exact False.elim (n61441 hq)
    · decide
    · decide
    · decide
    · decide
    · decide
  · intro q hq qout c hc cin cd
    simp only [set0,set1,set2,set3,set4,set5,set6,set7,set8,set9,set10,set11,set12,set13,mem_nodes,List.mem_cons,List.not_mem_nil,or_false] at cin
    rcases cin with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have eq := C.unique 3 (by norm_num) (by decide) (by decide) q hq 5 p5 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 5 ∈ set12)))
    · have eq := C.unique 5 (by norm_num) (by decide) (by decide) q hq 19 p19 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 19 ∈ set12)))
    · have eq := C.unique 7 (by norm_num) (by decide) (by decide) q hq 223 p223 cd (by decide)
      exact False.elim (qout (eq ▸ (by decide : 223 ∈ set12)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide +kernel

theorem c2 {P : Finset ℕ} (C : Kernel P) (cv : ∀ q ∈ P, q ≤ 131072 → q ∈ covered) (p3 : 3 ∈ P) (p5 : 5 ∈ P) (p7 : 7 ∈ P) (p19 : 19 ∈ P) (p31 : 31 ∈ P) (p223 : 223 ∈ P) (n607 : 607 ∉ P) (n1783 : 1783 ∉ P) : False := by
  by_cases p991 : 991 ∈ P
  · have _root_mem := p991
    exact c3 C cv p3 p5 p7 p19 p31 p223 p991 n607 n1783
  · exact c12 C cv p3 p5 p7 p19 p31 p223 n607 p991 n1783
end UnitaryLeaves.PrefixFast

/- The two necessary alternatives for the 223 family. -/
namespace UnitaryLeaves
open Finset

theorem seed_iff (q : ℕ) : q ∈ seed ↔ q ∈ base223 := by
  simp [seed,base223]

theorem finite_cover {P : Finset ℕ} (C : Kernel P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ≤ 131072 → q ∈ covered := by
  apply cover223 C.prime _ _ C.closure C.square
  · intro q hq
    exact (small_seed C sub q hq).imp_left (seed_iff q).mp
  · intro q hq out
    exact spent_seed C sub q hq (fun mem => out ((seed_iff q).mp mem))

/-- The two possibilities are disjoint since their combined abundancy exceeds two. -/
theorem residual_alternatives {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) (sub : seed ⊆ simple257 n) :
    (607 ∈ simple257 n ∨ (991 ∈ simple257 n ∧ 1783 ∈ simple257 n)) ∧
    ¬(607 ∈ simple257 n ∧ 991 ∈ simple257 n ∧ 1783 ∈ simple257 n) := by
  let C:=actual perf rep ha he
  have cv:=finite_cover C sub
  have h3:=sub (show 3 ∈ seed by decide)
  have h5:=sub (show 5 ∈ seed by decide)
  have h7:=sub (show 7 ∈ seed by decide)
  have h19:=sub (show 19 ∈ seed by decide)
  have h31:=sub (show 31 ∈ seed by decide)
  have h223:=sub (show 223 ∈ seed by decide)
  constructor
  · by_cases p : 607 ∈ simple257 n
    · exact Or.inl p
    right
    constructor
    · by_contra nope
      exact PrefixFast.c1 C cv h3 h5 h7 h19 h31 h223 p nope
    · by_contra nope
      exact PrefixFast.c2 C cv h3 h5 h7 h19 h31 h223 p nope
  · rintro ⟨p,r,s⟩
    exact incompatible (W:=({3,5,7,19,31,223,607,991,1783}:Finset ℕ)) C (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide +kernel)

end UnitaryLeaves

theorem UnitaryLeaves.even_residual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (even : Even (n.factorization 257))
    (sub : UnitaryLeaves.seed ⊆ UnitaryLeaves.simple257 n) :
    (607 ∈ UnitaryLeaves.simple257 n ∨ (991 ∈ UnitaryLeaves.simple257 n ∧ 1783 ∈ UnitaryLeaves.simple257 n)) ∧
    ¬(607 ∈ UnitaryLeaves.simple257 n ∧ 991 ∈ UnitaryLeaves.simple257 n ∧ 1783 ∈ UnitaryLeaves.simple257 n) :=
  UnitaryLeaves.residual_alternatives perf rep ha (UnitaryLeaves.exponent_floor perf rep even) sub

/- The forced prefix from 5, @physbuzz, c733c467. The concluding statement exposes the six intermediates in that proof. -/
-- Prefix certificate of @physbuzz, c733c4676231cb9128d8ddfe6447b24811169397.
-- Expose the six forced primes appearing in the original proof.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
/- A finite reflection principle for allowable prime successors. -/
namespace UnitaryLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
theorem cover_of_sieve {P : Finset ℕ} (C : Kernel P) (U F X Y : List ℕ)
    (B I J L : ℕ) (boundI : B+1 < 2^I) (boundJ : B+1 < 257^J)
    (base : ∀ q ∈ X, q ∈ U) (forbid : ∀ q ∈ Y, q ∉ P)
    (lower : ∀ q ∈ P, q ∉ X → L<q)
    (free : ∀ q ∈ P, q ∉ X → ∀ c ∈ U, c.Prime → c ∣ q+1 → c ∈ F)
    (primeF : ∀ c ∈ F, c.Prime)
    (test : ∀ d ∈ subProdsLe (B+1) F, ∀ i<I, ∀ j<J,
      let q:=2^i*257^j*d-1
      q≤B → L<q → q≠257 → q ∉ Y → q.Prime → q ∈ U) :
    ∀ q ∈ P, q≤B → q ∈ U := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hB
    by_cases seed : q ∈ X
    · exact base q seed
    obtain ⟨pr,n2,nz⟩:=C.prime q hq
    obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have u0 : u ≠ 0 := by rintro rfl; simp at e1
    obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 257 (by decide)
    have eqn : q+1=2^i*257^j*d := by rw [e1,e2]; ring
    have dd : d ∣ q+1 := ⟨2^i*257^j,by rw [eqn]; ring⟩
    have exclusive (c : ℕ) (hcd : c ∣ d) : c≠2 ∧ c≠257 :=
      ⟨fun h => hu (by rw [e2];exact (h ▸ hcd).mul_left _),fun h => hd (h ▸ hcd)⟩
    have candidates (c : ℕ) (hc : c.Prime) (hcd : c ∣ d) : c ∈ F := by
      obtain ⟨h2,hz⟩:=exclusive c hcd
      have hcp:=hcd.trans dd
      have leq:=two_mul_le hc h2 pr n2 hcp
      have := hc.two_le
      exact free q hq seed c (ih c (by omega) (C.closure c hc h2 hz q hq hcp) (by omega)) hc hcp
    have dt:=dvd_of_primes (D:=F.prod) (d:=d)
      (fun c hc cc => by
        obtain ⟨h2,hz⟩:=exclusive c ((Dvd.intro c rfl : c ∣ c*c).trans cc)
        exact C.square c hc h2 hz q hq (cc.trans dd))
      (fun c hc cd => List.dvd_prod (candidates c hc cd))
    have inD:=mem_subProdsLe (B+1) F primeF d dt ((Nat.le_of_dvd (by omega) dd).trans (by omega))
    have idvd : 2^i ∣ q+1 := ⟨257^j*d,by rw [eqn];ring⟩
    have jdvd : 257^j ∣ q+1 := ⟨2^i*d,by rw [eqn];ring⟩
    have ile : i<I := by
      by_contra! hi
      have := (Nat.pow_le_pow_right (by decide : 0<2) hi).trans (Nat.le_of_dvd (by omega) idvd)
      omega
    have jle : j<J := by
      by_contra! hj
      have := (Nat.pow_le_pow_right (by decide : 0<257) hj).trans (Nat.le_of_dvd (by omega) jdvd)
      omega
    have cert:=test d inD i ile j jle
    dsimp only at cert
    rw [show 2^i*257^j*d-1=q by omega] at cert
    exact cert hB (lower q hq seed) nz (fun hy => forbid q hy hq) pr

def compositeWitness (f : List ℕ) (q : ℕ) : Bool :=
  f.any fun r => decide (1<r ∧ r<q) && (q%r==0)
lemma composite_excludes {q : ℕ} {f : List ℕ} (hp : q.Prime) (h : compositeWitness f q=true) : False := by
  obtain ⟨r,_,hr⟩:=List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
  obtain ⟨⟨hh,hlt⟩,hz⟩:=hr
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with e|e <;> omega

def validRow (U Y f : List ℕ) (B I J L d : ℕ) : Bool :=
  (List.range I).all fun i => (List.range J).all fun j =>
    let q:=2^i*257^j*d-1
    if q≤B ∧ L<q ∧ q≠257 ∧ q ∉ Y ∧ q ∉ U then compositeWitness f q else true

theorem validRows_sound {U F X Y f : List ℕ} {B I J L : ℕ}
    (chk : (subProdsLe (B+1) F).all (validRow U Y f B I J L)=true) :
    ∀ d ∈ subProdsLe (B+1) F, ∀ i<I, ∀ j<J,
      let q:=2^i*257^j*d-1
      q≤B → L<q → q≠257 → q ∉ Y → q.Prime → q ∈ U := by
  intro d hd i hi j hj q hb hl hz hy hp
  by_contra no
  have row := List.all_eq_true.mp chk d hd
  have v := List.all_eq_true.mp (List.all_eq_true.mp row i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  change (if q≤B ∧ L<q ∧ q≠257 ∧ q ∉ Y ∧ q ∉ U then compositeWitness f q else true)=true at v
  rw [if_pos ⟨hb,hl,hz,hy,no⟩] at v
  exact composite_excludes hp v
end UnitaryLeaves

/- Cover all possible new members of a Graham forest in a doubling window. -/
namespace UnitaryLeaves.Search
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
def opens (X : List ℕ) : List ℕ :=
  X.filter fun c => !(X.any fun x => (x+1)%c==0)

theorem mem_opens {c : ℕ} {X : List ℕ} (h : c ∈ X) (free : ∀ x ∈ X, ¬ c ∣ x+1) :
    c ∈ opens X := by
  apply List.mem_filter.mpr
  refine ⟨h,?_⟩
  simp only [Bool.not_eq_true',List.any_eq_false,beq_eq_false_iff_ne]
  exact fun x hx e => free x hx (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp e))

structure State (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop where
  inside : ∀ x ∈ X, x ∈ P
  nodup : X.Nodup
  outside : ∀ y ∈ Y, y ∉ P
  complete : ∀ q ∈ P, q<N → q ∈ X

theorem open_of_div {P : Finset ℕ} (C : Kernel P) {X Y : List ℕ} {N q c : ℕ}
    (st : State P X Y N) (hq : q ∈ P) (out : q ∉ X)
    (hc : c ∈ X) (dv : c ∣ q+1) : c ∈ opens X := by
  obtain ⟨pr,n2,nz⟩:=C.prime c (st.inside c hc)
  exact mem_opens hc (fun x hx dx => out ((C.unique c pr n2 nz q hq x (st.inside x hx) dv dx) ▸ hx))

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

def possible (N j d : ℕ) : ℕ :=
  let w:=257^j*d
  2^(Nat.log2 (N/w)+1)*w-1

def skip (f X Y : List ℕ) (N M : ℕ) : Bool :=
  decide (N≤M ∧ M≤2*N-1 ∧ M≤1048576) &&
  (List.range 3).all fun j =>
    (subProdsLe (N/257^j) (opens X)).all fun d =>
      let q:=possible N j d
      if N≤q ∧ q<M ∧ q≠257 ∧ q ∉ X ∧ q ∉ Y then compositeWitness f q else true

theorem skip_sound {P : Finset ℕ} (C : Kernel P) {f X Y : List ℕ} {N M : ℕ}
    (st : State P X Y N) (check : skip f X Y N M=true) : State P X Y M := by
  simp only [skip,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨_,hM,hcap⟩,test⟩:=check
  refine ⟨st.inside,st.nodup,st.outside,?_⟩
  intro q hq edge
  by_contra out
  have lo : N≤q := by by_contra! e; exact out (st.complete q hq e)
  obtain ⟨pr,n2,nz⟩:=C.prime q hq
  have ht : q+1<2*N := by omega
  obtain ⟨i,u,hu,e1⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
  have u0 : u ≠ 0 := by rintro rfl; simp at e1
  obtain ⟨j,d,hd,e2⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=u) u0 257 (by decide)
  have eqn : q+1=2^i*257^j*d := by rw [e1,e2]; ring
  have dd : d ∣ q+1 := ⟨2^i*257^j,by rw [eqn]; ring⟩
  have exclusive (c : ℕ) (hcd : c ∣ d) : c≠2 ∧ c≠257 :=
    ⟨fun h => hu (by rw [e2];exact (h ▸ hcd).mul_left _),fun h => hd (h ▸ hcd)⟩
  have od : q%2=1 := pr.eq_two_or_odd.resolve_left n2
  have ip : 1 ≤ i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero,one_mul] at e1
    exact hu ⟨(q+1)/2,by omega⟩
  have jdvd : 257^j ∣ q+1 := ⟨2^i*d,by rw [eqn];ring⟩
  have jle : j<3 := by
    by_contra! h
    have cmp := (Nat.pow_le_pow_right (by decide : 0<257) h).trans (Nat.le_of_dvd (by omega) jdvd)
    norm_num at cmp
    omega
  have cand (c : ℕ) (hc : c.Prime) (cd : c ∣ d) : c ∈ opens X := by
    obtain ⟨h2,hz⟩:=exclusive c cd
    have dv:=cd.trans dd
    have sz:=two_mul_le hc h2 pr n2 dv
    exact open_of_div C st hq out (st.complete c (C.closure c hc h2 hz q hq dv) (by omega)) dv
  have dt:=dvd_of_primes (D:=(opens X).prod) (d:=d)
    (fun c hc cc => by
      obtain ⟨h2,hz⟩:=exclusive c ((Dvd.intro c rfl : c ∣ c*c).trans cc)
      exact C.square c hc h2 hz q hq (cc.trans dd))
    (fun c hc cd => List.dvd_prod (cand c hc cd))
  have wpos : 0<257^j*d := Nat.pos_of_ne_zero (e2 ▸ u0)
  have hw : 257^j*d ≤ N := by
    have sm:=Nat.mul_le_mul_right (257^j*d) (Nat.pow_le_pow_right (by decide : 0<2) ip)
    rw [Nat.mul_assoc] at eqn
    norm_num only [pow_one] at sm
    omega
  have mem:=mem_subProdsLe (N/257^j) (opens X) (fun c hc => (C.prime c (st.inside c (List.mem_filter.mp hc).1)).1)
    d dt ((Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [mul_comm] using hw))
  have hv : possible N j d=q := by
    dsimp only [possible]
    have eqn' : q+1=2^i*(257^j*d) := by rw [eqn];ring
    rw [pow_window wpos hw eqn' (by omega) ht]
    omega
  have entry:=List.all_eq_true.mp (List.all_eq_true.mp test j (List.mem_range.mpr jle)) d mem
  change (if _ then compositeWitness f (possible N j d) else true)=true at entry
  rw [hv,if_pos ⟨lo,edge,nz,out,fun h => st.outside q h hq⟩] at entry
  exact composite_excludes pr entry

end UnitaryLeaves.Search

/- A finite upper certificate with a variable prime cutoff. -/
namespace UnitaryLeaves
open Finset
theorem total_bound {P G F : Finset ℕ} (C : Kernel P) (N K : ℕ)
    (hN : 2 ≤ N) (hK : 2^K ≤ N+1) (good : (K:ℚ)+9 < 2*2^K)
    (all : ∀ q ∈ P, q ≤ N → q ∈ G)
    (free : ∀ q ∈ P, q ∉ G → ∀ c ∈ P, c ∈ G → c ∣ q+1 → c ∈ F)
    (test : (1+(1:ℚ)/2^256)^2 * (wt G *
      (((N:ℚ)+1)/(N-1))^F.card * ((2*2^K)/(2*2^K-((K:ℚ)+9)))) < 2) : False := by
  classical
  have t:=frontier P G F N K (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
    C.closure C.unique (fun q h out => by by_contra! lt; exact out (all q h lt.le))
    free hN hK good
  have wt0 : 0 ≤ wt G := prod_nonneg (fun q _ => by positivity)
  have ts : 0 ≤ wt (P.filter (fun p => p ∉ G)) := prod_nonneg (fun q _ => by positivity)
  have pr:=Finset.prod_filter_mul_prod_filter_not P (fun q => q ∈ G) (fun q => 1+1/(q:ℚ))
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at pr
  have subset : P.filter (fun p => p ∈ G) ⊆ G := fun q hq => (mem_filter.mp hq).2
  have bound:=mul_le_mul (wt_mono subset) t ts wt0
  change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) ≤ _ at bound
  rw [pr] at bound
  apply (not_le_of_gt test)
  apply C.lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc] using bound

end UnitaryLeaves

/- Soundness of a finite tree of certified interval and membership tests. -/
namespace UnitaryLeaves.Search
open Finset

def weight (X : List ℕ) : ℚ := (X.map (fun x : ℕ => 1+1/(x:ℚ))).prod
theorem weight_eq {X : List ℕ} (h : X.Nodup) : wt X.toFinset=weight X := by
  unfold wt weight
  rw [List.prod_toFinset _ h]

def upperTest (X : List ℕ) (N : ℕ) : Bool :=
  let k:=Nat.log2 (N+1)
  decide (2 ≤ N ∧ (k:ℚ)+9<2*2^k ∧
    (1+(1:ℚ)/2^256)^2 * (weight X * ((((N:ℚ)+1)/(N-1))^(opens X).length) *
      ((2*2^k)/(2*2^k-((k:ℚ)+9)))) < 2)

theorem upper_sound {P : Finset ℕ} (C : Kernel P) {X Y : List ℕ} {N : ℕ}
    (st : State P X Y N) (chk : upperTest X N=true) : False := by
  let k:=Nat.log2 (N+1)
  obtain ⟨hN,good,check⟩:=of_decide_eq_true chk
  have hk : 2^k ≤ N+1 := Nat.log2_self_le (by omega)
  have fr := frontier P X.toFinset (opens X).toFinset N k (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
    C.closure C.unique (fun q h out => by by_contra! e; exact out (List.mem_toFinset.mpr (st.complete q h e)))
    (fun q h out c hc cin cd => List.mem_toFinset.mpr (open_of_div C st h
      (fun ins => out (List.mem_toFinset.mpr ins)) (List.mem_toFinset.mp cin) cd))
    hN hk good
  have feq : P.filter (fun p => p ∈ X.toFinset) = X.toFinset := by
    ext q
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun hin => ⟨st.inside q hin,hin⟩⟩
  have eq := prod_filter_mul_prod_filter_not P (fun q => q ∈ X.toFinset) (fun q => 1+1/(q:ℚ))
  rw [feq] at eq
  change wt X.toFinset * _ = wt P at eq
  rw [weight_eq st.nodup] at eq
  have card : (opens X).toFinset.card=(opens X).length := List.toFinset_card_of_nodup (st.nodup.filter _)
  rw [card] at fr
  have wpos : 0 ≤ weight X := by rw [←weight_eq st.nodup]; exact prod_nonneg (fun _ _ => by positivity)
  have bound:=mul_le_mul_of_nonneg_left fr wpos
  rw [eq] at bound
  apply (not_le_of_gt check)
  apply C.lower.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc,k] using bound

inductive Tree where
  | stop
  | move (m : ℕ) (next : Tree)
  | split (m : ℕ) (yes no : Tree)
  | hole (i : ℕ)

def test (f : List ℕ) (holes : List (List ℕ × List ℕ × ℕ)) (X Y : List ℕ) (N : ℕ) : Tree → Bool
  | .stop => decide (2 ≤ weight X) || upperTest X N
  | .move m next => skip f X Y N m && test f holes X Y m next
  | .split m yes no => skip f X Y N m && decide (m ∉ X) &&
      test f holes (m::X) Y (m+1) yes && test f holes X (m::Y) (m+1) no
  | .hole i => holes[i]? == some (X,Y,N)

theorem sound {P : Finset ℕ} (C : Kernel P) (f : List ℕ) (holes : List (List ℕ × List ℕ × ℕ))
    (hholes : ∀ z ∈ holes, State P z.1 z.2.1 z.2.2 → False) (t : Tree) :
    ∀ (X Y : List ℕ) (N : ℕ), State P X Y N → test f holes X Y N t=true → False := by
  induction t with
  | stop =>
    intro X Y N st chk
    simp only [test,Bool.or_eq_true,decide_eq_true_eq] at chk
    rcases chk with high|low
    · apply incompatible (W:=X.toFinset) C (fun q h => st.inside q (List.mem_toFinset.mp h))
      rwa [weight_eq st.nodup]
    · exact upper_sound C st low
  | move m t ih =>
    intro X Y N st chk
    simp only [test,Bool.and_eq_true] at chk
    obtain ⟨sk,nt⟩:=chk
    exact ih X Y m (skip_sound C st sk) nt
  | split m yes no iy ino =>
    intro X Y N st chk
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at chk
    obtain ⟨⟨⟨sk,out⟩,cy⟩,cn⟩:=chk
    have next:=skip_sound C st sk
    by_cases hm : m ∈ P
    · apply iy (m::X) Y (m+1) _ cy
      refine ⟨fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ hm) (st.inside q),
        List.nodup_cons.mpr ⟨out,st.nodup⟩,st.outside,?_⟩
      intro q hq hlt
      by_cases eq : q=m
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons.mpr (Or.inr (next.complete q hq (by omega)))
    · apply ino X (m::Y) (m+1) _ cn
      refine ⟨st.inside,st.nodup,fun q h => (List.mem_cons.mp h).elim (fun e => e ▸ hm) (st.outside q),?_⟩
      intro q hq hlt
      exact next.complete q hq (by by_contra! e; exact hm ((show m=q by omega) ▸ hq))
  | hole i =>
    intro X Y N st chk
    change (holes[i]? == some (X,Y,N))=true at chk
    exact hholes (X,Y,N) (List.mem_of_getElem? (beq_iff_eq.mp chk)) st
end UnitaryLeaves.Search

/- Finite interval certificate with seeded prime support (3, 5) and missing (7,). -/
namespace UnitaryLeaves.Search.Force7
private def f : List ℕ := [3,5,11,13]
private def tree9 : Tree := (.split 127 (.move 255 .stop) (.move 255 .stop))
private def holes9 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check9 : test f holes9 [73,61,37,31,19,3,5] [7] 74 tree9=true := by decide +kernel
private theorem branch9 {P : Finset ℕ} (C : Kernel P) (st : State P [73,61,37,31,19,3,5] [7] 74) : False := by
  apply sound C f holes9 _ tree9 _ _ _ st check9
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree14 : Tree := (.split 127 (.move 255 .stop) .stop)
private def holes14 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check14 : test f holes14 [61,37,31,19,3,5] [73,7] 74 tree14=true := by decide +kernel
private theorem branch14 {P : Finset ℕ} (C : Kernel P) (st : State P [61,37,31,19,3,5] [73,7] 74) : False := by
  apply sound C f holes14 _ tree14 _ _ _ st check14
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree19 : Tree := (.split 127 (.move 255 .stop) .stop)
private def holes19 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check19 : test f holes19 [73,37,31,19,3,5] [61,7] 74 tree19=true := by decide +kernel
private theorem branch19 {P : Finset ℕ} (C : Kernel P) (st : State P [73,37,31,19,3,5] [61,7] 74) : False := by
  apply sound C f holes19 _ tree19 _ _ _ st check19
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree23 : Tree := (.split 127 (.move 255 .stop) .stop)
private def holes23 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check23 : test f holes23 [37,31,19,3,5] [73,61,7] 74 tree23=true := by decide +kernel
private theorem branch23 {P : Finset ℕ} (C : Kernel P) (st : State P [37,31,19,3,5] [73,61,7] 74) : False := by
  apply sound C f holes23 _ tree23 _ _ _ st check23
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree28 : Tree := (.move 123 (.split 127 .stop .stop))
private def holes28 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check28 : test f holes28 [61,31,19,3,5] [37,7] 62 tree28=true := by decide +kernel
private theorem branch28 {P : Finset ℕ} (C : Kernel P) (st : State P [61,31,19,3,5] [37,7] 62) : False := by
  apply sound C f holes28 _ tree28 _ _ _ st check28
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree32 : Tree := (.move 123 (.split 127 .stop .stop))
private def holes32 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check32 : test f holes32 [31,19,3,5] [61,37,7] 62 tree32=true := by decide +kernel
private theorem branch32 {P : Finset ℕ} (C : Kernel P) (st : State P [31,19,3,5] [61,37,7] 62) : False := by
  apply sound C f holes32 _ tree32 _ _ _ st check32
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree37 : Tree := (.split 73 (.split 127 .stop .stop) (.split 127 .stop .stop))
private def holes37 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check37 : test f holes37 [37,19,3,5] [31,7] 38 tree37=true := by decide +kernel
private theorem branch37 {P : Finset ℕ} (C : Kernel P) (st : State P [37,19,3,5] [31,7] 38) : False := by
  apply sound C f holes37 _ tree37 _ _ _ st check37
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree44 : Tree := (.move 75 .stop)
private def holes44 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check44 : test f holes44 [19,3,5] [37,31,7] 38 tree44=true := by decide +kernel
private theorem branch44 {P : Finset ℕ} (C : Kernel P) (st : State P [19,3,5] [37,31,7] 38) : False := by
  apply sound C f holes44 _ tree44 _ _ _ st check44
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree48 : Tree := (.split 79 (.split 127 .stop .stop) .stop)
private def holes48 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check48 : test f holes48 [61,31,3,5] [19,7] 62 tree48=true := by decide +kernel
private theorem branch48 {P : Finset ℕ} (C : Kernel P) (st : State P [61,31,3,5] [19,7] 62) : False := by
  apply sound C f holes48 _ tree48 _ _ _ st check48
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree53 : Tree := (.split 79 .stop .stop)
private def holes53 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check53 : test f holes53 [31,3,5] [61,19,7] 62 tree53=true := by decide +kernel
private theorem branch53 {P : Finset ℕ} (C : Kernel P) (st : State P [31,3,5] [61,19,7] 62) : False := by
  apply sound C f holes53 _ tree53 _ _ _ st check53
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree56 : Tree := (.move 63 .stop)
private def holes56 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check56 : test f holes56 [3,5] [31,19,7] 32 tree56=true := by decide +kernel
private theorem branch56 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5] [31,19,7] 32) : False := by
  apply sound C f holes56 _ tree56 _ _ _ st check56
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1 : Tree := (.move 5 (.move 9 (.move 17 (.split 19 (.split 31 (.split 37 (.split 61 (.split 73 (.hole 0) (.hole 1)) (.split 73 (.hole 2) (.hole 3))) (.split 61 (.hole 4) (.hole 5))) (.split 37 (.hole 6) (.hole 7))) (.split 31 (.split 61 (.hole 8) (.hole 9)) (.hole 10))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([73,61,37,31,19,3,5],[7],74),([61,37,31,19,3,5],[73,7],74),([73,37,31,19,3,5],[61,7],74),([37,31,19,3,5],[73,61,7],74),([61,31,19,3,5],[37,7],62),([31,19,3,5],[61,37,7],62),([37,19,3,5],[31,7],38),([19,3,5],[37,31,7],38),([61,31,3,5],[19,7],62),([31,3,5],[61,19,7],62),([3,5],[31,19,7],32)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [3,5] [7] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5] [7] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch9 C
  · exact branch14 C
  · exact branch19 C
  · exact branch23 C
  · exact branch28 C
  · exact branch32 C
  · exact branch37 C
  · exact branch44 C
  · exact branch48 C
  · exact branch53 C
  · exact branch56 C
end UnitaryLeaves.Search.Force7

/- Finite interval certificate with seeded prime support (3, 5, 7) and missing (19,). -/
namespace UnitaryLeaves.Search.Force19
private def f : List ℕ := [3,5,7,11,13,17,23,29,31,41,47,53,61,79,181]
private def tree24 : Tree := (.split 16381 (.split 16447 (.move 32895 (.move 65789 (.split 131071 (.move 262143 .stop) (.move 262143 .stop)))) (.move 32895 (.move 65789 (.split 131071 .stop .stop)))) (.split 16447 (.move 32895 (.move 65789 (.split 131071 (.split 262111 .stop .stop) .stop))) (.move 32895 (.move 65789 (.split 131071 .stop .stop)))))
private def holes24 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check24 : test f holes24 [8221,8191,4111,1663,631,79,13,3,5,7] [157,127,103,31,19] 8222 tree24=true := by decide +kernel
private theorem branch24 {P : Finset ℕ} (C : Kernel P) (st : State P [8221,8191,4111,1663,631,79,13,3,5,7] [157,127,103,31,19] 8222) : False := by
  apply sound C f holes24 _ tree24 _ _ _ st check24
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree58 : Tree := (.move 65775 (.split 131071 .stop .stop))
private def holes58 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check58 : test f holes58 [16447,16381,8191,4111,1663,631,79,13,3,5,7] [32887,8221,157,127,103,31,19] 32888 tree58=true := by decide +kernel
private theorem branch58 {P : Finset ℕ} (C : Kernel P) (st : State P [16447,16381,8191,4111,1663,631,79,13,3,5,7] [32887,8221,157,127,103,31,19] 32888) : False := by
  apply sound C f holes58 _ tree58 _ _ _ st check58
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree63 : Tree := (.move 65775 (.split 131071 .stop .stop))
private def holes63 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check63 : test f holes63 [32887,16381,8191,4111,1663,631,79,13,3,5,7] [16447,8221,157,127,103,31,19] 32888 tree63=true := by decide +kernel
private theorem branch63 {P : Finset ℕ} (C : Kernel P) (st : State P [32887,16381,8191,4111,1663,631,79,13,3,5,7] [16447,8221,157,127,103,31,19] 32888) : False := by
  apply sound C f holes63 _ tree63 _ _ _ st check63
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree75 : Tree := (.move 65775 (.split 131071 .stop .stop))
private def holes75 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check75 : test f holes75 [16447,8191,4111,1663,631,79,13,3,5,7] [32887,16381,8221,157,127,103,31,19] 32888 tree75=true := by decide +kernel
private theorem branch75 {P : Finset ℕ} (C : Kernel P) (st : State P [16447,8191,4111,1663,631,79,13,3,5,7] [32887,16381,8221,157,127,103,31,19] 32888) : False := by
  apply sound C f holes75 _ tree75 _ _ _ st check75
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree51 : Tree := (.split 16381 (.split 16447 (.split 32887 (.move 65775 (.split 131071 .stop .stop)) (.hole 0)) (.split 32887 (.hole 1) (.move 65775 .stop))) (.split 16447 (.split 32887 (.move 65775 (.split 131071 .stop .stop)) (.hole 2)) (.split 32887 (.move 65775 .stop) (.move 65775 .stop))))
private def holes51 : List (List ℕ × List ℕ × ℕ) := [([16447,16381,8191,4111,1663,631,79,13,3,5,7],[32887,8221,157,127,103,31,19],32888),([32887,16381,8191,4111,1663,631,79,13,3,5,7],[16447,8221,157,127,103,31,19],32888),([16447,8191,4111,1663,631,79,13,3,5,7],[32887,16381,8221,157,127,103,31,19],32888)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check51 : test f holes51 [8191,4111,1663,631,79,13,3,5,7] [8221,157,127,103,31,19] 8222 tree51=true := by decide +kernel
private theorem branch51 {P : Finset ℕ} (C : Kernel P) (st : State P [8191,4111,1663,631,79,13,3,5,7] [8221,157,127,103,31,19] 8222) : False := by
  apply sound C f holes51 _ tree51 _ _ _ st check51
  intro z hz
  simp only [holes51,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact branch58 C
  · exact branch63 C
  · exact branch75 C
private def tree84 : Tree := (.split 8221 (.move 16443 (.split 16447 (.move 32895 (.move 65789 .stop)) (.move 32895 (.move 65789 .stop)))) (.move 16443 (.split 16447 (.split 32887 (.move 65775 .stop) (.move 65775 .stop)) (.split 32887 (.move 65775 .stop) (.move 65775 .stop)))))
private def holes84 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check84 : test f holes84 [4111,1663,631,79,13,3,5,7] [8191,157,127,103,31,19] 8192 tree84=true := by decide +kernel
private theorem branch84 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,1663,631,79,13,3,5,7] [8191,157,127,103,31,19] 8192) : False := by
  apply sound C f holes84 _ tree84 _ _ _ st check84
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree105 : Tree := (.split 8191 (.split 16381 (.split 16447 (.move 32895 (.move 65789 .stop)) (.move 32895 .stop)) (.split 16447 (.move 32895 (.move 65789 .stop)) (.move 32895 .stop))) (.move 16383 (.split 16447 (.move 32895 .stop) (.move 32895 .stop))))
private def holes105 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check105 : test f holes105 [1663,631,79,13,3,5,7] [4111,157,127,103,31,19] 4112 tree105=true := by decide +kernel
private theorem branch105 {P : Finset ℕ} (C : Kernel P) (st : State P [1663,631,79,13,3,5,7] [4111,157,127,103,31,19] 4112) : False := by
  apply sound C f holes105 _ tree105 _ _ _ st check105
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree133 : Tree := (.move 32895 .stop)
private def holes133 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check133 : test f holes133 [16381,8221,8191,4111,631,79,13,3,5,7] [16447,1663,157,127,103,31,19] 16448 tree133=true := by decide +kernel
private theorem branch133 {P : Finset ℕ} (C : Kernel P) (st : State P [16381,8221,8191,4111,631,79,13,3,5,7] [16447,1663,157,127,103,31,19] 16448) : False := by
  apply sound C f holes133 _ tree133 _ _ _ st check133
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree138 : Tree := (.move 32895 .stop)
private def holes138 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check138 : test f holes138 [8221,8191,4111,631,79,13,3,5,7] [16447,16381,1663,157,127,103,31,19] 16448 tree138=true := by decide +kernel
private theorem branch138 {P : Finset ℕ} (C : Kernel P) (st : State P [8221,8191,4111,631,79,13,3,5,7] [16447,16381,1663,157,127,103,31,19] 16448) : False := by
  apply sound C f holes138 _ tree138 _ _ _ st check138
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree142 : Tree := (.split 32887 .stop .stop)
private def holes142 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check142 : test f holes142 [16447,16381,8191,4111,631,79,13,3,5,7] [8221,1663,157,127,103,31,19] 16448 tree142=true := by decide +kernel
private theorem branch142 {P : Finset ℕ} (C : Kernel P) (st : State P [16447,16381,8191,4111,631,79,13,3,5,7] [8221,1663,157,127,103,31,19] 16448) : False := by
  apply sound C f holes142 _ tree142 _ _ _ st check142
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree149 : Tree := (.split 32887 .stop .stop)
private def holes149 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check149 : test f holes149 [16447,8191,4111,631,79,13,3,5,7] [16381,8221,1663,157,127,103,31,19] 16448 tree149=true := by decide +kernel
private theorem branch149 {P : Finset ℕ} (C : Kernel P) (st : State P [16447,8191,4111,631,79,13,3,5,7] [16381,8221,1663,157,127,103,31,19] 16448) : False := by
  apply sound C f holes149 _ tree149 _ _ _ st check149
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree152 : Tree := (.split 32887 .stop .stop)
private def holes152 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check152 : test f holes152 [8191,4111,631,79,13,3,5,7] [16447,16381,8221,1663,157,127,103,31,19] 16448 tree152=true := by decide +kernel
private theorem branch152 {P : Finset ℕ} (C : Kernel P) (st : State P [8191,4111,631,79,13,3,5,7] [16447,16381,8221,1663,157,127,103,31,19] 16448) : False := by
  apply sound C f holes152 _ tree152 _ _ _ st check152
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree157 : Tree := (.split 16447 (.move 32895 .stop) (.move 32895 .stop))
private def holes157 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check157 : test f holes157 [8221,4111,631,79,13,3,5,7] [8191,1663,157,127,103,31,19] 16443 tree157=true := by decide +kernel
private theorem branch157 {P : Finset ℕ} (C : Kernel P) (st : State P [8221,4111,631,79,13,3,5,7] [8191,1663,157,127,103,31,19] 16443) : False := by
  apply sound C f holes157 _ tree157 _ _ _ st check157
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree127 : Tree := (.split 8191 (.split 8221 (.split 16381 (.split 16447 (.move 32895 .stop) (.hole 0)) (.split 16447 (.move 32895 .stop) (.hole 1))) (.split 16381 (.split 16447 (.hole 2) (.split 32887 .stop .stop)) (.split 16447 (.hole 3) (.hole 4)))) (.split 8221 (.move 16443 (.hole 5)) (.move 16443 .stop)))
private def holes127 : List (List ℕ × List ℕ × ℕ) := [([16381,8221,8191,4111,631,79,13,3,5,7],[16447,1663,157,127,103,31,19],16448),([8221,8191,4111,631,79,13,3,5,7],[16447,16381,1663,157,127,103,31,19],16448),([16447,16381,8191,4111,631,79,13,3,5,7],[8221,1663,157,127,103,31,19],16448),([16447,8191,4111,631,79,13,3,5,7],[16381,8221,1663,157,127,103,31,19],16448),([8191,4111,631,79,13,3,5,7],[16447,16381,8221,1663,157,127,103,31,19],16448),([8221,4111,631,79,13,3,5,7],[8191,1663,157,127,103,31,19],16443)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check127 : test f holes127 [4111,631,79,13,3,5,7] [1663,157,127,103,31,19] 4112 tree127=true := by decide +kernel
private theorem branch127 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,631,79,13,3,5,7] [1663,157,127,103,31,19] 4112) : False := by
  apply sound C f holes127 _ tree127 _ _ _ st check127
  intro z hz
  simp only [holes127,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch133 C
  · exact branch138 C
  · exact branch142 C
  · exact branch149 C
  · exact branch152 C
  · exact branch157 C
private def tree164 : Tree := (.split 8191 (.split 16381 (.split 16447 (.move 32895 .stop) .stop) (.split 16447 (.move 32895 .stop) .stop)) (.move 16383 .stop))
private def holes164 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check164 : test f holes164 [631,79,13,3,5,7] [4111,1663,157,127,103,31,19] 4112 tree164=true := by decide +kernel
private theorem branch164 {P : Finset ℕ} (C : Kernel P) (st : State P [631,79,13,3,5,7] [4111,1663,157,127,103,31,19] 4112) : False := by
  apply sound C f holes164 _ tree164 _ _ _ st check164
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree178 : Tree := (.move 3327 (.split 4111 (.split 8191 (.split 8221 (.split 10111 (.split 16381 (.split 16447 .stop .stop) (.split 16447 .stop .stop)) (.split 16381 (.split 16447 .stop .stop) .stop)) (.split 10111 (.split 16381 (.split 16447 .stop .stop) .stop) (.split 16381 .stop .stop))) .stop) (.split 8191 .stop .stop)))
private def holes178 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check178 : test f holes178 [1663,79,13,3,5,7] [631,157,127,103,31,19] 1664 tree178=true := by decide +kernel
private theorem branch178 {P : Finset ℕ} (C : Kernel P) (st : State P [1663,79,13,3,5,7] [631,157,127,103,31,19] 1664) : False := by
  apply sound C f holes178 _ tree178 _ _ _ st check178
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree208 : Tree := (.split 2053 (.move 4107 (.split 4111 (.split 8191 (.split 8221 (.split 16381 .stop .stop) (.split 16381 .stop .stop)) .stop) (.split 8191 .stop .stop))) (.move 4107 (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop))))
private def holes208 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check208 : test f holes208 [79,13,3,5,7] [1663,631,157,127,103,31,19] 1664 tree208=true := by decide +kernel
private theorem branch208 {P : Finset ℕ} (C : Kernel P) (st : State P [79,13,3,5,7] [1663,631,157,127,103,31,19] 1664) : False := by
  apply sound C f holes208 _ tree208 _ _ _ st check208
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree11 : Tree := (.split 127 .stop (.split 157 .stop (.move 315 (.move 629 (.split 631 (.move 1263 (.split 1663 (.move 3327 (.split 4111 (.split 8191 (.split 8221 (.hole 0) (.hole 1)) (.hole 2)) (.hole 3))) (.move 3327 (.split 4111 (.hole 4) (.hole 5))))) (.move 1263 (.split 1663 (.hole 6) (.hole 7))))))))
private def holes11 : List (List ℕ × List ℕ × ℕ) := [([8221,8191,4111,1663,631,79,13,3,5,7],[157,127,103,31,19],8222),([8191,4111,1663,631,79,13,3,5,7],[8221,157,127,103,31,19],8222),([4111,1663,631,79,13,3,5,7],[8191,157,127,103,31,19],8192),([1663,631,79,13,3,5,7],[4111,157,127,103,31,19],4112),([4111,631,79,13,3,5,7],[1663,157,127,103,31,19],4112),([631,79,13,3,5,7],[4111,1663,157,127,103,31,19],4112),([1663,79,13,3,5,7],[631,157,127,103,31,19],1664),([79,13,3,5,7],[1663,631,157,127,103,31,19],1664)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check11 : test f holes11 [79,13,3,5,7] [103,31,19] 104 tree11=true := by decide +kernel
private theorem branch11 {P : Finset ℕ} (C : Kernel P) (st : State P [79,13,3,5,7] [103,31,19] 104) : False := by
  apply sound C f holes11 _ tree11 _ _ _ st check11
  intro z hz
  simp only [holes11,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch24 C
  · exact branch51 C
  · exact branch84 C
  · exact branch105 C
  · exact branch127 C
  · exact branch164 C
  · exact branch178 C
  · exact branch208 C
private def tree239 : Tree := (.split 4111 (.split 5113 (.split 8191 .stop .stop) (.split 8191 .stop .stop)) (.split 5113 (.split 8191 .stop .stop) .stop))
private def holes239 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check239 : test f holes239 [2557,1279,823,103,13,3,5,7] [127,79,31,19] 2558 tree239=true := by decide +kernel
private theorem branch239 {P : Finset ℕ} (C : Kernel P) (st : State P [2557,1279,823,103,13,3,5,7] [127,79,31,19] 2558) : False := by
  apply sound C f holes239 _ tree239 _ _ _ st check239
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree252 : Tree := (.split 4111 (.split 8191 .stop .stop) .stop)
private def holes252 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check252 : test f holes252 [1279,823,103,13,3,5,7] [2557,127,79,31,19] 2558 tree252=true := by decide +kernel
private theorem branch252 {P : Finset ℕ} (C : Kernel P) (st : State P [1279,823,103,13,3,5,7] [2557,127,79,31,19] 2558) : False := by
  apply sound C f holes252 _ tree252 _ _ _ st check252
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree257 : Tree := (.move 2559 (.split 4111 .stop .stop))
private def holes257 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check257 : test f holes257 [823,103,13,3,5,7] [1279,127,79,31,19] 1280 tree257=true := by decide +kernel
private theorem branch257 {P : Finset ℕ} (C : Kernel P) (st : State P [823,103,13,3,5,7] [1279,127,79,31,19] 1280) : False := by
  apply sound C f holes257 _ tree257 _ _ _ st check257
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree261 : Tree := (.split 1279 (.split 2557 (.split 4111 .stop .stop) (.split 4111 .stop .stop)) (.move 2559 (.split 4111 .stop .stop)))
private def holes261 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check261 : test f holes261 [103,13,3,5,7] [823,127,79,31,19] 824 tree261=true := by decide +kernel
private theorem branch261 {P : Finset ℕ} (C : Kernel P) (st : State P [103,13,3,5,7] [823,127,79,31,19] 824) : False := by
  apply sound C f holes261 _ tree261 _ _ _ st check261
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree278 : Tree := (.move 2079 (.split 4111 .stop .stop))
private def holes278 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check278 : test f holes278 [1039,127,13,3,5,7] [103,79,31,19] 1040 tree278=true := by decide +kernel
private theorem branch278 {P : Finset ℕ} (C : Kernel P) (st : State P [1039,127,13,3,5,7] [103,79,31,19] 1040) : False := by
  apply sound C f holes278 _ tree278 _ _ _ st check278
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree284 : Tree := (.split 2557 (.split 4111 .stop .stop) (.split 4111 .stop .stop))
private def holes284 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check284 : test f holes284 [1663,1279,127,13,3,5,7] [1039,103,79,31,19] 1664 tree284=true := by decide +kernel
private theorem branch284 {P : Finset ℕ} (C : Kernel P) (st : State P [1663,1279,127,13,3,5,7] [1039,103,79,31,19] 1664) : False := by
  apply sound C f holes284 _ tree284 _ _ _ st check284
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree291 : Tree := (.split 2557 (.split 3301 .stop (.split 4111 .stop .stop)) (.split 3301 .stop .stop))
private def holes291 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check291 : test f holes291 [1279,127,13,3,5,7] [1663,1039,103,79,31,19] 1664 tree291=true := by decide +kernel
private theorem branch291 {P : Finset ℕ} (C : Kernel P) (st : State P [1279,127,13,3,5,7] [1663,1039,103,79,31,19] 1664) : False := by
  apply sound C f holes291 _ tree291 _ _ _ st check291
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree300 : Tree := (.split 1663 (.split 2539 .stop (.split 4111 .stop .stop)) (.split 2539 .stop .stop))
private def holes300 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check300 : test f holes300 [127,13,3,5,7] [1279,1039,103,79,31,19] 1280 tree300=true := by decide +kernel
private theorem branch300 {P : Finset ℕ} (C : Kernel P) (st : State P [127,13,3,5,7] [1279,1039,103,79,31,19] 1280) : False := by
  apply sound C f holes300 _ tree300 _ _ _ st check300
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree309 : Tree := (.move 255 (.move 509 (.move 1017 (.split 1039 .stop .stop))))
private def holes309 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check309 : test f holes309 [13,3,5,7] [127,103,79,31,19] 128 tree309=true := by decide +kernel
private theorem branch309 {P : Finset ℕ} (C : Kernel P) (st : State P [13,3,5,7] [127,103,79,31,19] 128) : False := by
  apply sound C f holes309 _ tree309 _ _ _ st check309
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree231 : Tree := (.split 103 (.split 127 .stop (.move 255 (.move 509 (.split 823 (.split 1279 (.split 2557 (.hole 0) (.hole 1)) (.hole 2)) (.hole 3))))) (.split 127 (.move 255 (.move 509 (.move 1017 (.split 1039 (.hole 4) (.split 1279 (.split 1663 (.hole 5) (.hole 6)) (.hole 7)))))) (.hole 8)))
private def holes231 : List (List ℕ × List ℕ × ℕ) := [([2557,1279,823,103,13,3,5,7],[127,79,31,19],2558),([1279,823,103,13,3,5,7],[2557,127,79,31,19],2558),([823,103,13,3,5,7],[1279,127,79,31,19],1280),([103,13,3,5,7],[823,127,79,31,19],824),([1039,127,13,3,5,7],[103,79,31,19],1040),([1663,1279,127,13,3,5,7],[1039,103,79,31,19],1664),([1279,127,13,3,5,7],[1663,1039,103,79,31,19],1664),([127,13,3,5,7],[1279,1039,103,79,31,19],1280),([13,3,5,7],[127,103,79,31,19],128)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check231 : test f holes231 [13,3,5,7] [79,31,19] 80 tree231=true := by decide +kernel
private theorem branch231 {P : Finset ℕ} (C : Kernel P) (st : State P [13,3,5,7] [79,31,19] 80) : False := by
  apply sound C f holes231 _ tree231 _ _ _ st check231
  intro z hz
  simp only [holes231,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch239 C
  · exact branch252 C
  · exact branch257 C
  · exact branch261 C
  · exact branch278 C
  · exact branch284 C
  · exact branch291 C
  · exact branch300 C
  · exact branch309 C
private def tree326 : Tree := (.split 2503 (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop)) (.split 4111 (.split 8191 .stop .stop) .stop))
private def holes326 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check326 : test f holes326 [1783,487,313,223,157,127,79,61,31,3,5,7] [13,19] 1784 tree326=true := by decide +kernel
private theorem branch326 {P : Finset ℕ} (C : Kernel P) (st : State P [1783,487,313,223,157,127,79,61,31,3,5,7] [13,19] 1784) : False := by
  apply sound C f holes326 _ tree326 _ _ _ st check326
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree339 : Tree := (.split 2503 (.split 4111 (.split 8191 .stop .stop) .stop) (.split 4111 (.split 8191 .stop .stop) .stop))
private def holes339 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check339 : test f holes339 [487,313,223,157,127,79,61,31,3,5,7] [1783,13,19] 1784 tree339=true := by decide +kernel
private theorem branch339 {P : Finset ℕ} (C : Kernel P) (st : State P [487,313,223,157,127,79,61,31,3,5,7] [1783,13,19] 1784) : False := by
  apply sound C f holes339 _ tree339 _ _ _ st check339
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree352 : Tree := (.split 1951 (.split 2503 (.split 4111 .stop .stop) (.split 4111 .stop .stop)) (.split 2503 (.split 4111 .stop .stop) (.split 4111 .stop .stop)))
private def holes352 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check352 : test f holes352 [1783,313,223,157,127,79,61,31,3,5,7] [487,13,19] 1784 tree352=true := by decide +kernel
private theorem branch352 {P : Finset ℕ} (C : Kernel P) (st : State P [1783,313,223,157,127,79,61,31,3,5,7] [487,13,19] 1784) : False := by
  apply sound C f holes352 _ tree352 _ _ _ st check352
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree367 : Tree := (.split 1951 (.split 2503 (.split 4111 .stop .stop) (.split 4111 .stop .stop)) (.split 2503 (.split 4111 .stop .stop) (.split 4111 .stop .stop)))
private def holes367 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check367 : test f holes367 [313,223,157,127,79,61,31,3,5,7] [1783,487,13,19] 1784 tree367=true := by decide +kernel
private theorem branch367 {P : Finset ℕ} (C : Kernel P) (st : State P [313,223,157,127,79,61,31,3,5,7] [1783,487,13,19] 1784) : False := by
  apply sound C f holes367 _ tree367 _ _ _ st check367
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree383 : Tree := (.move 975 (.split 1783 (.move 3567 .stop) (.move 3567 .stop)))
private def holes383 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check383 : test f holes383 [487,223,157,127,79,61,31,3,5,7] [313,13,19] 488 tree383=true := by decide +kernel
private theorem branch383 {P : Finset ℕ} (C : Kernel P) (st : State P [487,223,157,127,79,61,31,3,5,7] [313,13,19] 488) : False := by
  apply sound C f holes383 _ tree383 _ _ _ st check383
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree389 : Tree := (.move 975 (.split 1783 (.split 1951 (.move 3903 .stop) (.move 3903 .stop)) (.split 1951 (.move 3903 .stop) (.move 3903 .stop))))
private def holes389 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check389 : test f holes389 [223,157,127,79,61,31,3,5,7] [487,313,13,19] 488 tree389=true := by decide +kernel
private theorem branch389 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,127,79,61,31,3,5,7] [487,313,13,19] 488) : False := by
  apply sound C f holes389 _ tree389 _ _ _ st check389
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree403 : Tree := (.move 975 (.split 1777 (.split 2503 .stop .stop) (.split 2503 .stop .stop)))
private def holes403 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check403 : test f holes403 [487,313,157,127,79,61,31,3,5,7] [223,13,19] 488 tree403=true := by decide +kernel
private theorem branch403 {P : Finset ℕ} (C : Kernel P) (st : State P [487,313,157,127,79,61,31,3,5,7] [223,13,19] 488) : False := by
  apply sound C f holes403 _ tree403 _ _ _ st check403
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree412 : Tree := (.move 1707 (.split 2503 .stop .stop))
private def holes412 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check412 : test f holes412 [853,313,157,127,79,61,31,3,5,7] [487,223,13,19] 854 tree412=true := by decide +kernel
private theorem branch412 {P : Finset ℕ} (C : Kernel P) (st : State P [853,313,157,127,79,61,31,3,5,7] [487,223,13,19] 854) : False := by
  apply sound C f holes412 _ tree412 _ _ _ st check412
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree416 : Tree := (.move 1707 (.split 1777 (.split 1951 (.split 2503 .stop .stop) (.split 2503 .stop .stop)) (.split 1951 (.split 2503 .stop .stop) (.split 2503 .stop .stop))))
private def holes416 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check416 : test f holes416 [313,157,127,79,61,31,3,5,7] [853,487,223,13,19] 854 tree416=true := by decide +kernel
private theorem branch416 {P : Finset ℕ} (C : Kernel P) (st : State P [313,157,127,79,61,31,3,5,7] [853,487,223,13,19] 854) : False := by
  apply sound C f holes416 _ tree416 _ _ _ st check416
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree432 : Tree := (.split 487 (.move 975 (.split 1777 (.move 3555 .stop) (.move 3555 .stop))) (.split 853 (.move 1707 .stop) (.move 1707 .stop)))
private def holes432 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check432 : test f holes432 [157,127,79,61,31,3,5,7] [313,223,13,19] 314 tree432=true := by decide +kernel
private theorem branch432 {P : Finset ℕ} (C : Kernel P) (st : State P [157,127,79,61,31,3,5,7] [313,223,13,19] 314) : False := by
  apply sound C f holes432 _ tree432 _ _ _ st check432
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree321 : Tree := (.split 223 (.split 313 (.split 487 (.move 975 (.split 1783 (.hole 0) (.hole 1))) (.move 975 (.split 1783 (.hole 2) (.hole 3)))) (.split 487 (.hole 4) (.hole 5))) (.split 313 (.split 487 (.hole 6) (.split 853 (.hole 7) (.hole 8))) (.hole 9)))
private def holes321 : List (List ℕ × List ℕ × ℕ) := [([1783,487,313,223,157,127,79,61,31,3,5,7],[13,19],1784),([487,313,223,157,127,79,61,31,3,5,7],[1783,13,19],1784),([1783,313,223,157,127,79,61,31,3,5,7],[487,13,19],1784),([313,223,157,127,79,61,31,3,5,7],[1783,487,13,19],1784),([487,223,157,127,79,61,31,3,5,7],[313,13,19],488),([223,157,127,79,61,31,3,5,7],[487,313,13,19],488),([487,313,157,127,79,61,31,3,5,7],[223,13,19],488),([853,313,157,127,79,61,31,3,5,7],[487,223,13,19],854),([313,157,127,79,61,31,3,5,7],[853,487,223,13,19],854),([157,127,79,61,31,3,5,7],[313,223,13,19],314)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check321 : test f holes321 [157,127,79,61,31,3,5,7] [13,19] 158 tree321=true := by decide +kernel
private theorem branch321 {P : Finset ℕ} (C : Kernel P) (st : State P [157,127,79,61,31,3,5,7] [13,19] 158) : False := by
  apply sound C f holes321 _ tree321 _ _ _ st check321
  intro z hz
  simp only [holes321,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch326 C
  · exact branch339 C
  · exact branch352 C
  · exact branch367 C
  · exact branch383 C
  · exact branch389 C
  · exact branch403 C
  · exact branch412 C
  · exact branch416 C
  · exact branch432 C
private def tree449 : Tree := (.split 1783 (.move 3567 .stop) (.move 3567 .stop))
private def holes449 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check449 : test f holes449 [631,487,223,127,79,61,31,3,5,7] [157,13,19] 1263 tree449=true := by decide +kernel
private theorem branch449 {P : Finset ℕ} (C : Kernel P) (st : State P [631,487,223,127,79,61,31,3,5,7] [157,13,19] 1263) : False := by
  apply sound C f holes449 _ tree449 _ _ _ st check449
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree454 : Tree := (.move 1263 (.split 1783 .stop .stop))
private def holes454 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check454 : test f holes454 [487,223,127,79,61,31,3,5,7] [631,157,13,19] 632 tree454=true := by decide +kernel
private theorem branch454 {P : Finset ℕ} (C : Kernel P) (st : State P [487,223,127,79,61,31,3,5,7] [631,157,13,19] 632) : False := by
  apply sound C f holes454 _ tree454 _ _ _ st check454
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree459 : Tree := (.move 1263 (.split 1783 .stop .stop))
private def holes459 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check459 : test f holes459 [631,223,127,79,61,31,3,5,7] [487,157,13,19] 632 tree459=true := by decide +kernel
private theorem branch459 {P : Finset ℕ} (C : Kernel P) (st : State P [631,223,127,79,61,31,3,5,7] [487,157,13,19] 632) : False := by
  apply sound C f holes459 _ tree459 _ _ _ st check459
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree463 : Tree := (.move 1263 .stop)
private def holes463 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check463 : test f holes463 [223,127,79,61,31,3,5,7] [631,487,157,13,19] 632 tree463=true := by decide +kernel
private theorem branch463 {P : Finset ℕ} (C : Kernel P) (st : State P [223,127,79,61,31,3,5,7] [631,487,157,13,19] 632) : False := by
  apply sound C f holes463 _ tree463 _ _ _ st check463
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree470 : Tree := (.move 1263 .stop)
private def holes470 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check470 : test f holes470 [487,127,79,61,31,3,5,7] [631,223,157,13,19] 632 tree470=true := by decide +kernel
private theorem branch470 {P : Finset ℕ} (C : Kernel P) (st : State P [487,127,79,61,31,3,5,7] [631,223,157,13,19] 632) : False := by
  apply sound C f holes470 _ tree470 _ _ _ st check470
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree476 : Tree := (.move 1707 .stop)
private def holes476 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check476 : test f holes476 [631,127,79,61,31,3,5,7] [853,487,223,157,13,19] 854 tree476=true := by decide +kernel
private theorem branch476 {P : Finset ℕ} (C : Kernel P) (st : State P [631,127,79,61,31,3,5,7] [853,487,223,157,13,19] 854) : False := by
  apply sound C f holes476 _ tree476 _ _ _ st check476
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree478 : Tree := (.split 853 (.move 1707 .stop) (.move 1707 .stop))
private def holes478 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check478 : test f holes478 [127,79,61,31,3,5,7] [631,487,223,157,13,19] 632 tree478=true := by decide +kernel
private theorem branch478 {P : Finset ℕ} (C : Kernel P) (st : State P [127,79,61,31,3,5,7] [631,487,223,157,13,19] 632) : False := by
  apply sound C f holes478 _ tree478 _ _ _ st check478
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree444 : Tree := (.split 223 (.move 447 (.split 487 (.split 631 (.move 1263 (.hole 0)) (.hole 1)) (.split 631 (.hole 2) (.hole 3)))) (.move 447 (.split 487 (.split 631 (.move 1263 .stop) (.hole 4)) (.split 631 (.split 853 (.move 1707 .stop) (.hole 5)) (.hole 6)))))
private def holes444 : List (List ℕ × List ℕ × ℕ) := [([631,487,223,127,79,61,31,3,5,7],[157,13,19],1263),([487,223,127,79,61,31,3,5,7],[631,157,13,19],632),([631,223,127,79,61,31,3,5,7],[487,157,13,19],632),([223,127,79,61,31,3,5,7],[631,487,157,13,19],632),([487,127,79,61,31,3,5,7],[631,223,157,13,19],632),([631,127,79,61,31,3,5,7],[853,487,223,157,13,19],854),([127,79,61,31,3,5,7],[631,487,223,157,13,19],632)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check444 : test f holes444 [127,79,61,31,3,5,7] [157,13,19] 158 tree444=true := by decide +kernel
private theorem branch444 {P : Finset ℕ} (C : Kernel P) (st : State P [127,79,61,31,3,5,7] [157,13,19] 158) : False := by
  apply sound C f holes444 _ tree444 _ _ _ st check444
  intro z hz
  simp only [holes444,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch449 C
  · exact branch454 C
  · exact branch459 C
  · exact branch463 C
  · exact branch470 C
  · exact branch476 C
  · exact branch478 C
private def tree487 : Tree := (.move 975 (.split 1783 (.split 2503 .stop .stop) .stop))
private def holes487 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check487 : test f holes487 [487,313,223,157,79,61,31,3,5,7] [127,13,19] 488 tree487=true := by decide +kernel
private theorem branch487 {P : Finset ℕ} (C : Kernel P) (st : State P [487,313,223,157,79,61,31,3,5,7] [127,13,19] 488) : False := by
  apply sound C f holes487 _ tree487 _ _ _ st check487
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree493 : Tree := (.move 975 (.split 1783 .stop .stop))
private def holes493 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check493 : test f holes493 [313,223,157,79,61,31,3,5,7] [487,127,13,19] 488 tree493=true := by decide +kernel
private theorem branch493 {P : Finset ℕ} (C : Kernel P) (st : State P [313,223,157,79,61,31,3,5,7] [487,127,13,19] 488) : False := by
  apply sound C f holes493 _ tree493 _ _ _ st check493
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree498 : Tree := (.move 975 (.split 1783 .stop .stop))
private def holes498 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check498 : test f holes498 [487,223,157,79,61,31,3,5,7] [313,127,13,19] 488 tree498=true := by decide +kernel
private theorem branch498 {P : Finset ℕ} (C : Kernel P) (st : State P [487,223,157,79,61,31,3,5,7] [313,127,13,19] 488) : False := by
  apply sound C f holes498 _ tree498 _ _ _ st check498
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree502 : Tree := (.move 975 (.split 1783 .stop .stop))
private def holes502 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check502 : test f holes502 [223,157,79,61,31,3,5,7] [487,313,127,13,19] 488 tree502=true := by decide +kernel
private theorem branch502 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,79,61,31,3,5,7] [487,313,127,13,19] 488) : False := by
  apply sound C f holes502 _ tree502 _ _ _ st check502
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree508 : Tree := (.move 975 (.move 1949 .stop))
private def holes508 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check508 : test f holes508 [487,313,157,79,61,31,3,5,7] [223,127,13,19] 488 tree508=true := by decide +kernel
private theorem branch508 {P : Finset ℕ} (C : Kernel P) (st : State P [487,313,157,79,61,31,3,5,7] [223,127,13,19] 488) : False := by
  apply sound C f holes508 _ tree508 _ _ _ st check508
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree511 : Tree := (.split 853 (.move 1707 .stop) (.move 1707 .stop))
private def holes511 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check511 : test f holes511 [313,157,79,61,31,3,5,7] [487,223,127,13,19] 488 tree511=true := by decide +kernel
private theorem branch511 {P : Finset ℕ} (C : Kernel P) (st : State P [313,157,79,61,31,3,5,7] [487,223,127,13,19] 488) : False := by
  apply sound C f holes511 _ tree511 _ _ _ st check511
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree517 : Tree := (.move 975 (.move 1949 .stop))
private def holes517 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check517 : test f holes517 [487,157,79,61,31,3,5,7] [313,223,127,13,19] 488 tree517=true := by decide +kernel
private theorem branch517 {P : Finset ℕ} (C : Kernel P) (st : State P [487,157,79,61,31,3,5,7] [313,223,127,13,19] 488) : False := by
  apply sound C f holes517 _ tree517 _ _ _ st check517
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree520 : Tree := (.split 853 (.move 1707 .stop) (.move 1707 .stop))
private def holes520 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check520 : test f holes520 [157,79,61,31,3,5,7] [487,313,223,127,13,19] 488 tree520=true := by decide +kernel
private theorem branch520 {P : Finset ℕ} (C : Kernel P) (st : State P [157,79,61,31,3,5,7] [487,313,223,127,13,19] 488) : False := by
  apply sound C f holes520 _ tree520 _ _ _ st check520
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree528 : Tree := (.split 631 (.move 1263 .stop) (.move 1263 .stop))
private def holes528 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check528 : test f holes528 [487,223,79,61,31,3,5,7] [157,127,13,19] 488 tree528=true := by decide +kernel
private theorem branch528 {P : Finset ℕ} (C : Kernel P) (st : State P [487,223,79,61,31,3,5,7] [157,127,13,19] 488) : False := by
  apply sound C f holes528 _ tree528 _ _ _ st check528
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree533 : Tree := (.split 631 (.move 1263 .stop) (.move 1263 .stop))
private def holes533 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check533 : test f holes533 [223,79,61,31,3,5,7] [487,157,127,13,19] 488 tree533=true := by decide +kernel
private theorem branch533 {P : Finset ℕ} (C : Kernel P) (st : State P [223,79,61,31,3,5,7] [487,157,127,13,19] 488) : False := by
  apply sound C f holes533 _ tree533 _ _ _ st check533
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree539 : Tree := (.split 487 (.split 631 (.move 1263 .stop) (.move 1263 .stop)) (.split 631 .stop .stop))
private def holes539 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check539 : test f holes539 [79,61,31,3,5,7] [223,157,127,13,19] 447 tree539=true := by decide +kernel
private theorem branch539 {P : Finset ℕ} (C : Kernel P) (st : State P [79,61,31,3,5,7] [223,157,127,13,19] 447) : False := by
  apply sound C f holes539 _ tree539 _ _ _ st check539
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree483 : Tree := (.split 157 (.split 223 (.split 313 (.split 487 (.hole 0) (.hole 1)) (.split 487 (.hole 2) (.hole 3))) (.split 313 (.split 487 (.hole 4) (.hole 5)) (.split 487 (.hole 6) (.hole 7)))) (.split 223 (.move 447 (.split 487 (.hole 8) (.hole 9))) (.move 447 (.hole 10))))
private def holes483 : List (List ℕ × List ℕ × ℕ) := [([487,313,223,157,79,61,31,3,5,7],[127,13,19],488),([313,223,157,79,61,31,3,5,7],[487,127,13,19],488),([487,223,157,79,61,31,3,5,7],[313,127,13,19],488),([223,157,79,61,31,3,5,7],[487,313,127,13,19],488),([487,313,157,79,61,31,3,5,7],[223,127,13,19],488),([313,157,79,61,31,3,5,7],[487,223,127,13,19],488),([487,157,79,61,31,3,5,7],[313,223,127,13,19],488),([157,79,61,31,3,5,7],[487,313,223,127,13,19],488),([487,223,79,61,31,3,5,7],[157,127,13,19],488),([223,79,61,31,3,5,7],[487,157,127,13,19],488),([79,61,31,3,5,7],[223,157,127,13,19],447)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check483 : test f holes483 [79,61,31,3,5,7] [127,13,19] 128 tree483=true := by decide +kernel
private theorem branch483 {P : Finset ℕ} (C : Kernel P) (st : State P [79,61,31,3,5,7] [127,13,19] 128) : False := by
  apply sound C f holes483 _ tree483 _ _ _ st check483
  intro z hz
  simp only [holes483,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch487 C
  · exact branch493 C
  · exact branch498 C
  · exact branch502 C
  · exact branch508 C
  · exact branch511 C
  · exact branch517 C
  · exact branch520 C
  · exact branch528 C
  · exact branch533 C
  · exact branch539 C
private def tree552 : Tree := (.move 975 (.move 1949 .stop))
private def holes552 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check552 : test f holes552 [487,277,139,127,61,31,3,5,7] [79,13,19] 488 tree552=true := by decide +kernel
private theorem branch552 {P : Finset ℕ} (C : Kernel P) (st : State P [487,277,139,127,61,31,3,5,7] [79,13,19] 488) : False := by
  apply sound C f holes552 _ tree552 _ _ _ st check552
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree555 : Tree := (.move 975 (.move 1949 .stop))
private def holes555 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check555 : test f holes555 [277,139,127,61,31,3,5,7] [487,79,13,19] 488 tree555=true := by decide +kernel
private theorem branch555 {P : Finset ℕ} (C : Kernel P) (st : State P [277,139,127,61,31,3,5,7] [487,79,13,19] 488) : False := by
  apply sound C f holes555 _ tree555 _ _ _ st check555
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree558 : Tree := (.split 487 (.move 975 .stop) (.move 975 .stop))
private def holes558 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check558 : test f holes558 [139,127,61,31,3,5,7] [277,79,13,19] 278 tree558=true := by decide +kernel
private theorem branch558 {P : Finset ℕ} (C : Kernel P) (st : State P [139,127,61,31,3,5,7] [277,79,13,19] 278) : False := by
  apply sound C f holes558 _ tree558 _ _ _ st check558
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree564 : Tree := (.move 447 (.split 487 (.move 975 .stop) (.move 975 .stop)))
private def holes564 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check564 : test f holes564 [223,127,61,31,3,5,7] [139,79,13,19] 224 tree564=true := by decide +kernel
private theorem branch564 {P : Finset ℕ} (C : Kernel P) (st : State P [223,127,61,31,3,5,7] [139,79,13,19] 224) : False := by
  apply sound C f holes564 _ tree564 _ _ _ st check564
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree570 : Tree := (.move 447 (.split 487 (.move 975 .stop) (.split 853 .stop .stop)))
private def holes570 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check570 : test f holes570 [127,61,31,3,5,7] [223,139,79,13,19] 224 tree570=true := by decide +kernel
private theorem branch570 {P : Finset ℕ} (C : Kernel P) (st : State P [127,61,31,3,5,7] [223,139,79,13,19] 224) : False := by
  apply sound C f holes570 _ tree570 _ _ _ st check570
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree579 : Tree := (.split 487 (.move 975 .stop) (.move 975 .stop))
private def holes579 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check579 : test f holes579 [277,139,61,31,3,5,7] [127,79,13,19] 278 tree579=true := by decide +kernel
private theorem branch579 {P : Finset ℕ} (C : Kernel P) (st : State P [277,139,61,31,3,5,7] [127,79,13,19] 278) : False := by
  apply sound C f holes579 _ tree579 _ _ _ st check579
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree584 : Tree := (.split 487 (.move 975 .stop) (.move 975 .stop))
private def holes584 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check584 : test f holes584 [139,61,31,3,5,7] [277,127,79,13,19] 278 tree584=true := by decide +kernel
private theorem branch584 {P : Finset ℕ} (C : Kernel P) (st : State P [139,61,31,3,5,7] [277,127,79,13,19] 278) : False := by
  apply sound C f holes584 _ tree584 _ _ _ st check584
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree590 : Tree := (.move 447 (.split 487 (.move 975 .stop) (.move 975 .stop)))
private def holes590 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check590 : test f holes590 [223,61,31,3,5,7] [139,127,79,13,19] 224 tree590=true := by decide +kernel
private theorem branch590 {P : Finset ℕ} (C : Kernel P) (st : State P [223,61,31,3,5,7] [139,127,79,13,19] 224) : False := by
  apply sound C f holes590 _ tree590 _ _ _ st check590
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree596 : Tree := (.move 447 (.split 487 (.move 975 .stop) (.split 853 .stop .stop)))
private def holes596 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check596 : test f holes596 [61,31,3,5,7] [223,139,127,79,13,19] 224 tree596=true := by decide +kernel
private theorem branch596 {P : Finset ℕ} (C : Kernel P) (st : State P [61,31,3,5,7] [223,139,127,79,13,19] 224) : False := by
  apply sound C f holes596 _ tree596 _ _ _ st check596
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree548 : Tree := (.split 127 (.split 139 (.split 277 (.split 487 (.hole 0) (.hole 1)) (.hole 2)) (.split 223 (.hole 3) (.hole 4))) (.split 139 (.split 277 (.hole 5) (.hole 6)) (.split 223 (.hole 7) (.hole 8))))
private def holes548 : List (List ℕ × List ℕ × ℕ) := [([487,277,139,127,61,31,3,5,7],[79,13,19],488),([277,139,127,61,31,3,5,7],[487,79,13,19],488),([139,127,61,31,3,5,7],[277,79,13,19],278),([223,127,61,31,3,5,7],[139,79,13,19],224),([127,61,31,3,5,7],[223,139,79,13,19],224),([277,139,61,31,3,5,7],[127,79,13,19],278),([139,61,31,3,5,7],[277,127,79,13,19],278),([223,61,31,3,5,7],[139,127,79,13,19],224),([61,31,3,5,7],[223,139,127,79,13,19],224)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check548 : test f holes548 [61,31,3,5,7] [79,13,19] 80 tree548=true := by decide +kernel
private theorem branch548 {P : Finset ℕ} (C : Kernel P) (st : State P [61,31,3,5,7] [79,13,19] 80) : False := by
  apply sound C f holes548 _ tree548 _ _ _ st check548
  intro z hz
  simp only [holes548,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch552 C
  · exact branch555 C
  · exact branch558 C
  · exact branch564 C
  · exact branch570 C
  · exact branch579 C
  · exact branch584 C
  · exact branch590 C
  · exact branch596 C
private def tree607 : Tree := (.split 313 (.move 627 (.split 991 (.split 1783 .stop .stop) (.split 1783 .stop .stop))) (.move 627 (.split 991 (.split 1783 .stop .stop) .stop)))
private def holes607 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check607 : test f holes607 [223,157,127,79,31,3,5,7] [61,13,19] 224 tree607=true := by decide +kernel
private theorem branch607 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,127,79,31,3,5,7] [61,13,19] 224) : False := by
  apply sound C f holes607 _ tree607 _ _ _ st check607
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree622 : Tree := (.split 313 (.split 433 (.move 867 .stop) (.move 867 .stop)) (.split 433 (.move 867 .stop) (.move 867 .stop)))
private def holes622 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check622 : test f holes622 [157,127,79,31,3,5,7] [223,61,13,19] 224 tree622=true := by decide +kernel
private theorem branch622 {P : Finset ℕ} (C : Kernel P) (st : State P [157,127,79,31,3,5,7] [223,61,13,19] 224) : False := by
  apply sound C f holes622 _ tree622 _ _ _ st check622
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree633 : Tree := (.split 223 (.move 447 (.split 631 .stop .stop)) (.split 433 (.split 631 .stop .stop) (.split 631 .stop .stop)))
private def holes633 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check633 : test f holes633 [127,79,31,3,5,7] [157,61,13,19] 158 tree633=true := by decide +kernel
private theorem branch633 {P : Finset ℕ} (C : Kernel P) (st : State P [127,79,31,3,5,7] [157,61,13,19] 158) : False := by
  apply sound C f holes633 _ tree633 _ _ _ st check633
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree647 : Tree := (.split 313 (.move 627 .stop) (.move 627 .stop))
private def holes647 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check647 : test f holes647 [223,157,79,31,3,5,7] [127,61,13,19] 224 tree647=true := by decide +kernel
private theorem branch647 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,79,31,3,5,7] [127,61,13,19] 224) : False := by
  apply sound C f holes647 _ tree647 _ _ _ st check647
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree652 : Tree := (.split 313 (.split 433 (.move 867 .stop) (.move 867 .stop)) (.split 433 (.move 867 .stop) (.move 867 .stop)))
private def holes652 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check652 : test f holes652 [157,79,31,3,5,7] [223,127,61,13,19] 224 tree652=true := by decide +kernel
private theorem branch652 {P : Finset ℕ} (C : Kernel P) (st : State P [157,79,31,3,5,7] [223,127,61,13,19] 224) : False := by
  apply sound C f holes652 _ tree652 _ _ _ st check652
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree663 : Tree := (.split 223 (.move 447 (.split 631 .stop .stop)) (.split 433 (.split 631 .stop .stop) (.split 631 .stop .stop)))
private def holes663 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check663 : test f holes663 [79,31,3,5,7] [157,127,61,13,19] 158 tree663=true := by decide +kernel
private theorem branch663 {P : Finset ℕ} (C : Kernel P) (st : State P [79,31,3,5,7] [157,127,61,13,19] 158) : False := by
  apply sound C f holes663 _ tree663 _ _ _ st check663
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree677 : Tree := (.split 277 (.move 555 .stop) (.move 555 .stop))
private def holes677 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check677 : test f holes677 [139,127,31,3,5,7] [79,61,13,19] 140 tree677=true := by decide +kernel
private theorem branch677 {P : Finset ℕ} (C : Kernel P) (st : State P [139,127,31,3,5,7] [79,61,13,19] 140) : False := by
  apply sound C f holes677 _ tree677 _ _ _ st check677
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree682 : Tree := (.split 223 (.move 447 (.split 619 .stop .stop)) (.split 433 .stop (.split 619 .stop .stop)))
private def holes682 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check682 : test f holes682 [127,31,3,5,7] [139,79,61,13,19] 140 tree682=true := by decide +kernel
private theorem branch682 {P : Finset ℕ} (C : Kernel P) (st : State P [127,31,3,5,7] [139,79,61,13,19] 140) : False := by
  apply sound C f holes682 _ tree682 _ _ _ st check682
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree692 : Tree := (.split 139 (.split 277 (.move 555 .stop) .stop) (.split 223 (.move 447 .stop) (.split 433 .stop .stop)))
private def holes692 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check692 : test f holes692 [31,3,5,7] [127,79,61,13,19] 128 tree692=true := by decide +kernel
private theorem branch692 {P : Finset ℕ} (C : Kernel P) (st : State P [31,3,5,7] [127,79,61,13,19] 128) : False := by
  apply sound C f holes692 _ tree692 _ _ _ st check692
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree603 : Tree := (.split 79 (.split 127 (.split 157 (.split 223 (.hole 0) (.hole 1)) (.hole 2)) (.split 157 (.split 223 (.hole 3) (.hole 4)) (.hole 5))) (.split 127 (.split 139 (.hole 6) (.hole 7)) (.hole 8)))
private def holes603 : List (List ℕ × List ℕ × ℕ) := [([223,157,127,79,31,3,5,7],[61,13,19],224),([157,127,79,31,3,5,7],[223,61,13,19],224),([127,79,31,3,5,7],[157,61,13,19],158),([223,157,79,31,3,5,7],[127,61,13,19],224),([157,79,31,3,5,7],[223,127,61,13,19],224),([79,31,3,5,7],[157,127,61,13,19],158),([139,127,31,3,5,7],[79,61,13,19],140),([127,31,3,5,7],[139,79,61,13,19],140),([31,3,5,7],[127,79,61,13,19],128)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check603 : test f holes603 [31,3,5,7] [61,13,19] 62 tree603=true := by decide +kernel
private theorem branch603 {P : Finset ℕ} (C : Kernel P) (st : State P [31,3,5,7] [61,13,19] 62) : False := by
  apply sound C f holes603 _ tree603 _ _ _ st check603
  intro z hz
  simp only [holes603,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch607 C
  · exact branch622 C
  · exact branch633 C
  · exact branch647 C
  · exact branch652 C
  · exact branch663 C
  · exact branch677 C
  · exact branch682 C
  · exact branch692 C
private def tree708 : Tree := (.split 313 .stop .stop)
private def holes708 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check708 : test f holes708 [223,157,127,79,3,5,7] [31,13,19] 224 tree708=true := by decide +kernel
private theorem branch708 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,127,79,3,5,7] [31,13,19] 224) : False := by
  apply sound C f holes708 _ tree708 _ _ _ st check708
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree711 : Tree := (.split 313 .stop .stop)
private def holes711 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check711 : test f holes711 [157,127,79,3,5,7] [223,31,13,19] 224 tree711=true := by decide +kernel
private theorem branch711 {P : Finset ℕ} (C : Kernel P) (st : State P [157,127,79,3,5,7] [223,31,13,19] 224) : False := by
  apply sound C f holes711 _ tree711 _ _ _ st check711
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree714 : Tree := (.split 223 (.move 447 .stop) (.move 447 .stop))
private def holes714 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check714 : test f holes714 [127,79,3,5,7] [157,31,13,19] 158 tree714=true := by decide +kernel
private theorem branch714 {P : Finset ℕ} (C : Kernel P) (st : State P [127,79,3,5,7] [157,31,13,19] 158) : False := by
  apply sound C f holes714 _ tree714 _ _ _ st check714
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree721 : Tree := (.split 313 .stop .stop)
private def holes721 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check721 : test f holes721 [223,157,79,3,5,7] [127,31,13,19] 224 tree721=true := by decide +kernel
private theorem branch721 {P : Finset ℕ} (C : Kernel P) (st : State P [223,157,79,3,5,7] [127,31,13,19] 224) : False := by
  apply sound C f holes721 _ tree721 _ _ _ st check721
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree724 : Tree := (.split 313 .stop .stop)
private def holes724 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check724 : test f holes724 [157,79,3,5,7] [223,127,31,13,19] 224 tree724=true := by decide +kernel
private theorem branch724 {P : Finset ℕ} (C : Kernel P) (st : State P [157,79,3,5,7] [223,127,31,13,19] 224) : False := by
  apply sound C f holes724 _ tree724 _ _ _ st check724
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree727 : Tree := (.split 223 (.move 447 .stop) (.move 447 .stop))
private def holes727 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check727 : test f holes727 [79,3,5,7] [157,127,31,13,19] 158 tree727=true := by decide +kernel
private theorem branch727 {P : Finset ℕ} (C : Kernel P) (st : State P [79,3,5,7] [157,127,31,13,19] 158) : False := by
  apply sound C f holes727 _ tree727 _ _ _ st check727
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree734 : Tree := (.split 277 .stop .stop)
private def holes734 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check734 : test f holes734 [139,127,3,5,7] [79,31,13,19] 140 tree734=true := by decide +kernel
private theorem branch734 {P : Finset ℕ} (C : Kernel P) (st : State P [139,127,3,5,7] [79,31,13,19] 140) : False := by
  apply sound C f holes734 _ tree734 _ _ _ st check734
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree737 : Tree := (.split 223 (.move 447 .stop) (.move 447 .stop))
private def holes737 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check737 : test f holes737 [127,3,5,7] [139,79,31,13,19] 140 tree737=true := by decide +kernel
private theorem branch737 {P : Finset ℕ} (C : Kernel P) (st : State P [127,3,5,7] [139,79,31,13,19] 140) : False := by
  apply sound C f holes737 _ tree737 _ _ _ st check737
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree742 : Tree := (.split 139 .stop (.split 223 .stop .stop))
private def holes742 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check742 : test f holes742 [3,5,7] [127,79,31,13,19] 128 tree742=true := by decide +kernel
private theorem branch742 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7] [127,79,31,13,19] 128) : False := by
  apply sound C f holes742 _ tree742 _ _ _ st check742
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree703 : Tree := (.move 63 (.split 79 (.split 127 (.split 157 (.split 223 (.hole 0) (.hole 1)) (.hole 2)) (.split 157 (.split 223 (.hole 3) (.hole 4)) (.hole 5))) (.split 127 (.split 139 (.hole 6) (.hole 7)) (.hole 8))))
private def holes703 : List (List ℕ × List ℕ × ℕ) := [([223,157,127,79,3,5,7],[31,13,19],224),([157,127,79,3,5,7],[223,31,13,19],224),([127,79,3,5,7],[157,31,13,19],158),([223,157,79,3,5,7],[127,31,13,19],224),([157,79,3,5,7],[223,127,31,13,19],224),([79,3,5,7],[157,127,31,13,19],158),([139,127,3,5,7],[79,31,13,19],140),([127,3,5,7],[139,79,31,13,19],140),([3,5,7],[127,79,31,13,19],128)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check703 : test f holes703 [3,5,7] [31,13,19] 32 tree703=true := by decide +kernel
private theorem branch703 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7] [31,13,19] 32) : False := by
  apply sound C f holes703 _ tree703 _ _ _ st check703
  intro z hz
  simp only [holes703,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch708 C
  · exact branch711 C
  · exact branch714 C
  · exact branch721 C
  · exact branch724 C
  · exact branch727 C
  · exact branch734 C
  · exact branch737 C
  · exact branch742 C
private def tree1 : Tree := (.move 5 (.move 9 (.split 13 (.move 27 (.split 31 .stop (.move 63 (.split 79 (.split 103 .stop (.hole 0)) (.hole 1))))) (.move 27 (.split 31 (.split 61 (.split 79 (.split 127 (.split 157 (.hole 2) (.hole 3)) (.hole 4)) (.hole 5)) (.hole 6)) (.hole 7))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([79,13,3,5,7],[103,31,19],104),([13,3,5,7],[79,31,19],80),([157,127,79,61,31,3,5,7],[13,19],158),([127,79,61,31,3,5,7],[157,13,19],158),([79,61,31,3,5,7],[127,13,19],128),([61,31,3,5,7],[79,13,19],80),([31,3,5,7],[61,13,19],62),([3,5,7],[31,13,19],32)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [3,5,7] [19] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7] [19] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch11 C
  · exact branch231 C
  · exact branch321 C
  · exact branch444 C
  · exact branch483 C
  · exact branch548 C
  · exact branch603 C
  · exact branch703 C
end UnitaryLeaves.Search.Force19

/- Finite interval certificate with seeded prime support (3, 5, 7, 19) and missing (31,). -/
namespace UnitaryLeaves.Search.Force31
private def f : List ℕ := [3,5,7,11,13,17,19,23]
private def tree13 : Tree := (.move 893 (.split 1777 (.move 3555 (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop))) (.move 3555 (.split 3583 (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop)) (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop))))))
private def holes13 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check13 : test f holes13 [127,37,3,5,7,19] [223,73,13,31] 447 tree13=true := by decide +kernel
private theorem branch13 {P : Finset ℕ} (C : Kernel P) (st : State P [127,37,3,5,7,19] [223,73,13,31] 447) : False := by
  apply sound C f holes13 _ tree13 _ _ _ st check13
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree39 : Tree := (.split 223 (.move 447 (.move 893 (.split 1783 (.move 3567 .stop) (.move 3567 .stop)))) (.move 447 (.move 893 (.move 1785 .stop))))
private def holes39 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check39 : test f holes39 [37,3,5,7,19] [127,73,13,31] 128 tree39=true := by decide +kernel
private theorem branch39 {P : Finset ℕ} (C : Kernel P) (st : State P [37,3,5,7,19] [127,73,13,31] 128) : False := by
  apply sound C f holes39 _ tree39 _ _ _ st check39
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree54 : Tree := (.split 223 (.move 447 (.move 893 (.split 1783 .stop .stop))) (.move 447 (.move 893 (.split 1777 .stop .stop))))
private def holes54 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check54 : test f holes54 [151,127,3,5,7,19] [37,13,31] 152 tree54=true := by decide +kernel
private theorem branch54 {P : Finset ℕ} (C : Kernel P) (st : State P [151,127,3,5,7,19] [37,13,31] 152) : False := by
  apply sound C f holes54 _ tree54 _ _ _ st check54
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree65 : Tree := (.split 223 (.move 447 (.split 607 (.split 1213 .stop .stop) (.move 1215 .stop))) (.move 447 (.split 607 .stop .stop)))
private def holes65 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check65 : test f holes65 [127,3,5,7,19] [151,37,13,31] 152 tree65=true := by decide +kernel
private theorem branch65 {P : Finset ℕ} (C : Kernel P) (st : State P [127,3,5,7,19] [151,37,13,31] 152) : False := by
  apply sound C f holes65 _ tree65 _ _ _ st check65
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree78 : Tree := (.split 223 (.move 447 (.move 893 .stop)) (.move 447 (.move 893 .stop)))
private def holes78 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check78 : test f holes78 [151,3,5,7,19] [127,37,13,31] 152 tree78=true := by decide +kernel
private theorem branch78 {P : Finset ℕ} (C : Kernel P) (st : State P [151,3,5,7,19] [127,37,13,31] 152) : False := by
  apply sound C f holes78 _ tree78 _ _ _ st check78
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree85 : Tree := (.split 223 (.move 447 (.split 607 .stop .stop)) (.move 447 (.split 607 .stop .stop)))
private def holes85 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check85 : test f holes85 [3,5,7,19] [151,127,37,13,31] 152 tree85=true := by decide +kernel
private theorem branch85 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7,19] [151,127,37,13,31] 152) : False := by
  apply sound C f holes85 _ tree85 _ _ _ st check85
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree1 : Tree := (.move 5 (.move 9 (.split 13 .stop (.move 27 (.split 37 (.split 73 .stop (.split 127 (.split 223 .stop (.move 447 (.hole 0))) (.hole 1))) (.move 75 (.split 127 (.split 151 (.hole 2) (.hole 3)) (.split 151 (.hole 4) (.hole 5)))))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([127,37,3,5,7,19],[223,73,13,31],447),([37,3,5,7,19],[127,73,13,31],128),([151,127,3,5,7,19],[37,13,31],152),([127,3,5,7,19],[151,37,13,31],152),([151,3,5,7,19],[127,37,13,31],152),([3,5,7,19],[151,127,37,13,31],152)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [3,5,7,19] [31] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7,19] [31] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch13 C
  · exact branch39 C
  · exact branch54 C
  · exact branch65 C
  · exact branch78 C
  · exact branch85 C
end UnitaryLeaves.Search.Force31

/- Finite interval certificate with seeded prime support (3, 5, 7, 19, 31) and missing (223,). -/
namespace UnitaryLeaves.Search.Force223
private def f : List ℕ := [3,5,7,11,13,23,31,41,53,83,181]
private def tree24 : Tree := (.split 16381 (.split 16447 (.move 32895 .stop) (.move 32895 .stop)) (.split 16447 (.move 32895 .stop) (.move 32895 .stop)))
private def holes24 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check24 : test f holes24 [8221,8191,4111,3463,1213,607,433,3,5,7,19,31] [151,127,61,37,13,223] 8222 tree24=true := by decide +kernel
private theorem branch24 {P : Finset ℕ} (C : Kernel P) (st : State P [8221,8191,4111,3463,1213,607,433,3,5,7,19,31] [151,127,61,37,13,223] 8222) : False := by
  apply sound C f holes24 _ tree24 _ _ _ st check24
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree36 : Tree := (.split 16447 (.split 32887 .stop .stop) (.split 32887 .stop .stop))
private def holes36 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check36 : test f holes36 [16381,8191,4111,3463,1213,607,433,3,5,7,19,31] [8221,151,127,61,37,13,223] 16382 tree36=true := by decide +kernel
private theorem branch36 {P : Finset ℕ} (C : Kernel P) (st : State P [16381,8191,4111,3463,1213,607,433,3,5,7,19,31] [8221,151,127,61,37,13,223] 16382) : False := by
  apply sound C f holes36 _ tree36 _ _ _ st check36
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree43 : Tree := (.split 16447 (.split 32887 .stop .stop) (.split 32887 .stop .stop))
private def holes43 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check43 : test f holes43 [8191,4111,3463,1213,607,433,3,5,7,19,31] [16381,8221,151,127,61,37,13,223] 16382 tree43=true := by decide +kernel
private theorem branch43 {P : Finset ℕ} (C : Kernel P) (st : State P [8191,4111,3463,1213,607,433,3,5,7,19,31] [16381,8221,151,127,61,37,13,223] 16382) : False := by
  apply sound C f holes43 _ tree43 _ _ _ st check43
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree50 : Tree := (.split 8221 (.move 16443 .stop) (.move 16443 .stop))
private def holes50 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check50 : test f holes50 [4111,3463,1213,607,433,3,5,7,19,31] [8191,151,127,61,37,13,223] 8192 tree50=true := by decide +kernel
private theorem branch50 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,3463,1213,607,433,3,5,7,19,31] [8191,151,127,61,37,13,223] 8192) : False := by
  apply sound C f holes50 _ tree50 _ _ _ st check50
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree55 : Tree := (.split 8191 (.split 16381 (.split 16447 .stop .stop) (.split 16447 .stop .stop)) (.move 16383 .stop))
private def holes55 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check55 : test f holes55 [3463,1213,607,433,3,5,7,19,31] [4111,151,127,61,37,13,223] 4112 tree55=true := by decide +kernel
private theorem branch55 {P : Finset ℕ} (C : Kernel P) (st : State P [3463,1213,607,433,3,5,7,19,31] [4111,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes55 _ tree55 _ _ _ st check55
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree68 : Tree := (.split 16381 (.split 16447 (.move 32895 .stop) .stop) (.split 16447 (.move 32895 .stop) .stop))
private def holes68 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check68 : test f holes68 [8221,8191,4111,1213,607,433,3,5,7,19,31] [3463,151,127,61,37,13,223] 8222 tree68=true := by decide +kernel
private theorem branch68 {P : Finset ℕ} (C : Kernel P) (st : State P [8221,8191,4111,1213,607,433,3,5,7,19,31] [3463,151,127,61,37,13,223] 8222) : False := by
  apply sound C f holes68 _ tree68 _ _ _ st check68
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree77 : Tree := (.split 16381 (.split 16447 (.split 32887 .stop .stop) .stop) (.split 16447 .stop .stop))
private def holes77 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check77 : test f holes77 [8191,4111,1213,607,433,3,5,7,19,31] [8221,3463,151,127,61,37,13,223] 8222 tree77=true := by decide +kernel
private theorem branch77 {P : Finset ℕ} (C : Kernel P) (st : State P [8191,4111,1213,607,433,3,5,7,19,31] [8221,3463,151,127,61,37,13,223] 8222) : False := by
  apply sound C f holes77 _ tree77 _ _ _ st check77
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree86 : Tree := (.split 8221 (.move 16443 .stop) (.move 16443 .stop))
private def holes86 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check86 : test f holes86 [4111,1213,607,433,3,5,7,19,31] [8191,3463,151,127,61,37,13,223] 8192 tree86=true := by decide +kernel
private theorem branch86 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,1213,607,433,3,5,7,19,31] [8191,3463,151,127,61,37,13,223] 8192) : False := by
  apply sound C f holes86 _ tree86 _ _ _ st check86
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree91 : Tree := (.split 8191 (.split 16381 (.split 16447 .stop .stop) (.split 16447 .stop .stop)) (.move 16383 .stop))
private def holes91 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check91 : test f holes91 [1213,607,433,3,5,7,19,31] [4111,3463,151,127,61,37,13,223] 4112 tree91=true := by decide +kernel
private theorem branch91 {P : Finset ℕ} (C : Kernel P) (st : State P [1213,607,433,3,5,7,19,31] [4111,3463,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes91 _ tree91 _ _ _ st check91
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree19 : Tree := (.move 2427 (.split 3463 (.split 4111 (.split 8191 (.split 8221 (.hole 0) (.split 16381 (.hole 1) (.hole 2))) (.hole 3)) (.hole 4)) (.split 4111 (.split 8191 (.split 8221 (.hole 5) (.hole 6)) (.hole 7)) (.hole 8))))
private def holes19 : List (List ℕ × List ℕ × ℕ) := [([8221,8191,4111,3463,1213,607,433,3,5,7,19,31],[151,127,61,37,13,223],8222),([16381,8191,4111,3463,1213,607,433,3,5,7,19,31],[8221,151,127,61,37,13,223],16382),([8191,4111,3463,1213,607,433,3,5,7,19,31],[16381,8221,151,127,61,37,13,223],16382),([4111,3463,1213,607,433,3,5,7,19,31],[8191,151,127,61,37,13,223],8192),([3463,1213,607,433,3,5,7,19,31],[4111,151,127,61,37,13,223],4112),([8221,8191,4111,1213,607,433,3,5,7,19,31],[3463,151,127,61,37,13,223],8222),([8191,4111,1213,607,433,3,5,7,19,31],[8221,3463,151,127,61,37,13,223],8222),([4111,1213,607,433,3,5,7,19,31],[8191,3463,151,127,61,37,13,223],8192),([1213,607,433,3,5,7,19,31],[4111,3463,151,127,61,37,13,223],4112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check19 : test f holes19 [1213,607,433,3,5,7,19,31] [151,127,61,37,13,223] 1214 tree19=true := by decide +kernel
private theorem branch19 {P : Finset ℕ} (C : Kernel P) (st : State P [1213,607,433,3,5,7,19,31] [151,127,61,37,13,223] 1214) : False := by
  apply sound C f holes19 _ tree19 _ _ _ st check19
  intro z hz
  simp only [holes19,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch24 C
  · exact branch36 C
  · exact branch43 C
  · exact branch50 C
  · exact branch55 C
  · exact branch68 C
  · exact branch77 C
  · exact branch86 C
  · exact branch91 C
private def tree101 : Tree := (.move 2427 (.split 3463 (.split 4111 (.split 8191 (.split 8221 (.split 16381 (.split 16447 .stop .stop) .stop) (.split 16381 .stop .stop)) .stop) (.split 8191 .stop .stop)) (.split 4111 (.split 8191 (.split 8221 (.split 16381 .stop .stop) (.split 16381 .stop .stop)) .stop) (.split 8191 .stop .stop))))
private def holes101 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check101 : test f holes101 [607,433,3,5,7,19,31] [1213,151,127,61,37,13,223] 1214 tree101=true := by decide +kernel
private theorem branch101 {P : Finset ℕ} (C : Kernel P) (st : State P [607,433,3,5,7,19,31] [1213,151,127,61,37,13,223] 1214) : False := by
  apply sound C f holes101 _ tree101 _ _ _ st check101
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree131 : Tree := (.move 1215 (.move 2429 (.split 3463 (.split 4111 (.split 8191 .stop .stop) .stop) (.split 4111 (.split 8191 .stop .stop) .stop))))
private def holes131 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check131 : test f holes131 [433,3,5,7,19,31] [607,151,127,61,37,13,223] 608 tree131=true := by decide +kernel
private theorem branch131 {P : Finset ℕ} (C : Kernel P) (st : State P [433,3,5,7,19,31] [607,151,127,61,37,13,223] 608) : False := by
  apply sound C f holes131 _ tree131 _ _ _ st check131
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree151 : Tree := (.split 8191 (.split 8221 (.split 16381 .stop .stop) (.split 16381 .stop .stop)) .stop)
private def holes151 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check151 : test f holes151 [7927,4111,3583,1213,991,607,3,5,7,19,31] [433,151,127,61,37,13,223] 7928 tree151=true := by decide +kernel
private theorem branch151 {P : Finset ℕ} (C : Kernel P) (st : State P [7927,4111,3583,1213,991,607,3,5,7,19,31] [433,151,127,61,37,13,223] 7928) : False := by
  apply sound C f holes151 _ tree151 _ _ _ st check151
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree160 : Tree := (.split 8191 (.split 8221 (.split 16381 .stop .stop) (.split 16381 .stop .stop)) .stop)
private def holes160 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check160 : test f holes160 [4111,3583,1213,991,607,3,5,7,19,31] [7927,433,151,127,61,37,13,223] 7928 tree160=true := by decide +kernel
private theorem branch160 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,3583,1213,991,607,3,5,7,19,31] [7927,433,151,127,61,37,13,223] 7928) : False := by
  apply sound C f holes160 _ tree160 _ _ _ st check160
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree169 : Tree := (.split 7927 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes169 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check169 : test f holes169 [3583,1213,991,607,3,5,7,19,31] [4111,433,151,127,61,37,13,223] 4112 tree169=true := by decide +kernel
private theorem branch169 {P : Finset ℕ} (C : Kernel P) (st : State P [3583,1213,991,607,3,5,7,19,31] [4111,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes169 _ tree169 _ _ _ st check169
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree177 : Tree := (.split 7927 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes177 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check177 : test f holes177 [4111,1213,991,607,3,5,7,19,31] [3583,433,151,127,61,37,13,223] 4112 tree177=true := by decide +kernel
private theorem branch177 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,1213,991,607,3,5,7,19,31] [3583,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes177 _ tree177 _ _ _ st check177
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree184 : Tree := (.split 7927 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes184 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check184 : test f holes184 [1213,991,607,3,5,7,19,31] [4111,3583,433,151,127,61,37,13,223] 4112 tree184=true := by decide +kernel
private theorem branch184 {P : Finset ℕ} (C : Kernel P) (st : State P [1213,991,607,3,5,7,19,31] [4111,3583,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes184 _ tree184 _ _ _ st check184
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree194 : Tree := (.split 7927 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes194 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check194 : test f holes194 [4111,3583,991,607,3,5,7,19,31] [1213,433,151,127,61,37,13,223] 4112 tree194=true := by decide +kernel
private theorem branch194 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,3583,991,607,3,5,7,19,31] [1213,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes194 _ tree194 _ _ _ st check194
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree201 : Tree := (.split 7927 .stop .stop)
private def holes201 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check201 : test f holes201 [3583,991,607,3,5,7,19,31] [4111,1213,433,151,127,61,37,13,223] 4112 tree201=true := by decide +kernel
private theorem branch201 {P : Finset ℕ} (C : Kernel P) (st : State P [3583,991,607,3,5,7,19,31] [4111,1213,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes201 _ tree201 _ _ _ st check201
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree205 : Tree := (.split 7927 (.split 8191 .stop .stop) .stop)
private def holes205 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check205 : test f holes205 [4111,991,607,3,5,7,19,31] [3583,1213,433,151,127,61,37,13,223] 4112 tree205=true := by decide +kernel
private theorem branch205 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,991,607,3,5,7,19,31] [3583,1213,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes205 _ tree205 _ _ _ st check205
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree210 : Tree := (.split 7927 .stop .stop)
private def holes210 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check210 : test f holes210 [991,607,3,5,7,19,31] [4111,3583,1213,433,151,127,61,37,13,223] 4112 tree210=true := by decide +kernel
private theorem branch210 {P : Finset ℕ} (C : Kernel P) (st : State P [991,607,3,5,7,19,31] [4111,3583,1213,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes210 _ tree210 _ _ _ st check210
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree146 : Tree := (.split 1213 (.move 2427 (.split 3583 (.split 4111 (.split 7927 (.hole 0) (.hole 1)) (.hole 2)) (.split 4111 (.hole 3) (.hole 4)))) (.move 2427 (.split 3583 (.split 4111 (.hole 5) (.hole 6)) (.split 4111 (.hole 7) (.hole 8)))))
private def holes146 : List (List ℕ × List ℕ × ℕ) := [([7927,4111,3583,1213,991,607,3,5,7,19,31],[433,151,127,61,37,13,223],7928),([4111,3583,1213,991,607,3,5,7,19,31],[7927,433,151,127,61,37,13,223],7928),([3583,1213,991,607,3,5,7,19,31],[4111,433,151,127,61,37,13,223],4112),([4111,1213,991,607,3,5,7,19,31],[3583,433,151,127,61,37,13,223],4112),([1213,991,607,3,5,7,19,31],[4111,3583,433,151,127,61,37,13,223],4112),([4111,3583,991,607,3,5,7,19,31],[1213,433,151,127,61,37,13,223],4112),([3583,991,607,3,5,7,19,31],[4111,1213,433,151,127,61,37,13,223],4112),([4111,991,607,3,5,7,19,31],[3583,1213,433,151,127,61,37,13,223],4112),([991,607,3,5,7,19,31],[4111,3583,1213,433,151,127,61,37,13,223],4112)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check146 : test f holes146 [991,607,3,5,7,19,31] [433,151,127,61,37,13,223] 992 tree146=true := by decide +kernel
private theorem branch146 {P : Finset ℕ} (C : Kernel P) (st : State P [991,607,3,5,7,19,31] [433,151,127,61,37,13,223] 992) : False := by
  apply sound C f holes146 _ tree146 _ _ _ st check146
  intro z hz
  simp only [holes146,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch151 C
  · exact branch160 C
  · exact branch169 C
  · exact branch177 C
  · exact branch184 C
  · exact branch194 C
  · exact branch201 C
  · exact branch205 C
  · exact branch210 C
private def tree218 : Tree := (.split 7933 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes218 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check218 : test f holes218 [4111,3967,3583,1213,607,3,5,7,19,31] [991,433,151,127,61,37,13,223] 4112 tree218=true := by decide +kernel
private theorem branch218 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,3967,3583,1213,607,3,5,7,19,31] [991,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes218 _ tree218 _ _ _ st check218
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree225 : Tree := (.split 7933 .stop .stop)
private def holes225 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check225 : test f holes225 [3967,3583,1213,607,3,5,7,19,31] [4111,991,433,151,127,61,37,13,223] 4112 tree225=true := by decide +kernel
private theorem branch225 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,3583,1213,607,3,5,7,19,31] [4111,991,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes225 _ tree225 _ _ _ st check225
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree228 : Tree := (.split 4111 (.split 8191 .stop .stop) (.split 8191 .stop .stop))
private def holes228 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check228 : test f holes228 [3583,1213,607,3,5,7,19,31] [3967,991,433,151,127,61,37,13,223] 3968 tree228=true := by decide +kernel
private theorem branch228 {P : Finset ℕ} (C : Kernel P) (st : State P [3583,1213,607,3,5,7,19,31] [3967,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes228 _ tree228 _ _ _ st check228
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree237 : Tree := (.split 7933 (.split 8191 .stop .stop) .stop)
private def holes237 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check237 : test f holes237 [4111,3967,1213,607,3,5,7,19,31] [3583,991,433,151,127,61,37,13,223] 4112 tree237=true := by decide +kernel
private theorem branch237 {P : Finset ℕ} (C : Kernel P) (st : State P [4111,3967,1213,607,3,5,7,19,31] [3583,991,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes237 _ tree237 _ _ _ st check237
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree242 : Tree := (.split 7933 .stop .stop)
private def holes242 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check242 : test f holes242 [3967,1213,607,3,5,7,19,31] [4111,3583,991,433,151,127,61,37,13,223] 4112 tree242=true := by decide +kernel
private theorem branch242 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,1213,607,3,5,7,19,31] [4111,3583,991,433,151,127,61,37,13,223] 4112) : False := by
  apply sound C f holes242 _ tree242 _ _ _ st check242
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree245 : Tree := (.split 4111 (.split 8191 .stop .stop) .stop)
private def holes245 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check245 : test f holes245 [1213,607,3,5,7,19,31] [3967,3583,991,433,151,127,61,37,13,223] 3968 tree245=true := by decide +kernel
private theorem branch245 {P : Finset ℕ} (C : Kernel P) (st : State P [1213,607,3,5,7,19,31] [3967,3583,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes245 _ tree245 _ _ _ st check245
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree253 : Tree := (.split 4111 (.split 7933 .stop .stop) .stop)
private def holes253 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check253 : test f holes253 [3967,3583,607,3,5,7,19,31] [1213,991,433,151,127,61,37,13,223] 3968 tree253=true := by decide +kernel
private theorem branch253 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,3583,607,3,5,7,19,31] [1213,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes253 _ tree253 _ _ _ st check253
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree258 : Tree := (.split 4111 (.split 8191 .stop .stop) .stop)
private def holes258 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check258 : test f holes258 [3583,607,3,5,7,19,31] [3967,1213,991,433,151,127,61,37,13,223] 3968 tree258=true := by decide +kernel
private theorem branch258 {P : Finset ℕ} (C : Kernel P) (st : State P [3583,607,3,5,7,19,31] [3967,1213,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes258 _ tree258 _ _ _ st check258
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree264 : Tree := (.split 4111 (.split 7933 .stop .stop) .stop)
private def holes264 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check264 : test f holes264 [3967,607,3,5,7,19,31] [3583,1213,991,433,151,127,61,37,13,223] 3968 tree264=true := by decide +kernel
private theorem branch264 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,607,3,5,7,19,31] [3583,1213,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes264 _ tree264 _ _ _ st check264
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree269 : Tree := (.split 4111 .stop .stop)
private def holes269 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check269 : test f holes269 [607,3,5,7,19,31] [3967,3583,1213,991,433,151,127,61,37,13,223] 3968 tree269=true := by decide +kernel
private theorem branch269 {P : Finset ℕ} (C : Kernel P) (st : State P [607,3,5,7,19,31] [3967,3583,1213,991,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes269 _ tree269 _ _ _ st check269
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree213 : Tree := (.split 1213 (.move 2427 (.split 3583 (.split 3967 (.split 4111 (.hole 0) (.hole 1)) (.hole 2)) (.split 3967 (.split 4111 (.hole 3) (.hole 4)) (.hole 5)))) (.move 2427 (.split 3583 (.split 3967 (.hole 6) (.hole 7)) (.split 3967 (.hole 8) (.hole 9)))))
private def holes213 : List (List ℕ × List ℕ × ℕ) := [([4111,3967,3583,1213,607,3,5,7,19,31],[991,433,151,127,61,37,13,223],4112),([3967,3583,1213,607,3,5,7,19,31],[4111,991,433,151,127,61,37,13,223],4112),([3583,1213,607,3,5,7,19,31],[3967,991,433,151,127,61,37,13,223],3968),([4111,3967,1213,607,3,5,7,19,31],[3583,991,433,151,127,61,37,13,223],4112),([3967,1213,607,3,5,7,19,31],[4111,3583,991,433,151,127,61,37,13,223],4112),([1213,607,3,5,7,19,31],[3967,3583,991,433,151,127,61,37,13,223],3968),([3967,3583,607,3,5,7,19,31],[1213,991,433,151,127,61,37,13,223],3968),([3583,607,3,5,7,19,31],[3967,1213,991,433,151,127,61,37,13,223],3968),([3967,607,3,5,7,19,31],[3583,1213,991,433,151,127,61,37,13,223],3968),([607,3,5,7,19,31],[3967,3583,1213,991,433,151,127,61,37,13,223],3968)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check213 : test f holes213 [607,3,5,7,19,31] [991,433,151,127,61,37,13,223] 992 tree213=true := by decide +kernel
private theorem branch213 {P : Finset ℕ} (C : Kernel P) (st : State P [607,3,5,7,19,31] [991,433,151,127,61,37,13,223] 992) : False := by
  apply sound C f holes213 _ tree213 _ _ _ st check213
  intro z hz
  simp only [holes213,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch218 C
  · exact branch225 C
  · exact branch228 C
  · exact branch237 C
  · exact branch242 C
  · exact branch245 C
  · exact branch253 C
  · exact branch258 C
  · exact branch264 C
  · exact branch269 C
private def tree280 : Tree := (.split 4111 .stop .stop)
private def holes280 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check280 : test f holes280 [3583,991,3,5,7,19,31] [1063,607,433,151,127,61,37,13,223] 3584 tree280=true := by decide +kernel
private theorem branch280 {P : Finset ℕ} (C : Kernel P) (st : State P [3583,991,3,5,7,19,31] [1063,607,433,151,127,61,37,13,223] 3584) : False := by
  apply sound C f holes280 _ tree280 _ _ _ st check280
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree289 : Tree := (.split 4111 .stop .stop)
private def holes289 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check289 : test f holes289 [3967,1063,3,5,7,19,31] [991,607,433,151,127,61,37,13,223] 3968 tree289=true := by decide +kernel
private theorem branch289 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,1063,3,5,7,19,31] [991,607,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes289 _ tree289 _ _ _ st check289
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree298 : Tree := (.split 4111 .stop .stop)
private def holes298 : List (List ℕ × List ℕ × ℕ) := []
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check298 : test f holes298 [3967,3583,3,5,7,19,31] [1063,991,607,433,151,127,61,37,13,223] 3968 tree298=true := by decide +kernel
private theorem branch298 {P : Finset ℕ} (C : Kernel P) (st : State P [3967,3583,3,5,7,19,31] [1063,991,607,433,151,127,61,37,13,223] 3968) : False := by
  apply sound C f holes298 _ tree298 _ _ _ st check298
  intro z hz
  exact False.elim (List.not_mem_nil hz)
private def tree272 : Tree := (.split 991 (.split 1063 (.move 2127 (.split 4111 .stop .stop)) (.move 2127 (.split 3583 (.hole 0) (.split 4111 .stop .stop)))) (.split 1063 (.move 2127 (.split 3967 (.hole 1) (.split 4111 .stop .stop))) (.move 2127 (.split 3583 (.split 3967 (.hole 2) (.split 4111 .stop .stop)) .stop))))
private def holes272 : List (List ℕ × List ℕ × ℕ) := [([3583,991,3,5,7,19,31],[1063,607,433,151,127,61,37,13,223],3584),([3967,1063,3,5,7,19,31],[991,607,433,151,127,61,37,13,223],3968),([3967,3583,3,5,7,19,31],[1063,991,607,433,151,127,61,37,13,223],3968)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check272 : test f holes272 [3,5,7,19,31] [607,433,151,127,61,37,13,223] 608 tree272=true := by decide +kernel
private theorem branch272 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7,19,31] [607,433,151,127,61,37,13,223] 608) : False := by
  apply sound C f holes272 _ tree272 _ _ _ st check272
  intro z hz
  simp only [holes272,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact branch280 C
  · exact branch289 C
  · exact branch298 C
private def tree1 : Tree := (.move 5 (.move 9 (.split 13 .stop (.move 27 (.split 37 .stop (.split 61 .stop (.move 123 (.split 127 .stop (.split 151 .stop (.move 303 (.split 433 (.split 607 (.split 1213 (.hole 0) (.hole 1)) (.hole 2)) (.split 607 (.split 991 (.hole 3) (.hole 4)) (.hole 5)))))))))))))
private def holes1 : List (List ℕ × List ℕ × ℕ) := [([1213,607,433,3,5,7,19,31],[151,127,61,37,13,223],1214),([607,433,3,5,7,19,31],[1213,151,127,61,37,13,223],1214),([433,3,5,7,19,31],[607,151,127,61,37,13,223],608),([991,607,3,5,7,19,31],[433,151,127,61,37,13,223],992),([607,3,5,7,19,31],[991,433,151,127,61,37,13,223],992),([3,5,7,19,31],[607,433,151,127,61,37,13,223],608)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check1 : test f holes1 [3,5,7,19,31] [223] 3 tree1=true := by decide +kernel
theorem branch1 {P : Finset ℕ} (C : Kernel P) (st : State P [3,5,7,19,31] [223] 3) : False := by
  apply sound C f holes1 _ tree1 _ _ _ st check1
  intro z hz
  simp only [holes1,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact branch19 C
  · exact branch101 C
  · exact branch131 C
  · exact branch146 C
  · exact branch213 C
  · exact branch272 C
end UnitaryLeaves.Search.Force223

namespace UnitaryLeaves
open Finset
private theorem initial {P : Finset ℕ} (C : Kernel P) {X : List ℕ} {y : ℕ}
    (ins : ∀ x ∈ X, x ∈ P) (nd : X.Nodup) (out : y ∉ P) : Search.State P X [y] 3 := by
  refine ⟨ins,nd,?_,?_⟩
  · simpa using out
  · intro q hq low
    have h := (C.prime q hq).1.two_le
    have ne := (C.prime q hq).2.1
    omega

theorem forced_prefix_five {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 256 ≤ padicValNat 2 n) (even : Even (n.factorization 257)) (dv : 5 ∣ n) : UnitaryLeaves.seed ⊆ UnitaryLeaves.simple257 n := by
  have he:=exponent_floor perf rep even
  let C:=actual perf rep ha he
  have p5 : 5 ∈ simple257 n :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide,dv,perf.2.ne'⟩⟩,by decide⟩
  have p3:=C.closure 3 (by decide) (by decide) (by decide) 5 p5 (by decide)
  have p7 : 7 ∈ simple257 n := by
    by_contra out
    apply Search.Force7.branch1 C (initial C ?_ (by decide) out)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  have p19 : 19 ∈ simple257 n := by
    by_contra out
    apply Search.Force19.branch1 C (initial C ?_ (by decide) out)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> assumption
  have p31 : 31 ∈ simple257 n := by
    by_contra out
    apply Search.Force31.branch1 C (initial C ?_ (by decide) out)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  have p223 : 223 ∈ simple257 n := by
    by_contra out
    apply Search.Force223.branch1 C (initial C ?_ (by decide) out)
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  intro x hx
  simp only [seed,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end UnitaryLeaves

/- Refined terminal weights, @jaredwilder, 160d235e. -/
/- The dyadic estimates below are credited to @physbuzz, adapted from five-case.lean. -/
namespace EventTail
open Finset

/-- Once the exponent of z is given, a dyadic interval allows only one
power of 2 multiplying it. -/
theorem fixed_odd_power {a b c k : ℕ}
    (ha : 2^k ≤ 2^a*c) (ha' : 2^a*c < 2^(k+1))
    (hb : 2^k ≤ 2^b*c) (hb' : 2^b*c < 2^(k+1)) : a=b := by
  have upper (a b : ℕ) (lo : 2^k ≤ 2^a*c) (up : 2^b*c < 2^(k+1)) : b ≤ a := by
    by_contra! h
    have bigger:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega))
    rw [pow_succ 2 a,pow_succ 2 k] at *
    nlinarith
  exact Nat.le_antisymm (upper b a hb ha') (upper a b ha hb')

theorem shell_card {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    b*Q.card ≤ k+b := by
  classical
  choose i j eq using (fun q : Q => shape q.val q.property)
  have bound (q : Q) : b*j q ≤ k := by
    have small : 2^(b*j q) < 2^(k+1) := calc
      _ = (2^b)^(j q) := pow_mul .. 
      _ ≤ z^(j q) := Nat.pow_le_pow_left hz _
      _ ≤ 2^(i q)*z^(j q) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = q.val+1 := (eq q).symm
      _ < _ := hi q q.property
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp small)
  let f : Q → Fin (k/b+1) := fun q => ⟨j q,Nat.lt_succ_of_le
    ((Nat.le_div_iff_mul_le hb).mpr (by simpa only [Nat.mul_comm] using bound q))⟩
  have inj : Function.Injective f := by
    intro q r e
    have ej : j q=j r := congrArg Fin.val e
    have Lq:=lo q q.property
    have Lr:=lo r r.property
    have Uq:=hi q q.property
    have Ur:=hi r r.property
    rw [eq q,ej] at Lq Uq
    rw [eq r] at Lr Ur
    have ei:=fixed_odd_power Lq Uq Lr Ur
    apply Subtype.ext
    have er:=eq r
    have eq':=eq q
    rw [ej,ei,←er] at eq'
    omega
  have size : Q.card ≤ k/b+1 := by simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj
  have scaled:=Nat.mul_le_mul_right b size
  have rem:=Nat.div_mul_le_self k b
  nlinarith only [scaled,rem]

/-- The reciprocal mass in one shell. -/
theorem shell_weight {z b k : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+1)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ ((k:ℚ)+b)/2^k := by
  have count:=shell_card hb hz Q shape lo hi
  have m : (∑ q ∈ Q, (1:ℚ)/((q:ℚ)+1)) ≤ (Q.card:ℚ)/2^k := calc
    _ ≤ ∑ _q ∈ Q, (1:ℚ)/2^k := sum_le_sum (fun q hq => by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lo q hq)
    _ = _ := by simp [div_eq_mul_inv]
  have bq : 0 ≤ (b:ℚ) := by positivity
  have scale:=mul_le_mul_of_nonneg_left m bq
  have cap : (b:ℚ)*Q.card ≤ k+b := by exact_mod_cast count
  calc
    _ ≤ b*((Q.card:ℚ)/2^k) := scale
    _ = ((b:ℚ)*Q.card)/2^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right cap (by positivity)


/-- Exact geometric majorant; the estimate is uniform in the upper shell. -/
theorem dyadic_partial {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (l k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j)
    (lo : ∀ q ∈ Q, 2^k ≤ q+1) (hi : ∀ q ∈ Q, q+1 < 2^(k+l)) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  induction l generalizing k Q with
  | zero =>
    have empty : Q=∅ := eq_empty_iff_forall_notMem.mpr (fun q h =>
      (not_lt_of_ge (lo q h)) (by simpa using hi q h))
    rw [empty,sum_empty,mul_zero]
    positivity
  | succ l ih =>
    classical
    let L:=Q.filter (fun q => q+1<2^(k+1))
    let H:=Q.filter (fun q => ¬q+1<2^(k+1))
    have low:=shell_weight hb hz L (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => lo q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)
    have high:=ih (k+1) H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => le_of_not_gt (mem_filter.mp h).2)
      (fun q h => by simpa only [show k+1+l=k+(l+1) by omega] using hi q (mem_filter.mp h).1)
    have total := sum_filter_add_sum_filter_not (s:=Q) (p:=fun q => q+1<2^(k+1))
      (f:=fun q => (1:ℚ)/((q:ℚ)+1))
    change (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) + (∑ q ∈ H, (1:ℚ)/((q:ℚ)+1)) = _ at total
    rw [←total,mul_add]
    apply (add_le_add low high).trans
    apply le_of_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem dyadic_tail {z b : ℕ} (hb : 0 < b) (hz : 2^b ≤ z) (k : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*z^j) (lo : ∀ q ∈ Q, 2^k ≤ q+1) :
    (b:ℚ)*(∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2*((k:ℚ)+b+1)/2^k := by
  apply dyadic_partial hb hz (Q.sup (fun q => q+2)) k Q shape lo
  intro q h
  have sup:=le_sup (f:=fun q : ℕ => q+2) h
  have strict:=Nat.lt_two_pow_self (n:=k+Q.sup (fun q => q+2))
  omega

/-- Union bound for products, with no assumption that the total is small. -/
theorem union_product (Q : Finset ℕ) (u : ℕ → ℚ) (bounds : ∀ q ∈ Q, 0 ≤ u q ∧ u q ≤ 1) :
    1-(∑ q ∈ Q, u q) ≤ ∏ q ∈ Q, (1-u q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q Q nq ih =>
    obtain ⟨zero,one⟩:=bounds q (mem_insert_self ..)
    have small := mul_le_mul_of_nonneg_left (ih (fun r h => bounds r (mem_insert_of_mem h))) (by linarith : 0 ≤ 1-u q)
    have pos : 0 ≤ ∑ r ∈ Q, u r := sum_nonneg (fun r h => (bounds r (mem_insert_of_mem h)).1)
    simp only [sum_insert nq,prod_insert nq]
    nlinarith only [small,mul_nonneg zero pos]

theorem mass257 (K : ℕ) (Q : Finset ℕ)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, 2^K ≤ q+1) (oddSize : ∀ q ∈ Q, 2 ≤ q)
    (good : (K:ℚ)+9 < 2*2^K) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤ (2*2^K)/(2*2^K-((K:ℚ)+9)) := by
  let u:=fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have sum:=dyadic_tail (b:=8) (by decide) (by decide : 2^8 ≤ 257) K Q shape lo
  have lower:=union_product Q u (fun q h => by
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
  have form : (∑ q ∈ Q, u q)=2*(∑ q ∈ Q, 1/((q:ℚ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    dsimp [u];ring
  rw [form] at lower
  have denom : (0:ℚ) < 2*2^K := by positivity
  have room : 0 < 2*2^K-((K:ℚ)+9) := by linarith
  have main : (2*2^K-((K:ℚ)+9))/(2*2^K) ≤ ∏ q ∈ Q, (1-u q) := by
    apply le_trans _ lower
    apply (div_le_iff₀ denom).mpr
    have s := (le_div_iff₀ (by positivity)).mp sum
    norm_num only [Nat.cast_ofNat] at s
    nlinarith only [s]
  have inv : (∏ q ∈ Q, (1-u q))*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1))=1 := by
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
    dsimp [u]
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith]
    ring
  have nonneg : 0 ≤ ∏ q ∈ Q, ((q:ℚ)+1)/(q-1) :=
    prod_nonneg (fun q h => by have pos : (2:ℚ) ≤ q := by exact_mod_cast oddSize q h
                               exact div_nonneg (by positivity) (by linarith))
  have both:=mul_le_mul_of_nonneg_right main nonneg
  rw [inv] at both
  apply (le_div_iff₀ room).mpr
  calc
    _ = ((2*2^K-((K:ℚ)+9))/(2*2^K)*(∏ q ∈ Q, ((q:ℚ)+1)/(q-1)))*(2*2^K) := by field_simp
    _ ≤ 1*(2*2^K) := mul_le_mul_of_nonneg_right both denom.le
    _ = _ := one_mul _


end EventTail

namespace EventTail
open Finset
def candidates : Finset ℕ := {4111,8191,16447,131071,263167,524287,528391,2113567,16842751,2147483647,2164293631,4311744511,558396211327}
def witnesses : List ℕ := [2,7,11,13,23,29,31,41,47,73,97,223,233,239,241,743,8353,65537,82549,84313]
def bad (q : ℕ) : Bool := witnesses.any fun r => decide (1 < r ∧ r < q ∧ r ∣ q)
theorem bad_not_prime {q : ℕ} (h : bad q = true) (hp : q.Prime) : False := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true hr
  rcases (Nat.dvd_prime hp).mp h3 with h | h <;> omega
def test (i j : ℕ) : Bool :=
  let q := 2^i*257^j-1
  if 2 < q ∧ 478 ≤ q+1 ∧ q+1 < 2^40 ∧ q%3=1 ∧ q%5≠4 ∧ q%7≠6 ∧ q≠257
  then decide (q ∈ candidates) || bad q else true
set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem enumeration_bool :
    (List.range 40).all (fun i => (List.range 5).all (test i)) = true := by decide +kernel
theorem enumeration (i : Fin 40) (j : Fin 5) :
    let q := 2^i.val*257^j.val-1
    2 < q → 478 ≤ q+1 → q+1 < 2^40 → q%3=1 → q%5≠4 → q%7≠6 → q≠257 →
    q ∈ candidates ∨ bad q = true := by
  intro q h2 hlo hhi h3 h5 h7 h257
  have h := List.all_eq_true.mp (List.all_eq_true.mp enumeration_bool i.val
    (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  change (if 2 < q ∧ 478 ≤ q+1 ∧ q+1 < 2^40 ∧ q%3=1 ∧ q%5≠4 ∧ q%7≠6 ∧ q≠257
    then decide (q ∈ candidates) || bad q else true) = true at h
  rw [if_pos ⟨h2,hlo,hhi,h3,h5,h7,h257⟩] at h
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using h

theorem covered {q : ℕ} (hp : q.Prime) (h2 : 2 < q)
    (shape : ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : 478 ≤ q+1) (hi : q+1 < 2^40)
    (h3 : q%3=1) (h5 : q%5≠4) (h7 : q%7≠6) (h257 : q≠257) :
    q ∈ candidates := by
  obtain ⟨i,j,he⟩ := shape
  have hi' : i < 40 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hhh : 2^i ≤ q+1 := by rw [he]; exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hj' : j < 5 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 257) h
    have hhh : 257^j ≤ q+1 := by rw [he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hh
    omega
  have h := enumeration ⟨i,hi'⟩ ⟨j,hj'⟩
  dsimp only at h
  rw [←he, Nat.add_sub_cancel] at h
  rcases h h2 lo hi h3 h5 h7 h257 with hm | hbad
  · exact hm
  · exact False.elim (bad_not_prime hbad hp)

theorem refined_mass (Q : Finset ℕ) (N : ℕ) (hN : 478 ≤ N+1)
    (shape : ∀ q ∈ Q, ∃ i j : ℕ, q+1=2^i*257^j)
    (lo : ∀ q ∈ Q, N≤q) (hp : ∀ q ∈ Q, q.Prime)
    (mod3 : ∀ q ∈ Q, q%3=1) (mod5 : ∀ q ∈ Q, q%5≠4)
    (mod7 : ∀ q ∈ Q, q%7≠6) (ne257 : ∀ q ∈ Q, q≠257) :
    (∏ q ∈ Q, ((q:ℚ)+1)/(q-1)) ≤
      (∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1)) *
      ((2*2^40:ℚ)/(2*2^40-49)) := by
  classical
  let L := Q.filter (fun q => q+1<2^40)
  let H := Q.filter (fun q => ¬q+1<2^40)
  have sub : L ⊆ candidates.filter (fun q => N≤q) := by
    intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    have hqN := lo q hq
    exact mem_filter.mpr ⟨covered (hp q hq) (by omega) (shape q hq)
      (by omega) hh (mod3 q hq) (mod5 q hq) (mod7 q hq) (ne257 q hq),hqN⟩
  have lower : (∏ q ∈ L, ((q:ℚ)+1)/(q-1)) ≤
      ∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro q hq
      have hqN := (mem_filter.mp (sub hq)).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      exact div_nonneg (by positivity) (by linarith)
    · intro q hq _
      have hqN := (mem_filter.mp hq).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      rw [le_div_iff₀ (by linarith)]
      linarith
  have upper : (∏ q ∈ H, ((q:ℚ)+1)/(q-1)) ≤ ((2*2^40:ℚ)/(2*2^40-49)) := by
    have h := mass257 40 H (fun q h => shape q (mem_filter.mp h).1)
      (fun q h => Nat.le_of_not_gt (mem_filter.mp h).2)
      (fun q h => (hp q (mem_filter.mp h).1).two_le) (by norm_num)
    norm_num at h ⊢
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q+1<2^40) (fun q => ((q:ℚ)+1)/(q-1))]
  exact mul_le_mul lower upper (Finset.prod_nonneg fun q h => by
    have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hp q (mem_filter.mp h).1).two_le
    exact div_nonneg (by positivity) (by linarith))
    (Finset.prod_nonneg fun q h => by
      have hqN := (mem_filter.mp h).2
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (show 2≤q by omega)
      exact div_nonneg (by positivity) (by linarith))
end EventTail

/- The original path lemma and child selection are from @adammcarter’s merged reduction; the refined frontier builds on @physbuzz’s frontier. -/
namespace EventTail
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_prime_shape (n : ℕ) (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p=2 ∨ p=257) : ∃ i j : ℕ, n=2^i*257^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · exact ⟨0,0,by simp [one]⟩
    let p:=n.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have dvd : p ∣ n := Nat.minFac_dvd n
    let k:=n/p
    have eqn : k*p=n := Nat.div_mul_cancel dvd
    have pos : 0<k := Nat.div_pos (Nat.le_of_dvd hn dvd) prime.pos
    obtain ⟨i,j,hij⟩:=ih k (Nat.div_lt_self hn prime.one_lt) pos
      (fun r hr rd => h r hr (rd.trans ⟨p,eqn.symm⟩))
    rcases h p prime dvd with hp|hp
    · exact ⟨i+1,j,by rw [←eqn,hij,hp,pow_succ]; ring⟩
    · exact ⟨i,j+1,by rw [←eqn,hij,hp,pow_succ]; ring⟩

/-- Unknown primes lie on disjoint paths. Each path either reaches a free
small prime or terminates at a dyadically sparse, 257-smooth successor. -/
theorem frontier_refined (P S F : Finset ℕ) (N : ℕ) (L : ℕ → ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r)
    (small : ∀ q ∈ P, q ∉ S → N ≤ q)
    (free : ∀ q ∈ P, q ∉ S → ∀ c ∈ P, c ∈ S → c ∣ q+1 → c ∈ F)
    (hN : 477 ≤ N)
    (lpos : ∀ c ∈ F, 2 ≤ L c)
    (anchor : ∀ q ∈ P, q ∉ S → ∀ c ∈ F, c ∣ q+1 → L c ≤ q)
    (m3 : ∀ q ∈ P, q ∉ S → q%3=1)
    (m5 : ∀ q ∈ P, q ∉ S → q%5≠4)
    (m7 : ∀ q ∈ P, q ∉ S → q%7≠6)
    (ne257 : ∀ q ∈ P, q≠257) :
    (∏ q ∈ P.filter (fun q => q ∉ S), (1+1/(q:ℚ))) ≤
      (∏ c ∈ F, ((L c:ℚ)+1)/(L c-1)) *
      ((∏ q ∈ candidates.filter (fun q => N≤q), ((q:ℚ)+1)/(q-1)) * ((2*2^40:ℚ)/(2*2^40-49))) := by
  classical
  obtain ⟨g,hg⟩:=exists_child ({257}:Finset ℕ)
  let U:=P.filter (fun q => q ∉ S)
  let R:=U.filter (fun q => g q ∉ U)
  let β:=fun q : ℕ => ((q:ℚ)+1)/(q-1)
  have up {q} (hq : q ∈ U) := (mem_filter.mp hq).1
  have outside {q} (hq : q ∈ U) := (mem_filter.mp hq).2
  have ru {q} (hq : q ∈ R) := (mem_filter.mp hq).1
  have child {q} (hq : q ∈ P) (hne : g q ≠ 1) :
      (g q).Prime ∧ g q≠2 ∧ g q≠257 ∧ g q ∈ P ∧ 2*g q ≤ q+1 := by
    obtain ⟨pr,ne2,ne⟩:=(hg q).2.2.1 hne
    have nz : g q ≠ 257 := by simpa using ne
    exact ⟨pr,ne2,nz,closure _ pr ne2 nz _ hq (hg q).1,
      two_mul_le pr ne2 (hP q hq).1 (hP q hq).2 (hg q).1⟩
  have neone {q} (hq : g q ∈ U) : g q ≠ 1 := (hP _ (up hq)).1.ne_one
  have inj {q r} (hq : q ∈ U) (hr : r ∈ U) (hne : g q ≠ 1) (eq : g q=g r) : q=r := by
    obtain ⟨pr,n2,nz,-⟩:=child (up hq) hne
    exact unique _ pr n2 nz _ (up hq) _ (up hr) (hg q).1 (eq ▸ (hg r).1)
  have path : (∏ q ∈ U, (1+1/(q:ℚ))) ≤ ∏ q ∈ R, β q := by
    apply path_bound g β U.card U rfl (fun q hq => (hP q (up hq)).1.pos)
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      have := pr.two_le
      omega
    · exact fun _ hq _ hr hgu eq => inj hq hr (neone hgu) eq
    · exact fun q hq => one_add_le_B (hP q (up hq)).1.two_le
    · intro q hq hgu
      obtain ⟨pr,-,-,-,hh⟩:=child (up hq) (neone hgu)
      exact B_step pr.two_le hh
  let A:=R.filter (fun q => g q≠1)
  let T:=R.filter (fun q => ¬g q≠1)
  have maps {q} (hq : q∈A) : g q ∈ F := by
    obtain ⟨hr,h1⟩ := mem_filter.mp hq
    have cp := (child (up (ru hr)) h1).2.2.2.1
    have cs : g q ∈ S := by
      by_contra no
      exact (mem_filter.mp hr).2 (mem_filter.mpr ⟨cp,no⟩)
    exact free q (up (ru hr)) (outside (ru hr)) _ cp cs (hg q).1
  have injA : Set.InjOn g (↑A : Set ℕ) := by
    intro q hq r hr eq
    exact inj (ru (mem_filter.mp hq).1) (ru (mem_filter.mp hr).1) (mem_filter.mp hq).2 eq
  have posB {q} (hq : q ∈ R) : 0 ≤ β q := by
    dsimp [β]
    have hh : (2:ℚ) ≤ q := by exact_mod_cast (hP _ (up (ru hq))).1.two_le
    exact div_nonneg (by positivity) (by linarith)
  have boundA : (∏ q ∈ A, β q) ≤ ∏ c ∈ F, β (L c) := by
    calc
      _ ≤ ∏ q ∈ A, β (L (g q)) := Finset.prod_le_prod
        (fun q h => posB (mem_filter.mp h).1)
        (fun q h => B_anti (lpos _ (maps h))
          (anchor q (up (ru (mem_filter.mp h).1)) (outside (ru (mem_filter.mp h).1)) _ (maps h) (hg q).1))
      _ = ∏ c ∈ A.image g, β (L c) := (Finset.prod_image (f:=fun c => β (L c)) injA).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro c hc
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
          exact maps hq
        · intro c hc
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
          have h2 : (2:ℚ) ≤ L (g q) := by exact_mod_cast lpos _ (maps hq)
          dsimp [β]
          exact div_nonneg (by positivity) (by linarith)
        · intro c hc _
          have h2 : (2:ℚ) ≤ L c := by exact_mod_cast lpos _ hc
          dsimp [β]
          rw [le_div_iff₀ (by linarith)]
          linarith
  have boundT : (∏ q ∈ T, β q) ≤
      (∏ q ∈ candidates.filter (fun q => N≤q), β q) * ((2*2^40:ℚ)/(2*2^40-49)) := by
    apply refined_mass T N (by omega)
    · intro q hq
      obtain ⟨hr,h1⟩ := mem_filter.mp hq
      apply two_prime_shape _ (by omega)
      intro p pr dv
      by_cases h2 : p=2
      · exact Or.inl h2
      · exact Or.inr (mem_singleton.mp ((hg q).2.1 (not_not.mp h1) p pr h2 dv))
    · exact fun q hq => small q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => (hP q (up (ru (mem_filter.mp hq).1))).1
    · exact fun q hq => m3 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => m5 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => m7 q (up (ru (mem_filter.mp hq).1)) (outside (ru (mem_filter.mp hq).1))
    · exact fun q hq => ne257 q (up (ru (mem_filter.mp hq).1))
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun q => g q≠1) β]
  exact mul_le_mul boundA boundT (prod_nonneg fun q h => posB (mem_filter.mp h).1)
    (prod_nonneg fun c hc => by
      have h2 : (2:ℚ) ≤ L c := by exact_mod_cast lpos _ hc
      try dsimp [β]
      exact div_nonneg (by positivity) (by linarith))

end EventTail

/- The next two alternatives in the 607 family. -/
/- The seven-prime 607 prefix forces exactly one of 3967 and 4111.
The finite prime cover and ownership lemmas are from @physbuzz. The terminal
bound is @jaredwilder's refinement. The supplier bounds only use p ≡ 1 mod 6. -/

namespace Tree257Branch607
open Finset UnitaryLeaves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem split_607 {P : Finset ℕ} (C : Kernel P) (hseed : seed ⊆ P) (h607 : 607 ∈ P) :
    (3967 ∈ P ∨ 4111 ∈ P) ∧ ¬(3967 ∈ P ∧ 4111 ∈ P) := by
  classical
  let W := insert 607 seed
  have hW : W ⊆ P := Finset.insert_subset h607 hseed
  constructor
  swap
  · rintro ⟨h3967,h4111⟩
    exact incompatible C (Finset.insert_subset h3967 (Finset.insert_subset h4111 hW)) (by decide +kernel)
  by_contra both
  have n3967 : 3967 ∉ P := fun h => both (Or.inl h)
  have n4111 : 4111 ∉ P := fun h => both (Or.inr h)
  let G : Finset ℕ := {3,5,7,19,31,223,607,8191,16381,16447,19423,37633,63487,131071}
  let F : Finset ℕ := {31,223,607,8191,16381,16447,19423,37633,63487,131071}
  let L : ℕ → ℕ := fun c => if c=8191 then 163819 else if c=16381 then 229333 else if c=19423 then 155383 else if c=37633 then 301063 else if c=63487 then 507895 else if c=131071 then 262141 else 131072
  have hcover := finite_cover C hseed
  have absent (r : ℕ) (hh : 2 ≤ wt (insert r W)) : r ∉ P :=
    fun hr => incompatible C (Finset.insert_subset hr hW) hh
  have owner19 (q : ℕ) (hq : q ∈ P) (hd : 19 ∣ q+1) : q=607 :=
    C.unique 19 (by norm_num) (by decide) (by decide) q hq 607 h607 hd (by decide)
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P) (q : ℕ)
      (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have n991 := absent 991 (by decide +kernel)
  have n1213 := absent 1213 (by decide +kernel)
  have n1783 := absent 1783 (by decide +kernel)
  have n7927 := non 991 (by norm_num) (by decide) (by decide) n991 7927 (by decide)
  have n7933 := non 3967 (by norm_num) (by decide) (by decide) n3967 7933 (by decide)
  have n8221 := non 4111 (by norm_num) (by decide) (by decide) n4111 8221 (by decide)
  have n19531 (h : 19531 ∈ P) : False := (by decide : 19531 ≠ 607) (owner19 19531 h (by decide))
  have n32887 := non 4111 (by norm_num) (by decide) (by decide) n4111 32887 (by decide)
  have n37657 := non 991 (by norm_num) (by decide) (by decide) n991 37657 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 := non 991 (by norm_num) (by decide) (by decide) n991 61441 (by decide)
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n75391 (h : 75391 ∈ P) : False := (by decide : 75391 ≠ 607) (owner19 75391 h (by decide))
  have n126943 := non 3967 (by norm_num) (by decide) (by decide) n3967 126943 (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n991 hq
    · exact n1213 hq
    · exact n1783 hq
    · exact n3967 hq
    · exact n4111 hq
    · exact n7927 hq
    · exact n7933 hq
    · exact hout (by decide)
    · exact n8221 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n19531 hq
    · exact n32887 hq
    · exact hout (by decide)
    · exact n37657 hq
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact hout (by decide)
    · exact n75391 hq
    · exact n126943 hq
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  have hfree (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (_hc : c ∈ P) (hg : c ∈ G)
      (hd : c ∣ q+1) : c ∈ F := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (spent_seed C hseed _ hq (fun h => hn (hsG h)) 3 (by decide) hd)
    · exact False.elim (spent_seed C hseed _ hq (fun h => hn (hsG h)) 5 (by decide) hd)
    · exact False.elim (spent_seed C hseed _ hq (fun h => hn (hsG h)) 7 (by decide) hd)
    · exact False.elim (hn (owner19 q hq hd ▸ (by decide : 607 ∈ G)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hanchor (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (hc : c ∈ F)
      (hd : c ∣ q+1) : L c ≤ q := by
    have hmin := hsmall q hq hn
    have h3 := (hmod q hq hn).1
    have hodd := (C.prime q hq).1.eq_two_or_odd.resolve_left (C.prime q hq).2.1
    have h6 : (q+1)%6=2 := by omega
    obtain ⟨k,hk⟩ := hd
    have hc1 : c%6=1 := by
      revert hc
      have claim : ∀ t ∈ F, t%6=1 := by decide
      exact claim c
    have hK : k%6=2 := by
      rw [hk,Nat.mul_mod,hc1,one_mul,Nat.mod_mod] at h6
      exact h6
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hmin
    · exact hmin
    · exact hmin
    · change 163819 ≤ q; omega
    · change 229333 ≤ q; omega
    · exact hmin
    · change 155383 ≤ q; omega
    · change 301063 ≤ q; omega
    · change 507895 ≤ q; omega
    · change 262141 ≤ q; omega
  let T : ℚ := (∏ c ∈ F, ((L c : ℚ)+1)/(L c-1)) *
    ((∏ q ∈ EventTail.candidates.filter (fun q => 131072≤q), ((q:ℚ)+1)/(q-1)) *
    ((2*2^40:ℚ)/(2*2^40-49)))
  have ht : wt (P.filter (fun p => p ∉ G)) ≤ T := by
    apply EventTail.frontier_refined P G F 131072 L (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
      C.closure C.unique hsmall hfree (by decide) _ hanchor
      (fun q h hn => (hmod q h hn).1) (fun q h hn => (hmod q h hn).2.1)
      (fun q h hn => (hmod q h hn).2.2) (fun q h => (C.prime q h).2.2)
    intro c hc
    exact (show ∀ t ∈ F, 2 ≤ L t by decide) c hc
  have cut (j : ℕ) (hn : j ∉ P) (hcheck : (1+(1:ℚ)/2^256)^2 * (wt (G.erase j) * T) < 2) : False := by
    have hsub : P.filter (fun p => p ∈ G) ⊆ G.erase j := by
      intro p hp
      obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hpP),hpG⟩
    have hh := mul_le_mul (wt_mono hsub) ht
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
    have heq := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ G) (fun p => 1+1/(p:ℚ))
    change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at heq
    rw [heq] at hh
    exact (not_lt_of_ge (C.lower.trans (mul_le_mul_of_nonneg_left hh (by positivity)))) hcheck
  by_cases p19423 : 19423 ∈ P
  · have n37633 : 37633 ∉ P := by
      intro p37633
      have bad := C.unique 607 (by norm_num) (by decide) (by decide)
        19423 p19423 37633 p37633 (by decide) (by decide)
      omega
    exact cut 37633 n37633 (by decide +kernel)
  · exact cut 19423 p19423 (by decide +kernel)

end Tree257Branch607

/- The compulsory 4111 and the next two alternatives in the 991/1783 family. -/
/-
# New necessary divisors in the 991 and 1783 branch of the 257 kernel

If a unitary-perfect number has 257 as its only repeated odd prime, the exponent
of 257 is even, and its simple primes contain 3, 5, 7, 19, 31, 223, 991 and
1783, then 4111 divides it, and at least one of 7927 and 8191 divides it.

The abstract kernel inequalities and the cover up to 131072 are due to
@physbuzz (1b30b0ad08b4545a45ab35622715be6c14c51e9a). The refined
path and terminal estimates come from @jaredwilder
(160d235eda325347fc4dbd8e0944763b140a7e1f). We adapt the first kernel's
numerical cap from 256 to 24. The original forced primes supply enough
factors of two to obtain this lower bound for every input.
-/
set_option maxRecDepth 8192
namespace Tree257Core24
open Finset UnitaryLeaves
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
structure Kernel24 (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q≠2 ∧ q≠257
  closure : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, c ∣ q+1 → c ∈ P
  unique : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ∀ r ∈ P, c ∣ q+1 → c ∣ r+1 → q=r
  square : ∀ c, c.Prime → c≠2 → c≠257 → ∀ q ∈ P, ¬c*c ∣ q+1
  lower : 2 ≤ (1+(1:ℚ)/2^24)^2 * wt P
  upper : wt P < 2

theorem incompatible24 {P W : Finset ℕ} (C : Kernel24 P) (hw : W ⊆ P)
    (check : 2 ≤ wt W) : False := (not_le_of_gt C.upper) (check.trans (wt_mono hw))


theorem actual24 {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 24 ≤ padicValNat 2 n) (he : 32 ≤ n.factorization 257) : Kernel24 (simple257 n) := by
  obtain ⟨hz,hs⟩:=simple_of_unique_repeated perf.2.ne' rep
  have zpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perf.2.ne'⟩
  obtain ⟨hp,E⟩:=kernel_balance_one perf zpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨s1,-,s3,-,-,s6,-⟩:=facts hp (prime_dvd_prime_pow (z:=257) (e:=n.factorization 257) (by norm_num)) E
  have hn {c : ℕ} (h : c≠257) : c ∉ ({257}:Finset ℕ) := by simpa using h
  have bal:=rat_balance _ _ _ hp E
  let x:=(1:ℚ)/2^(padicValNat 2 n)
  let y:=(1:ℚ)/257^(n.factorization 257)
  let cap:=(1:ℚ)/2^24
  change (1+x)*(1+y)*wt (simple257 n)=2 at bal
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have wtpos : 0<wt (simple257 n) := prod_pos (fun _ _ => by positivity)
  have xl : x ≤ cap := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have yl : y ≤ cap := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      (2:ℚ)^24 ≤ 257^32 := by norm_num
      _ ≤ 257^(n.factorization 257) := pow_le_pow_right₀ (by norm_num) he
  refine ⟨fun q h => ⟨(hp q h).1,(hp q h).2,fun eq => (mem_filter.mp h).2 (mem_singleton.mpr eq)⟩,
    fun c pr ne nz => s1 c pr ne (hn nz),fun c pr ne nz => s3 c pr ne (hn nz),
    fun c pr ne nz => s6 c pr ne (hn nz),?_,?_⟩
  · change 2 ≤ (1+cap)^2*wt (simple257 n)
    apply bal.symm.le.trans
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ wtpos.le
    exact mul_le_mul (add_le_add_right xl 1) (add_le_add_right yl 1) (by linarith only [yp]) (by linarith only [xp,xl])
  · have factor : 1<(1+x)*(1+y) := by nlinarith only [xp,yp,mul_pos xp yp]
    exact bal ▸ (by simpa only [one_mul] using (mul_lt_mul_of_pos_right factor wtpos))

theorem small_seed24 {P : Finset ℕ} (C : Kernel24 P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∈ seed ∨ 476 < q := by
  intro q h
  by_cases qs : q ∈ seed
  · exact Or.inl qs
  right
  by_contra! low
  apply incompatible24 (W:=insert q seed) C (insert_subset h sub)
  have hq : (0:ℚ)<q := by exact_mod_cast (C.prime q h).1.pos
  have w : wt seed=(262144:ℚ)/131347 := by decide +kernel
  have frac := one_div_le_one_div_of_le hq (show (q:ℚ)≤476 by exact_mod_cast low)
  calc
    (2:ℚ) ≤ (1+1/476)*((262144:ℚ)/131347) := by norm_num
    _ ≤ (1+1/(q:ℚ))*wt seed := by rw [w]; exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ = wt (insert q seed) := by simp only [wt,prod_insert qs]

theorem spent_seed24 {P : Finset ℕ} (C : Kernel24 P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ∉ seed → ∀ c : ℕ, c=3 ∨ c=5 ∨ c=7 → ¬c ∣ q+1 := by
  intro q hq out c choice cd
  rcases choice with rfl|rfl|rfl
  · have mem : 5 ∈ seed := by decide
    exact out ((C.unique 3 (by decide) (by decide) (by decide) q hq 5 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 19 ∈ seed := by decide
    exact out ((C.unique 5 (by decide) (by decide) (by decide) q hq 19 (sub mem) cd (by decide)) ▸ mem)
  · have mem : 223 ∈ seed := by decide
    exact out ((C.unique 7 (by decide) (by decide) (by decide) q hq 223 (sub mem) cd (by decide)) ▸ mem)

theorem finite_cover24 {P : Finset ℕ} (C : Kernel24 P) (sub : seed ⊆ P) :
    ∀ q ∈ P, q ≤ 131072 → q ∈ covered := by
  apply cover223 C.prime _ _ C.closure C.square
  · intro q hq
    exact (small_seed24 C sub q hq).imp_left (seed_iff q).mp
  · intro q hq out
    exact spent_seed24 C sub q hq (fun mem => out ((seed_iff q).mp mem))

theorem input_exponent {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (hs : seed ⊆ simple257 n) (h991 : 991 ∈ simple257 n) (h1783 : 1783 ∈ simple257 n) :
    24 ≤ padicValNat 2 n := by
  classical
  obtain ⟨hz,hsimp⟩ := simple_of_unique_repeated perf.2.ne' rep
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perf.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one perf hzpf (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := simple257 n
  change (2^(padicValNat 2 n)+1)*(1+257^(n.factorization 257))*(∏ p ∈ P, (p+1)) =
    2^(padicValNat 2 n+1)*257^(n.factorization 257)*∏ p ∈ P,p at E
  let W : Finset ℕ := insert 991 (insert 1783 seed)
  have hW : W ⊆ P := Finset.insert_subset h991 (Finset.insert_subset h1783 hs)
  have dv : 2^25 ∣ ∏ p ∈ P, (p+1) :=
    (show 2^25 ∣ ∏ p ∈ W, (p+1) by decide +kernel).trans (Finset.prod_dvd_prod_of_subset W P (fun p => p+1) hW)
  have de : 2^25 ∣ 2^(padicValNat 2 n + 1)*(257^(n.factorization 257)*∏ p ∈ P,p) := by
    rw [← mul_assoc]
    rw [← E]
    exact dv.mul_left _
  have coP : Nat.Coprime 2 (∏ p ∈ P,p) :=
    Nat.coprime_prod_right_iff.mpr (fun p h => (Nat.coprime_primes Nat.prime_two (hp p h).1).mpr (Ne.symm (hp p h).2))
  have co257 := Nat.Coprime.pow_right (n.factorization 257) (by decide : Nat.Coprime 2 257)
  have dd := (Nat.Coprime.pow_left 25 (co257.mul_right coP)).dvd_of_dvd_mul_right de
  have he := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dd
  omega

end Tree257Core24
namespace Tree257Branch991All
open Finset UnitaryLeaves Tree257Core24

private theorem anchor_of_table {p c l : ℕ} (hp : p.Prime) (hd : c ∣ p+1)
    (hfloor : 131072 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h7 : p % 7 ≠ 6)
    (hs : l < c*65) (cert : ∀ k : Fin 65, let x := c*k.val-1
      131072 ≤ x → x < l → x % 3 = 1 → x % 5 ≠ 4 → x % 7 ≠ 6 → UnitaryLeaves.composites x = true) : l ≤ p := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := hd
  have hkb : k < 65 := by
    by_contra! hkhi
    have h := Nat.mul_le_mul_left c hkhi
    omega
  have hform : c*k-1 = p := by omega
  have h := cert ⟨k,hkb⟩
  dsimp only at h
  rw [hform] at h
  exact UnitaryLeaves.false_of_composite hp (h hfloor hlt h3 h5 h7)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem forced_4111 {P : Finset ℕ} (C : Kernel24 P) (hseed : seed ⊆ P)
    (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (n607 : 607 ∉ P) : 4111 ∈ P := by
  classical
  by_contra n4111
  let G : Finset ℕ := ({3,5,7,19,31,223,991,1783,7927,8191,16381,16447,19531,37657,131071} : Finset ℕ)
  let F : Finset ℕ := ({19,991,1783,7927,8191,16381,16447,19531,37657,131071} : Finset ℕ)
  let L (c : ℕ) : ℕ := if c=8191 then 250000 else if 7927 ≤ c then (if c=16447 then 400000 else 500000) else 131072
  have hcover := finite_cover24 C hseed
  have owned (c r : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc257 : c≠257)
      (hr : r ∈ P) (hd : c ∣ r+1) (q : ℕ) (hq : q ∈ P) (dq : c ∣ q+1) : q=r :=
    C.unique c hc hc2 hc257 q hq r hr dq hd
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P)
      (q : ℕ) (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have n1213 := non 607 (by norm_num) (by decide) (by decide) n607 1213 (by decide)
  have n3967 (h : 3967 ∈ P) : False := (by decide : 3967 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 3967 h (by decide))
  have n7933 := non 3967 (by norm_num) (by decide) (by decide) n3967 7933 (by decide)
  have n8221 := non 4111 (by norm_num) (by decide) (by decide) n4111 8221 (by decide)
  have n19423 := non 607 (by norm_num) (by decide) (by decide) n607 19423 (by decide)
  have n32887 := non 4111 (by norm_num) (by decide) (by decide) n4111 32887 (by decide)
  have n37633 := non 607 (by norm_num) (by decide) (by decide) n607 37633 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 (h : 61441 ∈ P) : False := (by decide : 61441 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 61441 h (by decide))
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n63487 (h : 63487 ∈ P) : False := (by decide : 63487 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 63487 h (by decide))
  have n75391 (h : 75391 ∈ P) : False := (by decide : 75391 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 75391 h (by decide))
  have n126943 := non 3967 (by norm_num) (by decide) (by decide) n3967 126943 (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n607 hq
    · exact hout (by decide)
    · exact n1213 hq
    · exact hout (by decide)
    · exact n3967 hq
    · exact n4111 hq
    · exact hout (by decide)
    · exact n7933 hq
    · exact hout (by decide)
    · exact n8221 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n19423 hq
    · exact hout (by decide)
    · exact n32887 hq
    · exact n37633 hq
    · exact hout (by decide)
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact n63487 hq
    · exact n75391 hq
    · exact n126943 hq
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed24 C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  have hfree (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (_hc : c ∈ P) (hg : c ∈ G)
      (hd : c ∣ q+1) : c ∈ F := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 3 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 5 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 7 (by decide) hd)
    · decide
    · have he := owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 991 ∈ G)))
    · have he := owned 223 1783 (by norm_num) (by decide) (by decide) h1783 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 1783 ∈ G)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hanchor (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (hc : c ∈ F)
      (hd : c ∣ q+1) : L c ≤ q := by
    obtain ⟨h3,h5,h7⟩ := hmod q hq hn
    have hfloor := hsmall q hq hn
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hfloor
    · exact hfloor
    · exact hfloor
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
  let T : ℚ := (∏ c ∈ F, ((L c : ℚ)+1)/(L c-1)) *
    ((∏ q ∈ EventTail.candidates.filter (fun q => 131072≤q), ((q:ℚ)+1)/(q-1)) *
    ((2*2^40:ℚ)/(2*2^40-49)))
  have ht : wt (P.filter (fun p => p ∉ G)) ≤ T := by
    apply EventTail.frontier_refined P G F 131072 L (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
      C.closure C.unique hsmall hfree (by decide) _ hanchor
      (fun q h hn => (hmod q h hn).1) (fun q h hn => (hmod q h hn).2.1)
      (fun q h hn => (hmod q h hn).2.2) (fun q h => (C.prime q h).2.2)
    intro c hc
    simp only [L]
    split <;> first | decide | (split <;> first | decide | (split <;> decide))
  have cut (j : ℕ) (hn : j ∉ P) (hcheck : (1+(1:ℚ)/2^24)^2 * (wt (G.erase j) * T) < 2) : False := by
    have hsub : P.filter (fun p => p ∈ G) ⊆ G.erase j := by
      intro p hp
      obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hpP),hpG⟩
    have hh := mul_le_mul (wt_mono hsub) ht
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
    have heq := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ G) (fun p => 1+1/(p:ℚ))
    change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at heq
    rw [heq] at hh
    exact (not_lt_of_ge (C.lower.trans (mul_le_mul_of_nonneg_left hh (by positivity)))) hcheck
  by_cases h19531 : 19531 ∈ P
  · have h37657 : 37657 ∉ P := by
      intro hm
      have eq := owned 19 19531 (by decide) (by decide) (by decide) h19531 (by decide) 37657 hm (by decide)
      omega
    exact cut 37657 h37657 (by decide +kernel)
  · exact cut 19531 h19531 (by decide +kernel)

theorem forced_4111_actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 24 ≤ padicValNat 2 n) (he : Even (n.factorization 257))
    (hs : seed ⊆ simple257 n) (h991 : 991 ∈ simple257 n) (h1783 : 1783 ∈ simple257 n)
    (n607 : 607 ∉ simple257 n) : 4111 ∣ n := by
  have h := forced_4111 (actual24 perf rep ha (exponent_floor perf rep he)) hs h991 h1783 n607
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)

end Tree257Branch991All

namespace Tree257Branch991AllNext
open Finset UnitaryLeaves Tree257Core24

private theorem anchor_of_table {p c l : ℕ} (hp : p.Prime) (hd : c ∣ p+1)
    (hfloor : 131072 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h7 : p % 7 ≠ 6)
    (hs : l < c*65) (cert : ∀ k : Fin 65, let x := c*k.val-1
      131072 ≤ x → x < l → x % 3 = 1 → x % 5 ≠ 4 → x % 7 ≠ 6 → UnitaryLeaves.composites x = true) : l ≤ p := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := hd
  have hkb : k < 65 := by
    by_contra! hkhi
    have h := Nat.mul_le_mul_left c hkhi
    omega
  have hform : c*k-1 = p := by omega
  have h := cert ⟨k,hkb⟩
  dsimp only at h
  rw [hform] at h
  exact UnitaryLeaves.false_of_composite hp (h hfloor hlt h3 h5 h7)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem forced_next {P : Finset ℕ} (C : Kernel24 P) (hseed : seed ⊆ P)
    (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (n607 : 607 ∉ P) : 7927 ∈ P ∨ 8191 ∈ P ∨ 8221 ∈ P := by
  classical
  by_contra! absent
  obtain ⟨n7927,n8191,n8221⟩ := absent
  let G : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,16447,19531,32887,37657,131071} : Finset ℕ)
  let F : Finset ℕ := ({19,991,1783,4111,16447,19531,32887,37657,131071} : Finset ℕ)
  let L (c : ℕ) : ℕ := if c=8191 then 250000 else if 7927 ≤ c then (if c=16447 then 400000 else 500000) else 131072
  have hcover := finite_cover24 C hseed
  have owned (c r : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc257 : c≠257)
      (hr : r ∈ P) (hd : c ∣ r+1) (q : ℕ) (hq : q ∈ P) (dq : c ∣ q+1) : q=r :=
    C.unique c hc hc2 hc257 q hq r hr dq hd
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P)
      (q : ℕ) (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have n1213 := non 607 (by norm_num) (by decide) (by decide) n607 1213 (by decide)
  have n3967 (h : 3967 ∈ P) : False := (by decide : 3967 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 3967 h (by decide))
  have n7933 := non 3967 (by norm_num) (by decide) (by decide) n3967 7933 (by decide)
  have n16381 := non 8191 (by norm_num) (by decide) (by decide) n8191 16381 (by decide)
  have n19423 := non 607 (by norm_num) (by decide) (by decide) n607 19423 (by decide)
  have n37633 := non 607 (by norm_num) (by decide) (by decide) n607 37633 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 (h : 61441 ∈ P) : False := (by decide : 61441 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 61441 h (by decide))
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n63487 (h : 63487 ∈ P) : False := (by decide : 63487 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 63487 h (by decide))
  have n75391 (h : 75391 ∈ P) : False := (by decide : 75391 ≠ 991) (owned 31 991 (by decide) (by decide) (by decide) h991 (by decide) 75391 h (by decide))
  have n126943 := non 3967 (by norm_num) (by decide) (by decide) n3967 126943 (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n607 hq
    · exact hout (by decide)
    · exact n1213 hq
    · exact hout (by decide)
    · exact n3967 hq
    · exact hout (by decide)
    · exact n7927 hq
    · exact n7933 hq
    · exact n8191 hq
    · exact n8221 hq
    · exact n16381 hq
    · exact hout (by decide)
    · exact n19423 hq
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n37633 hq
    · exact hout (by decide)
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact n63487 hq
    · exact n75391 hq
    · exact n126943 hq
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed24 C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  have hfree (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (_hc : c ∈ P) (hg : c ∈ G)
      (hd : c ∣ q+1) : c ∈ F := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 3 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 5 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 7 (by decide) hd)
    · decide
    · have he := owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 991 ∈ G)))
    · have he := owned 223 1783 (by norm_num) (by decide) (by decide) h1783 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 1783 ∈ G)))
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hanchor (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (hc : c ∈ F)
      (hd : c ∣ q+1) : L c ≤ q := by
    obtain ⟨h3,h5,h7⟩ := hmod q hq hn
    have hfloor := hsmall q hq hn
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hfloor
    · exact hfloor
    · exact hfloor
    · exact hfloor
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
  let T : ℚ := (∏ c ∈ F, ((L c : ℚ)+1)/(L c-1)) *
    ((∏ q ∈ EventTail.candidates.filter (fun q => 131072≤q), ((q:ℚ)+1)/(q-1)) *
    ((2*2^40:ℚ)/(2*2^40-49)))
  have ht : wt (P.filter (fun p => p ∉ G)) ≤ T := by
    apply EventTail.frontier_refined P G F 131072 L (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
      C.closure C.unique hsmall hfree (by decide) _ hanchor
      (fun q h hn => (hmod q h hn).1) (fun q h hn => (hmod q h hn).2.1)
      (fun q h hn => (hmod q h hn).2.2) (fun q h => (C.prime q h).2.2)
    intro c hc
    simp only [L]
    split <;> first | decide | (split <;> first | decide | (split <;> decide))
  have cut (j : ℕ) (hn : j ∉ P) (hcheck : (1+(1:ℚ)/2^24)^2 * (wt (G.erase j) * T) < 2) : False := by
    have hsub : P.filter (fun p => p ∈ G) ⊆ G.erase j := by
      intro p hp
      obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hpP),hpG⟩
    have hh := mul_le_mul (wt_mono hsub) ht
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
    have heq := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ G) (fun p => 1+1/(p:ℚ))
    change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at heq
    rw [heq] at hh
    exact (not_lt_of_ge (C.lower.trans (mul_le_mul_of_nonneg_left hh (by positivity)))) hcheck
  by_cases h19531 : 19531 ∈ P
  · have h37657 : 37657 ∉ P := by
      intro hm
      have eq := owned 19 19531 (by decide) (by decide) (by decide) h19531 (by decide) 37657 hm (by decide)
      omega
    exact cut 37657 h37657 (by decide +kernel)
  · exact cut 19531 h19531 (by decide +kernel)

theorem forced_next_actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 24 ≤ padicValNat 2 n) (he : Even (n.factorization 257))
    (hs : seed ⊆ simple257 n) (h991 : 991 ∈ simple257 n) (h1783 : 1783 ∈ simple257 n)
    (n607 : 607 ∉ simple257 n) :
    7927 ∣ n ∨ 8191 ∣ n ∨ 8221 ∣ n := by
  have h := forced_next (actual24 perf rep ha (exponent_floor perf rep he)) hs h991 h1783 n607
  have dvd' (q : ℕ) (hq : q ∈ simple257 n) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  exact h.imp (dvd' _) (fun t => t.imp (dvd' _) (dvd' _))

end Tree257Branch991AllNext

namespace Tree257Branch991AllBinary
open Finset UnitaryLeaves Tree257Core24

private theorem anchor_of_table {p c l : ℕ} (hp : p.Prime) (hd : c ∣ p+1)
    (hfloor : 131072 ≤ p) (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h7 : p % 7 ≠ 6)
    (hs : l < c*65) (cert : ∀ k : Fin 65, let x := c*k.val-1
      131072 ≤ x → x < l → x % 3 = 1 → x % 5 ≠ 4 → x % 7 ≠ 6 → UnitaryLeaves.composites x = true) : l ≤ p := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := hd
  have hkb : k < 65 := by
    by_contra! hkhi
    have h := Nat.mul_le_mul_left c hkhi
    omega
  have hform : c*k-1 = p := by omega
  have h := cert ⟨k,hkb⟩
  dsimp only at h
  rw [hform] at h
  exact UnitaryLeaves.false_of_composite hp (h hfloor hlt h3 h5 h7)

private theorem anchor_smooth {P G F : Finset ℕ} (C : Kernel24 P)
    (small : ∀ p ∈ P, p ∉ G → 131072 ≤ p)
    (free : ∀ p ∈ P, p ∉ G → ∀ r ∈ P, r ∈ G → r ∣ p+1 → r ∈ F)
    {p c l : ℕ} (hp : p ∈ P) (hn : p ∉ G) (h3 : p%3=1) (h5 : p%5≠4) (h7 : p%7≠6)
    (hc : c.Prime) (hc2 : c≠2) (hc257 : c≠257) (hd : c ∣ p+1)
    (low : ∀ r ∈ F, r≠c → l < c*r) (hlimit : l < c*2048)
    (cert : ∀ i : Fin 11, ∀ j : Fin 2, let x := c*(2^i.val*257^j.val)-1
      131072 ≤ x → x < l → x%3=1 → x%5≠4 → x%7≠6 →
      (UnitaryLeaves.composites x || (x%67==0 && decide (67<x))) = true) : l ≤ p := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := hd
  have kp : 0<k := by
    by_contra! hkz
    have hzero : k=0 := by omega
    simp [hzero] at hk
  have kbound : k<2048 := by
    by_contra! h
    have := Nat.mul_le_mul_left c h
    omega
  have shape : ∀ r, r.Prime → r ∣ k → r=2 ∨ r=257 := by
    intro r hr hrk
    by_cases hr2 : r=2
    · exact Or.inl hr2
    by_cases hr257 : r=257
    · exact Or.inr hr257
    exfalso
    have dp : r ∣ p+1 := hk ▸ hrk.mul_left c
    have hrP := C.closure r hr hr2 hr257 p hp dp
    have hrle := Nat.le_of_dvd kp hrk
    have hrG : r ∈ G := by
      by_contra no
      have := small r hrP no
      omega
    have hrF := free p hp hn r hrP hrG dp
    by_cases he : r=c
    · subst r
      have hh : c*c ∣ p+1 := hk ▸ Nat.mul_dvd_mul_left c hrk
      exact C.square c hc hc2 hc257 p hp hh
    · have hupper := Nat.mul_le_mul_left c hrle
      have hlow := low r hrF he
      omega
  obtain ⟨i,j,hform⟩ := EventTail.two_prime_shape k kp shape
  have ib : i<11 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) h
    have hle : 2^i ≤ k := by rw [hform]; exact Nat.le_mul_of_pos_right _ (by positivity)
    norm_num at hpow
    omega
  have jb : j<2 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<257) h
    have hle : 257^j ≤ k := by rw [hform]; exact Nat.le_mul_of_pos_left _ (by positivity)
    norm_num at hpow
    omega
  have hx : c*(2^i*257^j)-1 = p := by rw [← hform]; omega
  have h := cert ⟨i,ib⟩ ⟨j,jb⟩
  dsimp only at h
  rw [hx] at h
  have test := h (small p hp hn) hlt h3 h5 h7
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  rcases test with comp|⟨dv,lt⟩
  · exact false_of_composite (C.prime p hp).1 comp
  · rcases (Nat.dvd_prime (C.prime p hp).1).mp (Nat.dvd_of_mod_eq_zero dv) with eq|eq <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem forced_binary {P : Finset ℕ} (C : Kernel24 P) (hseed : seed ⊆ P)
    (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (n607 : 607 ∉ P) : 7927 ∈ P ∨ 8191 ∈ P := by
  classical
  by_contra! absent
  obtain ⟨n7927,n8191⟩ := absent
  have h8221 := (Tree257Branch991AllNext.forced_next C hseed h991 h1783 n607).resolve_left n7927
  replace h8221 := h8221.resolve_left n8191
  let G : Finset ℕ := ({3,5,7,19,31,223,991,1783,4111,8221,16447,19531,37657,131071} : Finset ℕ)
  let F : Finset ℕ := ({19,991,1783,8221,16447,19531,37657,131071} : Finset ℕ)
  let FF : Finset ℕ := ({991,1783,8221,16447,19531,131071} : Finset ℕ)
  let L (c : ℕ) : ℕ := if c=8221 then 250000 else if 7927 ≤ c then (if c=16447 then 400000 else 500000) else 131072
  let LL (c : ℕ) : ℕ := if c=1783 then 200000 else if c=8221 then 250000 else if c=16447 then 2000000 else 1000000
  have hcover := finite_cover24 C hseed
  have owned (c r : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc257 : c≠257)
      (hr : r ∈ P) (hd : c ∣ r+1) (q : ℕ) (hq : q ∈ P) (dq : c ∣ q+1) : q=r :=
    C.unique c hc hc2 hc257 q hq r hr dq hd
  have non (c : ℕ) (hc : c.Prime) (ht : c≠2) (hm : c≠257) (hn : c ∉ P)
      (q : ℕ) (hd : c ∣ q+1) : q ∉ P := fun hq => hn (C.closure c hc ht hm q hq hd)
  have n1213 := non 607 (by norm_num) (by decide) (by decide) n607 1213 (by decide)
  have n3967 (h : 3967 ∈ P) : False := (by decide : 3967 ≠ 991) (owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) 3967 h (by decide))
  have n7933 := non 3967 (by norm_num) (by decide) (by decide) n3967 7933 (by decide)
  have n16381 := non 8191 (by norm_num) (by decide) (by decide) n8191 16381 (by decide)
  have n19423 := non 607 (by norm_num) (by decide) (by decide) n607 19423 (by decide)
  have n32887 (h : 32887 ∈ P) : False := (by decide : 32887 ≠ 8221) (owned 4111 8221 (by norm_num) (by decide) (by decide) h8221 (by decide) 32887 h (by decide))
  have n37633 := non 607 (by norm_num) (by decide) (by decide) n607 37633 (by decide)
  have n46093 := non 1213 (by norm_num) (by decide) (by decide) n1213 46093 (by decide)
  have n61441 (h : 61441 ∈ P) : False := (by decide : 61441 ≠ 991) (owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) 61441 h (by decide))
  have n63463 := non 7933 (by norm_num) (by decide) (by decide) n7933 63463 (by decide)
  have n63487 (h : 63487 ∈ P) : False := (by decide : 63487 ≠ 991) (owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) 63487 h (by decide))
  have n75391 (h : 75391 ∈ P) : False := (by decide : 75391 ≠ 991) (owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) 75391 h (by decide))
  have n126943 := non 3967 (by norm_num) (by decide) (by decide) n3967 126943 (by decide)
  have hsmall (q : ℕ) (hq : q ∈ P) (hout : q ∉ G) : 131072 ≤ q := by
    by_contra! hlt
    have hm := hcover q hq hlt.le
    simp only [UnitaryLeaves.covered,UnitaryLeaves.available,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact hout (by decide)
    · exact n607 hq
    · exact hout (by decide)
    · exact n1213 hq
    · exact hout (by decide)
    · exact n3967 hq
    · exact hout (by decide)
    · exact n7927 hq
    · exact n7933 hq
    · exact n8191 hq
    · exact hout (by decide)
    · exact n16381 hq
    · exact hout (by decide)
    · exact n19423 hq
    · exact hout (by decide)
    · exact n32887 hq
    · exact n37633 hq
    · exact hout (by decide)
    · exact n46093 hq
    · exact n61441 hq
    · exact n63463 hq
    · exact n63487 hq
    · exact n75391 hq
    · exact n126943 hq
    · exact hout (by decide)
  have hsG : seed ⊆ G := by decide
  have hmod (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) : q%3=1 ∧ q%5≠4 ∧ q%7≠6 := by
    have hs := spent_seed24 C hseed q hq (fun h => hn (hsG h))
    have h3 := hs 3 (by decide)
    have h5 := hs 5 (by decide)
    have h7 := hs 7 (by decide)
    have hmin := hsmall q hq hn
    have hnot0 : ¬3 ∣ q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (C.prime q hq).1).mp h
      omega
    omega
  have hfree (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (_hc : c ∈ P) (hg : c ∈ G)
      (hd : c ∣ q+1) : c ∈ F := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 3 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 5 (by decide) hd)
    · exact False.elim (spent_seed24 C hseed _ hq (fun h => hn (hsG h)) 7 (by decide) hd)
    · decide
    · have he := owned 31 991 (by norm_num) (by decide) (by decide) h991 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 991 ∈ G)))
    · have he := owned 223 1783 (by norm_num) (by decide) (by decide) h1783 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 1783 ∈ G)))
    · decide
    · decide
    · have he := owned 4111 8221 (by norm_num) (by decide) (by decide) h8221 (by decide) _ hq hd
      exact False.elim (hn (he ▸ (by decide : 8221 ∈ G)))
    · decide
    · decide
    · decide
    · decide
    · decide
  have hanchor (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (hc : c ∈ F)
      (hd : c ∣ q+1) : L c ≤ q := by
    obtain ⟨h3,h5,h7⟩ := hmod q hq hn
    have hfloor := hsmall q hq hn
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hfloor
    · exact hfloor
    · exact hfloor
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
    · exact anchor_of_table (C.prime q hq).1 hd hfloor h3 h5 h7 (by decide) (by decide +kernel)
  let tail : ℚ := (∏ q ∈ EventTail.candidates.filter (fun q => 131072≤q), ((q:ℚ)+1)/(q-1)) *
    ((2*2^40:ℚ)/(2*2^40-49))
  have cut (S D : Finset ℕ) (f : ℕ → ℕ) (sub : P.filter (fun q => q ∈ G) ⊆ S)
      (free : ∀ q ∈ P, q ∉ G → ∀ c ∈ P, c ∈ G → c ∣ q+1 → c ∈ D)
      (floor : ∀ c ∈ D, 2 ≤ f c)
      (anc : ∀ q ∈ P, q ∉ G → ∀ c ∈ D, c ∣ q+1 → f c ≤ q)
      (ck : (1+(1:ℚ)/2^24)^2 * (wt S * ((∏ c ∈ D, ((f c:ℚ)+1)/(f c-1))*tail)) < 2) : False := by
    have ht := EventTail.frontier_refined P G D 131072 f (fun q h => ⟨(C.prime q h).1,(C.prime q h).2.1⟩)
      C.closure C.unique hsmall free (by decide) floor anc
      (fun q h hn => (hmod q h hn).1) (fun q h hn => (hmod q h hn).2.1)
      (fun q h hn => (hmod q h hn).2.2) (fun q h => (C.prime q h).2.2)
    have hh := mul_le_mul (wt_mono sub) ht
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
      (by exact Finset.prod_nonneg (fun _ _ => by positivity))
    have heq := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ G) (fun p => 1+1/(p:ℚ))
    change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) = wt P at heq
    change wt (P.filter (fun p => p ∈ G)) * wt (P.filter (fun p => p ∉ G)) ≤ _ at hh
    rw [heq] at hh
    exact (not_lt_of_ge (C.lower.trans (mul_le_mul_of_nonneg_left hh (by positivity)))) ck
  have lpos (c : ℕ) : 2 ≤ L c := by
    simp only [L]
    split <;> first | decide | (split <;> first | decide | (split <;> decide))
  have block (c r : ℕ) (hc : c.Prime) (hc2 : c≠2) (hcz : c≠257) (hr : r ∈ P)
      (hrG : r ∈ G) (hd : c ∣ r+1) (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (dh : c ∣ q+1) : False :=
    hn ((owned c r hc hc2 hcz hr hd q hq dh) ▸ hrG)
  have h19531 : 19531 ∈ P := by
    by_contra hno
    by_cases h37657 : 37657 ∈ P
    · refine cut (G.erase 19531) ((F.erase 19).erase 991) L ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_erase.mpr ⟨fun he => hno (he ▸ hpP),hpG⟩
      · intro q hq hn c hc hg hd
        apply Finset.mem_erase.mpr
        constructor
        · rintro rfl
          exact block 991 37657 (by norm_num) (by decide) (by decide) h37657 (by decide) (by decide) q hq hn hd
        · refine Finset.mem_erase.mpr ⟨?_,hfree q hq hn c hc hg hd⟩
          rintro rfl
          exact block 19 37657 (by decide) (by decide) (by decide) h37657 (by decide) (by decide) q hq hn hd
      · exact fun c _ => lpos c
      · exact fun q hq hn c hc hd => hanchor q hq hn c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)) hd
      · decide +kernel
    · refine cut ((G.erase 19531).erase 37657) F L ?_ ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_erase.mpr ⟨fun he => h37657 (he ▸ hpP),
          Finset.mem_erase.mpr ⟨fun he => hno (he ▸ hpP),hpG⟩⟩
      · exact hfree
      · exact fun c _ => lpos c
      · exact hanchor
      · decide +kernel
  have n37657 (h : 37657 ∈ P) : False := (by decide : 37657 ≠ 19531)
    (owned 19 19531 (by decide) (by decide) (by decide) h19531 (by decide) 37657 h (by decide))
  have finalFree (q : ℕ) (hq : q ∈ P) (hn : q ∉ G) (c : ℕ) (hc : c ∈ P) (hg : c ∈ G)
      (hd : c ∣ q+1) : c ∈ FF := by
    have cf := hfree q hq hn c hc hg hd
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at cf
    rcases cf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (block 19 19531 (by decide) (by decide) (by decide) h19531 (by decide) (by decide) q hq hn hd)
    · decide
    · decide
    · decide
    · decide
    · decide
    · exact False.elim (n37657 hc)
    · decide
  refine cut (G.erase 37657) FF LL ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpP,hpG⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨fun he => n37657 (he ▸ hpP),hpG⟩
  · exact finalFree
  · intro c hc
    simp only [LL]
    split <;> first | decide | (split <;> first | decide | (split <;> decide))
  · intro q hq hn c hc hd
    obtain ⟨h3,h5,h7⟩ := hmod q hq hn
    simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
    · refine anchor_smooth C hsmall finalFree hq hn h3 h5 h7 (by norm_num) (by decide) (by decide) hd ?_ ?_ ?_
      · intro r hr hn
        simp only [FF,Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> first | contradiction | decide
      · decide
      · decide +kernel
  · decide +kernel

theorem forced_binary_actual {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (ha : 24 ≤ padicValNat 2 n) (he : Even (n.factorization 257))
    (hs : seed ⊆ simple257 n) (h991 : 991 ∈ simple257 n) (h1783 : 1783 ∈ simple257 n)
    (n607 : 607 ∉ simple257 n) : 7927 ∣ n ∨ 8191 ∣ n := by
  have h := forced_binary (actual24 perf rep ha (exponent_floor perf rep he)) hs h991 h1783 n607
  have dvd' (q : ℕ) (hq : q ∈ simple257 n) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  exact h.imp (dvd' _) (dvd' _)

end Tree257Branch991AllBinary

namespace Tree257Branch991All
open Finset UnitaryLeaves Tree257Core24

theorem required_divisors {n : ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257)
    (he : Even (n.factorization 257))
    (hs : seed ⊆ simple257 n) (h991 : 991 ∈ simple257 n) (h1783 : 1783 ∈ simple257 n) :
    4111 ∣ n ∧ (7927 ∣ n ∨ 8191 ∣ n) := by
  have ha := input_exponent perf rep hs h991 h1783
  have C := actual24 perf rep ha (exponent_floor perf rep he)
  have n607 : 607 ∉ simple257 n := by
    intro hm
    exact incompatible24 C (Finset.insert_subset hm (Finset.insert_subset h991 (Finset.insert_subset h1783 hs)))
      (by decide +kernel)
  exact ⟨forced_4111_actual perf rep ha he hs h991 h1783 n607,
    Tree257Branch991AllBinary.forced_binary_actual perf rep ha he hs h991 h1783 n607⟩

end Tree257Branch991All

/- Existence of the allocation. -/
/- Splitting a unitary-product identity between its two sources. -/
namespace Tree257

lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*257^e) :
    ∃ i j i' j' : ℕ, U=2^i*257^j ∧ V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*257^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*257^j)
  calc (2^i*257^j)*V = 2^b*257^e := E
       _ = (2^i*257^j)*(2^(b-i)*257^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*257^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*257^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠257 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV

end Tree257

/- Uniqueness from a single source. -/
/- A single source balance determines its simple support and both exponents. -/
namespace Tree257

lemma greatest_obstruction {p i j : ℕ} {A B : Finset ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hz : p ≠ 257) (notB : p ∉ B) (bprime : ∀ q ∈ B, q.Prime)
    (aodd : ∀ q ∈ A, Odd q) (atop : ∀ q ∈ A, q≤p) :
    ¬ p ∣ 2^i*257^j*(∏ q ∈ B,q)*(∏ q ∈ A,(q+1)) := by
  intro h
  rcases hp.dvd_mul.mp h with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact hz ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp (hp.dvd_of_dvd_pow h))
    · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
      have eq := (Nat.prime_dvd_prime_iff_eq hp (bprime q hq)).mp hd
      exact notB (eq ▸ hq)
  · obtain ⟨q,hq,hd⟩ := hp.prime.exists_mem_finset_dvd h
    have lo := Nat.le_of_dvd (Nat.succ_pos q) hd
    have hi := atop q hq
    have op := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have oq := Nat.odd_iff.mp (aodd q hq)
    have eq : q=p := by omega
    subst q
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp hd))

theorem source_unique {X Z : Finset ℕ} {U i j k l : ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p≠2 ∧ p≠257) (hz : ∀ p ∈ Z, p.Prime ∧ p≠2 ∧ p≠257)
    (bx : U*(∏ p ∈ X,(p+1))=2^i*257^j*(∏ p ∈ X,p))
    (bz : U*(∏ p ∈ Z,(p+1))=2^k*257^l*(∏ p ∈ Z,p)) : X=Z ∧ i=k ∧ j=l := by
  let I := X∩Z
  let A := X\I
  let B := Z\I
  have ix : I⊆X := Finset.inter_subset_left
  have iz : I⊆Z := Finset.inter_subset_right
  have pa t (h : t∈A) := hx t (Finset.mem_sdiff.mp h).1
  have pb t (h : t∈B) := hz t (Finset.mem_sdiff.mp h).1
  have dis : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩))
  have cross : 2^i*257^j*(∏ p ∈ A,p)*(∏ p ∈ B,(p+1)) =
      2^k*257^l*(∏ p ∈ B,p)*(∏ p ∈ A,(p+1)) := by
    have raw : (2^i*257^j*(∏ p ∈ X,p))*(∏ p ∈ Z,(p+1)) =
        (2^k*257^l*(∏ p ∈ Z,p))*(∏ p ∈ X,(p+1)) := by rw [← bx,← bz]; ring
    rw [← Finset.prod_sdiff (f:=fun p : ℕ => p) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p) iz,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) ix,
      ← Finset.prod_sdiff (f:=fun p : ℕ => p+1) iz] at raw
    have di : 0 < ∏ p ∈ I,p := Finset.prod_pos (fun p h => (hx p (ix h)).1.pos)
    have ni : 0 < ∏ p ∈ I,(p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos di ni)
    simpa only [A,B,mul_assoc,mul_left_comm,mul_comm] using raw
  have empty : ¬(A∪B).Nonempty := by
    intro nonempty
    let p := (A∪B).max' nonempty
    have pm : p∈A∪B := Finset.max'_mem _ _
    have top (q : ℕ) (hq : q∈A∪B) : q≤p := Finset.le_max' _ q hq
    rcases Finset.mem_union.mp pm with ha|hb
    · obtain ⟨prime,two,z⟩ := pa p ha
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) ha).mul_left (2^i*257^j)).mul_right (∏ q ∈ B,(q+1))
      rw [cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis ha)
        (fun q h => (pb q h).1) (fun q h => (pa q h).1.odd_of_ne_two (pa q h).2.1)
        (fun q h => top q (Finset.mem_union_left B h)) hd
    · obtain ⟨prime,two,z⟩ := pb p hb
      have hd := ((Finset.dvd_prod_of_mem (fun q : ℕ => q) hb).mul_left (2^k*257^l)).mul_right (∏ q ∈ A,(q+1))
      rw [← cross] at hd
      exact greatest_obstruction prime two z (Finset.disjoint_left.mp dis.symm hb)
        (fun q h => (pa q h).1) (fun q h => (pb q h).1.odd_of_ne_two (pb q h).2.1)
        (fun q h => top q (Finset.mem_union_right A h)) hd
  have eq : X=Z := by
    ext p
    constructor
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_left B (Finset.mem_sdiff.mpr ⟨h,fun hi => off (iz hi)⟩)⟩
    · intro h
      by_contra off
      exact empty ⟨p,Finset.mem_union_right A (Finset.mem_sdiff.mpr ⟨h,fun hi => off (ix hi)⟩)⟩
  subst Z
  have pos : 0 < ∏ p ∈ X,p := Finset.prod_pos (fun p h => (hx p h).1.pos)
  have equal_weights := Nat.eq_of_mul_eq_mul_right pos (bx.symm.trans bz)
  have factor (c d : ℕ) : (2^c*257^d).factorization =
      Finsupp.single 2 c + Finsupp.single 257 d := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Nat.prime_two.factorization_pow,
      (by norm_num : Nat.Prime 257).factorization_pow]
  have f := congrArg Nat.factorization equal_weights
  rw [factor,factor] at f
  have two := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have z := congrArg (fun g : ℕ →₀ ℕ => g 257) f
  exact ⟨rfl,by simpa using two,by simpa using z⟩

end Tree257

/- A bounded dyadic-source contribution bounds the entire odd block. -/
/- A bounded allocation of the repeated prime bounds the entire opposite side.
The external-factor bound is due to justusklocke-cloud (open-math-agents PR 19978). -/
namespace Tree257

theorem bounded_side (J : ℕ) : ∃ B : ℕ, ∀ (Y : Finset ℕ) (e i' j j' : ℕ),
    (∀ q ∈ Y, q.Prime ∧ q ≠ 2 ∧ q ≠ 257) → 0 < e → j ≤ J → j+j'=e →
    (257^e+1)*(∏ q ∈ Y, (q+1))=2^i'*257^j'*(∏ q ∈ Y, q) →
    257^e*(∏ q ∈ Y, q) ≤ B ∧ e ≤ B := by
  obtain ⟨B,hB⟩ := OMA.UnitaryCoreAudit.bounded_of_external (257^J)
  refine ⟨B,?_⟩
  intro Y e i' j j' hY he hj add bal
  let f := fun q : ℕ => if q=257 then 257^e else q
  have nmem : 257∉Y := fun h => (hY 257 h).2.2 rfl
  have f257 : f 257=257^e := if_pos rfl
  have fY (q : ℕ) (hq : q∈Y) : f q=q := if_neg (hY q hq).2.2
  have factors : (∏ q ∈ insert 257 Y, f q) = 257^e*(∏ q ∈ Y, q) := by
    rw [Finset.prod_insert nmem,f257,Finset.prod_congr rfl fY]
  have shifts : (∏ q ∈ insert 257 Y, (f q+1)) = (257^e+1)*(∏ q ∈ Y, (q+1)) := by
    rw [Finset.prod_insert nmem,f257,Finset.prod_congr rfl (fun q hq => congrArg (·+1) (fY q hq))]
  have odd_ge (q : ℕ) (hq : q∈insert 257 Y) : Odd (f q) ∧ 3 ≤ f q := by
    rcases Finset.mem_insert.mp hq with rfl|hq
    · rw [f257]
      exact ⟨(show Odd (257:ℕ) by decide).pow, (by decide : 3≤257).trans (Nat.le_pow he)⟩
    · rw [fY q hq]
      obtain ⟨hp,h2,_⟩ := hY q hq
      exact ⟨hp.odd_of_ne_two h2,by have := hp.two_le; omega⟩
  have div : (∏ q ∈ insert 257 Y, f q) ∣ 257^j*∏ q ∈ insert 257 Y, (f q+1) := by
    rw [factors,shifts,bal]
    refine ⟨2^i',?_⟩
    rw [← add,pow_add]
    ring
  have bound := hB _ f (257^j) odd_ge (by positivity) (Nat.pow_le_pow_right (by decide) hj) div
  rw [factors] at bound
  have prod_pos : 0 < ∏ q ∈ Y, q := Finset.prod_pos fun q hq => (hY q hq).1.pos
  exact ⟨bound,(e.lt_pow_self (by decide : 1<257)).le.trans ((Nat.le_mul_of_pos_right _ prod_pos).trans bound)⟩

theorem bounded_allocation_iff {ι : Type*} (Y : ι → Finset ℕ) (e i' j j' : ι → ℕ)
    (hY : ∀ k, ∀ q ∈ Y k, q.Prime ∧ q ≠ 2 ∧ q ≠ 257)
    (he : ∀ k, 0 < e k) (add : ∀ k, j k + j' k = e k)
    (bal : ∀ k, (257^(e k)+1)*(∏ q ∈ Y k, (q+1)) =
      2^(i' k)*257^(j' k)*(∏ q ∈ Y k, q)) :
    (∃ J : ℕ, ∀ k, j k ≤ J) ↔ (∃ B : ℕ, ∀ k, e k ≤ B) := by
  constructor
  · rintro ⟨J,hJ⟩
    obtain ⟨B,hB⟩ := bounded_side J
    exact ⟨B, fun k => (hB _ _ _ _ _ (hY k) (he k) (hJ k) (add k) (bal k)).2⟩
  · rintro ⟨B,hB⟩
    exact ⟨B,fun k => (Nat.le_add_right (j k) (j' k)).trans ((add k) ▸ hB k)⟩

end Tree257

/- Exact bounds for the normalized 257-power. -/
set_option maxRecDepth 8192
namespace Tree257
open Finset

/-- The contribution of the simple odd factors in one source component. -/
def weight (T : Finset ℕ) : ℚ := ∏ t ∈ T, (1 + 1 / (t : ℚ))

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j).log2

lemma weight_mono {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T := by
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))

lemma weight_pos (T : Finset ℕ) : 0 < weight T := prod_pos (fun _ _ => by positivity)

lemma weight_one_le (T : Finset ℕ) : 1 ≤ weight T := by
  simpa [weight] using (weight_mono (S:=∅) (T:=T) (empty_subset T))

lemma pool_ratio {S : Finset ℕ} {u t : ℕ} (pos : ∀ p ∈ S, 0 < p)
    (bal : u * (∏ p ∈ S, (p+1)) = t * (∏ p ∈ S, p)) :
    (u : ℚ) * weight S = t := by
  have den : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast pos p hp
  have rat := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at rat
  have w : weight S = (∏ p ∈ S, ((p : ℚ)+1)) / ∏ p ∈ S, (p : ℚ) := by
    rw [weight, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have nonzero : (p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [w, ← mul_div_assoc]
  exact (div_eq_iff den.ne').mpr rat

/-- A prime dividing the successor of a vertex belongs to the same source component. -/
lemma same_pool {S : Finset ℕ} {u i j c q : ℕ}
    (prime : ∀ p ∈ S, p.Prime) (bal : u * (∏ p ∈ S, (p+1)) = 2^i * 257^j * ∏ p ∈ S,p)
    (hc : c.Prime) (h2 : c ≠ 2) (hz : c ≠ 257) (hq : q ∈ S) (edge : c ∣ q+1) : c ∈ S := by
  have h := (edge.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq)).mul_left u
  rw [bal] at h
  rcases hc.dvd_mul.mp h with hd|hp
  · rcases hc.dvd_mul.mp hd with h|h
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)))
    · exact False.elim (hz ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)))
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hc (prime p hp)).mp hd).symm ▸ hp

/-- Each normalized source sits strictly between its assigned prefix weight and twice
    the reciprocal of the complementary prefix weight. The normalization is forced. -/
theorem pool_phase {X Y : Finset ℕ} {a e i j i' j' : ℕ}
    (xp : ∀ p ∈ X, 0 < p) (yp : ∀ p ∈ Y, 0 < p)
    (bx : (2^a+1) * (∏ p ∈ X,(p+1)) = 2^i*257^j*(∏ p ∈ X,p))
    (by' : (257^e+1) * (∏ p ∈ Y,(p+1)) = 2^i'*257^j'*(∏ p ∈ Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    i ≤ a ∧ (257^j).log2 = a-i ∧ weight X < phase j ∧ phase j * weight Y < 2 := by
  have x := pool_ratio xp bx
  have y := pool_ratio yp by'
  push_cast at x y
  have xw := weight_one_le X
  have yw := weight_one_le Y
  have x0 := weight_pos X
  have y0 := weight_pos Y
  have ysmall : (257 : ℚ)^e < 2^i' * 257^j' := by nlinarith [mul_nonneg (show 0 ≤ (257:ℚ)^e by positivity) (sub_nonneg.mpr yw)]
  have ip : 0 < i' := by
    by_contra! h
    have hi0 : i'=0 := by omega
    rw [← hj, pow_add, hi0, pow_zero, one_mul] at ysmall
    have ysm : (257:ℚ)^j * 257^j' < 1 * 257^j' := by simpa using ysmall
    have small := lt_of_mul_lt_mul_right ysm (by positivity : 0 ≤ (257 : ℚ)^j')
    exact (not_lt_of_ge (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 257))) small
  have ia : i ≤ a := by omega
  let d := a-i
  have ad : a=i+d := by dsimp [d]; omega
  have id' : i'=d+1 := by dsimp [d]; omega
  rw [ad, pow_add] at x
  rw [← hj, pow_add, id'] at y
  have xle : (2:ℚ)^d * weight X < 257^j := by
    apply lt_of_mul_lt_mul_left (a:=(2:ℚ)^i) _ (by positivity)
    nlinarith only [x,x0]
  have yle : (257:ℚ)^j * weight Y < 2^(d+1) := by
    apply lt_of_mul_lt_mul_right (a:=(257:ℚ)^j') _ (by positivity)
    nlinarith only [y,y0]
  have lo : (2 : ℚ)^d ≤ 257^j := le_trans (by simpa using (mul_le_mul_of_nonneg_left xw (by positivity : 0 ≤ (2:ℚ)^d))) xle.le
  have up : (257 : ℚ)^j < 2^(d+1) := lt_of_le_of_lt (by simpa using (mul_le_mul_of_nonneg_left yw (by positivity : 0 ≤ (257:ℚ)^j))) yle
  have nd : (257^j).log2 = d := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast lo) (by exact_mod_cast up)
  refine ⟨ia,nd,?_,?_⟩ <;> rw [phase,nd]
  · apply (lt_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm (weight X)] using xle
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    simpa [pow_succ,mul_comm] using yle

end Tree257

/- Integer certificates for rational intervals. -/
namespace Tree257
open Finset

/-- Strict rational bounds for the normalized power, checked with integer products. -/
def insideWindow (loN loD hiN hiD j : ℕ) : Bool :=
  let z := 257^j
  let t := 2^z.log2
  decide (loN*t < loD*z ∧ hiD*z < hiN*t)

theorem window_lower {j K loN loD hiN hiD : ℕ} (D : 0 < loD) (E : 0 < hiD)
    (low : (loN:ℚ)/loD < phase j) (high : phase j < (hiN:ℚ)/hiD)
    (cert : (List.range K).all (fun k => !(insideWindow loN loD hiN hiD k)) = true) : K ≤ j := by
  by_contra! small
  have s := List.all_eq_true.mp cert j (List.mem_range.mpr small)
  have d1 : (0 : ℚ) < loD := by exact_mod_cast D
  have d2 : (0 : ℚ) < hiD := by exact_mod_cast E
  have t : (0 : ℚ) < 2^(257^j).log2 := by positivity
  have L := (div_lt_div_iff₀ d1 t).mp low
  have H := (div_lt_div_iff₀ t d2).mp high
  rw [mul_comm ((257:ℚ)^j)] at L H
  have ok : insideWindow loN loD hiN hiD j = true := by
    apply decide_eq_true
    exact ⟨by exact_mod_cast L, by exact_mod_cast H⟩
  simp [ok] at s

theorem window_of_clusters {X Y L R : Finset ℕ} {j : ℕ} {lo hi : ℚ}
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (lsub : L ⊆ X) (rsub : R ⊆ Y) (lower : weight L = lo) (upper : hi * weight R = 2) :
    lo < phase j ∧ phase j < hi := by
  refine ⟨lower ▸ (weight_mono lsub).trans_lt lb,?_⟩
  apply lt_of_mul_lt_mul_right (a:=weight R) _ (weight_pos R).le
  rw [upper]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (weight_mono rsub) (by unfold phase; positivity)) ub

end Tree257

/- The three indivisible chains in each branch. -/
namespace Tree257
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem cluster607 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p607 : 607 ∈ T) : ({607,19,5,3} : Finset ℕ) ⊆ T := by
  have p19 := closed 19 607 (by norm_num) (by decide) (by decide) p607 (by decide)
  have p5 := closed 5 19 (by norm_num) (by decide) (by decide) p19 (by decide)
  have p3 := closed 3 5 (by norm_num) (by decide) (by decide) p5 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> assumption

private theorem cluster223 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p223 : 223 ∈ T) : ({223,7} : Finset ℕ) ⊆ T := by
  have p7 := closed 7 223 (by norm_num) (by decide) (by decide) p223 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl <;> assumption

private theorem cluster31 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p31 : 31 ∈ T) : ({31} : Finset ℕ) ⊆ T := by
  simpa using p31

private theorem cluster3967 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p3967 : 3967 ∈ T) : ({3967,31} : Finset ℕ) ⊆ T := by
  have p31 := closed 31 3967 (by norm_num) (by decide) (by decide) p3967 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl <;> assumption

private theorem cluster19 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p19 : 19 ∈ T) : ({19,5,3} : Finset ℕ) ⊆ T := by
  have p5 := closed 5 19 (by norm_num) (by decide) (by decide) p19 (by decide)
  have p3 := closed 3 5 (by norm_num) (by decide) (by decide) p5 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

private theorem cluster1783 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p1783 : 1783 ∈ T) : ({1783,223,7} : Finset ℕ) ⊆ T := by
  have p223 := closed 223 1783 (by norm_num) (by decide) (by decide) p1783 (by decide)
  have p7 := closed 7 223 (by norm_num) (by decide) (by decide) p223 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

private theorem cluster991 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p991 : 991 ∈ T) : ({991,31} : Finset ℕ) ⊆ T := by
  have p31 := closed 31 991 (by norm_num) (by decide) (by decide) p991 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl <;> assumption

/-- Integer comparisons certify every assignment of the three forced chains. -/
theorem branch607_exponent {P X Y : Finset ℕ} {j : ℕ}
    (cover : ∀ p ∈ P, p∈X ∨ p∈Y)
    (closedX : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X)
    (closedY : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y)
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (p607 : 607∈P) (p223 : 223∈P) (p31 : 31∈P) : 186 ≤ j := by
  have s0 := (cover 607 p607).imp (cluster607 closedX) (cluster607 closedY)
  have s1 := (cover 223 p223).imp (cluster223 closedX) (cluster223 closedY)
  have s2 := (cover 31 p31).imp (cluster31 closedX) (cluster31 closedY)
  rcases s0 with s0|s0 <;> rcases s1 with s1|s1 <;> rcases s2 with s2|s2
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(8388608:ℚ)/4196191) (hi:=(2:ℚ)/1) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) s2) (Finset.empty_subset Y)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=8388608) (loD:=4196191) (hiN:=2) (hiD:=1)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(262144:ℚ)/135361) (hi:=(31:ℚ)/16) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) (Finset.union_subset (Finset.empty_subset Y) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=262144) (loD:=135361) (hiN:=31) (hiD:=16)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32768:ℚ)/18817) (hi:=(223:ℚ)/128) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s2) (Finset.union_subset (Finset.empty_subset Y) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=32768) (loD:=18817) (hiN:=223) (hiD:=128)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1024:ℚ)/607) (hi:=(6913:ℚ)/4096) lb ub
      (Finset.union_subset (Finset.empty_subset X) s0) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=1024) (loD:=607) (hiN:=6913) (hiD:=4096)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(8192:ℚ)/6913) (hi:=(607:ℚ)/512) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s1) s2) (Finset.union_subset (Finset.empty_subset Y) s0)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=8192) (loD:=6913) (hiN:=607) (hiD:=512)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(256:ℚ)/223) (hi:=(18817:ℚ)/16384) lb ub
      (Finset.union_subset (Finset.empty_subset X) s1) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=256) (loD:=223) (hiN:=18817) (hiD:=16384)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32:ℚ)/31) (hi:=(135361:ℚ)/131072) lb ub
      (Finset.union_subset (Finset.empty_subset X) s2) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=32) (loD:=31) (hiN:=135361) (hiD:=131072)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1:ℚ)/1) (hi:=(4196191:ℚ)/4194304) lb ub
      (Finset.empty_subset X) (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=186) (loN:=1) (loD:=1) (hiN:=4196191) (hiD:=4194304)
      (by decide) (by decide) lo hi (by decide +kernel)

/-- Integer comparisons certify every assignment of the three forced chains. -/
theorem branch3967_exponent {P X Y : Finset ℕ} {j : ℕ}
    (cover : ∀ p ∈ P, p∈X ∨ p∈Y)
    (closedX : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X)
    (closedY : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y)
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (p607 : 607∈P) (p223 : 223∈P) (p3967 : 3967∈P) : 391 ≤ j := by
  have s0 := (cover 607 p607).imp (cluster607 closedX) (cluster607 closedY)
  have s1 := (cover 223 p223).imp (cluster223 closedX) (cluster223 closedY)
  have s2 := (cover 3967 p3967).imp (cluster3967 closedX) (cluster3967 closedY)
  rcases s0 with s0|s0 <;> rcases s1 with s1|s1 <;> rcases s2 with s2|s2
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1073741824:ℚ)/536977087) (hi:=(2:ℚ)/1) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) s2) (Finset.empty_subset Y)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=1073741824) (loD:=536977087) (hiN:=2) (hiD:=1)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(262144:ℚ)/135361) (hi:=(3967:ℚ)/2048) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) (Finset.union_subset (Finset.empty_subset Y) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=262144) (loD:=135361) (hiN:=3967) (hiD:=2048)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(4194304:ℚ)/2407969) (hi:=(223:ℚ)/128) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s2) (Finset.union_subset (Finset.empty_subset Y) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=4194304) (loD:=2407969) (hiN:=223) (hiD:=128)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1024:ℚ)/607) (hi:=(884641:ℚ)/524288) lb ub
      (Finset.union_subset (Finset.empty_subset X) s0) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=1024) (loD:=607) (hiN:=884641) (hiD:=524288)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1048576:ℚ)/884641) (hi:=(607:ℚ)/512) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s1) s2) (Finset.union_subset (Finset.empty_subset Y) s0)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=1048576) (loD:=884641) (hiN:=607) (hiD:=512)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(256:ℚ)/223) (hi:=(2407969:ℚ)/2097152) lb ub
      (Finset.union_subset (Finset.empty_subset X) s1) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=256) (loD:=223) (hiN:=2407969) (hiD:=2097152)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(4096:ℚ)/3967) (hi:=(135361:ℚ)/131072) lb ub
      (Finset.union_subset (Finset.empty_subset X) s2) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=4096) (loD:=3967) (hiN:=135361) (hiD:=131072)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1:ℚ)/1) (hi:=(536977087:ℚ)/536870912) lb ub
      (Finset.empty_subset X) (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=391) (loN:=1) (loD:=1) (hiN:=536977087) (hiD:=536870912)
      (by decide) (by decide) lo hi (by decide +kernel)

/-- Integer comparisons certify every assignment of the three forced chains. -/
theorem branch991_exponent {P X Y : Finset ℕ} {j : ℕ}
    (cover : ∀ p ∈ P, p∈X ∨ p∈Y)
    (closedX : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X)
    (closedY : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y)
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (p19 : 19∈P) (p1783 : 1783∈P) (p991 : 991∈P) : 44 ≤ j := by
  have s0 := (cover 19 p19).imp (cluster19 closedX) (cluster19 closedY)
  have s1 := (cover 1783 p1783).imp (cluster1783 closedX) (cluster1783 closedY)
  have s2 := (cover 991 p991).imp (cluster991 closedX) (cluster991 closedY)
  rcases s0 with s0|s0 <;> rcases s1 with s1|s1 <;> rcases s2 with s2|s2
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(67108864:ℚ)/33572107) (hi:=(2:ℚ)/1) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) s2) (Finset.empty_subset Y)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=67108864) (loD:=33572107) (hiN:=2) (hiD:=1)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(65536:ℚ)/33877) (hi:=(991:ℚ)/512) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) (Finset.union_subset (Finset.empty_subset Y) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=65536) (loD:=33877) (hiN:=991) (hiD:=512)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32768:ℚ)/18829) (hi:=(1783:ℚ)/1024) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s2) (Finset.union_subset (Finset.empty_subset Y) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=32768) (loD:=18829) (hiN:=1783) (hiD:=1024)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32:ℚ)/19) (hi:=(1766953:ℚ)/1048576) lb ub
      (Finset.union_subset (Finset.empty_subset X) s0) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=32) (loD:=19) (hiN:=1766953) (hiD:=1048576)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(2097152:ℚ)/1766953) (hi:=(19:ℚ)/16) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s1) s2) (Finset.union_subset (Finset.empty_subset Y) s0)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=2097152) (loD:=1766953) (hiN:=19) (hiD:=16)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(2048:ℚ)/1783) (hi:=(18829:ℚ)/16384) lb ub
      (Finset.union_subset (Finset.empty_subset X) s1) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=2048) (loD:=1783) (hiN:=18829) (hiD:=16384)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1024:ℚ)/991) (hi:=(33877:ℚ)/32768) lb ub
      (Finset.union_subset (Finset.empty_subset X) s2) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=1024) (loD:=991) (hiN:=33877) (hiD:=32768)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1:ℚ)/1) (hi:=(33572107:ℚ)/33554432) lb ub
      (Finset.empty_subset X) (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=1) (loD:=1) (hiN:=33572107) (hiD:=33554432)
      (by decide) (by decide) lo hi (by decide +kernel)

end Tree257

/- Application to a unitary-perfect number. -/
/- Two-source restrictions for the unitary-perfect 257 family. -/
set_option maxRecDepth 8192
namespace Tree257
open Finset UnitaryLeaves

/-- Separate the two sources of the simple primes. The allocation satisfies an
explicit logarithmic relation and gives effective lower bounds in each surviving branch. -/
theorem source_profile {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (large : 256 ≤ padicValNat 2 n) (even : Even (n.factorization 257)) (five : 5 ∣ n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := simple257 n
    ∃ (X : Finset ℕ) (j : ℕ), X ⊆ P ∧ 44 ≤ j ∧ j ≤ e ∧ (257^j).log2 ≤ a ∧
      (2^a+1)*(∏ p ∈ X, (p+1)) = 2^(a-(257^j).log2)*257^j*(∏ p ∈ X,p) ∧
      (257^e+1)*(∏ p ∈ P \ X, (p+1)) = 2^((257^j).log2+1)*257^(e-j)*(∏ p ∈ P \ X,p) ∧
      (607 ∈ P → 186 ≤ j ∧ ((3967 ∈ P ∨ 4111 ∈ P) ∧ ¬(3967 ∈ P ∧ 4111 ∈ P)) ∧
        (3967 ∈ P → 391 ≤ j)) ∧
      (607 ∉ P → 991 ∈ P ∧ 1783 ∈ P ∧ 4111 ∈ P ∧ (7927 ∣ n ∨ 8191 ∣ n)) := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := simple257 n
  change ∃ (X : Finset ℕ) (j : ℕ), X ⊆ P ∧ _
  have seedP : seed ⊆ P := forced_prefix_five perfect rep large even five
  have C : Kernel P := actual perfect rep large (exponent_floor perfect rep even)
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated perfect.2.ne' rep
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hz,perfect.2.ne'⟩
  obtain ⟨_, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have balance : (2^a+1)*(257^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p) := by
    change (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*(∏ p ∈ P,p) at E
    rwa [Nat.add_comm 1 (257^e)] at E
  obtain ⟨X,hX,i,j,i',j',bx,by',hi,hj⟩ := allocation C.prime balance
  let Y := P \ X
  have hY : Y ⊆ P := sdiff_subset
  have pX (q : ℕ) (h : q∈X) := (C.prime q (hX h)).1
  have pY (q : ℕ) (h : q∈Y) := (C.prime q (hY h)).1
  obtain ⟨ia,hd,lb,ub⟩ := pool_phase (X:=X) (Y:=Y) (fun q h => (pX q h).pos)
    (fun q h => (pY q h).pos) bx by' hi hj
  have cover (q : ℕ) (hq : q∈P) : q ∈ X ∨ q ∈ Y := by
    by_cases x : q ∈ X
    · exact Or.inl x
    · exact Or.inr (mem_sdiff.mpr ⟨hq,x⟩)
  have cx : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X :=
    fun _ _ hp h2 hz hq h => same_pool pX bx hp h2 hz hq h
  have cy : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y :=
    fun _ _ hp h2 hz hq h => same_pool pY by' hp h2 hz hq h
  have p19 := seedP (show 19 ∈ seed by decide)
  have p223 := seedP (show 223 ∈ seed by decide)
  have p31 := seedP (show 31 ∈ seed by decide)
  have on607 (p : 607∈P) : 186 ≤ j ∧ ((3967 ∈ P ∨ 4111 ∈ P) ∧ ¬(3967 ∈ P ∧ 4111 ∈ P)) ∧ (3967∈P → 391≤j) :=
    ⟨branch607_exponent cover cx cy lb ub p p223 p31, Tree257Branch607.split_607 C seedP p,
      fun r => branch3967_exponent cover cx cy lb ub p p223 r⟩
  have on991 (p : 607∉P) : 991 ∈ P ∧ 1783 ∈ P ∧ 4111 ∈ P ∧ (7927∣n ∨ 8191∣n) ∧ 44 ≤ j := by
    have split := (residual_alternatives perfect rep large (exponent_floor perfect rep even) seedP).1
    obtain ⟨u,v⟩ := split.resolve_left p
    obtain ⟨four,either⟩ := Tree257Branch991All.required_divisors perfect rep even seedP u v
    have fourP : 4111 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by norm_num,four,perfect.2.ne'⟩⟩,by decide⟩
    exact ⟨u,v,fourP,either,branch991_exponent cover cx cy lb ub p19 v u⟩
  have small : 44 ≤ j := by
    by_cases p : 607∈P
    · exact (by decide : 44 ≤ 186).trans (on607 p).1
    · exact (on991 p).2.2.2.2
  have ri : a - (257^j).log2 = i := by omega
  have ri' : (257^j).log2 + 1 = i' := by omega
  have rj : e-j = j' := by omega
  have eqX : (2^a+1)*(∏ p ∈ X, (p+1)) = 2^(a-(257^j).log2)*257^j*(∏ p ∈ X,p) := by rwa [ri]
  have eqY : (257^e+1)*(∏ p ∈ P \ X, (p+1)) = 2^((257^j).log2+1)*257^(e-j)*(∏ p ∈ P \ X,p) := by rwa [ri',rj]
  exact ⟨X,j,hX,small,by omega,by omega,eqX,eqY,on607,fun h => ⟨(on991 h).1,(on991 h).2.1,(on991 h).2.2.1,(on991 h).2.2.2.1⟩⟩

end Tree257

#print axioms Tree257.source_unique
#print axioms Tree257.bounded_side
#print axioms Tree257Branch607.split_607
#print axioms Tree257Branch991All.required_divisors
#print axioms Tree257.source_profile
