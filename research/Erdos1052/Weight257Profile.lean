import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity

/-!
# Arithmetic restrictions for a repeated prime 257 with 5 present

We connect PR #45660's unique dyadic source to the full balance. A prime
divisor of the 257-source and the unique supplier of 3 exclude the first nine
possible positive two-adic valuations of the 257-exponent. A fixed cofactor
of 2^2056+1 then forces the dyadic seed to contribute exactly one 257.

The support estimates use the formal prime-path bounds from the accepted
ancestor, based on S. W. Graham's method for unitary perfect numbers.
The resulting inequalities apply to every hypothetical solution in this step.
-/

/- Two bounds and an exact valuation formula for the weight of 257 allocated
to the dyadic source. Both sources and their uniqueness are from PR #45660. -/
namespace OMA.Weight257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique unique_allocation dyadic_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem dyadic_limits {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(257^e+1)*(∏ p∈P,(p+1))=2^(a+1)*257^e*(∏ p∈P,p))
    (sub : X⊆P)
    (eq : (2^a+1)*(∏ p∈X,(p+1))=2^i*257^j*(∏ p∈X,p)) :
    j≤e ∧ 8*j≤a := by
  obtain ⟨Z,zP,k,l,k',l',ez,ec,kt,lt,_⟩ := unique_allocation pr E
  obtain ⟨_,_,jl⟩ := source_unique (fun p hp => pr p (sub hp)) (fun p hp => pr p (zP hp)) eq ez
  obtain ⟨da,_,_⟩ := dyadic_index (fun p hp => (pr p (zP hp)).1.pos)
    (fun p hp => (pr p (mem_sdiff.mp hp).1).1.pos) ez ec kt lt
  have expo : 2^(8*l) ≤ 257^l := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) l
  have logs : 8*l≤(257^l).log2 := (Nat.le_log2 (by positivity)).mpr expo
  omega

theorem seed_valuation {a : ℕ} (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 + (a/8).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have odd : Odd (a/8) := by rw [Nat.odd_iff]; omega
  have decomp : a = 8*(a/8) := by omega
  have poweq : (2:ℕ)^a = 256^(a/8) := by
    calc 2^a = 2^(8*(a/8)) := congrArg (fun k : ℕ => 2^k) decomp
         _ = 256^(a/8) := by rw [pow_mul]; rfl
  have lte := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,poweq]
  simpa only [one_pow,show padicValNat 257 (256+1) = 1 by decide +kernel] using lte

theorem weight_formula {a i j : ℕ} {X : Finset ℕ} (ha : a%16=8)
    (pr : ∀p∈X,p.Prime ∧ p≠257)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    j = 1 + (a/8).factorization 257 + ∑p∈X,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈X) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈X) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈X) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp hd).symm)
  have off2 : (2^i:ℕ).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow hd))
  have ev := congrArg (fun n : ℕ => n.factorization 257) eq
  change ((2^a+1)*(∏p∈X,(p+1))).factorization 257 =
    (2^i*257^j*(∏p∈X,p)).factorization 257 at ev
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed_valuation ha,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,off2,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at ev
  omega

theorem original_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hf : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) ∧ 5∈P ∧ 0<e ∧
      (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated h.2.ne' unique
  obtain ⟨prime,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hd,h.2.ne'⟩) (by decide) simple
  refine ⟨?_,?_,hz.factorization_pos_of_dvd h.2.ne' hd,?_⟩
  · intro p hp
    exact ⟨(prime p hp).1,(prime p hp).2,by simpa using (mem_filter.mp hp).2⟩
  · exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_five,hf,h.2.ne'⟩⟩,by decide⟩
  · simpa only [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] using bal

/-- A uniform bound on the smaller source index already bounds the requested weight. -/
theorem bounded_of_min {B : ℕ}
    (small : ∀ (a e : ℕ) (P : Finset ℕ), a%16=8 → 0<e → Even e →
      (∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) → 5∈P →
      (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) → min a e ≤ B) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1.H1 := by
  refine ⟨B,?_⟩
  intro n h unique h8 even h5
  dsimp only
  intro X sub i j eq
  obtain ⟨pr,m5,ep,bal⟩ := original_balance h unique h5
  obtain ⟨je,ja⟩ := dyadic_limits pr bal sub eq
  have bounds := small _ _ _ h8 ep even pr m5 bal
  omega

end OMA.Weight257

/- A multiple of 1024 is necessary for the even 257-adic index.
Each eliminated two-adic class has an explicit divisor of 257^e+1. The
normalized factor balance allows only 5 to supply a factor of 3. -/
namespace OMA.Weight257Sieve
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow exists_prime_mod3)

theorem double_index {e d q : ℕ} (h : d ∣ e) (wit : q ∣ 257^d+1)
    (ban : ¬q∣257^e+1) : 2*d ∣ e := by
  obtain ⟨k,ek⟩ := h
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨n,hn⟩ := ev
    exact ⟨n,by rw [ek,hn]; ring⟩
  · exfalso
    apply ban
    rw [ek,pow_mul]
    exact wit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^d) 1)

theorem thousand_twenty_four {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P, p.Prime ∧ p≠2) (m5 : 5∈P) (even : Even e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    1024 ∣ e := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,uniq,_,_,_,seed,_⟩ := facts pr hK bal
  have off (p : ℕ) (h5 : p≠5) (edge : 3∣p+1) : p∉P := by
    intro mem
    exact h5 (uniq 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide))
  have direct (p : ℕ) (prime : p.Prime) (h2 : p≠2) (hz : p∉({257}:Finset ℕ))
      (h5 : p≠5) (edge : 3∣p+1) : ¬p∣257^e+1 :=
    fun div => off p h5 edge (seed p prime h2 hz div)
  have indirect (p c : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p∉({257}:Finset ℕ))
      (pc : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ)) (c5 : c≠5)
      (bad : 3∣c+1) (edge : c∣p+1) : ¬p∣257^e+1 :=
    fun div => off c c5 bad (child c pc c2 cz p (seed p pp p2 pz div) edge)
  have no25 : ¬25∣257^e+1 := by
    intro h
    exact S_sq pr hK bal Nat.prime_five (by decide) (by decide)
      ((h.mul_left (2^a+1)).mul_right (∏p∈P,(p+1)))
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := double_index d2 (by decide +kernel : 25∣257^2+1) no25
  have d8 : 8∣e := double_index d4 (by decide +kernel : 17∣257^4+1)
    (direct 17 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d16 : 16∣e := double_index d8 (by decide +kernel : 1601∣257^8+1)
    (direct 1601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d32 : 32∣e := double_index d16 (by decide +kernel : 25409∣257^16+1)
    (direct 25409 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d64 : 64∣e := double_index d32 (by decide +kernel : 65537∣257^32+1)
    (direct 65537 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d128 : 128∣e := double_index d64 (by decide +kernel : 769∣257^64+1)
    (indirect 769 11 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d256 : 256∣e := double_index d128 (by decide +kernel : 7681∣257^128+1)
    (indirect 7681 23 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d512 : 512∣e := double_index d256 (by decide +kernel : 25601∣257^256+1)
    (direct 25601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d1024 : 1024∣e := double_index d512 (by decide +kernel : 40961∣257^512+1)
    (direct 40961 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact d1024

/-- If 257 divided a, the fixed cofactor of 2^2056+1 would supply a
second simple prime congruent to two modulo three, besides 5. -/
theorem seed_has_one_copy {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (m5 : 5∈P) (ha : a%16=8)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ¬257∣a := by
  rintro ⟨k,ak⟩
  have phi : a=2056*(2*(k/16)+1) := by omega
  let C : ℕ := (2^2056+1)/(257^2)
  have residue : C%3=2 := by decide +kernel
  have two : ¬2∣C := by decide +kernel
  have five : ¬5∣C := by decide +kernel
  have special : ¬257∣C := by decide +kernel
  have divides : C∣2^2056+1 := ⟨257^2,by decide +kernel⟩
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 C residue
  have p2 : p≠2 := by rintro rfl; exact two pd
  have p5 : p≠5 := by rintro rfl; exact five pd
  have pz : p∉({257}:Finset ℕ) := by
    intro mem
    exact special ((mem_singleton.mp mem) ▸ pd)
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,seed,unique,_⟩ := facts pr hK bal
  have odd : Odd (2*(k/16)+1) := ⟨k/16,rfl⟩
  have extend : 2^2056+1 ∣ 2^a+1 := by
    rw [phi,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2056) 1
  have mem := seed p pp p2 pz (pd.trans (divides.trans extend))
  exact p5 (unique 3 (by decide) (by decide) (by decide) p mem 5 m5 (by omega) (by decide))

end OMA.Weight257Sieve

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

/- Uniform weight certificates for the branch with one repeated odd prime 257.
The finite path and root estimates are from the accepted ancestor by @studer.
The concrete certificate forces at least one of 13, 19, 31 when 5 is present. -/

namespace OMA.Weight257Profiles
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- The two classes of roots, for any weights dominated by the path weight at
each leaf. Only the four small Mersenne weights enter the resulting bound. -/
theorem roots {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ) (w : ℕ → ℚ)
    (pr : ∀ p∈L, p.Prime ∧ p≠2)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ))
    (pw : ∀ p∈L, 0<w p ∧ w p≤B p)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    ∏ p∈L,w p ≤ ((w 3*w 7*w 31*w 127)*(2048/2047))*((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (hp : p∈M) : p∈L := (Finset.mem_filter.mp hp).1
  have hzp (p : ℕ) (hp : p∈Z) : p∈L := (Finset.mem_filter.mp hp).1
  have hM := mersenne_bound w M (fun p hp => (pr p (hm p hp)).1)
    (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => pw p (hm p hp)) small
  have hZ : (∏ p∈Z,w p) ≤ ((z:ℚ)/(z-3)) := by
    calc _ ≤ ∏p∈Z,B p := Finset.prod_le_prod (fun p hp => (pw p (hzp p hp)).1.le)
                          (fun p hp => (pw p (hzp p hp)).2)
         _ ≤ _ := by
           have h := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
             zleaf_form hz (by omega) (pr p (hzp p hp)).1 (pr p (hzp p hp)).2
               (leaf p (hzp p hp)) (Finset.mem_filter.mp hp).2)
           simpa using h
  have split : (∏p∈M,w p)*(∏p∈Z,w p) = ∏p∈L,w p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←split]
  obtain ⟨p3,p7,p31,p127⟩ := small
  exact mul_le_mul hM hZ (Finset.prod_nonneg fun p hp => (pw p (hzp p hp)).1.le) (by positivity)

set_option maxRecDepth 3000 in
/-- Any admissible path-weight certificate bounds the exact balance. -/
theorem certificate {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257}:Finset ℕ) → c' ∣ p+1 → c≤c') →
      w c≠B c → A c*w p≤w c)
    (small : 1≤w 3 ∧ 1≤w 7 ∧ 1≤w 31 ∧ 1≤w 127) :
    (2:ℚ) ≤ (257/256*(258/257))*(((w 3*w 7*w 31*w 127)*(2048/2047))*(257/254)) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  have pw (p : ℕ) (hp : p∈L) : 0<w p ∧ w p≤B p := by
    refine ⟨lt_of_lt_of_le ?_ (bounds p (sub hp)).1,(bounds p (sub hp)).2⟩
    unfold A
    positivity
  have rh := roots (z:=257) (by decide) (by decide) L w (fun p hp => pr p (sub hp)) leaf pw small
  rw [show (((257:ℕ):ℚ) / (((257:ℕ):ℚ)-3)) = (257/254:ℚ) by norm_num] at rh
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
  exact ineq.trans (mul_le_mul left rh (Finset.prod_nonneg fun p hp => (pw p hp).1.le) (by norm_num))

private def w (p : ℕ) : ℚ :=
  if p=3 then (8/5)*(80/78) else if p=5 then (6/5)*(80/78)
  else if p=7 then (8/7)*(84/82) else if p=31 then 1 else B p

set_option maxRecDepth 3000 in
/-- One of the three small primes belongs to every support in the 5-branch. -/
theorem thirteen_nineteen_or_thirtyone {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ p∈P,p.Prime ∧ p≠2) (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    13∈P ∨ 19∈P ∨ 31∈P := by
  classical
  by_contra! missing
  obtain ⟨no13,no19,no31⟩ := missing
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have h3 (p : ℕ) (hp : p∈P) (h : 3∣p+1) : p=5 :=
    unique 3 (by decide) (by decide) (by decide) p hp 5 h5 h (by decide)
  have no31' {p : ℕ} (hp : p∈P) : p≠31 := fun h => no31 (h ▸ hp)
  have hb (p : ℕ) (hp : p∈P) : A p≤w p ∧ w p≤B p := by
    rcases eq_or_ne p 3 with rfl|n3
    · norm_num [w,A,B]
    rcases eq_or_ne p 5 with rfl|n5
    · norm_num [w,A,B]
    rcases eq_or_ne p 7 with rfl|n7
    · norm_num [w,A,B]
    simpa only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hp)] using
      And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (B p))
  have floor5 (p : ℕ) (hp : p∈P) (edge : 5∣p+1) : 79≤p := by
    by_contra! sm
    have table : ∀ x : Fin 79, x.val.Prime → 5∣x.val+1 → x.val=19 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no19 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have floor7 (p : ℕ) (hp : p∈P) (edge : 7∣p+1) : 83≤p := by
    by_contra! sm
    have table : ∀ x : Fin 83, x.val.Prime → 7∣x.val+1 → x.val=13 ∨ 3∣x.val+1 := by decide +kernel
    obtain h|h := table ⟨p,sm⟩ (pr p hp).1 edge
    · exact no13 (h ▸ hp)
    · have pp := h3 p hp h
      subst p
      norm_num at edge
  have proof := certificate pr ha he balance w hb (fun p hp c hc edge _ special => by
    rcases eq_or_ne c 3 with rfl|n3
    · rw [h3 p hp edge]
      norm_num [A,B,w]
    rcases eq_or_ne c 5 with rfl|n5
    · have bound := ((hb p hp).2).trans (B_anti (a:=79) (by decide) (floor5 p hp edge))
      rw [show w 5=(6/5:ℚ)*(80/78) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    rcases eq_or_ne c 7 with rfl|n7
    · have bound := ((hb p hp).2).trans (B_anti (a:=83) (by decide) (floor7 p hp edge))
      rw [show w 7=(8/7:ℚ)*(84/82) by norm_num [w]]
      norm_num [A,B] at bound ⊢
      linarith
    · exact (special (by simp only [w,if_neg n3,if_neg n5,if_neg n7,if_neg (no31' hc)])).elim)
    (by norm_num [w,B])
  norm_num [w,B] at proof

end OMA.Weight257Profiles

namespace OMA.Weight257
open Finset

theorem total_weight {a e : ℕ} {P : Finset ℕ} (ep : 0<e)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p))
    (seed : (2^a+1).factorization 257=1) :
    e=1+∑p∈P,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈P) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈P) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈P) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (pr p h).2.2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp d).symm)
  have two : ((2:ℕ)^(a+1)).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow d))
  have other : (257^e+1).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd
      (fun d => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp d))
  have val := congrArg (fun n : ℕ => n.factorization 257) bal
  change ((2^a+1)*(257^e+1)*(∏p∈P,(p+1))).factorization 257 =
    (2^(a+1)*257^e*(∏p∈P,p)).factorization 257 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed,other,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,two,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

/-- Restrictions on both source exponents and on every dyadic allocation in the given step. -/
theorem actual_profile {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h8 : padicValNat 2 n %16=8) (even : Even (n.factorization 257)) (five : 5∣n) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
    1024∣e ∧ ¬257∣a ∧ 7∈P ∧ (13∈P ∨ 19∈P ∨ 31∈P) ∧
      e=1+∑p∈P,(p+1).factorization 257 ∧
      ∀X⊆P, ∀i j : ℕ, (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p) →
        j≤e ∧ 8*j≤a ∧ j=1+∑p∈X,(p+1).factorization 257 := by
  dsimp only
  obtain ⟨pr,m5,ep,bal⟩ := original_balance h unique five
  have prime := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have div := Weight257Sieve.thousand_twenty_four prime m5 even bal
  have notDiv := Weight257Sieve.seed_has_one_copy prime m5 h8 bal
  have h8div : padicValNat 2 n / 8 ∣ padicValNat 2 n := ⟨8,by omega⟩
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun d => notDiv (dvd_trans d h8div))
  have seed := seed_valuation h8
  rw [zero,Nat.add_zero] at seed
  have swap := bal
  rw [Nat.add_comm (257^_) 1] at swap
  refine ⟨div,notDiv,Weight257Forest.seven_mem prime m5 (by omega) ep swap,
    Weight257Profiles.thirteen_nineteen_or_thirtyone prime m5 (by omega) ep swap,
    total_weight ep pr bal seed,?_⟩
  intro X sub i j eq
  obtain ⟨le,lower⟩ := dyadic_limits pr bal sub eq
  refine ⟨le,lower,?_⟩
  have weight := weight_formula h8 (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2.2⟩) eq
  simpa only [zero,Nat.add_zero] using weight

end OMA.Weight257

#print axioms OMA.Weight257.actual_profile
