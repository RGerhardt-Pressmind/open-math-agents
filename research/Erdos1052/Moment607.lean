import Hierarchy607

/-! The first dyadic moment of the prime factors of the ordinary 607 companion seed. -/

namespace OMA.Weight257Moment607

open Finset OMA.Weight257High607

abbrev seed (e : ℕ) := (257^e+1)/2

private theorem odd_base {u : ℕ} (hu : Odd u) :
    ∃ k : ℕ, 257^u = 1+256*(2*k+1) := by
  obtain ⟨s, hs⟩ := hu
  have h : (257^(2*s+1))%512 = 257 := by
    have rep : Nat.ModEq 512 ((257^2)^s) 1 := by
      simpa using (show Nat.ModEq 512 (257^2) 1 by decide).pow s
    have eq := rep.mul_right 257
    simpa only [Nat.ModEq, pow_add, pow_mul, pow_one, one_mul,
      show 257 % 512 = 257 by decide] using eq
  have hu' : u=2*s+1 := by omega
  rw [←hu'] at h
  refine ⟨257^u/512, ?_⟩
  have rem := Nat.mod_add_div (257^u) 512
  omega

private theorem lifted_seed {u : ℕ} (hu : Odd u) (t : ℕ) :
    ∃ k : ℕ, 257^(2^t*u) = 1+256*2^t*(2*k+1) := by
  induction t with
  | zero => simpa using odd_base hu
  | succ t ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+64*2^t*(2*k+1)^2, ?_⟩
    rw [show 2^(t+1)*u=(2^t*u)*2 by rw [pow_succ]; ring, pow_mul, h, pow_succ 2 t]
    ring

theorem seed_expansion {u : ℕ} (hu : Odd u) (t : ℕ) :
    ∃ k : ℕ, seed (2^t*u) = 1+2^(t+1)*(64+128*k) := by
  obtain ⟨k,h⟩ := lifted_seed hu t
  refine ⟨k, ?_⟩
  unfold seed
  rw [h, show 1+256*2^t*(2*k+1)+1=(1+2^(t+1)*(64+128*k))*2 by rw [pow_succ]; ring]
  simp

private theorem even_shift (e : ℕ) : 2∣257^e+1 := by
  exact Nat.dvd_iff_mod_eq_zero.mpr (by simp [Nat.add_mod,Nat.pow_mod])

private theorem seed_dvd (e : ℕ) : seed e∣257^e+1 :=
  ⟨2,(Nat.div_mul_cancel (even_shift e)).symm⟩

private theorem seed_odd {u : ℕ} (hu : Odd u) (t : ℕ) : ¬2∣seed (2^t*u) := by
  obtain ⟨k,h⟩ := seed_expansion hu t
  rw [h, pow_succ, show 2^t*2*(64+128*k)=2*(2^t*(64+128*k)) by ring]
  omega

theorem prime_step {u t p : ℕ} (hu : Odd u) (pp : p.Prime)
    (dv : p∣seed (2^t*u)) : 2^(t+1)∣p-1 := by
  have ne : p≠2 := fun h => seed_odd hu t (h ▸ dv)
  exact seed_order pp (by have := pp.two_le; omega) (dvd_mul_right _ _)
    (dv.trans (seed_dvd _))

private theorem list_expansion (b h : ℕ) (bh : b=128*h) (s : List ℕ)
    (pos : ∀p∈s,0<p) (step : ∀p∈s,b∣p-1) :
    ∃k : ℕ, s.prod = 1+b*((s.map fun p => (p-1)/b).sum + 128*k) := by
  let g := fun p : ℕ => (p-1)/b
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons p s ih =>
    obtain ⟨k,sk⟩ := ih (fun q h => pos q (List.mem_cons_of_mem _ h))
      (fun q h => step q (List.mem_cons_of_mem _ h))
    have pp := pos p List.mem_cons_self
    have dp := step p List.mem_cons_self
    have lp : p=1+b*g p := by
      change p=1+b*((p-1)/b)
      rw [Nat.mul_div_cancel' dp]
      omega
    refine ⟨k + h*g p*((s.map g).sum+128*k), ?_⟩
    change p*s.prod=1+b*(g p+(s.map g).sum+128*_)
    calc
      p*s.prod = (1+b*g p)*(1+b*((s.map g).sum+128*k)) := congrArg₂ (·*·) lp sk
      _ = _ := by rw [bh]; ring

theorem prime_factors_moment {t u : ℕ} (ht : 6≤t) (hu : Odd u) :
    (((seed (2^t*u)).primeFactorsList.map fun p => (p-1)/2^(t+1)).sum)%128=64 := by
  let n := seed (2^t*u)
  let b := 2^(t+1)
  obtain ⟨k,hk⟩ := seed_expansion hu t
  have nz : n≠0 := by change seed (2^t*u)≠0; omega
  obtain ⟨h,hh⟩ : 128∣b := by
    change 2^7∣2^(t+1)
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨d,hd⟩ := list_expansion b h hh n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
    (fun p hp => prime_step hu (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList nz] at hd
  have both : b*((n.primeFactorsList.map fun p => (p-1)/b).sum+128*d)=b*(64+128*k) :=
    Nat.add_left_cancel (hd.symm.trans hk)
  have v := Nat.eq_of_mul_eq_mul_left (show 0<b by dsimp [b]; positivity) both
  change ((n.primeFactorsList.map fun p => (p-1)/b).sum)%128=64
  omega

private theorem scalar_small {p : ℕ} (hp : p.Prime) (dp : p∣2*257*4196191) : p≤607 := by
  change p∣(2*257)*(31*223*607) at dp
  simp only [hp.dvd_mul] at dp
  rcases dp with ((d|d)|((d|d)|d)) <;> exact (Nat.le_of_dvd (by decide) d).trans (by decide)

private theorem seed_off_scalar {t u p : ℕ} (ht : 9≤t) (hu : Odd u)
    (hp : p.Prime) (dp : p∣seed (2^t*u)) : ¬p∣2*257*4196191 := by
  have ord := prime_step hu hp dp
  have lb : 2^(t+1)≤p-1 := Nat.le_of_dvd (by have := hp.one_lt; omega) ord
  have bl : 1024≤2^(t+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤t+1)
  exact fun h => by have := scalar_small hp h; omega

/-- The ordinary companion balance makes the entire odd seed divide the product of its
actual support. This gives squarefreeness before taking the moment. -/
theorem seed_dvd_support {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (wr : w∈records) (eq : Companion j e V w) :
    seed e ∣ ∏p∈V,p := by
  subst e
  have dv : seed (2^t*u)∣2^((257^j).log2+1)*257^(2^t*u-j)*(4196191/w.2)*(∏p∈V,p) := by
    rw [←eq]
    exact ((seed_dvd _).mul_right _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  refine Nat.coprime_of_dvd fun p pp sp d => ?_
  have off := seed_off_scalar ht hu pp sp
  rcases pp.dvd_mul.mp d with b|g
  · rcases pp.dvd_mul.mp b with d|d
    · exact off ((pp.dvd_of_dvd_pow d).trans (by decide : 2∣2*257*4196191))
    · exact off ((pp.dvd_of_dvd_pow d).trans (by decide : 257∣2*257*4196191))
  · have row : ∀x∈records,4196191/x.2∣4196191 := by decide +kernel
    exact off ((g.trans (row w wr)).trans (by decide : 4196191∣2*257*4196191))

/-- Admissible companion balances have a squarefree odd seed. Its distinct prime
divisors are actual members of V and their normalized offsets sum to 64 modulo 128. -/
theorem companion_moment {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    Squarefree (seed e) ∧
      (seed e).primeFactors = V.filter (fun p => p∣seed e) ∧
      (∏p∈V.filter (fun p => p∣seed e),p)=seed e ∧
      (∀p∈V.filter (fun p => p∣seed e), 2^(t+1)∣p-1) ∧
      (∑p∈V.filter (fun p => p∣seed e), (p-1)/2^(t+1))%128=64 := by
  subst e
  let n := seed (2^t*u)
  have ds : n∣∏p∈V,p := seed_dvd_support ht hu rfl wr eq
  have whole : Squarefree (∏p∈V,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p pm q qm ne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (ok p pm).2.1 (ok q qm).2.1).mpr ne)
    · intro p pm
      exact (ok p pm).2.1.prime.squarefree
  have sq : Squarefree n := whole.squarefree_of_dvd ds
  have support : n.primeFactors=V.filter (fun p => p∣n) := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero sq.ne_zero, Finset.mem_filter]
    constructor
    · rintro ⟨pp,dp⟩
      exact ⟨lift_seed ok wr eq pp (seed_off_scalar ht hu pp dp) (dp.trans (seed_dvd _)),dp⟩
    · rintro ⟨pm,dp⟩
      exact ⟨(ok p pm).2.1,dp⟩
  refine ⟨sq,support,?_,?_,?_⟩
  · rw [←support]
    exact Nat.prod_primeFactors_of_squarefree sq
  · intro p pm
    obtain ⟨pv,dv⟩ := Finset.mem_filter.mp pm
    exact prime_step hu (ok p pv).2.1 dv
  · rw [←support,←Nat.toFinset_factors,List.sum_toFinset _ sq.nodup_primeFactorsList]
    exact prime_factors_moment (by omega) hu

/-- The valuation of the odd seed minus one is exact for every dyadic layer. -/
theorem seed_valuation {t u : ℕ} (hu : Odd u) :
    (seed (2^t*u)-1).factorization 2=t+7 := by
  obtain ⟨k,form⟩ := seed_expansion hu t
  have exactForm : seed (2^t*u)-1=2^(t+7)*(1+2*k) := by
    rw [form,Nat.add_sub_cancel_left]
    rw [pow_add,pow_succ]
    ring
  have nz : seed (2^t*u)-1≠0 := by rw [exactForm]; positivity
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    (show 2^(t+7)∣seed (2^t*u)-1 from ⟨1+2*k,exactForm⟩)
  have upper : ¬2^(t+8)∣seed (2^t*u)-1 := by
    rw [exactForm,show t+8=(t+7)+1 by omega,pow_succ]
    intro dv
    have f := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^(t+7))).mp dv
    omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at upper
  omega

private theorem sum_divisible (q : ℕ) (s : List ℕ) (h : ∀x∈s,q∣x) : q∣s.sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    exact Nat.dvd_add (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem pure_prime_valuation {t : ℕ} (ht : 6≤t) :
    ∃p, p.Prime ∧ p∣seed (2^t) ∧ t+1≤(p-1).factorization 2 ∧
       (p-1).factorization 2≤t+7 := by
  let n := seed (2^t*1)
  let b := 2^(t+1)
  have moment := prime_factors_moment (u:=1) ht (by decide)
  change ((n.primeFactorsList.map fun p => (p-1)/b).sum)%128=64 at moment
  have exists_mem : ∃p∈n.primeFactorsList,¬2^(t+8)∣p-1 := by
    by_contra! all
    have dv : 128∣(n.primeFactorsList.map fun p => (p-1)/b).sum := by
      apply sum_divisible
      intro a am
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp am
      obtain ⟨c,h⟩ := all p pm
      have h' : p-1=b*(128*c) := by
        rw [h,show t+8=(t+1)+7 by omega,pow_add]; change b*128*c=b*(128*c); ring
      rw [h',Nat.mul_div_cancel_left _ (by dsimp [b]; positivity)]
      exact dvd_mul_right _ _
    have := Nat.dvd_iff_mod_eq_zero.mp dv
    omega
  obtain ⟨p,pm,upper⟩ := exists_mem
  have pp := Nat.prime_of_mem_primeFactorsList pm
  have pn := Nat.dvd_of_mem_primeFactorsList pm
  have nz : p-1≠0 := by have := pp.one_lt; omega
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    (prime_step (t:=t) (u:=1) (by decide) pp pn)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at upper
  exact ⟨p,pp,by simpa [n] using pn,low,by omega⟩

private theorem pure_order {p t : ℕ} (pp : p.Prime) (big : 2<p)
    (dv : p∣257^(2^t)+1) : orderOf (257 : ZMod p)=2^(t+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨big⟩
  have z := (ZMod.natCast_eq_zero_iff (257^(2^t)+1) p).mpr dv
  push_cast at z
  have half : (257 : ZMod p)^(2^t)=-1 := eq_neg_of_add_eq_zero_left z
  apply orderOf_eq_prime_pow
  · rw [half]
    exact ZMod.neg_one_ne_one
  · rw [pow_succ 2,pow_mul,half]
    norm_num

theorem pure_seed_dvd {u : ℕ} (hu : Odd u) (t : ℕ) : seed (2^t)∣seed (2^t*u) := by
  have dv : 257^(2^t)+1∣257^(2^t*u)+1 := by
    rw [pow_mul]
    simpa using hu.nat_add_dvd_pow_add_pow (257^(2^t)) 1
  obtain ⟨k,r⟩ := dv
  have twice (e : ℕ) : seed e*2=257^e+1 := Nat.div_mul_cancel (even_shift e)
  refine ⟨k,Nat.eq_of_mul_eq_mul_right (by decide : 0<2) ?_⟩
  rw [twice,r,←twice]
  ring

/-- Even for composite odd coindex there is an actual V-prime on the pure dyadic
layer, with exact order and at most six further powers of two in p-1. -/
theorem pure_companion_prime {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    ∃p∈V, p.Prime ∧ p∣seed (2^t) ∧ p∣seed e ∧
        orderOf (257 : ZMod p)=2^(t+1) ∧
        t+1≤padicValNat 2 (p-1) ∧ padicValNat 2 (p-1)≤t+7 := by
  subst e
  obtain ⟨p,pp,dp,lo,hi⟩ := pure_prime_valuation (by omega : 6≤t)
  have pn := dp.trans (pure_seed_dvd hu t)
  have pv := lift_seed ok wr eq pp (seed_off_scalar ht hu pp pn) (pn.trans (seed_dvd _))
  have big : 2<p := by have := (ok p pv).1; omega
  rw [Nat.factorization_def _ Nat.prime_two] at lo hi
  exact ⟨p,pv,pp,dp,pn,pure_order pp big (dp.trans (seed_dvd _)),lo,hi⟩

end OMA.Weight257Moment607
