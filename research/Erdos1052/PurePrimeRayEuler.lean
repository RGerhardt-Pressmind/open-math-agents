import Mathlib

/-!
# Irrational Euler products on pure prime chains

Let p(0), p(1), ... be strictly increasing odd primes greater than two with
p(n+1)+1 = 2^t(n) p(n) and t(n)>0. Their product of 1+1/p(n) converges
to an irrational real. The exponents need not themselves be odd.

For every positive block length k, from any prime q on the sequence the
k-block of exponents modulo q-1 changes within q blocks, since a repeated
affine map on the finite field returns to its initial residue. Any rational
Euler product limit would make a bounded sequence of integer remainders
determine the exponents by a finite deterministic rule. This would force
eventual periodicity and contradict the block result.
-/

/- A pure chain must change its power pattern modulo each initial prime. -/
namespace OMA.PrimeRayEuler
open Function

private def affineSteps (q : ℕ) (t : ℕ→ℕ) : ℕ→ZMod q→ZMod q
  | 0,x => x
  | i+1,x => 2^(t i)*affineSteps q t i x-1

/-- A block of k exponent residues modulo q-1 cannot recur q consecutive
times starting from the prime q, even in a finite segment of a pure chain. -/
theorem varying_block (v t : ℕ→ℕ) (k : ℕ) (kp : 0 < k) (big : 2 < v 0)
    (prime : ∀i ≤ v 0*k,(v i).Prime) (rise : ∀i,0 < i → i ≤ v 0*k → v 0 < v i)
    (edge : ∀i < v 0*k,v (i+1)+1=2^(t i)*v i) :
    ∃b < v 0,∃i < k,t (b*k+i) % (v 0-1) ≠ t i % (v 0-1) := by
  let q:=v 0
  have qp : q.Prime:=prime 0 (Nat.zero_le _)
  let : Fact q.Prime := ⟨qp⟩
  have two : (2:ZMod q)≠0:=by
    intro zero
    have div : q∣2:=(ZMod.natCast_eq_zero_iff 2 q).mp zero
    exact (Nat.not_le_of_lt big) (Nat.le_of_dvd (by decide) div)
  have fermat : (2:ZMod q)^(q-1)=1:=by
    simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (2:ZMod q) two
  have initial : (v 0 : ZMod q)=0:=(ZMod.natCast_eq_zero_iff (v 0) q).mpr (dvd_refl _)
  let F:=affineSteps q t k
  have inj (n : ℕ) : Injective (affineSteps q t n):=by
    induction n with
    | zero=>exact injective_id
    | succ n ih=>
      intro x y eq
      change 2^(t n)*affineSteps q t n x-1=2^(t n)*affineSteps q t n y-1 at eq
      exact ih (mul_left_cancel₀ (pow_ne_zero _ two) (sub_left_inj.mp eq))
  by_contra! same
  have block (b : ℕ) (hb : b < q) (i : ℕ) (hi : i≤k) :
      (v (b*k+i):ZMod q)=affineSteps q t i (v (b*k)):=by
    induction i with
    | zero=>simp [affineSteps]
    | succ i ih=>
      have ik : i < k:=by omega
      have within : b*k+i < q*k:=by
        calc _ < b*k+k:=Nat.add_lt_add_left ik _
             _ = (b+1)*k:=by rw [Nat.add_mul,one_mul]
             _ ≤ _:=Nat.mul_le_mul_right _ hb
      have val:=congrArg (fun z : ℕ=>(z:ZMod q)) (edge _ within)
      push_cast at val
      have changePow : (2:ZMod q)^(t (b*k+i))=2^(t i):=
        pow_eq_pow_of_modEq (same b hb i ik) fermat
      change ((v (b*k+i+1)):ZMod q)=2^(t i)*affineSteps q t i (v (b*k))-1
      rw [changePow,ih ik.le] at val
      linear_combination val
  have blocks (b : ℕ) (hb : b < q) : (v ((b+1)*k) : ZMod q)=F (v (b*k)):=by
    simpa only [Nat.add_mul,one_mul,F] using block b hb k le_rfl
  have orbit (b : ℕ) (hb : b ≤ q) : (v (b*k):ZMod q)=F^[b] 0:=by
    induction b with
    | zero=>simpa only [Nat.zero_mul,iterate_zero_apply] using initial
    | succ b ih=>
      rw [blocks b (by omega),ih (by omega),iterate_succ_apply']
  let h:=minimalPeriod F 0
  have pos : 0<h:=minimalPeriod_pos_of_mem_periodicPts ((inj k).mem_periodicPts 0)
  have top : h ≤ q:=by
    simpa only [ZMod.card] using (minimalPeriod_le_card (f:=F) (x:=(0:ZMod q)))
  have hit : (v (h*k):ZMod q)=0:=(orbit h top).trans (iterate_minimalPeriod (f:=F) (x:=0))
  have dvd : q∣v (h*k):=(ZMod.natCast_eq_zero_iff _ _).mp hit
  have hk:=Nat.mul_le_mul_right k top
  have equal := (Nat.prime_dvd_prime_iff_eq qp (prime (h*k) hk)).mp dvd
  exact (rise _ (Nat.mul_pos pos kp) hk).ne equal

/-- At each vertex and for every proposed block length, a residue already
differs before the first q blocks end. -/
theorem ray_varies {v t : ℕ→ℕ} (big : ∀i,2 < v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N k : ℕ) (hk : 0 < k) :
    ∃b < v N,∃i < k,t (N+b*k+i) % (v N-1) ≠ t (N+i) % (v N-1) :=by
  let u (i : ℕ):=v (N+i)
  let s (i : ℕ):=t (N+i)
  have res:=varying_block u s k hk (by simpa only [u,Nat.add_zero] using big N)
    (fun i _=>prime _) (fun i hi _=>by
      apply asc
      omega
    ) (fun i _=>edge (N+i))
  simpa only [u,s,Nat.add_zero,Nat.add_assoc] using res

end OMA.PrimeRayEuler

/- A rational value cannot belong to all nested intervals cut out by a pure prime ray. -/
namespace OMA.PrimeRayEuler
open Function

def rayScale (t : ℕ→ℕ) : ℕ→ℕ
  | 0=>1
  | n+1=>2^(t n)*rayScale t n

theorem rayScale_pos (t : ℕ→ℕ) (n : ℕ) : 0<rayScale t n:=by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>exact Nat.mul_pos (by positivity) ih

private theorem window_unique {u v c B : ℕ} (lu : B<2^u*c) (uu : 2^u*c≤2*B)
    (lv : B<2^v*c) (uv : 2^v*c≤2*B) : u=v:=by
  have no {s d : ℕ} (lo : B<2^s*c) (up : 2^d*c≤2*B) : ¬s<d:=by
    intro lt
    have powers:=Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤d from lt))
    rw [pow_succ] at powers
    have same : (2^s*2)*c=2*(2^s*c):=by ring
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (no lv uu)) (Nat.le_of_not_gt (no lu uv))

/-- For every rational A/B, some dyadic interval of a strictly increasing
prime chain misses A/B. The endpoints are (v n - 1)/rayScale t n and
v n/rayScale t n, with the latter excluded. -/
theorem ray_rational_gap {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (A B : ℕ) :
    ∃n,B*v n≤A*rayScale t n ∨ A*rayScale t n+B<B*v n:=by
  by_contra! all
  let r (n : ℕ):=B*v n-A*rayScale t n
  have inside (n : ℕ) : 0<r n ∧ r n≤B:=by
    have w:=all n
    dsimp [r]
    omega
  have restore (n : ℕ) : A*rayScale t n+r n=B*v n:=by
    have w:=all n
    dsimp [r]
    omega
  have resStep (n : ℕ) : r (n+1)+B=2^(t n)*r n:=by
    have eq : B*v (n+1)+B=2^(t n)*(B*v n):=by
      calc _=B*(v (n+1)+1):=by ring
           _=B*(2^(t n)*v n):=by rw [edge]
           _=_:=by ring
    have prev:=congrArg (fun z=>2^(t n)*z) (restore n)
    rw [Nat.mul_add] at prev
    have cur:=restore (n+1)
    have fac : A*rayScale t (n+1)=2^(t n)*(A*rayScale t n):=by
      simp only [rayScale];ring
    omega
  have deterministic {i j : ℕ} (same : r i=r j) : t i=t j ∧ r (i+1)=r (j+1):=by
    have w (n : ℕ) : B<2^(t n)*r n ∧ 2^(t n)*r n≤2*B:=by
      rw [←resStep]
      have:=inside (n+1)
      omega
    have wi:=w i
    rw [same] at wi
    have equal:=window_unique wi.1 wi.2 (w j).1 (w j).2
    exact ⟨equal,by have one:=resStep i;rw [equal,same,←resStep] at one;omega⟩
  let state (i : ℕ) : Fin (B+1):=⟨r i,Nat.lt_succ_of_le (inside i).2⟩
  obtain ⟨m,n,same,ne⟩ : ∃m n,state m=state n ∧ m≠n:=by
    simpa only [Injective,not_forall,exists_prop] using not_injective_infinite_finite state
  have eq : r m=r n:=congrArg Fin.val same
  have hit : ∃N k:ℕ,0<k ∧ r (N+k)=r N:=by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨m,n-m,by omega,by rw [show m+(n-m)=n by omega,eq]⟩
    · exact ⟨n,m-n,by omega,by rw [show n+(m-n)=m by omega,eq]⟩
  obtain ⟨N,k,kpos,matchR⟩:=hit
  have run (i : ℕ) : r (N+k+i)=r (N+i):=by
    induction i with
    | zero=>exact matchR
    | succ i ih=>exact (deterministic ih).2
  have period (i : ℕ) : t (N+k+i)=t (N+i):=(deterministic (run i)).1
  have block (b i : ℕ) : t (N+b*k+i)=t (N+i):=by
    induction b with
    | zero=>simp
    | succ b ih=>
      have s : N+(b+1)*k+i=N+k+(b*k+i):=by ring
      rw [s,period]
      simpa only [Nat.add_assoc] using ih
  obtain ⟨b,_,i,_,different⟩:=ray_varies big prime asc edge N k kpos
  exact different (by rw [block])

end OMA.PrimeRayEuler

/- The Euler product along a strictly increasing pure chain of primes has an irrational limit. -/
namespace OMA.PrimeRayEuler
open Filter Finset
open scoped Topology

noncomputable def scaledHead (v t : ℕ→ℕ) (n : ℕ) : ℝ := (v n : ℝ)/rayScale t n

private noncomputable def scaledFloor (v t : ℕ→ℕ) (n : ℕ) : ℝ := ((v n : ℝ)-1)/rayScale t n

private theorem scale_mono {v t : ℕ→ℕ} (positive : ∀i,0<t i)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    (∀n,scaledHead v t (n+1)<scaledHead v t n) ∧ Monotone (scaledFloor v t) := by
  have all (n : ℕ) : scaledHead v t (n+1)<scaledHead v t n ∧
      scaledFloor v t n ≤ scaledFloor v t (n+1):=by
    have realEdge : (v (n+1):ℝ)+1=2^(t n)*(v n):=by exact_mod_cast edge n
    have sc : (0:ℝ)<(rayScale t n):=by exact_mod_cast rayScale_pos t n
    have powpos : (0:ℝ)<2^(t n):=by positivity
    have two : (2:ℝ)≤2^(t n):=by
      exact_mod_cast (show 2≤2^(t n) by simpa only [pow_one] using
        (Nat.pow_le_pow_right (by decide : 0<2) (positive n)))
    have next : ((rayScale t (n+1):ℕ):ℝ)=2^(t n)*(rayScale t n):=by simp [rayScale]
    constructor
    · unfold scaledHead
      rw [next,div_lt_div_iff₀ (mul_pos powpos sc) sc]
      nlinarith only [congrArg (fun z=>z*(rayScale t n:ℝ)) realEdge,sc]
    · unfold scaledFloor
      rw [next,div_le_div_iff₀ sc (mul_pos powpos sc)]
      have term:=mul_le_mul_of_nonneg_right two sc.le
      nlinarith only [congrArg (fun z=>z*(rayScale t n:ℝ)) realEdge,term]
  exact ⟨fun n=>(all n).1,monotone_nat_of_le_succ (fun n=>(all n).2)⟩

/-- No positive-denominator rational is the limit of the normalized heads. -/
theorem scaled_head_not_rational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (A B : ℕ) (pb : 0<B) :
    ¬Tendsto (scaledHead v t) atTop (𝓝 ((A:ℝ)/(B:ℝ))) := by
  intro limit
  obtain ⟨dec,lowMono⟩:=scale_mono positive edge
  have anti:=(strictAnti_nat_of_succ_lt dec).antitone
  obtain ⟨n,miss⟩:=ray_rational_gap big prime asc edge A B
  have bp : (0:ℝ)<B:=by exact_mod_cast pb
  have sp : (0:ℝ)<rayScale t n:=by exact_mod_cast rayScale_pos t n
  rcases miss with bad|bad
  · have div : (A:ℝ)/B<scaledHead v t n:=
      (le_of_tendsto limit ((eventually_ge_atTop (n+1)).mono fun k hk=>anti hk)).trans_lt (dec n)
    have inequality:= (div_lt_div_iff₀ bp sp).mp div
    have bound : (B:ℝ)*v n≤A*(rayScale t n):=by exact_mod_cast bad
    linarith
  · have div : scaledFloor v t n≤(A:ℝ)/B:=by
      apply ge_of_tendsto limit
      filter_upwards [eventually_ge_atTop n] with k hk
      apply (lowMono hk).trans
      unfold scaledHead scaledFloor
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have inequality:=(div_le_div_iff₀ sp bp).mp div
    have bound : (A:ℝ)*rayScale t n+B<B*v n:=by exact_mod_cast bad
    nlinarith

noncomputable def primeRayProduct (v : ℕ→ℕ) (n : ℕ) : ℝ :=
  ∏i∈range (n+1), (1+1/(v i:ℝ))

theorem ray_product_telescopes {v t : ℕ→ℕ} (bp : ∀i,0<v i)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) (n : ℕ) :
    primeRayProduct v n=((v 0:ℝ)+1)*rayScale t n/(v n:ℝ):=by
  have nz (i : ℕ) : (v i:ℝ)≠0:=by exact_mod_cast (bp i).ne'
  induction n with
  | zero=>
    simp only [primeRayProduct,Nat.zero_add,Finset.prod_range_succ,Finset.prod_range_zero,one_mul,rayScale,Nat.cast_one,mul_one]
    field_simp [nz 0]
  | succ n ih=>
    have step : primeRayProduct v (n+1)=primeRayProduct v n*(1+1/(v (n+1):ℝ)):=
      prod_range_succ _ _
    have rel : (v (n+1):ℝ)+1=2^(t n)*(v n):=by exact_mod_cast edge n
    rw [step,ih,rayScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp [nz n,nz (n+1)]
    linear_combination (rayScale t n:ℝ)*rel

/-- This Euler product cannot converge to any positive rational A/B. -/
theorem ray_euler_not_rational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (A B : ℕ) (ap : 0<A) (bp : 0<B) :
    ¬Tendsto (primeRayProduct v) atTop (𝓝 ((A:ℝ)/(B:ℝ))) := by
  intro limit
  have aa : (A:ℝ)≠0:=by exact_mod_cast ap.ne'
  have bb : (B:ℝ)≠0:=by exact_mod_cast bp.ne'
  have ratio : (A:ℝ)/(B:ℝ)≠0:=div_ne_zero aa bb
  have joined:= (tendsto_const_nhds (x:=((v 0:ℝ)+1))).div limit ratio
  have scale (n : ℕ) : ((v 0:ℝ)+1)/primeRayProduct v n=scaledHead v t n:=by
    have vp : ∀i,0<v i:=fun i=>by have:=big i;omega
    have nz (i : ℕ) : (v i:ℝ)≠0:=by exact_mod_cast (vp i).ne'
    have z : (rayScale t n:ℝ)≠0:=by exact_mod_cast (rayScale_pos t n).ne'
    rw [ray_product_telescopes vp edge n,scaledHead]
    field_simp [nz n,z,show (v 0:ℝ)+1≠0 by positivity]
  have rat : ((v 0:ℝ)+1)/((A:ℝ)/(B:ℝ))=((((v 0+1)*B:ℕ):ℝ)/(A:ℝ)):=by
    push_cast
    field_simp
  apply scaled_head_not_rational big prime asc positive edge ((v 0+1)*B) A ap
  have funs : (fun _ : ℕ=>(v 0:ℝ)+1)/primeRayProduct v=scaledHead v t:=funext scale
  rwa [funs,rat] at joined

/-- The finite partial products along a pure prime ray converge to an irrational real. -/
theorem ray_euler_irrational {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    ∃x:ℝ,Irrational x ∧ Tendsto (primeRayProduct v) atTop (𝓝 x):=by
  obtain ⟨dec,lowMono⟩:=scale_mono positive edge
  have near (n : ℕ) : ((v 0:ℝ)-1) ≤ scaledHead v t n:=by
    have start : scaledFloor v t 0=(v 0:ℝ)-1:=by simp [scaledFloor,rayScale]
    rw [←start]
    apply (lowMono (Nat.zero_le n)).trans
    unfold scaledHead scaledFloor
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  let y:=⨅n,scaledHead v t n
  have bounded : BddBelow (Set.range (scaledHead v t)):=by
    refine ⟨(v 0:ℝ)-1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact near n
  have conv : Tendsto (scaledHead v t) atTop (𝓝 y):=
    tendsto_atTop_ciInf (strictAnti_nat_of_succ_lt dec).antitone bounded
  have yn : (v 0:ℝ)-1≤y:=ge_of_tendsto conv (Filter.Eventually.of_forall near)
  have vp : ∀i,0<v i:=fun i=>by have:=big i;omega
  have b0 : (2:ℝ)<v 0:=by exact_mod_cast big 0
  have ypos : 0<y:=by linarith
  let x:=((v 0:ℝ)+1)/y
  have xpos : 0<x:=div_pos (by linarith) ypos
  have joined:=(tendsto_const_nhds (x:=((v 0:ℝ)+1))).div conv ypos.ne'
  have funcs : (fun _ : ℕ=>(v 0:ℝ)+1)/scaledHead v t=primeRayProduct v:=by
    ext n
    change ((v 0:ℝ)+1)/scaledHead v t n=primeRayProduct v n
    rw [ray_product_telescopes vp edge n,scaledHead]
    field_simp [show (v n:ℝ)≠0 by exact_mod_cast (vp n).ne',
      show (rayScale t n:ℝ)≠0 by exact_mod_cast (rayScale_pos t n).ne']
  have limit : Tendsto (primeRayProduct v) atTop (𝓝 x):=funcs ▸ joined
  refine ⟨x,?_,limit⟩
  rintro ⟨q,hq⟩
  have qpos : 0<q:=by exact_mod_cast (show (0:ℝ)<q by rw [hq];exact xpos)
  have numpos := Rat.num_pos.mpr qpos
  have same : (q.num.toNat:ℤ)=q.num:=Int.toNat_of_nonneg numpos.le
  have poss : 0<q.num.toNat:=by omega
  have realnum : (q.num.toNat:ℝ)=(q.num:ℝ):=by exact_mod_cast same
  have rat : x=(q.num.toNat:ℝ)/q.den:=by rw [←hq,Rat.cast_def,realnum]
  exact ray_euler_not_rational big prime asc positive edge _ _ poss q.den_pos (rat ▸ limit)

end OMA.PrimeRayEuler

#print axioms OMA.PrimeRayEuler.ray_euler_irrational
