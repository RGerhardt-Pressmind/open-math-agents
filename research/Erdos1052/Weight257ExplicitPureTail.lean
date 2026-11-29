import PurePrimeRayQuantitative
import Weight257TwoPrimeRays

/-!
# An explicit upper bound for a single binary prime chain

For a fixed 991 companion V and any cutoff H, put F equal to the finite set of
all admissible ordinary primes up to H, K = 2^shift(V) times the product of r+1
over F, and B = ledger(V) times the product of r over F. Let Q=2(B+K)+1,
A=K(Q+1) and J=B+B Q (2B)^B. For each registered witness whose primes above
H form one pure chain, this file proves

  2^a ≤ max(2K, A (B+max(B,A))^(J+max(B,A))).

The head of the chain, its length, all dyadic exponents and the actual subset
of primes below the cutoff are free. Every integer in the bound depends only
on V and H. The finite product can be formed directly without enumerating
subsets of the eligible prefix.
-/

/- An effective length bound for a finite pure prime chain with fixed positive terminal residual. -/
namespace OMA.PrimeRayEuler
set_option maxHeartbeats 2200000

/-- If B times the final prime agrees with A times the dyadic multiplier up
to the fixed additive residual C, a chain can have only bounded length. -/
theorem terminal_bounds {v t : ℕ→ℕ} {A B C N : ℕ} (bp : 0<B) (cp : 0<C) (big : 2<v 0)
    (prime : ∀i≤N,(v i).Prime) (rise : ∀i j,i<j → j≤N → v i<v j)
    (pos : ∀i<N,0<t i) (edge : ∀i<N,v (i+1)+1=2^(t i)*v i)
    (last : B*v N=A*rayScale t N+C) :
    (∀i<N,2^(t i)≤B+max B C) ∧ N<gapHorizon (v 0) B+max B C :=by
  let D:=max B C
  let H:=gapHorizon (v 0) B
  let r (i : ℕ) : ℤ:=(B:ℤ)*(v i)-(A:ℤ)*(rayScale t i)
  have finish : r N=C:=by
    have l : (B:ℤ)*v N=A*(rayScale t N:ℤ)+C:=by exact_mod_cast last
    dsimp [r];omega
  have dB : (B:ℤ)≤D:=by exact_mod_cast (le_max_left B C)
  have dC : (C:ℤ)≤D:=by exact_mod_cast (le_max_right B C)
  have bPos : (0:ℤ)<B:=by exact_mod_cast bp
  have cPos : (0:ℤ)<C:=by exact_mod_cast cp
  have advance (i : ℕ) (hi : i<N) : (2:ℤ)^(t i)*r i=r (i+1)+B:=by
    have ep : (v (i+1):ℤ)+1=2^(t i)*(v i):=by exact_mod_cast edge i hi
    unfold r
    simp only [rayScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linear_combination -(B:ℤ)*ep
  have two (i : ℕ) (hi : i<N) : (2:ℤ)≤2^(t i):=by
    exact_mod_cast (show 2≤2^(t i) by simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0<2) (pos i hi)))
  have normal (i : ℕ) (h : i≤N) : 0<r i ∧ r i≤D:=by
    induction gap : N-i using Nat.strong_induction_on generalizing i with
    | h gap ih=>
      by_cases done:i=N
      · exact done ▸ ⟨finish.symm ▸ cPos,finish.symm ▸ dC⟩
      have nxt:=ih (N-(i+1)) (by omega) (i+1) (by omega) rfl
      have st:=advance i (by omega)
      have po:=two i (by omega)
      have rp : 0<r i:=pos_of_mul_pos_right (st ▸ (show (0:ℤ)<r (i+1)+B by omega)) (by positivity)
      have bound:=mul_le_mul_of_nonneg_right po rp.le
      exact ⟨rp,by linarith only [bound,st,nxt.2,dB]⟩
  have increases (i : ℕ) (hi : i<N) (l : (B:ℤ)<r i) : r i+1≤r (i+1):=by
    have st:=advance i hi
    have bound:=mul_le_mul_of_nonneg_right (two i hi) (normal i hi.le).1.le
    omega
  constructor
  · intro i hi
    have m := normal i hi.le
    have b := (normal (i+1) hi).2
    have st:=advance i hi
    have prod:=(mul_le_mul_of_nonneg_left (show (1:ℤ)≤r i by omega)
      (show (0:ℤ)≤2^(t i) by positivity))
    rw [mul_one] at prod
    have out : (2:ℤ)^(t i)≤(B:ℤ)+D:=by omega
    exact_mod_cast out
  · by_contra! tooLong
    change H+D≤N at tooLong
    have narrow (i : ℕ) (hi : i≤H) : r i≤B:=by
      by_contra! fat
      have stretch (s : ℕ) (hs : i+s≤N) : r i+s≤r (i+s):=by
        induction s with
        | zero=>simp
        | succ s ih=>
          have mid:=ih (by omega)
          have step:=increases (i+s) (by omega) (by omega)
          change r i+((s+1:ℕ):ℤ) ≤ r ((i+s)+1)
          rw [Nat.cast_add,Nat.cast_one]
          linarith only [mid,step]
      have bigLast:=stretch D (by omega)
      have cap:=(normal (i+D) (by omega)).2
      omega
    obtain ⟨i,ih,miss⟩:=finite_ray_gap v t A B big (fun i hi=>prime i (by omega))
      (fun i j ij jh=>rise i j ij (by omega)) (fun i hi=>edge i (by omega))
    have near:=narrow i ih
    have rp:=(normal i (by omega)).1
    dsimp only [r] at near rp
    rcases miss with lo|hi
    · have le : (B:ℤ)*v i≤A*(rayScale t i:ℤ):=by exact_mod_cast lo
      omega
    · have lt : (A:ℤ)*rayScale t i+B<B*v i:=by exact_mod_cast hi
      omega

end OMA.PrimeRayEuler

/- An explicit source-exponent bound for a single pure chain with fixed coefficient and first prime. -/
namespace OMA.PrimeRayEuler
set_option maxHeartbeats 2100000

theorem cancel_pos_le {m u v : ℕ} (mp : 0 < m) (h : m*u ≤ m*v) : u ≤ v:=by
  by_contra! g
  exact (Nat.mul_lt_mul_of_pos_left g mp).not_ge h

private theorem scale_power (t : ℕ→ℕ) (n : ℕ) : ∃s:ℕ,rayScale t n=2^s:=by
  induction n with
  | zero=>exact ⟨0,rfl⟩
  | succ n ih=>
    obtain ⟨s,h⟩:=ih
    exact ⟨t n+s,by rw [rayScale,h,pow_add]⟩

theorem power_of_single_tail {v t : ℕ→ℕ} {A B N a : ℕ} (ap : 0<A) (bp : 0<B)
    (oddB : Odd B) (big : 2<v 0) (prime : ∀i ≤ N,(v i).Prime)
    (rise : ∀i j,i<j → j ≤ N → v i<v j) (pos : ∀i<N,0<t i)
    (edge : ∀i<N,v (i+1)+1=2^(t i)*v i)
    (balance : (2^a+1)*A*rayScale t N=2^a*B*v N) :
    2^a ≤ A*(B+max B A)^(gapHorizon (v 0) B+max B A):=by
  let X:=2^a
  let W:=rayScale t N
  have xp : 0<X:=by dsimp only [X];positivity
  have wp : 0<W:=rayScale_pos t N
  have cp : 0<A*W:=Nat.mul_pos ap wp
  have bal : (X+1)*(A*W)=X*(B*v N):=by simpa only [X,W,Nat.mul_assoc] using balance
  have lt : A*W<B*v N:=by
    apply (Nat.mul_lt_mul_left xp).mp
    calc X*(A*W)<(X+1)*(A*W):=Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self X) cp
         _=_:=bal
  let C:=B*v N-A*W
  have cpos : 0<C:=Nat.sub_pos_of_lt lt
  have endEq : B*v N=A*W+C:=(Nat.add_sub_of_le lt.le).symm
  have relation : X*C=A*W:=by
    rw [endEq,Nat.mul_add,Nat.add_mul,one_mul] at bal
    omega
  have head : 2<v N:=by
    by_cases z:N=0
    · simpa only [z] using big
    · exact big.trans (rise 0 N (by omega) le_rfl)
  have oddN := (prime N le_rfl).odd_of_ne_two (by omega)
  have o:=oddB.mul oddN
  have cop : (2:ℕ).Coprime (B*v N):=Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun div=>by have k:=Nat.odd_iff.mp o;omega)
  obtain ⟨s,sW⟩:=scale_power t N
  have dw : W∣X*(B*v N):=bal ▸ dvd_mul_of_dvd_right (dvd_mul_left W A) (X+1)
  have co : W.Coprime (B*v N):=by
    change (rayScale t N).Coprime _
    rw [sW]
    exact cop.pow_left _
  have low : W ≤ X:=Nat.le_of_dvd xp (co.dvd_of_dvd_mul_right dw)
  have csmall : C ≤ A:=by
    apply cancel_pos_le xp
    rw [relation,mul_comm X]
    exact Nat.mul_le_mul_left A low
  obtain ⟨fees,length⟩:=terminal_bounds bp cpos big prime rise pos edge endEq
  let Z:=B+max B A
  have zpos : 0<Z:=by dsimp [Z];omega
  have maxed : max B C ≤ max B A:=max_le_max_left B csmall
  have boundW (n : ℕ) (hn : n ≤ N) : rayScale t n ≤ Z^n:=by
    induction n with
    | zero=>simp [rayScale]
    | succ n ih=>
      rw [rayScale,pow_succ']
      exact Nat.mul_le_mul ((fees n (by omega)).trans (Nat.add_le_add_left maxed B)) (ih (by omega))
  have subExp : N ≤ gapHorizon (v 0) B+max B A:=length.le.trans (Nat.add_le_add_left maxed _)
  have fx:=Nat.le_of_dvd cp (show X∣A*W from ⟨C,relation.symm⟩)
  refine fx.trans (Nat.mul_le_mul_left A ?_)
  exact (boundW N le_rfl).trans (Nat.pow_le_pow_right zpos subExp)

end OMA.PrimeRayEuler

/- Uniformity in the starting prime as well as the chain length and dyadic powers. -/
namespace OMA.PrimeRayEuler
set_option maxHeartbeats 2200000

private theorem head_strip {v t : ℕ→ℕ} {N : ℕ} (pos : ∀i<N,0<t i)
    (edge : ∀i<N,v (i+1)+1=2^(t i)*v i) :
    v N ≤ rayScale t N*v 0 ∧ rayScale t N*v 0+1 ≤ v N+rayScale t N:=by
  have measured (n : ℕ) (hn : n ≤ N) : v n ≤ rayScale t n*v 0 ∧ rayScale t n*v 0+1 ≤ v n+rayScale t n:=by
    induction n with
    | zero=>simp [rayScale]
    | succ n ih=>
      obtain ⟨ub,lb⟩:=ih (by omega)
      have op:=edge n hn
      have wt : 2 ≤ 2^(t n):=by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2) (pos n hn)
      have a:=Nat.mul_le_mul_left (2^(t n)) ub
      have b:=Nat.mul_le_mul_left (2^(t n)) lb
      simp only [rayScale]
      constructor <;> nlinarith only [op,wt,a,b]
  exact measured N le_rfl

private theorem head_bound {q P X K B W : ℕ} (xp : 0<X) (kp : 0<K) (wp : 0<W)
    (up : P ≤ W*q) (low : W*q+1 ≤ P+W) (bal : (X+1)*(K*(q+1))*W=X*B*P) :
    X<2*K ∨ q ≤ 2*(B+K)+1:=by
  by_cases small:X<2*K
  · exact Or.inl small
  right
  have bK : K<B:=by
    by_contra! bad
    have co : X*B ≤ X*K:=Nat.mul_le_mul_left X bad
    have uu:=Nat.mul_le_mul co up
    have diff : X*K*W*q<(X+1)*(K*(q+1))*W:=by
      have positive : 0<X*K*W:=Nat.mul_pos (Nat.mul_pos xp kp) wp
      nlinarith only [positive,Nat.zero_le (K*q*W),Nat.zero_le (K*W)]
    nlinarith only [diff,bal,uu]
  have scaled : X*B*q ≤ (X+1)*K*(q+1)+X*B:=by
    apply cancel_pos_le wp
    have raised:=Nat.mul_le_mul_left (X*B) (show W*q ≤ P+W by omega)
    nlinarith only [raised,bal]
  have comp:=Nat.mul_le_mul_left (X*q) (show K+1 ≤ B from bK)
  have twice:=Nat.mul_le_mul_right q (Nat.le_of_not_gt small)
  apply cancel_pos_le xp
  nlinarith only [scaled,comp,twice,Nat.le_of_not_gt small]

def oneChainBound (K B : ℕ) : ℕ:=
  let Q:=2*(B+K)+1
  let A:=K*(Q+1)
  max (2*K) (A*(B+max B A)^(gapHorizon Q B+max B A))

/-- Enlarging the two positive source coefficients can only increase the cap. -/
theorem oneChainBound_mono {K B K' B' : ℕ} (ki : K ≤ K') (bi : B ≤ B') (bp : 0<B') :
    oneChainBound K B ≤ oneChainBound K' B':=by
  let q:=2*(B+K)+1
  let q':=2*(B'+K')+1
  let a:=K*(q+1)
  let a':=K'*(q'+1)
  have qq : q ≤ q':=by dsimp only [q,q'];omega
  have aa : a ≤ a':=Nat.mul_le_mul ki (Nat.add_le_add_right qq 1)
  have mm:=max_le_max bi aa
  have pp : (2*B)^B ≤ (2*B')^B':=by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 bi) B).trans
    exact Nat.pow_le_pow_right (by omega) bi
  have gh : gapHorizon q B ≤ gapHorizon q' B':=
    Nat.add_le_add bi (Nat.mul_le_mul (Nat.mul_le_mul qq pp) bi)
  have exp:=Nat.add_le_add gh mm
  have bases := Nat.add_le_add bi mm
  have bPos : 0<B'+max B' a':=by omega
  refine max_le_max (Nat.mul_le_mul_left 2 ki) (Nat.mul_le_mul aa ?_)
  exact (Nat.pow_le_pow_left bases _).trans (Nat.pow_le_pow_right bPos exp)

/-- The bound involves only K and B in the original dyadic source equation.
The first prime, the final prime, the number of vertices and all exponents may vary. -/
theorem binary_chain_bound {v t : ℕ→ℕ} {K B N a : ℕ} (kp : 0<K) (bp : 0<B)
    (oddB : Odd B) (big : 2<v 0) (prime : ∀i ≤ N,(v i).Prime)
    (rise : ∀i j,i<j → j ≤ N → v i<v j) (pos : ∀i<N,0<t i)
    (edge : ∀i<N,v (i+1)+1=2^(t i)*v i)
    (balance : (2^a+1)*(K*(v 0+1))*rayScale t N=2^a*B*v N) :
    2^a ≤ oneChainBound K B:=by
  let Q:=2*(B+K)+1
  let A:=K*(Q+1)
  obtain ⟨up,low⟩:=head_strip pos edge
  rcases head_bound (by positivity : 0<2^a) kp (rayScale_pos t N) up low balance with small|head
  · exact small.le.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have ap : 0<K*(v 0+1):=Nat.mul_pos kp (Nat.succ_pos _)
  have power:=power_of_single_tail ap bp oddB big prime rise pos edge balance
  have scale : K*(v 0+1) ≤ A:=Nat.mul_le_mul_left K (Nat.add_le_add_right head 1)
  have maxed:=max_le_max_left B scale
  have heights : gapHorizon (v 0) B ≤ gapHorizon Q B:=Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ head)) _
  have upper : gapHorizon (v 0) B+max B (K*(v 0+1)) ≤ gapHorizon Q B+max B A:=Nat.add_le_add heights maxed
  refine power.trans (Nat.mul_le_mul scale ?_)
  refine (Nat.pow_le_pow_left (Nat.add_le_add_left maxed B) _).trans (Nat.pow_le_pow_right ?_ upper)
  omega

end OMA.PrimeRayEuler

/- An explicit arithmetic upper bound for the fixed companion with at most one pure tail. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large OMA.PrimeRayEuler
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

private theorem exact_source {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    (2^a+1)*2^(shift991 V)*M U=2^a*ledger991 V*P U:=by
  obtain ⟨big,_,da,_,_,_,je,_,_,_,_,_,_,pr,wr,_,_,one,two,_⟩:=src
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  let d:=(257^j).log2
  have de : d≤a:=da
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pr _ (mem_union_left _ hr)).2.1.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have power : 2^d*2^(a-d)=2^a:=by rw [←pow_add];congr 1;omega
  change (2^a+1)*2^(d+w.1)*M U=2^a*(257^j*w.2)*P U
  calc _ = 2^d*((2^a+1)*2^w.1*M U):=by rw [pow_add];ring
       _ = 2^d*(2^(a-d)*257^j*w.2*P U):=congrArg _ raw.1
       _ = (2^d*2^(a-d))*(257^j*w.2)*P U:=by ring
       _ = _ :=by rw [power]

private theorem chain_nat_prod {v t : ℕ→ℕ} {N : ℕ} (edge : ∀i<N,v (i+1)+1=2^(t i)*v i) :
    (∏i∈range (N+1),(v i+1))*v N=(v 0+1)*rayScale t N*(∏i∈range (N+1),v i):=by
  have run (n : ℕ) (hn : n≤N) :
      (∏i∈range (n+1),(v i+1))*v n=(v 0+1)*rayScale t n*(∏i∈range (n+1),v i):=by
    induction n with
    | zero=>simp [rayScale]
    | succ n ih=>
      rw [prod_range_succ (fun i=>v i+1) (n+1),prod_range_succ v (n+1),rayScale]
      have eq:=ih (by omega)
      have e:=edge n hn
      rw [e]
      calc _=((∏i∈range (n+1),(v i+1))*v n)*(2^(t n)*v (n+1)):=by ring
           _=_:=by rw [eq];ring
  exact run N le_rfl

def fixedPrefixBound (V F : Finset ℕ) : ℕ:=
  oneChainBound (2^(shift991 V)*M F) (ledger991 V*P F)

def explicitTailBound (V : Finset ℕ) (H : ℕ) : ℕ:=
  fixedPrefixBound V (ordinarySet V H)

/-- A closed, computable upper bound for 2^a. The formula uses only V and H. -/
theorem explicit_one_tail_bound (V : Finset ℕ) (H : ℕ) {a : ℕ} {U : Finset ℕ}
    (actual : Source991 V a U) (tail : OnePureTail U H) : 2^a≤explicitTailBound V H:=by
  classical
  let F:=U.filter (fun p=>p≤H)
  let W:=U.filter (fun p=>H<p)
  let K:=2^(shift991 V)*M F
  let B:=ledger991 V*P F
  let X:=2^a
  have data:=source_fields actual
  have pr (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2:=by
    have el:=data.1 _ hr
    exact ⟨el.2.2.1,by have:=el.2.1;omega⟩
  have sub : F⊆ordinarySet V H:=by
    intro p hp
    obtain ⟨hu,small⟩:=mem_filter.mp hp
    obtain ⟨off,low,prime,n607,n991,n1783,d3,d5,d7⟩:=data.1 _ hu
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small,prime⟩,low,off,n607,n991,n1783,d3,d5,d7⟩
  let T:=ordinarySet V H
  have tp : 0<P T:=prod_pos (fun r hr=>(Nat.prime_of_mem_primesLE (mem_filter.mp hr).1).pos)
  have pmle : P F ≤ P T:=Nat.le_of_dvd tp (prod_dvd_prod_of_subset F T (fun r:ℕ=>r) sub)
  have mmle : M F ≤ M T:=Nat.le_of_dvd (prod_pos (fun r (_:r∈T)=>Nat.succ_pos r))
    (prod_dvd_prod_of_subset F T (fun r:ℕ=>r+1) sub)
  have below : fixedPrefixBound V F ≤ explicitTailBound V H:=
    oneChainBound_mono (Nat.mul_le_mul_left _ mmle) (Nat.mul_le_mul_left _ pmle) (Nat.mul_pos data.2.2.1 tp)
  apply le_trans _ below
  change X≤oneChainBound K B
  have split : F∪W=U:=by
    ext p
    by_cases pu:p∈U <;> by_cases small:p≤H <;> simp [F,W,pu,small,Nat.lt_of_not_ge]
  have dis : Disjoint F W:=by
    apply disjoint_left.mpr
    intro p hp hw
    exact (Nat.not_lt_of_ge (mem_filter.mp hp).2) (mem_filter.mp hw).2
  have pm : P U=P F*P W:=(congrArg P split.symm).trans (prod_union dis)
  have mm : M U=M F*M W:=(congrArg M split.symm).trans (prod_union dis)
  have fpr (p : ℕ) (h : p∈F):=pr p (mem_filter.mp h).1
  have wpr (p : ℕ) (h : p∈W):=pr p (mem_filter.mp h).1
  have pf : 0<P F:=prod_pos (fun p h=>(fpr p h).1.pos)
  have pw : 0<P W:=prod_pos (fun p h=>(wpr p h).1.pos)
  have kp : 0<K:=Nat.mul_pos (by positivity) (prod_pos (fun p _=>Nat.succ_pos p))
  have bp : 0<B:=Nat.mul_pos data.2.2.1 pf
  have xp : 0<X:=by dsimp [X];positivity
  have og : ¬2∣ledger991 V:=Nat.prime_two.coprime_iff_not_dvd.mp data.2.1.symm
  have ofp : ¬2∣P F:=by
    intro dv
    obtain ⟨r,hr,div⟩:=(Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dv
    exact (fpr _ hr).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (fpr _ hr).1).mp div).symm
  have ob : Odd B:=Nat.odd_iff.mpr (by
    have nd : ¬2∣B:=fun dv=>(Nat.prime_two.dvd_mul.mp dv).elim og ofp
    omega)
  have global:=exact_source actual
  rw [pm,mm] at global
  have joined : (X+1)*K*M W=X*B*P W:=by
    simpa only [X,K,B,Nat.mul_assoc] using global
  obtain ⟨n,v,asc,description,links⟩:=tail
  change W=(range n).image v at description
  cases n with
  | zero=>
    have nil : W=∅:=by simpa only [range_zero,image_empty] using description
    rw [nil] at joined
    simp only [M,P,prod_empty,mul_one] at joined
    have eq : X*K+K=X*B:=by simpa only [Nat.add_mul,one_mul] using joined
    have dvd : X∣X*K+K:=by rw [eq];exact dvd_mul_right _ _
    have dK:= (Nat.dvd_add_right (dvd_mul_right X K)).mp dvd
    exact (Nat.le_of_dvd kp dK).trans ((show K≤2*K by omega).trans (le_max_left _ _))
  | succ N=>
    have posV (i : ℕ) (hi : i≤N) : (v i).Prime ∧ v i≠2:=by
      apply wpr
      rw [description]
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
    have pp(i : ℕ)(hi:i≤N):= (posV i hi).1
    have head : 2<v 0:=by have h:=posV 0 (Nat.zero_le _);have:=h.1.two_le;omega
    let t (i : ℕ):=if h:i<N then (links i (by omega)).choose else 0
    have step (i : ℕ) (hi : i<N) : v (i+1)+1=2^(t i)*v i:=by
      simpa only [t,dif_pos hi] using (links i (by omega)).choose_spec
    have tall (i : ℕ) (hi : i<N) : 0<t i:=by
      by_contra! zero
      have eq:=step i hi
      rw [show t i=0 by omega,pow_zero,one_mul] at eq
      have mon:=asc (show i < i+1 by omega)
      omega
    have wd : P W=∏i∈range (N+1),v i:=by
      rw [description]
      exact prod_image (fun _ _ _ _ same=>asc.injective same)
    have wm : M W=∏i∈range (N+1),(v i+1):=by
      rw [description]
      exact prod_image (fun _ _ _ _ same=>asc.injective same)
    have clean : M W*v N=(v 0+1)*rayScale t N*P W:=by rw [wd,wm];exact chain_nat_prod step
    have natural : (X+1)*(K*(v 0+1))*rayScale t N=X*B*v N:=by
      apply Nat.eq_of_mul_eq_mul_left pw
      calc P W*((X+1)*(K*(v 0+1))*rayScale t N)=((X+1)*K)*((v 0+1)*rayScale t N*P W):=by ring
           _=((X+1)*K*M W)*v N:=by rw [←clean];ring
           _=P W*(X*B*v N):=by rw [joined];ring
    exact binary_chain_bound kp bp ob head pp (fun i j ij _=>asc ij) tall step natural

end OMA.Weight257Frontier

#print axioms OMA.PrimeRayEuler.binary_chain_bound
#print axioms OMA.Weight257Frontier.explicit_one_tail_bound
