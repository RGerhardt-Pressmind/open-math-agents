import Weight257CoherentRay
import PurePrimeRayEuler

/-!
# Two disjoint pure prime rays or infinitely many jointly realized Mersenne primes

For an unbounded family of solutions with one fixed 991 companion, local
agreement yields an infinite limiting prime support. Its Euler product equals
the exact rational value fixed by the companion. A single pure prime ray has
irrational Euler product, so removing any such ray still leaves infinitely
many primes. If the limiting support contains only finitely many Mersenne
primes, the successor valuation and uniqueness rules give a second, disjoint ray.
Every finite pair of initial segments occurs together at arbitrarily large exponents.
The theorem covers arbitrary additional predicates on the witnesses.

The last corollary bounds a uniformly for every fixed V and cutoff H whenever
the increasing sequence of binary primes above H forms just one pure chain.
-/

/- Any locally recurring infinite support has the exact rational mass of its fixed companion. -/
namespace OMA.Weight257Frontier
open Finset Filter OMA.Weight257Large OMA.QIndex
open scoped Topology
set_option maxHeartbeats 2200000

noncomputable def limitCut (L : Set ℕ) (H : ℕ) : Finset ℕ:=by
  classical
  exact (range H).filter (fun p=>p∈L)

theorem mem_limitCut {L : Set ℕ} {H p : ℕ} :
    p∈limitCut L H ↔ p<H ∧ p∈L :=by classical simp [limitCut]

noncomputable def limitMass (L : Set ℕ) (H : ℕ) : ℝ := (mass (limitCut L H):ℝ)

def shift991 (V : Finset ℕ) : ℕ :=
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  (257^j).log2+(26-L)

private theorem prefix_near (V : Finset ℕ) (eps : ℝ) (ep : 0<eps) :
    ∃H0,∀H≥H0,∀a U,Source991 V a U →
    (((2:ℝ)^a+1)*2^(shift991 V)*(mass (U.filter (fun r=>r<H)):ℝ)≤(2:ℝ)^a*(ledger991 V)) ∧
    (2:ℝ)^a*(ledger991 V)≤(1+eps)*((2^a+1)*2^(shift991 V)*(mass (U.filter (fun r=>r<H)):ℝ)) :=by
  obtain ⟨H0,bound⟩:=registered_prefix V eps ep
  refine ⟨H0,?_⟩
  intro H h a U w
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20⟩:=w
  exact (bound H h a U a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20).2

private theorem agreement_cut {S : Finset ℕ} {L : Set ℕ} {H : ℕ}
    (agree : ∀r<H,(r∈S ↔ r∈L)) : S.filter (fun r=>r<H)=limitCut L H :=by
  ext r
  simp only [mem_filter,mem_limitCut]
  by_cases hr:r<H
  · simp only [hr,and_true,true_and,agree r hr]
  · simp [hr]

theorem limit_mass_converges {V : Finset ℕ} {a : ℕ→ℕ} {S : ℕ→Finset ℕ} {L : Set ℕ}
    (large : ∀n,n≤a n) (actual : ∀n,Source991 V (a n) (S n))
    (recur : ∀H N:ℕ,∃n≥N,∀r<H,(r∈S n↔r∈L)) :
    Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V))) :=by
  let G:ℝ:=ledger991 V
  let D:ℝ:=(2:ℝ)^(shift991 V)
  have dp : 0<D:=by dsimp [D];positivity
  have gp : 0<G:=by dsimp only [G];exact_mod_cast (source_fields (actual 0)).2.2.1
  have intervals (eps : ℝ) (ep : 0<eps) : ∃H0,∀H≥H0,
      D*limitMass L H≤G ∧ G≤(1+eps)*(D*limitMass L H):=by
    obtain ⟨H0,valid⟩:=prefix_near V eps ep
    refine ⟨H0,?_⟩
    intro H hH
    let x:=D*limitMass L H
    have xp : 0≤x:=by
      have pos : (0:ℚ) ≤ mass (limitCut L H):=Finset.prod_nonneg fun p _=>by positivity
      exact mul_nonneg dp.le (by unfold limitMass;exact_mod_cast pos)
    have window (N : ℕ) : ∃z:ℕ,(N:ℝ)≤(2:ℝ)^z ∧
        ((2:ℝ)^z+1)*x≤2^z*G ∧ 2^z*G≤(1+eps)*((2^z+1)*x):=by
      obtain ⟨n,hn,agree⟩:=recur H N
      have p:=valid H hH (a n) (S n) (actual n)
      rw [agreement_cut agree] at p
      refine ⟨a n,?_,?_⟩
      · exact_mod_cast hn.trans ((large n).trans (a n).lt_two_pow_self.le)
      · simpa only [x,D,G,limitMass,mul_assoc] using p
    constructor
    · obtain ⟨z,_,le,_⟩:=window 0
      by_contra! tooBig
      have powPos : (0:ℝ)<2^z:=by positivity
      have impossible:=mul_lt_mul_of_pos_left tooBig powPos
      change G<x at tooBig
      nlinarith only [impossible,le,xp]
    · by_contra! short
      change (1+eps)*x<G at short
      have diff : 0<G-(1+eps)*x:=sub_pos.mpr short
      obtain ⟨N,hN⟩:=exists_nat_gt ((1+eps)*x/(G-(1+eps)*x))
      obtain ⟨z,cap,_,bound⟩:=window N
      have enough := (div_lt_iff₀ diff).mp (hN.trans_le cap)
      nlinarith only [enough,bound]
  apply Metric.tendsto_atTop.mpr
  intro delta positive
  let eps:=delta/(G/D+1)
  have rpos:=div_pos gp dp
  have ep : 0<eps:=div_pos positive (by linarith)
  obtain ⟨H0,restrict⟩:=intervals eps ep
  refine ⟨H0,?_⟩
  intro H hh
  obtain ⟨lb,ub⟩:=restrict H hh
  have mx : limitMass L H≤G/D:=(le_div_iff₀ dp).mpr (by simpa only [mul_comm] using lb)
  have distId : dist (limitMass L H) (G/D)=G/D-limitMass L H:=by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr mx)];ring
  change dist (limitMass L H) (G/D)<delta
  rw [distId]
  have rp : 0<G/D+1:=by linarith
  have val : eps*(G/D+1)=delta:=div_mul_cancel₀ _ rp.ne'
  have left : G/D≤(1+eps)*limitMass L H:=(div_le_iff₀ dp).mpr (by nlinarith only [ub])
  have upper := mul_le_mul_of_nonneg_left mx ep.le
  nlinarith only [left,upper,val,ep]

end OMA.Weight257Frontier

/- In a rational limiting forest, the complement of each pure infinite prime ray is infinite. -/
namespace OMA.Weight257Frontier
open Finset Filter OMA.QIndex OMA.PrimeRayEuler
open scoped Topology
set_option maxHeartbeats 2200000

theorem remainder_infinite {V : Finset ℕ} {L : Set ℕ} {v t : ℕ→ℕ}
    (conv : Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V))))
    (into : ∀i,v i∈L) (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (positive : ∀i,0<t i) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    (L\Set.range v).Infinite:=by
  classical
  intro finite
  let F:=finite.toFinset
  have mf (p : ℕ) : p∈F ↔ p∈L ∧ p∉Set.range v:=finite.mem_toFinset
  let W (n : ℕ):=(range (n+1)).image v
  have dis (n : ℕ) : Disjoint F (W n):=by
    apply disjoint_left.mpr
    intro p fp wp
    obtain ⟨i,_,rfl⟩:=mem_image.mp wp
    exact (mf _ |>.mp fp).2 ⟨i,rfl⟩
  have finCut {n : ℕ} (large : F.sup id≤n) : limitCut L (v n+1)=F∪W n:=by
    ext p
    rw [mem_limitCut,mem_union]
    constructor
    · rintro ⟨pb,pl⟩
      by_cases hit : p∈Set.range v
      · obtain ⟨i,rfl⟩:=hit
        have le : i≤n:=asc.le_iff_le.mp (Nat.le_of_lt_succ pb)
        exact Or.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
      · exact Or.inl ((mf _).mpr ⟨pl,hit⟩)
    · rintro (fp|wp)
      · have hp : p≤F.sup id:=Finset.le_sup (f:=id) fp
        have vn : n≤v n:=asc.id_le n
        exact ⟨by omega,((mf _).mp fp).1⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp wp
        have low : i≤n:=Nat.le_of_lt_succ (mem_range.mp hi)
        exact ⟨Nat.lt_succ_of_le (asc.monotone low),into i⟩
  have img (n : ℕ) : (mass (W n):ℝ)=primeRayProduct v n:=by
    unfold mass primeRayProduct W
    rw [Finset.prod_image (fun _ _ _ _ eq=>asc.injective eq)]
    push_cast
    rfl
  have agree : (fun n=>limitMass L (v n+1))=ᶠ[atTop] (fun n=>(mass F:ℝ)*primeRayProduct v n):=by
    filter_upwards [eventually_ge_atTop (F.sup id)] with n hn
    rw [limitMass,finCut hn,←img]
    norm_cast
    exact prod_union (dis n)
  have climbs : Tendsto (fun n=>v n+1) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    have grow : n≤v n:=asc.id_le n
    omega
  have exactMass:= (conv.comp climbs).congr' agree
  obtain ⟨x,irr,prodlim⟩:=ray_euler_irrational big prime asc positive edge
  have joint:= (tendsto_const_nhds (x:=(mass F:ℝ))).mul prodlim
  have same: (mass F:ℝ)*x=(ledger991 V:ℝ)/(2:ℝ)^(shift991 V):=
    tendsto_nhds_unique joint exactMass
  have mz : (mass F:ℝ)≠0:=by
    have pos : (0:ℚ) < mass F:=Finset.prod_pos fun p _=>by positivity
    exact_mod_cast pos.ne'
  apply irr
  refine ⟨(ledger991 V:ℚ)/2^(shift991 V)/mass F,?_⟩
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  exact (div_eq_iff mz).mpr (by simpa only [mul_comm] using same.symm)

end OMA.Weight257Frontier

/- An infinite rational forest with finitely many pure endpoints contains two disjoint infinite rays. -/
namespace OMA.Weight257Frontier
open Finset Filter
open scoped Topology
set_option maxHeartbeats 2000000

def risingPure (L : Set ℕ) (v : ℕ→ℕ) : Prop :=
  ∀i,v i∈L ∧ v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i

private theorem positive_odd_power {x y t : ℕ} (hx : x%3=1) (hy : y%3=1)
    (edge : x+1=2^t*y) : Odd t:=by
  rcases Nat.even_or_odd t with ⟨r,tr⟩|ot
  · have evenExp : t=2*r:=by omega
    have power : (2:ℕ)^t ≡ 1 [MOD 3]:=by
      rw [evenExp,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow r
    have y1 : y ≡ 1 [MOD 3]:=hy
    have val : (2^t*y)%3=1:=by simpa only [Nat.ModEq,one_mul] using power.mul y1
    omega
  · exact ot

theorem two_rays_in_limit {V : Finset ℕ} {L : Set ℕ} (inf : L.Infinite)
    (admiss : ∀p∈L,2<p ∧ p.Prime ∧ p%3=1) (ends : {p∈L | pureChild p∉L}.Finite)
    (unique : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q)
    (conv : Tendsto (limitMass L) atTop (𝓝 ((ledger991 V:ℝ)/(2:ℝ)^(shift991 V)))) :
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧ risingPure L v ∧ risingPure L w:=by
  have down {p : ℕ} (hc : pureChild p∈L) : pureChild p<p:=
    (pureChild_active (by have h:=(admiss _ hc).1;omega)).1
  have law {v : ℕ→ℕ} (mem : ∀i,v i∈L)
      (edges : ∀i,v i<v (i+1) ∧ pureChild (v (i+1))=v i) : risingPure L v:=by
    intro i
    obtain ⟨rise,child⟩:=edges i
    have nz : pureChild (v (i+1))≠0:=by have lo:=(admiss _ (mem i)).1;omega
    have step:=(pureChild_active nz).2
    rw [child] at step
    exact ⟨mem i,rise,_,positive_odd_power (admiss _ (mem (i+1))).2.2 (admiss _ (mem i)).2.2 step,step⟩
  obtain ⟨v,mv,edges⟩:=ray_of_finite_ends inf ends (fun _ _ h=>down h) unique
  have vr:=law mv edges
  choose t todd step using fun i=>(vr i).2.2
  have positive (i : ℕ) : 0<t i:=by obtain ⟨z,h⟩:=todd i;omega
  let K:=L\Set.range v
  have many : K.Infinite:=remainder_infinite conv mv (fun i=>(admiss _ (mv i)).1)
    (fun i=>(admiss _ (mv i)).2.1) (strictMono_nat_of_lt_succ (fun i=>(edges i).1)) positive step
  have newEnds : {p∈K | pureChild p∉K}.Finite:=by
    apply ends.subset
    rintro p ⟨hp,bad⟩
    refine ⟨hp.1,?_⟩
    intro hc
    by_cases hit:pureChild p∈Set.range v
    · obtain ⟨i,eq⟩:=hit
      have same := unique p hp.1 (v (i+1)) (mv _) hc (eq.symm.trans (edges i).2.symm)
      exact hp.2 ⟨i+1,same.symm⟩
    · exact bad ⟨hc,hit⟩
  obtain ⟨w,mw,links⟩:=ray_of_finite_ends many newEnds (fun _ _ h=>down h.1)
    (fun p hp q hq hc=>unique p hp.1 q hq.1 hc.1)
  refine ⟨v,w,?_,vr,law (fun i=>(mw i).1) links⟩
  apply Set.disjoint_left.mpr
  rintro p hv ⟨i,rfl⟩
  exact (mw i).2 hv

end OMA.Weight257Frontier

/- Both infinite alternatives consist of primes occurring together in actual fixed-companion witnesses. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

theorem registered_two_disjoint_rays_for (V : Finset ℕ) (extra : ℕ→Finset ℕ→Prop)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ W⊆U) ∨
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧
      risingPure (admissible991 V) v ∧ risingPure (admissible991 V) w ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ ∀i≤k,v i∈U ∧ w i∈U :=by
  classical
  choose expo S large both using unbounded
  have actual (n : ℕ) := (both n).1
  have fields (n : ℕ):=source_fields (actual n)
  let A:=admissible991 V
  let G:=ledger991 V
  let B (H : ℕ):=endOfBand G (ordinarySet V H)
  have admiss (n r : ℕ) : r∈S n → r∈A:=(fields n).1 r
  have basic (r : ℕ) (hr : r∈A) : 0<r ∧ r%3=1:=by
    obtain ⟨_,low,prime,_,_,_,suc,_,_⟩:=hr
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
      omega
    omega
  have primes (n r : ℕ) (hr : r∈S n) : r.Prime ∧ r≠2:=by
    have dat:=admiss n r hr
    exact ⟨dat.2.2.1,by have:=dat.2.1;omega⟩
  have occupied (H : ℕ) : ∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H:=by
    filter_upwards [eventually_ge_atTop (4*scale G (ordinarySet V H))] with n high
    rcases (fields n).2.2.2.2.2 H with tooSmall|inBand
    · exact False.elim (tooSmall.not_ge (high.trans ((large n).trans (expo n).lt_two_pow_self.le)))
    · exact inBand
  obtain ⟨L,inf,recur⟩:=limit_support S B occupied
  have inside {p : ℕ} (hp : p∈L) : p∈A:=by
    obtain ⟨n,_,agree⟩:=recur (p+1) 0
    exact admiss n p ((agree p (by omega)).mpr hp)
  have witnessed (W : Finset ℕ) (sub : (W:Set ℕ)⊆L) (N : ℕ) :
      ∃a U,N≤a ∧ Source991 V a U ∧ extra a U ∧ W⊆U:=by
    obtain ⟨n,hn,agree⟩:=recur (W.sup id+1) N
    refine ⟨expo n,S n,hn.trans (large n),actual n,(both n).2,?_⟩
    intro p hp
    have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
    exact (agree p (by omega)).mpr (sub hp)
  let K : Set ℕ:={p∈L | 2^(Nat.log 2 (p+1))=p+1}
  by_cases mi:K.Infinite
  · exact Or.inl ⟨K,mi,fun p hp=>⟨inside hp.1,hp.2⟩,fun W sub=>witnessed W (fun r hr=>(sub hr).1)⟩
  right
  have finiteK : K.Finite:=not_not.mp mi
  let M:=finiteK.toFinset
  let T (H : ℕ):=(range H).filter (fun p=>p∈L)
  have trunc (H : ℕ) : (∀p∈T H,p∈L) ∧ (∀p∈T H,p.Prime ∧ p≠2) ∧ (∀p∈T H,G.Coprime p) ∧
      ∃D i:ℕ,D*OMA.Weight257Large.M (T H)=2^i*G*P (T H):=by
    obtain ⟨n,_,agree⟩:=recur H 0
    have eq : (S n).filter (fun p=>p<H)=T H:=by
      ext p
      simp only [T,mem_filter,mem_range]
      by_cases low : p<H
      · simp only [low,and_true,true_and,agree p low]
      · simp [low]
    have sub : T H⊆S n:=eq ▸ filter_subset _ _
    obtain ⟨_,_,_,cop,⟨D,i,bal⟩,_⟩:=fields n
    obtain ⟨D',trim⟩:=trim_ordinary_source H (primes n) bal
    exact ⟨fun p hp=>(mem_filter.mp hp).2,fun p hp=>primes n p (sub hp),
      fun p hp=>cop p (sub hp),D',i,by simpa only [eq] using trim⟩
  have go : G.Coprime 2 := (fields 0).2.1
  have gp : 0<G := (fields 0).2.2.1
  have ecap (n : ℕ) : ((T n).filter (fun p=>pureChild p∉T n)).card
      ≤ 2*M.card+3*ArithmeticFunction.cardFactors G:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    have sub : mersennes (T n)⊆M:=by
      intro p h
      obtain ⟨mp,shape⟩:=mem_filter.mp h
      exact finiteK.mem_toFinset.mpr ⟨(trunc n).1 p mp,shape⟩
    exact (pure_end_bound go gp cop pr bal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  have unique (n : ℕ) : ∀p∈T n,∀q∈T n,pureChild p∈T n → pureChild p=pureChild q → p=q:=by
    obtain ⟨_,pr,cop,⟨D,i,bal⟩⟩:=trunc n
    exact pure_unique gp cop pr bal
  have endFinite : {p∈L | pureChild p∉L}.Finite:=by
    by_contra infinite
    obtain ⟨W,subset,size⟩:=(show {p∈L | pureChild p∉L}.Infinite from infinite).exists_subset_card_eq
      (2*M.card+3*ArithmeticFunction.cardFactors G+1)
    let H:=W.sup id+1
    have forced : W⊆(T H).filter (fun p=>pureChild p∉T H):=by
      intro p hp
      have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
      have st:=subset hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le low),st.1⟩,
        fun hit=>st.2 (mem_filter.mp hit).2⟩
    have bound:=(card_le_card forced).trans (ecap H)
    omega
  have uniq : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q:=by
    intro p hp q hq hc same
    let H:=p+q+1
    have mp : p∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hp⟩
    have mq : q∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hq⟩
    have ch:=pureChild_le p
    have mc : pureChild p∈T H:=mem_filter.mpr ⟨mem_range.mpr (by dsimp [H];omega),hc⟩
    exact unique H p mp q mq mc same
  have permitted (p : ℕ) (hp : p∈L) : 2<p ∧ p.Prime ∧ p%3=1:=by
    have w:=inside hp
    exact ⟨by have:=w.2.1;omega,w.2.2.1,(basic _ w).2⟩
  obtain ⟨v,w,disjoint,vr,wr⟩:=two_rays_in_limit inf permitted endFinite uniq (limit_mass_converges large actual recur)
  have lift {u : ℕ→ℕ} (uL : risingPure L u) : risingPure (admissible991 V) u:=
    fun i=>⟨inside (uL i).1,(uL i).2⟩
  refine ⟨v,w,disjoint,lift vr,lift wr,?_⟩
  intro k N
  let W:=(range (k+1)).image v ∪ (range (k+1)).image w
  have sub : (W:Set ℕ)⊆L:=by
    intro p hp
    rcases mem_union.mp hp with hv|hw
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      exact (vr i).1
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hw
      exact (wr i).1
  obtain ⟨a,U,hn,act,more,su⟩:=witnessed W sub N
  refine ⟨a,U,hn,act,more,?_⟩
  intro i hi
  have mi : i∈range (k+1):=mem_range.mpr (by omega)
  exact ⟨su (mem_union_left _ (mem_image.mpr ⟨i,mi,rfl⟩)),su (mem_union_right _ (mem_image.mpr ⟨i,mi,rfl⟩))⟩

theorem registered_two_disjoint_rays (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ W⊆U) ∨
    ∃v w : ℕ→ℕ,Disjoint (Set.range v) (Set.range w) ∧
      risingPure (admissible991 V) v ∧ risingPure (admissible991 V) w ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U ∧ w i∈U :=by
  have src : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ True:=by
    intro N
    obtain ⟨a,U,hn,hw⟩:=unbounded N
    exact ⟨a,U,hn,hw,trivial⟩
  simpa only [true_and] using registered_two_disjoint_rays_for V (fun _ _=>True) src

end OMA.Weight257Frontier

/- A uniform exponent bound when the primes above a prescribed cutoff form just one pure chain. -/
namespace OMA.Weight257Frontier
open Finset
set_option maxHeartbeats 2000000

/-- The increasing enumeration of the primes of U above H satisfies the pure
dyadic successor equality on each consecutive pair. The empty tail is allowed. -/
def OnePureTail (U : Finset ℕ) (H : ℕ) : Prop :=
  ∃n:ℕ,∃v:ℕ→ℕ,StrictMono v ∧ U.filter (fun p=>H<p)=(range n).image v ∧
    ∀i,i+1<n → ∃t:ℕ,v (i+1)+1=2^t*v i

private theorem no_mersenne_pair {U : Finset ℕ} {H p q : ℕ} (tail : OnePureTail U H)
    (pr : ∀r∈U,r.Prime ∧ r≠2) (pm : p∈U) (qm : q∈U) (hp : H<p) (hq : H<q)
    (ps : 2^(Nat.log 2 (p+1))=p+1) (qs : 2^(Nat.log 2 (q+1))=q+1) : p=q:=by
  obtain ⟨n,v,_,enumer,edges⟩:=tail
  have unique (x : ℕ) (mem : x∈U) (large : H<x) (shape : 2^(Nat.log 2 (x+1))=x+1) : x=v 0:=by
    have inImg:=enumer ▸ (mem_filter.mpr ⟨mem,large⟩ : x∈U.filter (fun r=>H<r))
    obtain ⟨i,ii,rfl⟩:=mem_image.mp inImg
    cases i with
    | zero=>rfl
    | succ i=>
      obtain ⟨t,line⟩:=edges i (mem_range.mp ii)
      have old : v i∈U:=by
        have s : v i∈(range n).image v:=mem_image.mpr ⟨i,mem_range.mpr (by have:=mem_range.mp ii;omega),rfl⟩
        exact (mem_filter.mp (enumer.symm ▸ s)).1
      have dv : v i∣2^(Nat.log 2 (v (i+1)+1)):=shape.symm ▸ line ▸ dvd_mul_left _ _
      have d2:=(pr _ old).1.dvd_of_dvd_pow dv
      exact False.elim ((pr _ old).2 ((Nat.prime_dvd_prime_iff_eq (pr _ old).1 Nat.prime_two).mp d2))
  exact (unique p pm hp ps).trans (unique q qm hq qs).symm

private theorem no_crossing {U : Finset ℕ} {H x y z t : ℕ} (tail : OnePureTail U H)
    (pr : ∀r∈U,r.Prime ∧ r≠2) (xm : x∈U) (ym : y∈U) (zm : z∈U)
    (hx : H<x) (xy : x<y) (yz : y<z) (line : z+1=2^t*x) : False:=by
  obtain ⟨n,v,asc,enumer,edges⟩:=tail
  have location (p : ℕ) (hp : p∈U) (lp : H<p) : ∃i<n,v i=p:=by
    obtain ⟨i,hi,eq⟩:=mem_image.mp (enumer ▸ (mem_filter.mpr ⟨hp,lp⟩ : p∈U.filter (fun r=>H<r)))
    exact ⟨i,mem_range.mp hi,eq⟩
  obtain ⟨i,ii,ex⟩:=location x xm hx
  obtain ⟨j,jj,ey⟩:=location y ym (by omega)
  obtain ⟨k,kk,ez⟩:=location z zm (by omega)
  have ij : i<j:=asc.lt_iff_lt.mp (by rwa [ex,ey])
  have jk : j<k:=asc.lt_iff_lt.mp (by rwa [ey,ez])
  cases k with
  | zero=>omega
  | succ k=>
    have old : v k∈U:=by
      have s : v k∈(range n).image v:=mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
      exact (mem_filter.mp (enumer.symm ▸ s)).1
    obtain ⟨s,hstep⟩:=edges k kk
    rw [ez] at hstep
    have dx : x∣2^s*v k:=hstep ▸ line ▸ dvd_mul_left _ _
    have px:=(pr _ xm).1
    have dvd:= (px.dvd_mul.mp dx).resolve_left (fun d=>(pr _ xm).2 ((Nat.prime_dvd_prime_iff_eq px Nat.prime_two).mp (px.dvd_of_dvd_pow d)))
    have same:=(Nat.prime_dvd_prime_iff_eq px (pr _ old).1).mp dvd
    have indices:=asc.injective (ex.trans same)
    omega

private theorem crossing_indices {A : Set ℕ} {v w : ℕ→ℕ} (vr : risingPure A v) (wr : risingPure A w)
    (dis : Disjoint (Set.range v) (Set.range w)) (H : ℕ) :
    ∃i j:ℕ,H<v i ∧ v i<w j ∧ w j<v (i+1):=by
  have vs:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
  have ws:=strictMono_nat_of_lt_succ (fun i=>(wr i).2.1)
  let j:=v (H+1)+1
  have jj : v (H+1)<w j:=(show v (H+1)<j from Nat.lt_succ_self _).trans_le (ws.id_le j)
  have hi : ∃i,w j<v i:=⟨w j+1,by have h : w j+1≤v (w j+1):=vs.id_le _;omega⟩
  let k:=Nat.find hi
  have high : w j<v k:=Nat.find_spec hi
  have later : H+1<k:=vs.lt_iff_lt.mp (jj.trans high)
  obtain ⟨i,ki⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have ne : v i≠w j:=by
    intro eq
    exact Set.disjoint_left.mp dis ⟨i,rfl⟩ ⟨j,eq.symm⟩
  have pre := Nat.find_min hi (show i<k by omega)
  have pi : H<v i:=by have b : i≤v i:=vs.id_le _;omega
  exact ⟨i,j,pi,by omega,by simpa only [ki] using high⟩

/-- The fixed companion admits only bounded exponents among witnesses
whose ordinary primes above H form one pure dyadic chain. -/
theorem one_tail_exponent_bound (V : Finset ℕ) (H : ℕ) :
    ∃X:ℕ,∀a U,Source991 V a U → OnePureTail U H → a≤X:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ OnePureTail U H:=by
    intro N
    obtain ⟨a,U,w,tail,big⟩:=unbound N
    exact ⟨a,U,big.le,w,tail⟩
  have pr {a : ℕ} {U : Finset ℕ} (act : Source991 V a U) (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2:=by
    have data:=(source_fields act).1 _ hr
    exact ⟨data.2.2.1,by have:=data.2.1;omega⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>OnePureTail U H) un with
    ⟨K,many,mer,real⟩|⟨v,w,d,vr,wr,real⟩
  · have next (h : ℕ) : ∃p∈K,h<p:=by
      by_contra! none
      exact many ((Set.finite_le_nat h).subset none)
    obtain ⟨p,mp,lp⟩:=next H
    obtain ⟨q,mq,lq⟩:=next p
    have sub : (({p,q}:Finset ℕ):Set ℕ)⊆K:=by
      intro r hr
      simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl
      · exact mp
      · exact mq
    obtain ⟨a,U,_,act,tail,old⟩:=real {p,q} sub 0
    exact lq.ne (no_mersenne_pair tail (pr act) (old (by simp)) (old (by simp)) lp (by omega) (mer _ mp).2 (mer _ mq).2)
  · obtain ⟨i,j,above,xy,yz⟩:=crossing_indices vr wr d H
    obtain ⟨a,U,_,act,tail,mem⟩:=real (max (i+1) j) 0
    obtain ⟨t,_,line⟩:=(vr i).2.2
    exact no_crossing tail (pr act) (mem i (by omega)).1 (mem j (by omega)).2
      (mem (i+1) (by omega)).1 above xy yz line

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.registered_two_disjoint_rays_for
#print axioms OMA.Weight257Frontier.registered_two_disjoint_rays
#print axioms OMA.Weight257Frontier.one_tail_exponent_bound
