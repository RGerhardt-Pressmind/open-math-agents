import Weight257IndexTerminals

/-!
# Finite vertices for individual prime indices in the 991 source

Fix a companion V in Left to Solve #62857.H4. For each prime p dividing a/8,
the final theorem allocates its seed to a subset S of the original binary
support. The odd payment g of S belongs to a finite set determined by V.

Write Q=257g and H for the largest power of two below Q. The ratio
A=floor(H/(Q-H))+1 yields an explicit choice: either 2^(8p)<4A or there
is a prime r in S strictly below 64A(Ω(g)+1)+4. For r≤32p an actual
larger vertex t in this same S satisfies r | t+1. The admissibility test
on g itself uses only comparisons of integers.
-/

/- How many ordinary vertices can spend a factor of the fixed odd denominator. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

theorem exceptional_capacity {D i g : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (bal : D*M S=2^i*g*P S) :
    2^(S.filter (fun p=>¬g.Coprime (p+1))).card≤g ∧
    (S.filter (fun p=>¬g.Coprime (p+1))).card≤ArithmeticFunction.cardFactors g := by
  let E:=S.filter (fun p=>¬g.Coprime (p+1))
  let A:=∏p∈E,g.gcd (p+1)
  have sub : E⊆S := filter_subset _ _
  have lo : 2^E.card≤A := by
    have each (p : ℕ) (hp : p∈E) : 2≤g.gcd (p+1) := by
      have ne := (mem_filter.mp hp).2
      have pos := Nat.gcd_pos_of_pos_left (p+1) gp
      change g.gcd (p+1)≠1 at ne
      omega
    simpa [A] using prod_le_prod' each
  have du : A∣M S := by
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.gcd_dvd_right _ _)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have dg : A∣g^E.card := by
    have h := Finset.prod_dvd_prod_of_dvd (s:=E) (fun p=>g.gcd (p+1)) (fun _=>g) (fun p _=>Nat.gcd_dvd_left _ _)
    simpa only [prod_const] using h
  have cp : (g^E.card).Coprime (2^i*P S) :=
    ((go.pow_right _).mul_right (Nat.Coprime.prod_right (fun p hp=>cop _ hp))).pow_left _
  have right := du.mul_left D
  rw [bal,show 2^i*g*P S=(2^i*P S)*g by ring] at right
  have winner := (cp.coprime_dvd_left dg).dvd_of_dvd_mul_left right
  refine ⟨lo.trans (Nat.le_of_dvd gp winner),?_⟩
  obtain ⟨z,gz⟩:=winner
  have hp : 0<A := (Nat.two_pow_pos _).trans_le lo
  have zp : z≠0 := by rintro rfl;simp_all
  have factorBound : ArithmeticFunction.cardFactors A≤ArithmeticFunction.cardFactors g := by
    rw [gz,ArithmeticFunction.cardFactors_mul hp.ne' zp];omega
  have sum (X : Finset ℕ) (incl : X⊆E) :
      X.card≤ArithmeticFunction.cardFactors (∏p∈X,g.gcd (p+1)) := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert p X fresh ih =>
      have sx:=insert_subset_iff.mp incl
      have ne := (mem_filter.mp sx.1).2
      change g.gcd (p+1)≠1 at ne
      have pg := Nat.gcd_pos_of_pos_left (p+1) gp
      have one := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega : 1<g.gcd (p+1))
      have prod : 0<∏q∈X,g.gcd (q+1):=prod_pos (fun q _=>Nat.gcd_pos_of_pos_left _ gp)
      rw [card_insert_of_notMem fresh,prod_insert fresh,ArithmeticFunction.cardFactors_mul pg.ne' prod.ne']
      have less := ih sx.2
      omega
  exact (sum E Subset.rfl).trans factorBound

end OMA.Weight257Frontier

/- A paid seed component of appreciable mass contains an ordinary vertex in a fixed interval. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem local_val {D i g : ℕ} {S : Finset ℕ} (gp : 0<g)
    (pr : ∀p∈S,p.Prime) (bal : D*M S=2^i*g*P S)
    {r : ℕ} (_rp : r.Prime) (r2 : r≠2) (rg : ¬r∣g) :
    D.factorization r+(∑p∈S,(p+1).factorization r)=if r∈S then 1 else 0 := by
  have den : P S≠0 := (prod_pos (fun p hp=>(pr _ hp).pos)).ne'
  have num : M S≠0 := (prod_pos (fun p _=>Nat.succ_pos p)).ne'
  have rhs : 0<2^i*g*P S := Nat.mul_pos (Nat.mul_pos (by positivity) gp) (Nat.pos_of_ne_zero den)
  have dp := (Nat.pos_of_mul_pos_right (bal ▸ rhs)).ne'
  have vec := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dp num,Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gp.ne') den,
      Nat.factorization_mul (a:=2^i) (by positivity) gp.ne',Nat.prime_two.factorization_pow,
      Nat.factorization_prod (fun p (_:p∈S)=>Nat.succ_ne_zero p),
      Nat.factorization_prod (fun p h=>(pr _ h).ne_zero)] at vec
  have val := congrArg (fun f : ℕ→₀ℕ=>f r) vec
  have simple : (∑p∈S,p.factorization r)=if r∈S then 1 else 0 := by
    calc _ = ∑p∈S,(if p=r then 1 else 0) := by
           apply sum_congr rfl;intro p hp;rw [(pr _ hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm r2,if_false,Nat.factorization_eq_zero_of_not_dvd rg,zero_add] using val

private theorem powers_separate {A : Finset ℕ} (dy : ∀q∈A,∃k:ℕ,q+1=2^k) :
    ∀p∈A,∀q∈A,p<q → 2*p+1≤q := by
  intro p mp q mq less
  obtain ⟨k,pk⟩:=dy p mp
  obtain ⟨l,ql⟩:=dy q mq
  have kl : k<l := by
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no
    omega
  have step := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k+1≤l by omega)
  rw [pow_succ] at step
  omega

/-- If all ordinary vertices exceed L, the pure dyadic leaves occupy a geometric
tail; at most g other leaves can spend an odd endpoint. -/
theorem mass_ceiling_of_count {D i g L N : ℕ} {S : Finset ℕ}
    (_go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S)
    (floor : 5≤L) (large : ∀p∈S,L≤p) (count : (S.filter (fun p=>¬g.Coprime (p+1))).card≤N) :
    OMA.QIndex.mass S ≤ ((L:ℚ)+1)/(L-3) * (1+2/(L-1))^N := by
  classical
  obtain ⟨f,hf⟩ := exists_child (∅:Finset ℕ)
  let β := fun p : ℕ=>((p:ℚ)+1)/(p-1)
  let R:=S.filter (fun p=>f p∉S)
  have sub : R⊆S := filter_subset _ _
  have sq (c : ℕ) (mc : c∈S) := local_val gp (fun p m=>(pr p m).1) bal
    (pr c mc).1 (pr c mc).2 (fun h=>(pr c mc).1.not_dvd_one (by
      have cp: c.Coprime g:=(cop c mc).symm
      exact (Nat.coprime_iff_gcd_eq_one.mp cp) ▸ Nat.dvd_gcd (dvd_refl c) h))
  have unique (p : ℕ) (mp : p∈S) (q : ℕ) (mq : q∈S) (mc : f p∈S) (eq : f p=f q) : p=q := by
    by_contra ne
    have ub := sq _ mc
    rw [if_pos mc] at ub
    have ppos := (pr _ mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero p) (hf p).1
    have qpos := (pr _ mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) (eq ▸ (hf q).1)
    have qle := single_le_sum (s:=S.erase p) (f:=fun r:ℕ=>(r+1).factorization (f p))
      (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm ne,mq⟩)
    change 0<(p+1).factorization (f p) at ppos
    change 0<(q+1).factorization (f p) at qpos
    have cut:=sum_erase_add S (fun r:ℕ=>(r+1).factorization (f p)) mp
    omega
  have step (p : ℕ) (hp : p∈S) (mc : f p∈S) : 2*f p≤p+1 :=
    two_mul_le (pr _ mc).1 (pr _ mc).2 (pr _ hp).1 (pr _ hp).2 (hf p).1
  have paths : OMA.QIndex.mass S≤∏p∈R,β p :=
    path_bound f β S.card S rfl (fun p hp=>(pr _ hp).1.pos)
      (fun p hp mc=>by have:=step p hp mc;have:=(pr _ mc).1.two_le;omega) unique
      (fun p hp=>one_add_le_B (pr _ hp).1.two_le) (fun p hp mc=>B_step (pr _ mc).1.two_le (step p hp mc))
  let A:=R.filter (fun p=>g.Coprime (p+1))
  let E:=R\A
  have sa : A⊆R := filter_subset _ _
  have se : E⊆R := sdiff_subset
  have pure (p : ℕ) (hp : p∈A) : ∃k:ℕ,p+1=2^k := by
    have mp:=sub (sa hp)
    have cap := (mem_filter.mp hp).2
    have missing := (mem_filter.mp (sa hp)).2
    have unit : f p=1 := by
      by_contra no
      obtain ⟨fc,f2,_⟩ := (hf p).2.2.1 no
      have cg : ¬f p∣g := fun h=>fc.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp cap) ▸ Nat.dvd_gcd h (hf p).1)
      have val:=local_val gp (fun r h=>(pr _ h).1) bal fc f2 cg
      rw [if_neg missing] at val
      have valP:=fc.factorization_pos_of_dvd (Nat.succ_ne_zero p) (hf p).1
      change 0<(p+1).factorization (f p) at valP
      have le:=single_le_sum (s:=S) (f:=fun r:ℕ=>(r+1).factorization (f p)) (fun _ _=>Nat.zero_le _) mp
      omega
    obtain ⟨k,t,nt,id⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
    have one : t=1 := by
      by_contra n
      have prime:=Nat.minFac_prime n
      have d:=Nat.minFac_dvd t
      have n2 : t.minFac≠2 := fun e=>nt (e ▸ d)
      simpa using (hf p).2.1 unit _ prime n2 (id ▸ d.mul_left _)
    exact ⟨k,by simpa only [one,mul_one] using id⟩
  have included : E⊆S.filter (fun p=>¬g.Coprime (p+1)) := by
    intro p hp
    obtain ⟨mem,n⟩:=mem_sdiff.mp hp
    exact mem_filter.mpr ⟨sub mem,fun cp=>n (mem_filter.mpr ⟨mem,cp⟩)⟩
  have size : E.card≤N := (card_le_card included).trans count
  have dy := tail_bound A.card A L rfl (by omega) (fun p h=>large _ (sub (sa h))) (powers_separate pure)
  have other : (∏p∈E,β p)≤(1+2/((L:ℚ)-1))^E.card := by
    have bound (p : ℕ) (hp : p∈E) : β p≤1+2/((L:ℚ)-1) := by
      have le:=B_anti (show 2≤L by omega) (large p (sub (se hp)))
      have lp : (5:ℚ)≤L := by exact_mod_cast floor
      calc β p ≤ ((L:ℚ)+1)/(L-1) := le
           _ = _ := by field_simp [show (L:ℚ)-1≠0 by linarith];ring
    have nonneg (p : ℕ) (hp : p∈E) : 0≤β p := by
      have h : (2:ℚ)≤p:=by exact_mod_cast (pr p (sub (se hp))).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    simpa only [prod_const] using prod_le_prod nonneg bound
  have lp : (5:ℚ)≤L := by exact_mod_cast floor
  have xpos : (0:ℚ)≤2/(L-1) := div_nonneg (by norm_num) (by linarith)
  have lift := pow_le_pow_right₀ (show (1:ℚ)≤1+2/(L-1) by linarith) size
  have expense := other.trans lift
  have combined : A∪E=R := union_sdiff_of_subset sa
  have dis : Disjoint A E := Finset.disjoint_sdiff
  rw [←combined,prod_union dis] at paths
  have loR : 0≤∏p∈E,β p := prod_nonneg (fun p hp=>by
    have v : (2:ℚ)≤p:=by exact_mod_cast (pr p (sub (se hp))).1.two_le
    exact div_nonneg (by linarith) (by linarith))
  exact paths.trans (mul_le_mul dy expense loR (div_nonneg (by linarith) (by linarith)))

theorem mass_omega_ceiling {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S)
    (floor : 5≤L) (large : ∀p∈S,L≤p) :
    OMA.QIndex.mass S ≤ ((L:ℚ)+1)/(L-3) * (1+2/(L-1))^(ArithmeticFunction.cardFactors g) :=
  mass_ceiling_of_count go gp cop pr bal floor large (exceptional_capacity go gp cop bal).2

end OMA.Weight257Frontier

/- A computable root horizon uses the actual distance from an odd payment to a power of two. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 2000000

def resolution (Q : ℕ) : ℕ := let H:=2^(Nat.log 2 Q); H/(Q-H)+1

def searchLimit (g : ℕ) : ℕ := 64*resolution (257*g)*(ArithmeticFunction.cardFactors g+1)+4

private theorem strict_floor {Q : ℕ} (odd : Odd Q) (lo : 2≤Q) : 2^(Nat.log 2 Q)<Q := by
  have up := Nat.pow_log_le_self 2 (show Q≠0 by omega)
  have pos : 1≤Nat.log 2 Q := Nat.le_log_of_pow_le (by decide) (by simpa only [pow_one] using lo)
  by_contra! bad
  have e := le_antisymm up bad
  have even : 2∣Q := e ▸ dvd_pow_self 2 (show Nat.log 2 Q ≠ 0 by omega)
  obtain ⟨v,w⟩:=odd
  omega

theorem rounded_gain {t i Q : ℕ} (oQ : Odd Q) (lo : 2≤Q) (wide : 4*resolution Q≤2^t)
    (above : 2^t<2^i*Q) : (4*resolution Q+1)*(2^t+1)<4*resolution Q*(2^i*Q) := by
  let H:=2^(Nat.log 2 Q)
  let A:=resolution Q
  have strict : H<Q:=strict_floor oQ lo
  have ap : 1≤A := Nat.le_add_left 1 _
  have full : H≤A*(Q-H) := by
    have nz : 0<Q-H := by omega
    have parts := Nat.mod_add_div H (Q-H)
    have back := Nat.mod_lt H nz
    change H≤(H/(Q-H)+1)*(Q-H)
    nlinarith only [parts,back]
  change 4*A≤2^t at wide
  change (4*A+1)*(2^t+1)<4*A*(2^i*Q)
  by_cases sm : i≤t
  · let T:=2^(t-i)
    have te : 2^t=2^i*T := by dsimp [T];rw [←pow_add];congr 1;omega
    have lower : T<Q := Nat.lt_of_mul_lt_mul_left (te ▸ above)
    have idx := Nat.le_log_of_pow_le (by decide : 1<2) lower.le
    have th : T≤H := Nat.pow_le_pow_right (by decide) idx
    have dx : Q-H≤Q-T := by omega
    have cover := th.trans (full.trans (Nat.mul_le_mul_left A dx))
    have share := Nat.mul_le_mul_left (2^i) cover
    rw [←te] at share
    have split : 2^t+2^i*(Q-T)=2^i*Q := by rw [te,←Nat.mul_add,Nat.add_sub_of_le lower.le]
    have paid := congrArg (fun n : ℕ=>4*A*n) split
    nlinarith only [share,paid,wide,ap]
  · have above' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show t + 1 ≤ i by omega)
    rw [pow_succ] at above'
    have pq : 2^i≤2^i*Q := Nat.le_mul_of_pos_right _ (by omega)
    have diff : 2^t+2^t≤2^i*Q := by omega
    have paid := Nat.mul_le_mul_left (4*A) diff
    have af:=Nat.mul_le_mul_right (2^t) ap
    simp only [one_mul] at af
    nlinarith only [paid,wide,af,ap]

private theorem bernoulli (n : ℕ) {x : ℚ} (xp : 0≤x) :
    (1-(n:ℚ)*x)*(1+x)^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have positive : 0≤(1+x)^n := by positivity
    have side : (1-((n:ℚ)+1)*x)*(1+x)≤1-n*x := by nlinarith only [mul_nonneg (show 0≤(n:ℚ)+1 by positivity) (sq_nonneg x)]
    have m:=mul_le_mul_of_nonneg_right side positive
    nlinarith only [m,ih]

private theorem ceiling_resolution {g : ℕ} (_gp : 0<g) :
    let L : ℚ:=searchLimit g
    (L+1)/(L-3)*(1+2/(L-1))^(ArithmeticFunction.cardFactors g)≤1+1/(4*(resolution (257*g):ℚ)) := by
  let L:ℚ:=searchLimit g
  let N:=ArithmeticFunction.cardFactors g
  let A:ℚ:=resolution (257*g)
  have ap : 1≤A := by dsimp [A,resolution];exact_mod_cast Nat.le_add_left 1 _
  have nn : (0:ℚ)≤N:=by positivity
  have Lval : L=64*A*(N+1)+4 := by dsimp [L,A,N,searchLimit];push_cast;rfl
  have lbig : 64*A+4≤L := by rw [Lval];nlinarith only [mul_nonneg (le_trans (by norm_num) ap) nn]
  have l5 : 5≤L := by linarith
  let x:=2/(L-1)
  have xp : 0≤x := div_nonneg (by norm_num) (by linarith)
  have half : (N:ℚ)*x ≤ 1/(32*A) := by
    dsimp [x];rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    rw [Lval];nlinarith only [ap]
  have xsmall : (N:ℚ)*x≤1/2 := by
    exact half.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have gap : 0<1-(N:ℚ)*x := by linarith
  have b:=bernoulli N xp
  have two : (1+x)^N≤1+2*(N:ℚ)*x := by
    apply le_of_mul_le_mul_left _ gap
    refine b.trans ?_
    have nnx := mul_nonneg nn xp
    nlinarith only [mul_nonneg nnx (show 0≤1-2*(N:ℚ)*x by linarith)]
  have high : 1+2*(N:ℚ)*x ≤ 1+1/(16*A) := by
    calc _ = 1+2*((N:ℚ)*x) := by ring
         _ ≤ 1+2*(1/(32*A)) := add_le_add_right (mul_le_mul_of_nonneg_left half (by norm_num)) _
         _ = _ := by field_simp;ring
  have lo : (L+1)/(L-3)≤1+1/(16*A) := by
    apply (div_le_iff₀ (by linarith)).mpr
    field_simp
    nlinarith only [lbig]
  have cap := mul_le_mul lo (two.trans high) (by positivity) (by positivity)
  change (L+1)/(L-3)*(1+x)^N≤1+1/(4*A)
  refine cap.trans ?_
  field_simp
  nlinarith only [ap]

private theorem scalar (S : Finset ℕ) (pos : ∀p∈S,0<p) :
    mass S*(P S:ℚ)=(M S:ℚ) := by
  dsimp only [mass,M,P]
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  field_simp

theorem rounded_paid_frontier {p i g : ℕ} {S : Finset ℕ}
    (odd : Odd p) (gp : 0<g) (go : g.Coprime 2)
    (cop : ∀r∈S,g.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2)
    (eq : part p*M S=2^i*g*P S) :
    2^(8*p)<4*resolution (257*g) ∨ ∃r∈S,r < searchLimit g := by
  let K:=resolution (257*g)
  by_cases small : 2^(8*p)<4*K
  · exact Or.inl small
  right
  by_contra! none
  have kp : 1≤K := Nat.le_add_left 1 _
  have hp : 5 ≤ searchLimit g := by
    unfold searchLimit
    change 5≤64*K*(ArithmeticFunction.cardFactors g+1)+4
    nlinarith only [Nat.mul_le_mul_left (ArithmeticFunction.cardFactors g+1) kp,Nat.zero_le (ArithmeticFunction.cardFactors g)]
  have limit := (mass_omega_ceiling go gp cop pr eq hp none).trans (ceiling_resolution gp)
  have nz : 0<P S := prod_pos (fun r h=>(pr r h).1.pos)
  have funds : 257*part p=2^(8*p)+1 := by rw [part_eq odd,pow_mul];rfl
  have source : (2^(8*p)+1)*M S=(2^i*(257*g))*P S := by rw [←funds,←Nat.mul_assoc, Nat.mul_assoc 257 (part p), eq];ring
  have gain : 2^(8*p)<2^i*(257*g) := by
    have d := Nat.mul_le_mul_left (2^(8*p)+1) (mass_le S)
    rw [source] at d
    have le:=Nat.le_of_mul_le_mul_right d nz
    omega
  have oddG : Odd g := Nat.odd_iff.mpr (by have := Nat.prime_two.coprime_iff_not_dvd.mp go.symm;omega)
  have h:=rounded_gain ((by decide : Odd (257:ℕ)).mul oddG) (by omega : 2≤257*g) (by omega : 4*K≤2^(8*p)) gain
  change (4*K+1)*(2^(8*p)+1)<4*K*(2^i*(257*g)) at h
  have priced : (4*K+1)*P S<4*K*M S := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(8*p)+1)
    calc _ = (4*K+1)*(2^(8*p)+1)*P S := by ring
         _ < 4*K*(2^i*(257*g))*P S := Nat.mul_lt_mul_of_pos_right h nz
         _ = _ := by rw [Nat.mul_assoc (4*K), ←source];ring
  have qpos : (0:ℚ)<P S := by exact_mod_cast nz
  change mass S≤1+1/(4*(K:ℚ)) at limit
  have rlim := mul_le_mul_of_nonneg_right limit qpos.le
  rw [scalar S (fun p h=>(pr p h).1.pos)] at rlim
  have kr : (0:ℚ)<K := by exact_mod_cast show 0<K by omega
  have converted : (4*(K:ℚ)+1)*(P S)<4*K*M S := by exact_mod_cast priced
  field_simp at rlim
  nlinarith only [rlim,converted]

end OMA.Weight257Frontier

/- A membership test in the fixed finite pool uses a single rational interval. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 1400000

abbrev admissible (g : ℕ) : Prop :=
  33554432*2^24*(257*g)<33572107*(2^24+1)*2^(Nat.log 2 (257*g))

def candidates (G : ℕ) : Finset ℕ :=
  G.divisors.filter (fun g=>888≤cost g ∧ admissible g)

theorem admission {p i g : ℕ} {S : Finset ℕ} (floor : 3≤p) (odd : Odd p)
    (pos : ∀r∈S,0<r) (mass : 33554432*M S<33572107*P S)
    (eq : part p*M S=2^i*g*P S) : admissible g := by
  let Q:=257*g
  let H:=2^(Nat.log 2 Q)
  let T:=2^(8*p)
  have ps : 0<P S:=prod_pos pos
  have numer : 257*part p=T+1 := by rw [part_eq odd];dsimp [T];rw [pow_mul];rfl
  have raw : (T+1)*M S=(2^i*Q)*P S := by rw [←numer,←Nat.mul_assoc,Nat.mul_assoc 257 (part p),eq];ring
  have gt : T<2^i*Q := by
    have m := Nat.mul_le_mul_left (T+1) (mass_le S)
    rw [raw] at m
    have := Nat.le_of_mul_le_mul_right m ps
    omega
  have cap : 33554432*(2^i*Q)<33572107*(T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=P S)
    calc _ = 33554432*((T+1)*M S) := by rw [raw];ring
         _ < (T+1)*(33572107*P S) := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left mass (Nat.succ_pos T)
         _ = _ := by ring
  have dyadic : T≤2^i*H := by
    by_cases h : i≤8*p
    · have split : T=2^i*2^(8*p-i) := by dsimp [T];rw [←pow_add];congr 1;omega
      have lg:=Nat.le_log_of_pow_le (by decide : 1<2) (Nat.lt_of_mul_lt_mul_left (split ▸ gt)).le
      rw [split]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lg)
    · have small := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8*p ≤ i)
      exact small.trans (Nat.le_mul_of_pos_right _ (by dsimp [H];positivity))
  have ub : 33554432*T*Q<33572107*(T+1)*H := by
    calc _ ≤ 33554432*(2^i*Q)*H := by
           have h:=Nat.mul_le_mul (Nat.mul_le_mul_left 33554432 dyadic) (le_refl Q)
           simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
         _ < _ := Nat.mul_lt_mul_of_pos_right cap (by dsimp [H];positivity)
  have t0 : 2^24≤T := Nat.pow_le_pow_right (by decide) (by omega)
  have window : 2^24*(T+1)≤(2^24+1)*T := by nlinarith only [t0]
  apply Nat.lt_of_mul_lt_mul_right (a:=T)
  change (33554432*2^24*Q)*T<(33572107*(2^24+1)*H)*T
  calc _ = 2^24*(33554432*T*Q) := by ring
       _ < 2^24*(33572107*(T+1)*H) := Nat.mul_lt_mul_of_pos_left ub (by positivity)
       _ ≤ (33572107*(2^24+1)*H)*T := by
         have hh := Nat.mul_le_mul_right (33572107*H) window
         simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

end OMA.Weight257Frontier

/- Choose the entire allocated subforest for each prime index, including a vertex from a finite set. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- A small vertex in the block for p must have a genuine larger parent unless it
is large enough to be a primitive prime of the seed itself. -/
theorem paid_parent {p i g r : ℕ} {S : Finset ℕ} (pp : p.Prime) (p2 : p≠2) (off : p≠257)
    (pr : ∀t∈S,t.Prime ∧ t≠2) (eq : part p*M S=2^i*g*P S) (hr : r∈S) (small : r≤32*p) :
    ∃t∈S,2*r≤t+1 ∧ r∣t+1 := by
  have rp:=(pr r hr).1
  have no : ¬r∣part p := by
    intro hit
    have d : r∣OMA.Weight257PowerLayers.reduced p 0 := by
      simpa only [OMA.Weight257PowerLayers.reduced,if_neg off,OMA.Weight257PowerLayers.layer,
        Nat.zero_add,pow_one,pow_zero,Nat.reduceAdd,part] using hit
    have factor := (OMA.Weight257PowerLayers.binary_order pp p2 rp d).2
    rw [Nat.zero_add,pow_one] at factor
    have := rp.two_le
    have := pp.two_le
    have lb:=Nat.le_of_dvd (show 0<r-1 by have:=rp.two_le;omega) factor
    omega
  have right : r∣2^i*g*P S:=(dvd_prod_of_mem (fun t:ℕ=>t) hr).mul_left _
  rw [←eq] at right
  obtain ⟨t,ht,edge⟩:=(Prime.dvd_finsetProd_iff rp.prime _).mp ((rp.dvd_mul.mp right).resolve_left no)
  exact ⟨t,ht,OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rp (pr _ hr).2 (pr _ ht).1 (pr _ ht).2 edge,edge⟩

theorem actual_paid_frontier {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (phase : a%16=8) (big : 0<j) (pr : ∀r∈U,607≤r ∧ r.Prime)
    (no991 : 991∉U) (no1783 : 1783∉U) (wr : w∈records) (raw : Raw a e j U V w)
    (mass : ∀S⊆U,33554432*M S<33572107*P S) (unit : ¬257∣a/8) :
    let K:=257^j*w.2
    ∀p∈(a/8).primeFactors,∃S⊆U,∃i g : ℕ,
      g∈candidates (257^(j-1)*w.2) ∧ 257*g∣K ∧ 888≤cost g ∧ (part p*M S=2^i*g*P S) ∧
      (2^(8*p)<4*resolution (257*g) ∨ ∃r∈S,r < searchLimit g ∧ (r≤32*p → ∃t∈S,2*r≤t+1 ∧ r∣t+1)) := by
  let m:=a/8
  have am : a=8*m := by dsimp [m];omega
  have om : Odd m := ⟨a/16,by dsimp [m];omega⟩
  have seed : 257*part m=2^a+1 := by rw [am,part_eq om,pow_mul];rfl
  have reduced : (part m*2^w.1)*M U=2^(a-(257^j:ℕ).log2)*(257^(j-1)*w.2)*P U := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257)
    calc _ = (2^a+1)*2^w.1*M U := by rw [←seed];ring
         _ = 2^(a-(257^j:ℕ).log2)*257^j*w.2*P U := raw.1
         _ = _ := by
           have once : 257^j=257^(j-1)*257 := by conv_lhs => rw [show j=j-1+1 by omega,pow_succ]
           rw [once];ring
  have vals : ∀w∈records,w.2∣33572107 ∧ Odd w.2 := by decide +kernel
  obtain ⟨vd,wo⟩ := vals w wr
  have owner (r : ℕ) (hr : r∈U) : (257^(j-1)*w.2).Coprime r := by
    have rp := (pr _ hr).2
    have low := (pr _ hr).1
    apply Nat.Coprime.symm
    apply rp.coprime_iff_not_dvd.mpr
    intro h
    rcases rp.dvd_mul.mp h with base|small
    · have first := rp.dvd_of_dvd_pow base
      have := Nat.le_of_dvd (by decide : 0<257) first
      omega
    · have parts : r∣19*991*1783 := small.trans vd
      rcases rp.dvd_mul.mp parts with pre|one
      · rcases rp.dvd_mul.mp pre with one|two
        · have := Nat.le_of_dvd (by decide : 0<19) one; omega
        · exact no991 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 991)).mp two) ▸ hr)
      · exact no1783 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 1783)).mp one) ▸ hr)
  dsimp only
  intro p hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have po := om.of_dvd_nat pd
  obtain ⟨D,sp⟩:=divides_part om pd
  have combined : part p*(D*2^w.1)*M U=2^(a-(257^j:ℕ).log2)*(257^(j-1)*w.2)*P U := by rwa [←Nat.mul_assoc,←sp]
  have oddG := ((by decide : Odd (257:ℕ)).pow (n:=j-1)).mul wo
  obtain ⟨S,sub,i,k,g,h,_,gh,gpos,_,go,_,first,_⟩:=OMA.OddPool.allocate oddG
    (fun r hr=>⟨(pr _ hr).2,by have:=(pr _ hr).1;omega⟩) combined
  have d : g∣257^(j-1)*w.2 := ⟨h,gh.symm⟩
  have restore : 257*(257^(j-1)*w.2)=257^j*w.2 := by
    rw [←Nat.mul_assoc,←pow_succ',show (j-1+1)=j by omega]
  have dw : 257*g∣257^j*w.2 := restore ▸ Nat.mul_dvd_mul_left 257 d
  have pp := Nat.prime_of_mem_primeFactors hp
  have floor : 3≤p := by obtain ⟨v,m⟩:=po;have:=pp.two_le;omega
  have price := part_bill floor po (fun r hr=>(pr _ (sub hr)).2.pos) d vd (mass S sub) first
  have go2 : g.Coprime 2:=Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp go;omega))
  have ps (r : ℕ) (hr : r∈S) : r.Prime ∧ r≠2 := ⟨(pr _ (sub hr)).2,by have:=(pr _ (sub hr)).1;omega⟩
  have feasible := rounded_paid_frontier po gpos go2 (fun r hr=>(owner r (sub hr)).coprime_dvd_left d) ps first
  have gpool : g∈candidates (257^(j-1)*w.2) := by
    have vpos := Nat.pos_of_dvd_of_pos vd (by decide)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d,Nat.mul_ne_zero (by positivity) vpos.ne'⟩,price,
      admission floor po (fun r hr=>(ps _ hr).1.pos) (mass S sub) first⟩
  refine ⟨S,sub,i,g,gpool,dw,price,first,feasible.imp_right ?_⟩
  rintro ⟨r,hr,small⟩
  exact ⟨r,hr,small,paid_parent pp (by omega) (fun e=>unit (e ▸ pd)) ps first hr⟩

end OMA.Weight257Frontier

/- Finite candidates for an ordinary vertex in the subforest of each large prime index. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large OMA.QIndex OMA.Weight257Raw991
set_option maxHeartbeats 2000000

theorem registered_frontier :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    ∀p∈(a/8).primeFactors,∃S⊆U,∃i g : ℕ,
      g∈candidates (257^(j-1)*w.2) ∧ 257*g∣257^j*w.2 ∧ 888≤cost g ∧ (part p*M S=2^i*g*P S) ∧
      (2^(8*p)<4*resolution (257*g) ∨ ∃r∈S,r < searchLimit g ∧ (r≤32*p → ∃t∈S,2*r≤t+1 ∧ r∣t+1)) := by
  intro V
  dsimp only
  intro a U big phase da _ _ _ je _ _ nn991 nn1783 _ _ pr wr _ _ one two charge
  have pu (r : ℕ) (h : r∈U) : 607≤r ∧ r.Prime := by
    have hr := pr r (mem_union_left _ h)
    exact ⟨hr.1,hr.2.1⟩
  obtain ⟨raw,mass⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have cc (S : Finset ℕ) :
     (∑p∈S,(p+1).factorization 257)=indicator 4111 (F∩S)+∑p∈S\F,(p+1).factorization 257 := by
    have d : Disjoint (S\F) (S∩F) := disjoint_sdiff_inter _ _
    have table : ∀B∈F.powerset,(∑p∈B,(p+1).factorization 257)=indicator 4111 B := by decide +kernel
    calc _ = ∑p∈(S\F)∪(S∩F),(p+1).factorization 257 := by rw [sdiff_union_inter]
         _ = _ := by rw [sum_union d,inter_comm S F,table _ (mem_powerset.mpr inter_subset_left),Nat.add_comm]
  have paired := charge
  conv at paired =>
    rhs
    change 1+indicator 4111 (F∩U)+∑p∈U\F,(p+1).factorization 257
    rw [Nat.add_assoc,←cc U]
  have unit := (index_units phase pu wr raw paired).2
  exact actual_paid_frontier phase (by omega) pu
    (fun h=>nn991 (mem_union_left _ h)) (fun h=>nn1783 (mem_union_left _ h)) wr raw mass unit

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.registered_frontier
