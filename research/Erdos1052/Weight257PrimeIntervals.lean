import Weight257FiniteFrontier
import Mathlib.NumberTheory.Chebyshev

/-!
# Uniform mass tails and occupied prime intervals for the fixed 991 companion

For the registered data of Left to Solve #62857.H4, G = 257^j w₂ depends only
on the finite companion V. As the cutoff L grows, the product of (1+1/p)
over all binary vertices p≥L tends to one uniformly in a and the binary support.
The explicit envelope uses the fixed number Ω(G) and the prime count π(L).

For a given H, let A be the finite set of all admissible ordinary primes
up to H outside V. Set K = G times the product of A and
L = 64 K (Ω(G)+|A|+1)+4. If 2^a is at least 4 K, the binary forest
contains an actual prime in the open interval from H to L. The two registered
theorems near the end give the same hypotheses as the original fixed-companion
problem.
-/

/- A uniform upper envelope for the abundance of all ordinary primes beyond a cutoff. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem card_factor_product (A : Finset ℕ) (pr : ∀p∈A,p.Prime) :
    ArithmeticFunction.cardFactors (P A)=A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A fresh ih =>
    have prime:=pr p (mem_insert_self ..)
    have prs : ∀q∈A,q.Prime:=fun q h=>pr q (mem_insert_of_mem h)
    have nz : (P A)≠0:=(prod_pos fun r h=>(prs r h).pos).ne'
    rw [P,prod_insert fresh,ArithmeticFunction.cardFactors_mul prime.ne_zero nz,
        card_insert_of_notMem fresh,ArithmeticFunction.cardFactors_apply_prime prime]
    change 1+ArithmeticFunction.cardFactors (P A)=A.card+1
    rw [ih prs,Nat.add_comm]

/-- The forest tail has only as many exceptional leaves as there are spent
prime factors of g and distinct ordinary primes on the small side of the cut. -/
theorem tail_mass {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S) (floor : 5≤L) :
    let B:=S.filter (fun p=>p<L)
    mass (S\B)≤((L:ℚ)+1)/(L-3)*(1+2/(L-1))^(ArithmeticFunction.cardFactors g+B.card) := by
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bs : B⊆S:=filter_subset _ _
  have ts : T⊆S:=sdiff_subset
  have eqS : B∪T=S:=union_sdiff_of_subset bs
  have dis : Disjoint B T:=Finset.disjoint_sdiff
  have divs (f : ℕ→ℕ) : (∏r∈S,f r)=(∏r∈B,f r)*(∏r∈T,f r) := by
    conv_lhs=>rw [←eqS,prod_union dis]
  have source : (D*M B)*M T=2^i*(g*P B)*P T := by
    have h := bal
    rw [show M S=M B*M T from divs _,show P S=P B*P T from divs _] at h
    simpa only [Nat.mul_assoc] using h
  have pB : ∀r∈B,r.Prime:=fun r h=>(pr r (bs h)).1
  have oddB : (P B).Coprime 2 := (Nat.Coprime.prod_right fun r h=>
    ((pB r h).coprime_iff_not_dvd.mpr fun d=>(pr r (bs h)).2 ((Nat.prime_dvd_prime_iff_eq (pB r h) Nat.prime_two).mp d)).symm).symm
  have bp : 0<P B:=prod_pos fun r h=>(pB r h).pos
  have co (r : ℕ) (hr : r∈T) : (g*P B).Coprime r := by
    apply (cop r (ts hr)).mul_left
    apply Nat.Coprime.symm
    apply Nat.Coprime.prod_right
    intro q hq
    exact (Nat.coprime_primes (pr r (ts hr)).1 (pB q hq)).mpr (fun e=> (mem_sdiff.mp hr).2 (e ▸ hq))
  have low (r : ℕ) (h : r∈T) : L≤r := by
    by_contra! neg
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨ts h,neg⟩)
  have cap := mass_omega_ceiling (go.mul_left oddB) (Nat.mul_pos gp bp) co
    (fun r h=>pr r (ts h)) source floor low
  rw [ArithmeticFunction.cardFactors_mul gp.ne' bp.ne',card_factor_product B pB] at cap
  exact cap

/-- The admissible tail estimate now depends on the integer cutoff alone,
in addition to the fixed odd payment. -/
theorem blind_tail_mass {D i g L : ℕ} {S : Finset ℕ}
    (go : g.Coprime 2) (gp : 0<g) (cop : ∀p∈S,g.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2) (bal : D*M S=2^i*g*P S) (floor : 5≤L) :
    mass (S\S.filter (fun p=>p<L))≤((L:ℚ)+1)/(L-3)*(1+2/(L-1))^(ArithmeticFunction.cardFactors g+Nat.primeCounting L) := by
  let B:=S.filter (fun p=>p<L)
  have bs : B⊆L.primesLE := by
    intro r h
    obtain ⟨hr,below⟩:=mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨below.le,(pr r hr).1⟩
  have card:=card_le_card bs
  rw [Nat.primesLE_card_eq_primeCounting] at card
  have lp : (5:ℚ)≤L:=by exact_mod_cast floor
  have plus : (1:ℚ)≤1+2/(L-1):=by have h : (0:ℚ)≤2/(L-1):=div_nonneg (by norm_num) (by linarith);linarith
  exact (tail_mass go gp cop pr bal floor).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ plus (Nat.add_le_add_left card _)) (div_nonneg (by linarith) (by linarith)))

end OMA.Weight257Frontier

/- The prime-counting bound makes the tail mass tend uniformly to one. -/
namespace OMA.Weight257Frontier
open Filter Finset OMA.QIndex OMA.Weight257Large
open scoped Topology
set_option maxHeartbeats 1600000

private theorem prime_density :
    Tendsto (fun N : ℕ=>(N.primeCounting:ℝ)/N) atTop (𝓝 0) := by
  have law := Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num)
  have emb : Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have rn := emb.eventually law
  have dom : ∀ᶠ N : ℕ in atTop, (N.primeCounting:ℝ)/N≤(Real.log 4+1)/Real.log N := by
    filter_upwards [rn,eventually_ge_atTop 2] with N hn hN
    have nz : (0:ℝ)<N:=by exact_mod_cast (by omega : 0<N)
    have cmp : (N.primeCounting:ℝ)≤(Real.log 4+1)*N/Real.log N:=by simpa using hn
    rw [div_le_iff₀ nz]
    calc _ ≤ _ := cmp
         _ = _ := by ring
  exact squeeze_zero' (Eventually.of_forall fun N=>by positivity) dom
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp emb))

private theorem tail_exponent (G : ℕ) : Tendsto
    (fun N : ℕ => ((G+N.primeCounting:ℕ):ℝ)*(2/(N-1))) atTop (𝓝 0) := by
  have emb : Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have cn : Tendsto (fun N:ℕ=>(4*(G:ℝ))/N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop emb
  have pn : Tendsto (fun N:ℕ=>4*((N.primeCounting:ℝ)/N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using prime_density.const_mul (4:ℝ)
  have dom : ∀ᶠ N : ℕ in atTop, ((G+N.primeCounting:ℕ):ℝ)*(2/(N-1))≤
      4*(G:ℝ)/N+4*((N.primeCounting:ℝ)/N) := by
    filter_upwards [eventually_ge_atTop 2] with N h
    have nr : (2:ℝ)≤N:=by exact_mod_cast h
    have npos : (0:ℝ)<N:=by linarith
    have one : (0:ℝ)<N-1:=by linarith
    have b : (2:ℝ)/(N-1)≤4/N := by rw [div_le_div_iff₀ one npos];linarith
    push_cast
    calc _ ≤ ((G:ℝ)+N.primeCounting)*(4/N) := mul_le_mul_of_nonneg_left b (by positivity)
         _ = _ := by ring
  apply squeeze_zero' _ dom (by simpa only [add_zero] using cn.add pn)
  filter_upwards [eventually_ge_atTop 2] with N h
  have nr : (2:ℝ)≤N:=by exact_mod_cast h
  exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))

theorem uniform_tail (g : ℕ) (ε : ℝ) (pos : 0<ε) :
    ∃L₀:ℕ,∀L≥L₀,∀(D i:ℕ)(S:Finset ℕ),
      g.Coprime 2 → 0<g → (∀p∈S,g.Coprime p) → (∀p∈S,p.Prime ∧ p≠2) →
      D*M S=2^i*g*P S →
      (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε := by
  let F:ℕ→ℝ:=fun L=>(L+1)/(L-3)
  let E:ℕ→ℝ:=fun L=>((ArithmeticFunction.cardFactors g+L.primeCounting:ℕ):ℝ)*(2/((L:ℝ)-1))
  have emb:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have div : Tendsto (fun N:ℕ=>(4:ℝ)/(N-3)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-3:ℝ) emb)
  have pre : Tendsto F atTop (𝓝 1) := by
    have start:Tendsto (fun N:ℕ=>1+(4:ℝ)/(N-3)) atTop (𝓝 1):=by simpa only [add_zero] using div.const_add 1
    apply start.congr'
    filter_upwards [eventually_ge_atTop 4] with N h
    have nr : (4:ℝ)≤N:=by exact_mod_cast h
    dsimp [F]
    field_simp [show (N:ℝ)-3≠0 by linarith];ring
  have growth : Tendsto (fun L=>Real.exp (E L)) atTop (𝓝 1) := by
    simpa only [E,Function.comp_def,Real.exp_zero] using (Real.continuous_exp.tendsto (0:ℝ)).comp (tail_exponent (ArithmeticFunction.cardFactors g))
  have joint : Tendsto (fun L=>F L*Real.exp (E L)) atTop (𝓝 1) := by simpa only [mul_one] using pre.mul growth
  have cut := joint.eventually_lt_const (show (1:ℝ)<1+ε by linarith)
  obtain ⟨b,hb⟩:=eventually_atTop.1 cut
  refine ⟨max b 5,?_⟩
  intro L h D i S go gp cop ordinary eq
  have lf : 5≤L:=le_trans (le_max_right _ _) h
  have lr : (5:ℝ)≤L:=by exact_mod_cast lf
  have cap:=blind_tail_mass go gp cop ordinary eq lf
  have cap' : (mass (S\S.filter (fun p=>p<L)):ℝ)≤F L*(1+2/((L:ℝ)-1))^(ArithmeticFunction.cardFactors g+L.primeCounting) := by
    dsimp [F]
    exact_mod_cast cap
  have nz : (0:ℝ)≤1+2/(L-1):=by have:=div_nonneg (by norm_num : 0≤(2:ℝ)) (by linarith : 0≤(L:ℝ)-1);linarith
  have ex := pow_le_pow_left₀ nz (show 1+2/((L:ℝ)-1)≤Real.exp (2/((L:ℝ)-1)) by simpa only [add_comm] using Real.add_one_le_exp (2/((L:ℝ)-1))) (ArithmeticFunction.cardFactors g+L.primeCounting)
  rw [←Real.exp_nat_mul] at ex
  have fn : 0≤F L:=div_nonneg (by linarith) (by linarith)
  exact (cap'.trans (mul_le_mul_of_nonneg_left (by simpa only [E,add_comm] using ex) fn)).trans (hb L ((le_max_left _ _).trans h)).le

end OMA.Weight257Frontier

/- A fixed companion is detected to arbitrary relative accuracy using a finite prime prefix. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large OMA.Weight257Raw991
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem raw_owners {U : Finset ℕ} {N : ℕ} {w : ℕ×ℕ} (wr : w∈records)
    (pr : ∀r∈U,607≤r ∧ r.Prime) (no991 : 991∉U) (no1783 : 1783∉U) :
    ∀r∈U,(257^N*w.2).Coprime r := by
  have hd : ∀w∈records,w.2∣33572107 := by decide +kernel
  intro r hr
  have rp:=(pr _ hr).2
  have low:=(pr _ hr).1
  apply Nat.Coprime.symm
  apply rp.coprime_iff_not_dvd.mpr
  intro h
  rcases rp.dvd_mul.mp h with b|c
  · have l:=Nat.le_of_dvd (by decide : 0<257) (rp.dvd_of_dvd_pow b);omega
  · have parts : r∣19*991*1783:=c.trans (hd _ wr)
    rcases rp.dvd_mul.mp parts with d|d
    · rcases rp.dvd_mul.mp d with f|f
      · have l:=Nat.le_of_dvd (by decide : 0<19) f;omega
      · exact no991 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 991)).mp f) ▸ hr)
    · exact no1783 (((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 1783)).mp d) ▸ hr)

private theorem score (S : Finset ℕ) (pos : ∀p∈S,0<p) :
    (mass S:ℝ)*(P S:ℝ)=(M S:ℝ) := by
  have rat : mass S*(P S:ℚ)=(M S:ℚ) := by
    dsimp only [mass,M,P]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have n : (p:ℚ)≠0:=by exact_mod_cast (pos _ hp).ne'
    field_simp
  exact_mod_cast rat

theorem prefix_interval {a d u G L : ℕ} {S : Finset ℕ} {ε:ℝ} (da : d≤a)
    (pr : ∀r∈S,0<r)
    (source : (2^a+1)*2^u*M S=2^(a-d)*G*P S)
    (tail : (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε) :
    let B:=S.filter (fun p=>p<L)
    ((2:ℝ)^a+1)*2^(d+u)*(mass B:ℝ)≤2^a*G ∧
    (2:ℝ)^a*G≤(1+ε)*((2^a+1)*2^(d+u)*(mass B:ℝ)) := by
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bt : B∪T=S:=union_sdiff_of_subset (filter_subset _ _)
  have cut : mass S=mass B*mass T:=by unfold mass;conv_lhs=>rw [←bt,prod_union Finset.disjoint_sdiff]
  have pows: (2:ℕ)^d*2^(a-d)=2^a:=by rw [←pow_add];congr 1;omega
  have prod : (2^a+1)*2^(d+u)*M S=2^a*G*P S := by
    calc _ = 2^d*((2^a+1)*2^u*M S) := by rw [pow_add];ring
         _ = _ := by rw [source,←pows];ring
  have realProd : ((2:ℝ)^a+1)*2^(d+u)*(M S:ℝ)=2^a*G*(P S:ℝ) := by exact_mod_cast prod
  have den : (P S:ℝ)≠0:=by exact_mod_cast (prod_pos pr).ne'
  have eq : ((2:ℝ)^a+1)*2^(d+u)*(mass S:ℝ)=2^a*G := by
    apply mul_right_cancel₀ den
    rw [mul_assoc,score S pr]
    exact realProd
  rw [cut,Rat.cast_mul,←mul_assoc] at eq
  have one (V : Finset ℕ) : (1:ℝ)≤ mass V:=by
    have q : (1:ℚ)≤ mass V:=by simpa only [mass,prod_empty] using mass_mono (empty_subset V)
    exact_mod_cast q
  have pos : (0:ℝ)≤(2^a+1)*2^(d+u)*(mass B:ℝ):=by have:=one B;positivity
  have low:=mul_le_mul_of_nonneg_left (one T) pos
  rw [mul_one,eq] at low
  have high:=mul_le_mul_of_nonneg_left tail pos
  change _*(mass T:ℝ)≤_ at high
  rw [eq] at high
  exact ⟨low,high.trans_eq (mul_comm _ _)⟩

private theorem at_cut {a e j L : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ} {ε : ℝ}
    (small : ∀ (D i:ℕ) (S:Finset ℕ), (257^j*w.2).Coprime 2 → 0<257^j*w.2 →
      (∀p∈S,(257^j*w.2).Coprime p) → (∀p∈S,p.Prime ∧ p≠2) →
      D*M S=2^i*(257^j*w.2)*P S → (mass (S\S.filter (fun p=>p<L)):ℝ)≤1+ε)
    (da : (257^j:ℕ).log2≤a) (pr : ∀r∈U,607≤r ∧ r.Prime) (no991 : 991∉U) (no1783 : 1783∉U)
    (wr : w∈records) (raw : Raw a e j U V w) :
    let B:=U.filter (fun p=>p<L)
    (mass (U\B):ℝ)≤1+ε ∧
    ((2:ℝ)^a+1)*2^((257^j:ℕ).log2+w.1)*(mass B:ℝ)≤(2:ℝ)^a*(257^j*w.2:ℕ) ∧
    (2:ℝ)^a*(257^j*w.2:ℕ)≤(1+ε)*((2^a+1)*2^((257^j:ℕ).log2+w.1)*(mass B:ℝ)) := by
  have data : ∀v∈records,Odd v.2 ∧ 0<v.2:=by decide +kernel
  have o:Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul (data w wr).1
  have go: (257^j*w.2).Coprime 2:=Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by have:=Nat.odd_iff.mp o;omega))
  have eq : (2^a+1)*2^w.1*M U=2^(a-(257^j:ℕ).log2)*(257^j*w.2)*P U:=by
    simpa only [Nat.mul_assoc] using raw.1
  have tail:=small _ _ U go (Nat.mul_pos (by positivity) (data _ wr).2)
    (raw_owners wr pr no991 no1783) (fun r hr=>⟨(pr _ hr).2,by have:=(pr _ hr).1;omega⟩) eq
  exact ⟨tail,prefix_interval da (fun r hr=>(pr _ hr).2.pos) eq tail⟩

/-- A single cutoff suffices for every binary witness a,U of the fixed companion V. -/
theorem registered_prefix :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ε : ℝ,0<ε → ∃L₀:ℕ,∀cutoff≥L₀,∀ (a : ℕ) (U : Finset ℕ),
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
    let Z:=U.filter (fun p=>p<cutoff)
    (mass (U\Z):ℝ)≤1+ε ∧
    ((2:ℝ)^a+1)*2^(d+w.1)*(mass Z:ℝ)≤(2:ℝ)^a*(257^j*w.2:ℕ) ∧
    (2:ℝ)^a*(257^j*w.2:ℕ)≤(1+ε)*((2^a+1)*2^(d+w.1)*(mass Z:ℝ)) := by
  intro V
  let s:=fun p:ℕ=>∑r∈V,(r+1).factorization p
  let l:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+l+1))
  let G:=257^j*(33572107/(19^s 19*991^s 991*1783^s 1783))
  dsimp only
  intro ε ep
  obtain ⟨H,bounded⟩:=uniform_tail G ε ep
  refine ⟨H,?_⟩
  intro L hl a U big phase da _ _ _ je _ _ nn991 nn1783 _ _ pr wr _ _ one two _
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime := ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  exact at_cut (bounded L hl) da pu
    (fun h=>nn991 (mem_union_left _ h)) (fun h=>nn1783 (mem_union_left _ h)) wr raw

end OMA.Weight257Frontier

/- At large dyadic exponents every prescribed prime prefix must acquire another vertex
inside an explicit finite interval, whose endpoints depend only on the fixed odd payment. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def scale (G : ℕ) (A : Finset ℕ) := G*P A
def endOfBand (G : ℕ) (A : Finset ℕ) := 64*scale G A*(ArithmeticFunction.cardFactors G+A.card+1)+4

private theorem integer_shortfall {A C Y K : ℕ} (cp : 0<C) (yk : Y≤K) (wide : 4*K≤A)
    (low : (A+1)*C≤A*Y) (high : 4*K*(A*Y)≤(4*K+1)*((A+1)*C)) : False := by
  have lt : C<Y := by
    by_contra! no
    have:=Nat.mul_le_mul_left A no
    nlinarith only [this,low,cp]
  have a1:=Nat.mul_le_mul_left (4*K*A) (show C+1≤Y by omega)
  have up:=Nat.mul_le_mul_left (A+4*K+1) (show C≤K by omega)
  have kA:=Nat.mul_le_mul_right K wide
  nlinarith only [a1,up,kA,high,cp,lt,yk]

private theorem bernoulli_band (n : ℕ) {x : ℚ} (xp : 0≤x) :
    (1-(n:ℚ)*x)*(1+x)^n≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have positive : 0≤(1+x)^n:=by positivity
    have side : (1-((n:ℚ)+1)*x)*(1+x)≤1-n*x := by
      nlinarith only [mul_nonneg (show 0≤(n:ℚ)+1 by positivity) (sq_nonneg x)]
    have mul:=mul_le_mul_of_nonneg_right side positive
    nlinarith only [mul,ih]

private theorem band_envelope {K n L : ℕ} (kp : 0<K) (lower : 64*K*(n+1)+4≤L) :
    ((L:ℚ)+1)/(L-3)*(1+2/(L-1))^n ≤ 1+1/(4*K) := by
  have k : (1:ℚ)≤K:=by exact_mod_cast kp
  have n0 : (0:ℚ)≤n:=by positivity
  have length : 64*(K:ℚ)*(n+1)+4≤L:=by exact_mod_cast lower
  have room : 64*(K:ℚ)+4≤L := by nlinarith only [length,mul_nonneg (le_trans (by norm_num) k) n0]
  have lf : (5:ℚ)≤L:=by linarith
  let x:ℚ:=2/(L-1)
  have xp : 0≤x:=div_nonneg (by norm_num) (by linarith)
  have small : (n:ℚ)*x≤1/(32*K):=by
    dsimp [x];rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [length,k]
  have halve : (n:ℚ)*x≤1/2:=small.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have bench := bernoulli_band n xp
  have bounded : (1+x)^n≤1+2*(n:ℚ)*x:=by
    apply le_of_mul_le_mul_left _ (show 0<1-(n:ℚ)*x by linarith)
    refine bench.trans ?_
    nlinarith only [mul_nonneg (mul_nonneg n0 xp) (show 0≤1-2*(n:ℚ)*x by linarith)]
  have two : 1+2*(n:ℚ)*x≤1+1/(16*K):=by
    calc _ = 1+2*((n:ℚ)*x) := by ring
         _ ≤ 1+2*(1/(32*K)) := add_le_add_right (mul_le_mul_of_nonneg_left small (by norm_num)) _
         _ = _ := by field_simp;ring
  have one : ((L:ℚ)+1)/(L-3)≤1+1/(16*K):=by
    apply (div_le_iff₀ (by linarith)).mpr
    field_simp;nlinarith only [room]
  refine (mul_le_mul one (bounded.trans two) (by positivity) (by positivity)).trans ?_
  field_simp
  nlinarith only [k]

private theorem mass_score (S : Finset ℕ) (pos : ∀p∈S,0<p) :
    mass S*(P S:ℚ)=(M S:ℚ) := by
  dsimp only [mass,M,P]
  push_cast
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (p:ℚ)≠0:=by exact_mod_cast (pos p hp).ne'
  field_simp

theorem forced_band {a d u G : ℕ} {S : Finset ℕ} (H : ℕ) (A : Finset ℕ)
    (apos : ∀r∈A,0<r) (allowed : ∀r∈S,r≤H → r∈A) (da : d≤a) (go : G.Coprime 2) (gp : 0<G) (cop : ∀p∈S,G.Coprime p)
    (pr : ∀p∈S,p.Prime ∧ p≠2)
    (bal : (2^a+1)*2^u*M S=2^(a-d)*G*P S) :
    2^a<4*scale G A ∨ ∃r∈S,H<r ∧ r < endOfBand G A := by
  let K:=scale G A
  let L:=endOfBand G A
  let N:=ArithmeticFunction.cardFactors G+A.card
  have ks : 0<K:=Nat.mul_pos gp (prod_pos apos)
  by_cases sm : 2^a<4*K
  · exact Or.inl sm
  right
  by_contra! gap
  let B:=S.filter (fun p=>p<L)
  let T:=S\B
  have bs : B⊆S:=filter_subset _ _
  have bp : 0<P B:=prod_pos fun r h=>(pr r (bs h)).1.pos
  have small (r : ℕ) (h : r∈B) : r≤H:=by
    by_contra! neg
    exact (not_le_of_gt (mem_filter.mp h).2) (gap r (bs h) neg)
  have smallSet : B⊆A:=fun r hr=>allowed r (bs hr) (small r hr)
  have card := card_le_card smallSet
  have pBound : P B≤P A:=Nat.le_of_dvd (prod_pos apos) (prod_dvd_prod_of_subset B A (fun p:ℕ=>p) smallSet)
  have yk : G*P B≤K:=Nat.mul_le_mul_left _ pBound
  have lower : 64*K*(ArithmeticFunction.cardFactors G+B.card+1)+4≤L := by
    change _≤64*K*(ArithmeticFunction.cardFactors G+A.card+1)+4
    have w := Nat.mul_le_mul_left (64*K) (show ArithmeticFunction.cardFactors G+B.card+1≤ArithmeticFunction.cardFactors G+A.card+1 by omega)
    omega
  have lf : 5≤L:=by
    change 5≤64*K*(N+1)+4
    nlinarith only [Nat.mul_le_mul_left (N+1) ks,Nat.zero_le N]
  have ceil:mass T≤1+1/(4*(K:ℚ)):=(tail_mass go gp cop pr bal lf).trans (band_envelope ks lower)
  have tpos : 0<P T:=prod_pos fun r hr=>(pr r ((mem_sdiff.mp hr).1)).1.pos
  have weights:=mass_score T (fun r hr=>(pr r ((mem_sdiff.mp hr).1)).1.pos)
  have upper : 4*K*M T≤(4*K+1)*P T:=by
    have realP : (0:ℚ)<P T:=by exact_mod_cast tpos
    have kr : (0:ℚ)<K:=by exact_mod_cast ks
    have eff:=mul_le_mul_of_nonneg_right ceil realP.le
    rw [weights] at eff
    field_simp at eff
    have folded : M T*4*K≤(4*K+1)*P T:=by exact_mod_cast eff
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using folded
  have cut : ∀f : ℕ→ℕ,(∏p∈S,f p)=(∏p∈B,f p)*(∏p∈T,f p):=by
    intro f
    have all : B∪T=S:=union_sdiff_of_subset bs
    conv_lhs=>rw [←all,prod_union Finset.disjoint_sdiff]
  let C:=2^(d+u)*M B
  let Y:=G*P B
  have v : 2^d*2^(a-d)=2^a:=by rw [←pow_add];congr 1;omega
  have exacts : (2^a+1)*C*M T=2^a*Y*P T:=by
    have m:=bal
    rw [show M S=M B*M T from cut _,show P S=P B*P T from cut _] at m
    calc _=2^d*((2^a+1)*2^u*(M B*M T)):=by dsimp [C];rw [pow_add];ring
         _=_:=by rw [m];dsimp [Y];rw [←v];ring
  have low : (2^a+1)*C≤2^a*Y:=by
    have m:=Nat.mul_le_mul_left ((2^a+1)*C) (mass_le T)
    rw [exacts] at m
    exact Nat.le_of_mul_le_mul_right m tpos
  have high : 4*K*(2^a*Y)≤(4*K+1)*((2^a+1)*C):=by
    have weighted : 4*K*(2^a*Y)*P T≤(4*K+1)*((2^a+1)*C)*P T := by
      calc _=4*K*((2^a+1)*C*M T):=by rw [exacts];ring
           _≤(4*K+1)*((2^a+1)*C)*P T:=by
             have m:=Nat.mul_le_mul_left ((2^a+1)*C) upper
             simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using m
    exact Nat.le_of_mul_le_mul_right weighted tpos
  have cp:0<C:=Nat.mul_pos (by positivity) (prod_pos fun r _=>Nat.succ_pos r)
  exact integer_shortfall cp yk (by omega) low high

end OMA.Weight257Frontier

/- Every fixed companion and finite prime cutoff yields another explicitly bounded prime interval. -/
namespace OMA.Weight257Frontier
open Finset OMA.QIndex OMA.Weight257Large
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000

def ordinarySet (V : Finset ℕ) (H : ℕ) : Finset ℕ :=
  H.primesLE.filter (fun r=>607≤r ∧ r∉V ∧ r≠607 ∧ r≠991 ∧ r≠1783 ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)

/-- A large source cannot skip the full computed interval above H. -/
theorem registered_band :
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
    ∀H : ℕ, let A:=ordinarySet V H
      2^a<4*scale (257^j*w.2) A ∨ ∃r∈U,H<r ∧ r < endOfBand (257^j*w.2) A := by
  intro V
  dsimp only
  intro a U big phase da _ _ _ je dis n607 n991 n1783 _ _ pr wr _ _ one two _ H
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀w∈records,Odd w.2 ∧ 0<w.2:=by decide +kernel
  have wo:=(opts _ wr).1
  have pG:=(opts _ wr).2
  have allOdd (j : ℕ) := ((by decide : Odd (257:ℕ)).pow (n:=j)).mul wo
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let u:=26-(5*s 19+10*s 991+11*s 1783)
  refine forced_band (u:=u) H (ordinarySet V H) ?_ ?_ da ?_ (Nat.mul_pos (by positivity) pG)
    (raw_owners wr pu (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)))
    (fun r h=>⟨(pu _ h).2,by have:=(pu _ h).1;omega⟩) ?_
  · intro r hr
    exact (Nat.prime_of_mem_primesLE (mem_filter.mp hr).1).pos
  · intro r hr small
    have ru:=mem_union_left V hr
    have props:=pr r ru
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small,props.2.1⟩,props.1,fun v=>Finset.disjoint_left.mp dis hr v,
      fun e=>n607 (e ▸ ru),fun e=>n991 (e ▸ ru),fun e=>n1783 (e ▸ ru),props.2.2⟩
  · have copOdd {n:ℕ} (o:Odd n) : n.Coprime 2:=Nat.Coprime.symm
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by have par:=Nat.odd_iff.mp o;omega))
    exact copOdd (allOdd _)
  · simpa only [Nat.mul_assoc] using raw.1

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.registered_prefix
#print axioms OMA.Weight257Frontier.registered_band
