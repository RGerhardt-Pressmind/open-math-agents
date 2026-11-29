import Weight257TwoPrimeRays

/-! For each fixed companion set in the 991 branch of #62857.H4, the exponents
are bounded exactly when the ordinary dyadic source has boundedly many vertices
above an arbitrary prescribed cutoff whose successor has 2-adic valuation at
least five, odd, and odd part either one or another ordinary source vertex.
The proof uses monotonicity modulo five along a pure ray and the earlier theorem
giving recurrent Mersenne vertices or two infinite pure rays. -/

/- On an admissible pure prime ray the residues modulo five can only rise. -/
namespace OMA.Weight257Frontier
set_option maxHeartbeats 1700000

theorem five_transition {p q t : ℕ} (lo : 1≤p%5) (hi : p%5≤3)
    (lo' : 1≤q%5) (hi' : q%5≤3) (odd : Odd t) (edge : q+1=2^t*p) :
    p%5≤q%5 ∧ (p%5=q%5 → (p%5=1 ∧ t%4=1) ∨ (p%5=3 ∧ t%4=3)):=by
  have pc : 2^t ≡ (2:ℕ)^(t%4) [MOD 5]:=by
    conv_lhs=>rw [←Nat.mod_add_div t 4,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (Nat.ModEq.refl ((2:ℕ)^(t%4))).mul ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4))
  have modE:=congrArg (fun n:ℕ=>n%5) edge
  change (q+1)%5=(2^t*p)%5 at modE
  rw [Nat.add_mod q 1 5,Nat.mul_mod (2^t) p 5] at modE
  change (2^t)%5=(2^(t%4))%5 at pc
  rw [pc] at modE
  have tt : t%4=1 ∨ t%4=3:=by have ht:=Nat.odd_iff.mp odd;omega
  have pv : p%5=1 ∨ p%5=2 ∨ p%5=3:=by omega
  have qv : q%5=1 ∨ q%5=2 ∨ q%5=3:=by omega
  rcases tt with a|a <;> rcases pv with u|u|u <;> rcases qv with w|w|w <;>
    rw [a,u,w] at modE <;> norm_num at modE <;> omega

private theorem residues5 {V : Finset ℕ} {p : ℕ} (good : p∈admissible991 V) :
    1≤p%5 ∧ p%5≤3:=by
  have low:=good.2.1
  have prime:=good.2.2.1
  have nd : ¬5∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp h;omega
  have succ:=good.2.2.2.2.2.2.2.1
  omega

/-- Starting from the first vertex, the ray is either always 1 mod 5 or
reaches 3 mod 5 permanently. In the latter case a single 2 mod 5 can occur. -/
theorem five_phases {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (ot : ∀i,Odd (t i)) (edges : ∀i,v (i+1)+1=2^(t i)*v i) :
    (∀i,v i%5=1 ∧ t i%4=1) ∨ (∃N,∀i≥N,v i%5=3 ∧ t i%4=3) :=by
  have trans (i : ℕ):=five_transition (residues5 (pr i)).1 (residues5 (pr i)).2
    (residues5 (pr (i+1))).1 (residues5 (pr (i+1))).2 (ot i) (edges i)
  have mono : Monotone (fun i=>v i%5):=monotone_nat_of_le_succ (fun i=>(trans i).1)
  by_cases hit:∃N,v N%5=3
  · obtain ⟨N,n⟩:=hit
    have stable (i : ℕ) (hi : N ≤ i) : v i%5=3:=by
      have mm:=mono hi
      have upper:=(residues5 (pr i)).2
      change v N%5 ≤ v i%5 at mm
      omega
    exact Or.inr ⟨N,fun i hi=>⟨stable i hi,by
      have s:=stable i hi
      have nxt:=stable (i+1) (by omega)
      obtain a|b:=(trans i).2 (by omega)
      · omega
      · exact b.2⟩⟩
  · left
    have no3 (i : ℕ) : v i%5≠3:=fun h=>hit ⟨i,h⟩
    have first (i : ℕ) : v i%5=1:=by
      have r:=residues5 (pr i)
      have r':=residues5 (pr (i+1))
      have s:=trans i
      have n:=no3 i
      have n':=no3 (i+1)
      by_contra! skip
      have eq:v i%5=v (i+1)%5:=by omega
      rcases s.2 eq with a|b <;> omega
    intro i
    refine ⟨first i,?_⟩
    obtain a|b:=(trans i).2 ((first i).trans (first (i+1)).symm)
    · exact a.2
    · have pp:=first i;omega

/-- Infinitely many steps use t≥5; in the eventual 3 mod 5 branch one may take t≥7. -/
theorem many_five_steps {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (ot : ∀i,Odd (t i)) (edges : ∀i,v (i+1)+1=2^(t i)*v i) :
    ∃c∈({1,3}:Finset ℕ),{i | v i%5=c ∧ t i%4=c ∧ c+4≤t i}.Infinite:=by
  have alt:=five_phases pr ot edges
  have all (c N : ℕ) (c1 : c=1 ∨ c=3) (stable : ∀i≥N,v i%5=c ∧ t i%4=c) :
      {i | v i%5=c ∧ t i%4=c ∧ c+4≤t i}.Infinite:=by
    intro fin
    obtain ⟨M,cap⟩:=fin.bddAbove
    let T:=max (M+1) N
    have later (i : ℕ) (hi : T ≤ i) : t i=c:=by
      have pn:=stable i (show N ≤ i from (le_max_right _ _).trans hi)
      have notBig : ¬c+4≤t i:=fun h=>by
        have bound:=cap (show i∈{i | v i%5=c ∧ t i%4=c ∧ c+4≤t i} from ⟨pn.1,pn.2,h⟩)
        have cutoff : M+1≤T:=le_max_left _ _
        omega
      rcases c1 with rfl|rfl <;> omega
    obtain ⟨b,_,i,_,different⟩:=ray_varies (fun i=>by have:=(pr i).2.1;omega)
      (fun i=>(pr i).2.2.1) asc edges T 1 (by decide)
    exact different (by rw [later _ (by omega : T≤T+b*1+i),later _ (by omega : T≤T+i)])
  rcases alt with one|⟨N,three⟩
  · exact ⟨1,by decide,all 1 0 (Or.inl rfl) (fun i _=>one i)⟩
  · exact ⟨3,by decide,all 3 N (Or.inr rfl) three⟩

end OMA.Weight257Frontier

/- Every unbounded family has unboundedly many precise odd-quotient dyadic vertices. -/
namespace OMA.Weight257Frontier
open Finset
set_option maxHeartbeats 2100000

def high32Unary (H : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter (fun p=>H<p ∧ 5≤(p+1).factorization 2 ∧ Odd ((p+1).factorization 2) ∧
    (dyadicChild p=1 ∨ dyadicChild p∈U))

private theorem value_child {p q t : ℕ} (qp : 0<q) (odd : ¬2∣q) (edge : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q:=by
  have v : (p+1).factorization 2=t:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]
  exact ⟨v,by rw [dyadicChild,v,edge,Nat.mul_div_cancel_left _ (by positivity)]⟩

private theorem mersenne_node {p H : ℕ} {U V : Finset ℕ} (mp : p∈U) (high : H<p)
    (good : p∈admissible991 V) (mer : 2^(Nat.log 2 (p+1))=p+1) : p∈high32Unary H U:=by
  let t:=Nat.log 2 (p+1)
  have card : 5≤t:=by
    have min:=good.2.1
    by_contra! small
    have q : 2^t≤16:=Nat.pow_le_pow_right (by decide) (show t≤4 by omega)
    change 2^t=p+1 at mer
    omega
  have eq : p+1=2^t*1:=by simpa only [mul_one] using mer.symm
  have val:=value_child (by decide : 0<1) (by decide) eq
  have modP : p%3=1:=by
    have low:=good.2.1
    have np : ¬3∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three good.2.2.1).mp h;omega
    have ns:=good.2.2.2.2.2.2.1
    omega
  have oddT : Odd t:=by
    rcases Nat.even_or_odd t with ⟨d,still⟩|yes
    · have td : t=2*d:=by omega
      have two : (2:ℕ)^t ≡ 1 [MOD 3]:=by
        rw [td,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow d
      have z : (2^t)%3=1:=two
      change 2^t=p+1 at mer
      omega
    · exact yes
  exact mem_filter.mpr ⟨mp,high,val.1.symm ▸ card,val.1.symm ▸ oddT,Or.inl val.2⟩

theorem exponent_bound_of_high32_unary (V : Finset ℕ) (H C : ℕ) :
    ∃A:ℕ,∀a U,Source991 V a U → (high32Unary H U).card ≤ C → a≤A:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ (high32Unary H U).card ≤ C:=by
    intro N
    obtain ⟨a,U,src,num,big⟩:=unbound N
    exact ⟨a,U,big.le,src,num⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>(high32Unary H U).card≤C) un with
    ⟨K,inf,shape,recur⟩|⟨v,w,_,vr,_,recur⟩
  · obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    obtain ⟨a,U,_,_,cap,mem⟩:=recur W (fun p hp=>(sub hp).1) 0
    have wanted : W⊆high32Unary H U:=by
      intro p hp
      have k:=sub hp
      exact mersenne_node (mem hp) (by have h:¬p≤H:=k.2;omega) (shape _ k.1).1 (shape _ k.1).2
    have large:=(card_le_card wanted).trans cap
    omega
  · have asc:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
    choose t odd edges using fun i=>(vr i).2.2
    obtain ⟨c,candidates,deep⟩:=many_five_steps (fun i=>(vr i).1) asc odd edges
    have cls : c=1 ∨ c=3:=by simpa only [mem_insert,mem_singleton] using candidates
    have high : {i | 5≤t i}.Infinite:=deep.mono (by
      rintro i ⟨_,_,level⟩
      change 5≤t i
      rcases cls with rfl|rfl <;> omega)
    obtain ⟨W,sub,size⟩:=(high.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    let f (i : ℕ):=v (i+1)
    have inj : Function.Injective f:=by
      intro i j h
      have same:=asc.injective h
      omega
    obtain ⟨a,U,_,_,cap,mem⟩:=recur (W.sup id+1) 0
    have wanted : W.image f⊆high32Unary H U:=by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      have bounds : i≤W.sup id:=le_sup (f:=id) hi
      have height : H < f i:=by
        have idx : ¬i≤H:=(sub hi).2
        have z : i+1≤v (i+1):=asc.id_le _
        dsimp only [f];omega
      have admiss:=(vr i).1
      have low:=admiss.2.1
      have po:=admiss.2.2.1
      have nd : ¬2∣v i:=fun dvd=>by have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two po).mp dvd;omega
      have val:=value_child po.pos nd (edges i)
      exact mem_filter.mpr ⟨(mem (i+1) (by omega)).1,height,
        val.1.symm ▸ (sub hi).1,val.1.symm ▸ odd i,Or.inr (val.2.symm ▸ (mem i (by omega)).1)⟩
    have many:=(card_le_card wanted).trans cap
    rw [card_image_of_injective _ inj,size] at many
    omega

end OMA.Weight257Frontier

/- The exceptional-prime count and the exponent are uniformly bounded together. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 2100000

theorem high32_budget {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U) :
    5*(high32Unary H U).card ≤ a:=by
  let S:=high32Unary H U
  have sub : S⊆U:=filter_subset _ _
  have ed (p : ℕ) (hp : p∈S) : 2^5∣p+1:=
    (pow_dvd_pow 2 (mem_filter.mp hp).2.2.1).trans (Nat.ordProj_dvd (p+1) 2)
  have divis : 2^(5*S.card)∣M U:=by
    apply dvd_trans _ (prod_dvd_prod_of_subset S U (fun p:ℕ=>p+1) sub)
    rw [pow_mul]
    simpa only [prod_const] using (Finset.prod_dvd_prod_of_dvd (s:=S) (f:=fun _=>2^5) (g:=fun p:ℕ=>p+1) ed)
  obtain ⟨big,_,da,_,_,_,je,_,_,_,_,_,_,pr,wr,_,_,one,two,_⟩:=src
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  let d:=(257^j).log2
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pr _ (mem_union_left _ hr)).2.1.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have nodiv : ¬2∣P U:=by
    intro div
    obtain ⟨p,hp,pdiv⟩:=(Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp div
    have data:=pr p (mem_union_left _ hp)
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two data.2.1).mp pdiv
    omega
  have opts : ∀z∈records,¬2∣z.2:=by decide +kernel
  have co : (2:ℕ).Coprime (257^j*w.2*P U):=Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hw|up
    · rcases Nat.prime_two.dvd_mul.mp hw with p|c
      · exact (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow p)
      · exact opts w wr c
    · exact nodiv up)
  have scaled : 2^(5*S.card)∣2^(a-d)*(257^j*w.2*P U):=by
    have yes:=divis.mul_left ((2^a+1)*2^w.1)
    rw [raw.1] at yes
    change 2^(5*S.card)∣2^(a-d)*257^j*w.2*P U at yes
    simpa only [Nat.mul_assoc] using yes
  have smaller:=Nat.le_of_dvd (by positivity : 0<2^(a-d)) ((co.pow_left _).dvd_of_dvd_mul_right scaled)
  have exps : 5*S.card≤a-d:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp smaller
  exact exps.trans (Nat.sub_le ..)

/-- For fixed V, bounding the original exponent is equivalent to bounding
only these explicitly testable primes above any prescribed fixed cutoff. -/
theorem high32_iff (V : Finset ℕ) (H : ℕ) :
    (∃A:ℕ,∀a U,Source991 V a U → a≤A) ↔
      ∃C:ℕ,∀a U,Source991 V a U → (high32Unary H U).card ≤ C:=by
  constructor
  · rintro ⟨A,bound⟩
    exact ⟨A/5,fun a U h=>by have le:=(high32_budget (H:=H) h).trans (bound a U h);omega⟩
  · rintro ⟨C,bound⟩
    obtain ⟨A,applyBound⟩:=exponent_bound_of_high32_unary V H C
    exact ⟨A,fun a U h=>applyBound a U h (bound a U h)⟩

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.five_phases
#print axioms OMA.Weight257Frontier.high32_iff
