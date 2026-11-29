import Weight257PureChains
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# A coherent infinite prime ray for the fixed 991 companion

An unbounded family of exponents for one fixed V produces one of two prime
configurations. There are infinitely many admissible Mersenne primes, every
finite subset occurring together at arbitrarily large exponents; or there is a
strictly increasing infinite sequence of admissible primes with exact relations
p(i+1)+1 = 2^t(i) p(i), all t(i) odd, whose every finite initial segment occurs
together at arbitrarily large exponents.

Along any such sequence, from any prime q onward, no block of k exponent
residues modulo q-1 repeats q consecutive times. The finite-segment result
uses the period bound for an injective affine map of the finite field.
-/

/- An infinite set of integers with a decreasing child map, unique parents and
finitely many endpoints contains one infinite, strictly increasing parent ray. -/
namespace OMA.Weight257Frontier
open Finset Function

theorem ray_of_finite_ends {L : Set ℕ} {f : ℕ→ℕ} (large : L.Infinite)
    (ends : {p∈L | f p∉L}.Finite)
    (down : ∀p∈L,f p∈L → f p<p)
    (unique : ∀p∈L,∀q∈L,f p∈L → f p=f q → p=q) :
    ∃v : ℕ→ℕ,(∀i,v i∈L) ∧ ∀i,v i<v (i+1) ∧ f (v (i+1))=v i := by
  classical
  let up (q : ℕ):=if h:∃p∈L,f p=q then h.choose else q
  have inverse {p : ℕ} (hp : p∈L) (hc : f p∈L) : up (f p)=p:=by
    have existsP : ∃t∈L,f t=f p:=⟨p,hp,rfl⟩
    dsimp only [up]
    rw [dif_pos existsP]
    obtain ⟨parent,edge⟩:=existsP.choose_spec
    exact unique _ parent _ hp (edge.symm ▸ hc) edge
  have step {q : ℕ} (hq : q∈L) : up q∈L ∧ (up q=q ∨ q<up q ∧ f (up q)=q):=by
    by_cases e:∃p∈L,f p=q
    · dsimp only [up]
      rw [dif_pos e]
      obtain ⟨parent,edge⟩:=e.choose_spec
      have small : q<e.choose:=Eq.trans_lt edge.symm (down _ parent (edge.symm ▸ hq))
      exact ⟨parent,Or.inr ⟨small,edge⟩⟩
    · simpa only [up,dif_neg e,eq_self, true_or, and_true] using hq
  let ends' : Set ℕ:={p∈L | f p∉L}
  have attached : ∀p∈L,∃e∈ends',∃n:ℕ,up^[n] e=p:=by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases hc:f p∈L
      · obtain ⟨e,he,n,atP⟩:=ih (f p) (down p hp hc) hc
        exact ⟨e,he,n+1,by rw [iterate_succ_apply',atP,inverse hp hc]⟩
      · exact ⟨p,⟨hp,hc⟩,0,rfl⟩
  have someInfinite : ∃e∈ends',(Set.range (fun n:ℕ=>up^[n] e)).Infinite:=by
    by_contra! none
    have unionFinite := ends.biUnion (fun e he=>none e he)
    apply large (unionFinite.subset ?_)
    intro p hp
    obtain ⟨e,he,n,eq⟩:=attached p hp
    exact Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨he,⟨n,eq⟩⟩⟩
  obtain ⟨e,he,inf⟩:=someInfinite
  let v (i : ℕ) := up^[i] e
  have vs (i : ℕ) : v (i+1)=up (v i):=iterate_succ_apply' _ _ _
  have inside : ∀i,v i∈L:=by
    intro i
    induction i with
    | zero=>exact he.1
    | succ i ih=>rw [vs];exact (step ih).1
  refine ⟨v,inside,?_⟩
  intro i
  rw [vs]
  rcases (step (inside i)).2 with fixed|growth
  · exfalso
    have stable (d : ℕ) : v (i+d)=v i:=by
      induction d with
      | zero=>rfl
      | succ d ih=>rw [Nat.add_succ,vs,ih,fixed]
    apply inf (((range (i+1)).image v).finite_toSet.subset ?_)
    rintro q ⟨k,rfl⟩
    by_cases small : k ≤ i
    · exact mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩
    · have same : i+(k-i)=k:=by omega
      have eq:= (stable (k-i)).symm
      rw [same] at eq
      exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_self _),eq⟩
  · exact growth

end OMA.Weight257Frontier

/- A locally realized infinite prime support from finite witnesses with occupied fixed bands. -/
namespace OMA.Weight257Frontier
open Filter Finset

theorem limit_support (S : ℕ→Finset ℕ) (B : ℕ→ℕ)
    (occupied : ∀H,∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H) :
    ∃L : Set ℕ,L.Infinite ∧
      ∀H N:ℕ,∃n≥N,∀r<H,(r∈S n ↔ r∈L) := by
  classical
  let u:=Ultrafilter.of (atTop : Filter ℕ)
  let L : Set ℕ:={r | ∀ᶠ n in u,r∈S n}
  have agrees (r : ℕ) : ∀ᶠ n in u,r∈S n ↔ r∈L:=by
    by_cases yes : r∈L
    · exact (show ∀ᶠ n in u,r∈S n from yes).mono fun _ h=>iff_of_true h yes
    · have no : ∀ᶠ n in u,r∉S n:=Ultrafilter.eventually_not.mpr yes
      exact no.mono fun _ h=>iff_of_false h yes
  have cut (H : ℕ) : ∀ᶠ n in u,∀r<H,(r∈S n ↔ r∈L):=by
    simpa only [mem_range] using (Filter.eventually_all_finset (range H)).mpr (fun r _=>agrees r)
  have mono {P : ℕ→Prop} (e : ∀ᶠ n in atTop,P n) : ∀ᶠ n in u,P n:=
    e.filter_mono (Ultrafilter.of_le atTop)
  refine ⟨L,?_,?_⟩
  · intro fin
    obtain ⟨h,hi⟩:=fin.bddAbove
    obtain ⟨n,⟨r,hr,rh,rb⟩,same⟩:=((mono (occupied h)).and (cut (B h))).exists
    exact rh.not_ge (hi ((same r rb).mp hr))
  · intro H N
    exact ((mono (eventually_ge_atTop N)).and (cut H)).exists

end OMA.Weight257Frontier

/- Uniformly few exceptions to the deterministic dyadic successor map. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 1800000

def pureChild (p : ℕ) := if dyadicChild p<p then dyadicChild p else 0

theorem pureChild_le (p : ℕ) : pureChild p≤p:=by
  unfold pureChild
  split <;> omega

theorem pureChild_active {p : ℕ} (nz : pureChild p≠0) :
    pureChild p<p ∧ p+1=2^((p+1).factorization 2)*pureChild p:=by
  have good : dyadicChild p<p:=by
    by_contra no
    exact nz (if_neg no)
  rw [pureChild,if_pos good]
  exact ⟨good,(Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm⟩

private theorem actual_child {p q z : ℕ} (qp : q.Prime) (qo : q≠2) (sm : q<p)
    (edge : p+1=2^z*q) : pureChild p=q:=by
  have qo' : ¬2∣q:=fun d=>qo ((Nat.prime_dvd_prime_iff_eq Nat.prime_two qp).mp d).symm
  have val : (p+1).factorization 2=z:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne_zero,Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd qo',add_zero]
  have child : dyadicChild p=q:=by
    rw [dyadicChild,val,edge,Nat.mul_div_cancel_left _ (by positivity)]
  exact (if_pos (show dyadicChild p<p by simpa only [child] using sm)).trans child

theorem pure_unique {D i G : ℕ} {S : Finset ℕ} (gp : 0<G) (cop : ∀r∈S,G.Coprime r)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    ∀p∈S,∀q∈S,pureChild p∈S → pureChild p=pureChild q → p=q:=by
  intro p hp q hq hc same
  by_contra ne
  have cp:=(pr _ hc).1
  have off:=cp.coprime_iff_not_dvd.mp (cop _ hc).symm
  have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal cp (pr _ hc).2 off
  rw [if_pos hc] at val
  have divides (z : ℕ) (nz : pureChild z≠0) : pureChild z∣z+1:=
    (pureChild_active nz).2 ▸ dvd_mul_left _ _
  have pv : 0<(p+1).factorization (pureChild p):=cp.factorization_pos_of_dvd (Nat.succ_ne_zero p) (divides _ cp.ne_zero)
  have dv : pureChild p∣q+1:=same ▸ divides q (same ▸ cp.ne_zero)
  have qv : 0<(q+1).factorization (pureChild p):=cp.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
  have le:=single_le_sum (s:=S.erase p) (f:=fun t:ℕ=>(t+1).factorization (pureChild p)) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm ne,hq⟩)
  have cut:=sum_erase_add S (fun t:ℕ=>(t+1).factorization (pureChild p)) hp
  omega

theorem pure_end_bound {D i G : ℕ} {S : Finset ℕ} (go : G.Coprime 2) (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    (S.filter (fun r=>pureChild r∉S)).card ≤ 2*(mersennes S).card+3*ArithmeticFunction.cardFactors G := by
  have pmax : (payers G S).card≤ArithmeticFunction.cardFactors G:=(exceptional_capacity go gp cop bal).2
  have primitive : leaves S⊆mersennes S ∪ payers G S := by
    intro p h
    obtain ⟨hp,nil⟩:=mem_filter.mp h
    by_cases c : G.Coprime (p+1)
    · exact mem_union_left _ ((odd_children gp cop pr bal hp c).1 nil)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
  have leafMax := (card_le_card primitive).trans (card_union_le _ _)
  have forks:=(child_counts gp cop pr bal).2
  have subset : S.filter (fun p=>pureChild p∉S) ⊆ (leaves S ∪ bifurcations S) ∪ payers G S := by
    intro p h
    obtain ⟨hp,bad⟩:=mem_filter.mp h
    by_cases c : G.Coprime (p+1)
    · by_cases nil : (children S p).card=0
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,nil⟩))
      · have two : 2≤(children S p).card:=by
          by_contra! small
          obtain ⟨q,single⟩:=card_eq_one.mp (show (children S p).card=1 by omega)
          obtain ⟨hq,dv⟩:=mem_filter.mp (show q∈children S p from single ▸ mem_singleton_self _)
          obtain ⟨z,_,ed⟩:=(odd_children gp cop pr bal hp c).2 q single
          have sm:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ hq).1 (pr _ hq).2 (pr _ hp).1 (pr _ hp).2 dv
          have ge:=(pr _ hq).1.two_le
          exact bad ((actual_child (pr _ hq).1 (pr _ hq).2 (by omega) ed).symm ▸ hq)
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,two⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
  have comp := (card_le_card subset).trans (card_union_le _ _)
  have ab:=card_union_le (leaves S) (bifurcations S)
  omega

end OMA.Weight257Frontier

/- A coherent infinite prime chain, with each finite segment recurring in arbitrarily late finite supports. -/
namespace OMA.Weight257Frontier
open Finset Filter

private theorem limiting_odd {p q t : ℕ} (x : p%3=1) (y : q%3=1) (edge : p+1=2^t*q) :
    Odd t:=by
  rcases Nat.even_or_odd t with ⟨j,h⟩|h
  · have tj : t=2*j:=by omega
    have two : (2:ℕ)^t ≡ 1 [MOD 3] :=by
      rw [tj,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
    have y' : q ≡ 1 [MOD 3] :=y
    have prod : (2^t*q)%3=1:=by simpa only [Nat.ModEq,one_mul] using two.mul y'
    omega
  · exact h

theorem coherent_ray {S : ℕ→Finset ℕ} {A : Set ℕ} {B : ℕ→ℕ} {C : ℕ}
    (occupied : ∀H,∀ᶠ n in atTop,∃r∈S n,H<r ∧ r<B H)
    (admiss : ∀n r,r∈S n → r∈A) (ordinary : ∀r∈A,0<r ∧ r%3=1)
    (endcap : ∀n,((S n).filter (fun p=>pureChild p∉S n)).card≤C)
    (uniq : ∀n,∀p∈S n,∀q∈S n,pureChild p∈S n → pureChild p=pureChild q → p=q) :
    ∃v : ℕ→ℕ,(∀i,v i∈A) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃n≥N,∀i≤k,v i∈S n:=by
  classical
  obtain ⟨L,inf,recur⟩:=limit_support S B occupied
  have allA {r : ℕ} (hr : r∈L) : r∈A:=by
    obtain ⟨n,_,agree⟩:=recur (r+1) 0
    exact admiss n r ((agree r (by omega)).mpr hr)
  have finiteEnd : {p∈L | pureChild p∉L}.Finite:=by
    by_contra infinite
    obtain ⟨W,sub,size⟩:=(show {p∈L | pureChild p∉L}.Infinite from infinite).exists_subset_card_eq (C+1)
    obtain ⟨n,_,agree⟩:=recur (W.sup id+1) 0
    have side : W⊆(S n).filter (fun p=>pureChild p∉S n):=by
      intro p hp
      have low : p≤W.sup id:=Finset.le_sup (f:=id) hp
      have pp:=sub hp
      have ch:=pureChild_le p
      exact mem_filter.mpr ⟨(agree p (by omega)).mpr pp.1,fun ins=>pp.2 ((agree _ (by omega)).mp ins)⟩
    have limit:=(card_le_card side).trans (endcap n)
    omega
  have inject : ∀p∈L,∀q∈L,pureChild p∈L → pureChild p=pureChild q → p=q:=by
    intro p hp q hq hc same
    have ch:=pureChild_le p
    obtain ⟨n,_,agree⟩:=recur (p+q+1) 0
    exact uniq n p ((agree p (by omega)).mpr hp) q ((agree q (by omega)).mpr hq)
      ((agree _ (by omega)).mpr hc) same
  have down (p : ℕ) (_hp : p∈L) (hc : pureChild p∈L) : pureChild p<p:=
    (pureChild_active (ordinary _ (allA hc)).1.ne').1
  obtain ⟨v,inside,rise⟩:=ray_of_finite_ends inf finiteEnd down inject
  have asc:=strictMono_nat_of_lt_succ (fun i=>(rise i).1)
  refine ⟨v,fun i=>allA (inside i),?_,?_⟩
  · intro i
    obtain ⟨up,child⟩:=rise i
    have nonzero : pureChild (v (i+1))≠0:=child.symm ▸ (ordinary _ (allA (inside i))).1.ne'
    have edge:=(pureChild_active nonzero).2
    rw [child] at edge
    exact ⟨up,_,limiting_odd (ordinary _ (allA (inside (i+1)))).2 (ordinary _ (allA (inside i))).2 edge,edge⟩
  · intro k N
    obtain ⟨n,nN,agree⟩:=recur (v k+1) N
    exact ⟨n,nN,fun i hi=>(agree _ (Nat.lt_succ_of_le (asc.monotone hi))).mpr (inside i)⟩

end OMA.Weight257Frontier

/- The exact fixed 991 arithmetic hypotheses and a coherent infinite-path obstruction. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

/-- The arithmetic premises of #62857.H4 for a particular a and U. -/
def Source991 (V : Finset ℕ) (a : ℕ) (U : Finset ℕ) : Prop :=
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j ∧
    a%16=8 ∧
    d≤a ∧
    488≤a ∧
    0<e ∧
    1024∣e ∧
    j≤e ∧
    Disjoint U V ∧
    607∉R ∧
    991∉R ∧
    1783∉R ∧
    4111∈R ∧
    (7927∈R ∨ 8191∈R) ∧
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
    w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) ∧
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) ∧
    (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) ∧
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) ∧
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) ∧
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257

def admissible991 (V : Finset ℕ) : Set ℕ :=
  {p | p∉V ∧ 607≤p ∧ p.Prime ∧ p≠607 ∧ p≠991 ∧ p≠1783 ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1}

def ledger991 (V : Finset ℕ) : ℕ :=
  let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  257^j*(33572107/(19^s 19*991^s 991*1783^s 1783))

theorem source_fields {V U : Finset ℕ} {a : ℕ} (witness : Source991 V a U) :
    let G:=ledger991 V
    (∀p∈U,p∈admissible991 V) ∧ G.Coprime 2 ∧ 0<G ∧ (∀r∈U,G.Coprime r) ∧
      (∃D i:ℕ,D*M U=2^i*G*P U) ∧
      ∀H:ℕ,2^a<4*scale G (ordinarySet V H) ∨ ∃r∈U,H<r ∧ r<endOfBand G (ordinarySet V H) := by
  obtain ⟨big,phase,da,low,ep,mult,je,dis,n607,n991,n1783,got4111,got,pr,wr,vr,special,one,two,charge⟩:=witness
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have bands:=registered_band V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pu _ hr).2.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀z∈records,Odd z.2 ∧ 0<z.2:=by decide +kernel
  have op:=opts w wr
  have oddG : Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul op.1
  have copG := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣257^j*w.2 by have h:=Nat.odd_iff.mp oddG;omega))
  refine ⟨?_,copG,Nat.mul_pos (by positivity) op.2,raw_owners wr pu
    (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)),
    ⟨(2^a+1)*2^w.1,a-(257^j).log2,?_⟩,bands⟩
  · intro p hp
    have ru:=mem_union_left V hp
    obtain ⟨hmin,prime,good⟩:=pr p ru
    exact ⟨fun v=>Finset.disjoint_left.mp dis hp v,hmin,prime, fun e=>n607 (e ▸ ru),
      fun e=>n991 (e ▸ ru),fun e=>n1783 (e ▸ ru),good⟩
  · simpa only [ledger991,Nat.mul_assoc] using raw.1

/-- If a single fixed companion admits arbitrarily large exponents, then there
are infinitely many admissible Mersenne primes or one strictly increasing ray
of admissible primes with exact odd-exponent dyadic edges. Every finite segment
of the ray occurs in witnesses with arbitrarily large exponents. -/
theorem registered_infinite_ray (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    {p∈admissible991 V | 2^(Nat.log 2 (p+1))=p+1}.Infinite ∨
    ∃v : ℕ→ℕ,(∀i,v i∈admissible991 V) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U:=by
  classical
  choose expo S large actual using unbounded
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
  by_cases inf : {p∈A | 2^(Nat.log 2 (p+1))=p+1}.Infinite
  · exact Or.inl inf
  right
  have fin : {p∈A | 2^(Nat.log 2 (p+1))=p+1}.Finite:=not_not.mp inf
  let M:=fin.toFinset
  have ecap (n : ℕ) :((S n).filter (fun p=>pureChild p∉S n)).card
      ≤ 2*M.card+3*ArithmeticFunction.cardFactors G:=by
    have sub : mersennes (S n)⊆M:=by
      intro p h
      obtain ⟨mp,shape⟩:=mem_filter.mp h
      exact fin.mem_toFinset.mpr ⟨admiss n p mp,shape⟩
    obtain ⟨_,go,gp,cop,⟨D,i,bal⟩,_⟩:=fields n
    exact (pure_end_bound go gp cop (primes n) bal).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (card_le_card sub)) _)
  have unique (n : ℕ) : ∀p∈S n,∀q∈S n,pureChild p∈S n → pureChild p=pureChild q → p=q:=by
    obtain ⟨_,_,gp,cop,⟨D,i,bal⟩,_⟩:=fields n
    exact pure_unique gp cop (primes n) bal
  obtain ⟨v,mem,growth,real⟩:=coherent_ray occupied admiss basic ecap unique
  refine ⟨v,mem,growth,?_⟩
  intro k N
  obtain ⟨n,hn,vals⟩:=real k N
  exact ⟨expo n,S n,hn.trans (large n),actual n,vals⟩

end OMA.Weight257Frontier

/- Both infinite alternatives consist of primes occurring together in actual fixed-companion witnesses. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Filter
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

theorem registered_realized_obstruction (V : Finset ℕ)
    (unbounded : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U) :
    (∃K : Set ℕ,K.Infinite ∧ (∀p∈K,p∈admissible991 V ∧ 2^(Nat.log 2 (p+1))=p+1) ∧
      ∀W : Finset ℕ,(W:Set ℕ)⊆K → ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ W⊆U) ∨
    ∃v : ℕ→ℕ,(∀i,v i∈admissible991 V) ∧
      (∀i,v i<v (i+1) ∧ ∃t:ℕ,Odd t ∧ v (i+1)+1=2^t*v i) ∧
      ∀k N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ ∀i≤k,v i∈U :=by
  classical
  choose expo S large actual using unbounded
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
      ∃a U,N≤a ∧ Source991 V a U ∧ W⊆U:=by
    obtain ⟨n,hn,agree⟩:=recur (W.sup id+1) N
    refine ⟨expo n,S n,hn.trans (large n),actual n,?_⟩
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
  have nextExists (H : ℕ) : ∃r∈L,H<r:=by
    by_contra! none
    exact inf ((Set.finite_le_nat H).subset none)
  choose nx nxL gt using nextExists
  have cutBands (H : ℕ) : ∀ᶠ n in atTop,∃r∈T n,H<r ∧ r<nx H+1:=by
    filter_upwards [eventually_ge_atTop (nx H+1)] with n high
    exact ⟨nx H,mem_filter.mpr ⟨mem_range.mpr (by omega),nxL H⟩,gt H,Nat.lt_succ_self _⟩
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
  obtain ⟨v,mem,growth,_⟩:=coherent_ray cutBands (fun n _=> (trunc n).1 _) (fun p hp=>basic p (inside hp)) ecap unique
  refine ⟨v,fun i=>inside (mem i),growth,?_⟩
  intro k N
  let W:=(range (k+1)).image v
  have sub : (W:Set ℕ)⊆L:=by
    rintro p hp
    obtain ⟨i,_,rfl⟩:=mem_image.mp hp
    exact mem i
  obtain ⟨a,U,hn,act,su⟩:=witnessed W sub N
  exact ⟨a,U,hn,act,fun i hi=>su (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)⟩

end OMA.Weight257Frontier

/- A pure chain must change its power pattern modulo each initial prime. -/
namespace OMA.Weight257Frontier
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

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.registered_realized_obstruction
#print axioms OMA.Weight257Frontier.ray_varies
