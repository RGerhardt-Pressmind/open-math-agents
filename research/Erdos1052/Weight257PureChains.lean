import Weight257PrimeIntervals

/-!
# Forced pure dyadic chains in the 991 fixed-companion problem

For every fixed V and any two prescribed integers k and m, the interval formulas
give bounds H and E that are independent of a and U. Every source with 2^a at least E
has either more than m actual Mersenne primes below H or a chain of k edges below H.
On every edge, p and q are actual ordinary primes and p+1 = 2^t q for an odd t.
The final theorem gives a sufficient finite arithmetic test involving V alone.
It makes no assertion that a prescribed choice of k,m passes this test.

Only the previous fixed-companion interval module is needed.
-/

/- Explicit horizons for finding as many binary support primes as prescribed. -/
namespace OMA.Weight257Frontier
open Finset
set_option maxHeartbeats 1000000

/-- Pair (cutoff, threshold on 2^a) after k occupied intervals. -/
def prefixHorizon (G : ℕ) (allowed : ℕ→Finset ℕ) : ℕ→ℕ×ℕ
  | 0 => (0,0)
  | k+1 =>
    let old:=prefixHorizon G allowed k
    let A:=allowed old.1
    (max (old.1+1) (endOfBand G A),max old.2 (4*scale G A))

theorem many_small_primes {S : Finset ℕ} {G E : ℕ} {allowed : ℕ→Finset ℕ}
    (bands : ∀H:ℕ, E<4*scale G (allowed H) ∨ ∃r∈S,H<r ∧ r < endOfBand G (allowed H)) :
    ∀k : ℕ, let w:=prefixHorizon G allowed k
      E<w.2 ∨ k≤(S.filter (fun r=>r<w.1)).card := by
  intro k
  induction k with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ k ih =>
    let old:=prefixHorizon G allowed k
    let F:=max (old.1+1) (endOfBand G (allowed old.1))
    let B:=max old.2 (4*scale G (allowed old.1))
    change E<B ∨ k+1≤(S.filter (fun r=>r<F)).card
    by_cases small : E<B
    · exact Or.inl small
    right
    have previous := ih.resolve_left (fun lt => small (lt_of_lt_of_le lt (le_max_left _ _)))
    obtain ⟨p,mp,hp,hi⟩:=(bands old.1).resolve_left (fun lt=>small (lt_of_lt_of_le lt (le_max_right _ _)))
    have next : old.1<F:=lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    let T:=S.filter (fun r=>r<old.1)
    have fresh : p∉T:=fun h=>(not_lt_of_ge hp.le) (mem_filter.mp h).2
    have inc : insert p T⊆S.filter (fun r=>r<F):=by
      apply insert_subset_iff.mpr
      refine ⟨mem_filter.mpr ⟨mp,hi.trans_le (le_max_right _ _)⟩,?_⟩
      intro r hr
      exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.trans next⟩
    have nr:=card_le_card inc
    rw [card_insert_of_notMem fresh] at nr
    change k≤T.card at previous
    omega

end OMA.Weight257Frontier

/- A finite predecessor map with unique parents has at most (height times leaf count) vertices. -/
namespace OMA.Weight257Frontier
open Finset Function
set_option maxHeartbeats 1300000

def inPath (f : ℕ→ℕ) (S : Finset ℕ) (n p : ℕ) : Prop :=
  ∀i≤n,f^[i] p∈S

private theorem reach_leaf {f : ℕ→ℕ} {S : Finset ℕ}
    (decr : ∀p∈S,f p∈S → f p<p) :
    ∀p∈S,∃n:ℕ,inPath f S n p ∧ f (f^[n] p)∉S := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases step : f p∈S
    · obtain ⟨n,walk,leaf⟩:=ih (f p) (decr p hp step) step
      refine ⟨n+1,?_,?_⟩
      · intro i hi
        cases i with
        | zero=>exact hp
        | succ i=>exact walk i (by omega)
      · simpa only [Function.iterate_succ_apply] using leaf
    · refine ⟨0,?_,by simpa using step⟩
      intro n h
      have z : n=0:=by omega
      simpa [z] using hp

private theorem same_origin {f : ℕ→ℕ} {S : Finset ℕ}
    (unique : ∀p∈S,∀q∈S,f p∈S → f p=f q → p=q) :
    ∀n p q : ℕ,inPath f S n p → inPath f S n q → f^[n] p=f^[n] q → p=q := by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
    intro p q hP hQ eq
    have first : f p=f q:=ih (f p) (f q)
      (fun i hi=>hP (i+1) (by omega)) (fun i hi=>hQ (i+1) (by omega)) eq
    exact unique p (hP 0 (Nat.zero_le _)) q (hQ 0 (Nat.zero_le _)) (hP 1 (by omega)) first

theorem path_or_few {f : ℕ→ℕ} {S : Finset ℕ} (k : ℕ)
    (decr : ∀p∈S,f p∈S → f p<p) (unique : ∀p∈S,∀q∈S,f p∈S → f p=f q → p=q) :
    S.card≤(S.filter (fun p=>f p∉S)).card*k ∨ ∃p∈S,inPath f S k p := by
  classical
  by_cases hit : ∃p∈S,inPath f S k p
  · exact Or.inr hit
  left
  let n (p : ℕ) := if h:p∈S then (reach_leaf decr p h).choose else 0
  have endp (p : ℕ) (hp : p∈S) : inPath f S (n p) p ∧ f (f^[n p] p)∉S := by
    simpa only [n,dif_pos hp] using (reach_leaf decr p hp).choose_spec
  let pair (p : ℕ):=(f^[n p] p,n p)
  let leaves:=S.filter (fun p=>f p∉S)
  have bounds (p : ℕ) (hp : p∈S) : pair p∈leaves×ˢrange k := by
    have fin:=endp p hp
    refine mem_product.mpr ⟨mem_filter.mpr ⟨fin.1 _ le_rfl,fin.2⟩,mem_range.mpr ?_⟩
    by_contra! no
    exact hit ⟨p,hp,fun i hi=>fin.1 i (hi.trans no)⟩
  have injection : Set.InjOn pair (S:Set ℕ):=by
    intro p hp q hq val
    have same : n p=n q:=congrArg Prod.snd val
    have eq : f^[n p] p=f^[n q] q:=congrArg Prod.fst val
    exact same_origin unique (n p) p q (endp _ hp).1 (same.symm ▸ (endp _ hq).1) (same.symm ▸ eq)
  have b:=card_le_card_of_injOn pair bounds injection
  simpa only [card_product,card_range] using b

end OMA.Weight257Frontier

/- Expensive and branching vertices in a simple prime successor forest. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem forest_valuation {D i g : ℕ} {S : Finset ℕ} (gp : 0<g)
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


abbrev children (S : Finset ℕ) (p : ℕ) := S.filter (fun q=>q∣p+1)
abbrev leaves (S : Finset ℕ) := S.filter (fun p=>(children S p).card=0)
abbrev bifurcations (S : Finset ℕ) := S.filter (fun p=>2≤(children S p).card)
abbrev payers (G : ℕ) (S : Finset ℕ) := S.filter (fun p=>¬G.Coprime (p+1))
abbrev mersennes (S : Finset ℕ) := S.filter (fun p=>2^(Nat.log 2 (p+1))=p+1)

theorem child_counts {D i G : ℕ} {S : Finset ℕ} (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2)
    (bal : D*M S=2^i*G*P S) :
    (∑p∈S,(children S p).card)≤S.card ∧ (bifurcations S).card≤(leaves S).card := by
  classical
  have total : (∑p∈S,(children S p).card)≤S.card := by
    calc _ = ∑p∈S,∑r∈S,(if r∣p+1 then 1 else 0 : ℕ) := by simp
         _ = ∑r∈S,∑p∈S,(if r∣p+1 then 1 else 0 : ℕ) := sum_comm
         _ ≤ ∑r∈S,1 := by
           apply sum_le_sum
           intro r hr
           have no:= (pr _ hr).1.coprime_iff_not_dvd.mp (cop r hr).symm
           have val:=forest_valuation gp (fun p hp=>(pr _ hp).1) bal (pr _ hr).1 (pr _ hr).2 no
           rw [if_pos hr] at val
           calc _ ≤ ∑p∈S,(p+1).factorization r := by
                  apply sum_le_sum
                  intro p hp
                  by_cases d : r∣p+1
                  · rw [if_pos d];exact (pr _ hr).1.factorization_pos_of_dvd (by omega) d
                  · simp [d]
                _ ≤ 1 := by omega
         _ = _ := by simp
  refine ⟨total,?_⟩
  have lower := sum_le_sum (s:=S) (fun p (_:p∈S)=>show
      (if (children S p).card=0 then 0 else 1)+(if 2≤(children S p).card then 1 else 0)≤(children S p).card by
      split <;> split <;> omega)
  have rep (p : ℕ) : (if (children S p).card=0 then 0 else 1 : ℕ)=if ¬(children S p).card=0 then 1 else 0:=by
    split <;> simp_all
  simp only [rep,sum_add_distrib,sum_boole] at lower
  norm_cast at lower
  have all:=card_filter_add_card_filter_not (s:=S) (fun p=>(children S p).card=0)
  unfold bifurcations leaves
  omega

private theorem unique_divisor {d c : ℕ} (cd : c∣d) (off : ¬c^2∣d)
    (only : ∀q : ℕ,q.Prime→q∣d→q=c) : d=c := by
  obtain ⟨s,rfl⟩:=cd
  by_cases u : s=1
  · simp [u]
  exfalso
  have eq:=only s.minFac (Nat.minFac_prime u) ((Nat.minFac_dvd s).trans (dvd_mul_left _ _))
  have cs : c∣s:=eq ▸ Nat.minFac_dvd s
  apply off
  rw [pow_two];exact Nat.mul_dvd_mul_left _ cs

theorem odd_children {D i G p : ℕ} {S : Finset ℕ} (gp : 0<G)
    (cop : ∀r∈S,G.Coprime r) (pr : ∀r∈S,r.Prime ∧ r≠2)
    (bal : D*M S=2^i*G*P S) (hp : p∈S) (free : G.Coprime (p+1)) :
    ((children S p).card=0 → p∈mersennes S) ∧
    (∀r : ℕ,children S p={r} → ∃k:ℕ,1≤k ∧ p+1=2^k*r) := by
  obtain ⟨k,t,nt,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
  have all (q : ℕ) (qp : q.Prime) (hqt : q∣t) : q∈children S p := by
    have edge : q∣p+1:=eq ▸ hqt.mul_left _
    have q2 : q≠2:=fun h=>nt (h ▸ hqt)
    have ng : ¬q∣G:=fun h=>qp.not_dvd_one ((Nat.coprime_iff_gcd_eq_one.mp free) ▸ Nat.dvd_gcd h edge)
    have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal qp q2 ng
    refine mem_filter.mpr ⟨?_,edge⟩
    by_contra no
    rw [if_neg no] at val
    have bit : 0<(p+1).factorization q:=qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le:=single_le_sum (s:=S) (f:=fun r:ℕ=>(r+1).factorization q) (fun _ _=>Nat.zero_le _) hp
    omega
  have kpos : 1≤k:=by
    by_contra! zero
    have kt : k=0:=by omega
    rw [kt,pow_zero,one_mul] at eq
    have po:=Nat.odd_iff.mp ((pr _ hp).1.odd_of_ne_two (pr _ hp).2)
    omega
  refine ⟨?_,?_⟩
  · intro nil
    have only : t=1:=by
      by_contra no
      have v:=all _ (Nat.minFac_prime no) (Nat.minFac_dvd t)
      rw [card_eq_zero.mp nil] at v
      exact notMem_empty _ v
    have hz : p+1=2^k:=by simpa [only] using eq
    exact mem_filter.mpr ⟨hp,by rw [hz,Nat.log_pow (by decide : 1<2)]⟩
  · intro r one
    have mem : r∈children S p:=one ▸ mem_singleton_self r
    have rp:=(pr r (mem_filter.mp mem).1).1
    have oddR:=(pr r (mem_filter.mp mem).1).2
    have rt : r∣t:= (rp.dvd_mul.mp (eq ▸ (mem_filter.mp mem).2)).resolve_left
      (fun v=>oddR ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow v)))
    have gs:=(pr r (mem_filter.mp mem).1).1.coprime_iff_not_dvd.mp (cop _ (mem_filter.mp mem).1).symm
    have val:=forest_valuation gp (fun q h=>(pr _ h).1) bal rp oddR gs
    rw [if_pos (mem_filter.mp mem).1] at val
    have lim:=single_le_sum (s:=S) (f:=fun q:ℕ=>(q+1).factorization r) (fun _ _=>Nat.zero_le _) hp
    have off : ¬r^2∣t:=by
      intro h
      have dv : r^2∣p+1:=by rw [eq];exact h.mul_left _
      have h2 : 2≤(p+1).factorization r:=(rp.pow_dvd_iff_le_factorization (show p+1≠0 by omega)).mp dv
      omega
    have tr:=unique_divisor rt off (fun q qp h=>mem_singleton.mp (one ▸ all q qp h))
    exact ⟨k,kpos,by simpa [tr] using eq⟩

end OMA.Weight257Frontier

/- A finite unitary-successor forest either contains a pure dyadic prime chain or has bounded size. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large Function
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

def DyadicChain (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃v : ℕ→ℕ,(∀i≤k,v i∈S) ∧
    ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,1≤t ∧ v i+1=2^t*v (i+1)

theorem dyadic_chain_or_few {D i G : ℕ} {S : Finset ℕ} (k : ℕ)
    (go : G.Coprime 2) (gp : 0<G) (cop : ∀r∈S,G.Coprime r)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (bal : D*M S=2^i*G*P S) :
    S.card≤(2*(mersennes S).card+3*ArithmeticFunction.cardFactors G)*k ∨ DyadicChain S k := by
  classical
  let ok (p : ℕ):=(children S p).card=1 ∧ G.Coprime (p+1)
  let f(p : ℕ):=if h:ok p then (card_eq_one.mp h.1).choose else 0
  have same (p : ℕ) (h : ok p) : children S p={f p}:=by
    simpa only [f,dif_pos h] using (card_eq_one.mp h.1).choose_spec
  have n0 : 0∉S:=fun m=>Nat.not_prime_zero (pr 0 m).1
  have good (p : ℕ) (hf : f p∈S) : ok p:=by
    by_contra n
    exact n0 (by simpa only [f,dif_neg n] using hf)
  have next (p : ℕ) (hp : p∈S) (hf : f p∈S) : ∃z:ℕ,1≤z ∧ p+1=2^z*f p :=
    (odd_children gp cop pr bal hp (good p hf).2).2 _ (same p (good p hf))
  have divides (p : ℕ) (hp : p∈S) (hf : f p∈S) : f p∣p+1:=by
    obtain ⟨z,_,h⟩:=next p hp hf
    exact h ▸ dvd_mul_left _ _
  have decr (p : ℕ) (hp : p∈S) (hf : f p∈S) : f p<p:=by
    have b:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ hf).1 (pr _ hf).2 (pr _ hp).1 (pr _ hp).2 (divides _ hp hf)
    have:= (pr _ hf).1.two_le
    omega
  have unique (p : ℕ) (hp : p∈S) (q : ℕ) (hq : q∈S) (hf : f p∈S) (eq : f p=f q) : p=q:=by
    by_contra ne
    have qp:=(pr _ hf).1
    have off:=qp.coprime_iff_not_dvd.mp (cop _ hf).symm
    have val:=forest_valuation gp (fun r h=>(pr _ h).1) bal qp (pr _ hf).2 off
    rw [if_pos hf] at val
    have pv : 0<(p+1).factorization (f p):=qp.factorization_pos_of_dvd (by omega) (divides _ hp hf)
    have qv : 0<(q+1).factorization (f p):=qp.factorization_pos_of_dvd (by omega) (eq ▸ divides _ hq (eq ▸ hf))
    have le:=single_le_sum (s:=S.erase p) (f:=fun t:ℕ=>(t+1).factorization (f p)) (fun _ _=>Nat.zero_le _)
      (mem_erase.mpr ⟨Ne.symm ne,hq⟩)
    have cut:=sum_erase_add S (fun t:ℕ=>(t+1).factorization (f p)) hp
    omega
  rcases path_or_few k decr unique with few|⟨p,hp,walk⟩
  · left
    have pmax : (payers G S).card≤ArithmeticFunction.cardFactors G:=(exceptional_capacity go gp cop bal).2
    have primitive : leaves S⊆mersennes S ∪ payers G S := by
      intro p h
      obtain ⟨hp,nil⟩:=mem_filter.mp h
      by_cases c : G.Coprime (p+1)
      · exact mem_union_left _ ((odd_children gp cop pr bal hp c).1 nil)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
    have leafMax := (card_le_card primitive).trans (card_union_le _ _)
    have forks:=(child_counts gp cop pr bal).2
    have subset : S.filter (fun p=>f p∉S) ⊆ (leaves S ∪ bifurcations S) ∪ payers G S := by
      intro p h
      obtain ⟨hp,bad⟩:=mem_filter.mp h
      by_cases c : G.Coprime (p+1)
      · by_cases nil : (children S p).card=0
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,nil⟩))
        · have two : 2≤(children S p).card:=by
            by_contra! small
            have gd : ok p:=⟨by omega,c⟩
            have m : f p∈children S p:=(same p gd) ▸ mem_singleton_self _
            exact bad (mem_filter.mp m).1
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,two⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,c⟩)
    have comp := (card_le_card subset).trans (card_union_le _ _)
    have ab:=card_union_le (leaves S) (bifurcations S)
    exact few.trans (Nat.mul_le_mul_right _ (by omega))
  · right
    refine ⟨fun t=>f^[t] p,walk,?_⟩
    intro t ht
    have pt:=walk t ht.le
    have nx : f (f^[t] p)∈S:=by simpa only [Function.iterate_succ_apply'] using walk (t+1) ht
    change f^[t+1] p<f^[t] p ∧ ∃e:ℕ,1≤e ∧ f^[t] p+1=2^e*(f^[t+1] p)
    simpa only [Function.iterate_succ_apply'] using And.intro (decr _ pt nx) (next _ pt nx)

end OMA.Weight257Frontier

/- A bounded initial prime set inherits the same right-hand scalar from the larger source. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 1800000

theorem trim_ordinary_source {S : Finset ℕ} {D A : ℕ} (L : ℕ)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (eq : D*M S=A*P S) :
    ∃D' : ℕ,D'*M (S.filter (fun r=>r<L))=A*P (S.filter (fun r=>r<L)) := by
  classical
  induction S using Finset.induction_on_max generalizing D with
  | empty => exact ⟨D,by simpa using eq⟩
  | insert p T top ih =>
    have np : p∉T:=fun h=>(lt_irrefl p) (top p h)
    have pp:=(pr p (mem_insert_self ..)).1
    have ps:=(pr p (mem_insert_self ..)).2
    have pT : ∀r∈T,r.Prime ∧ r≠2:=fun r h=>pr r (mem_insert_of_mem h)
    by_cases inc : p<L
    · have all : (insert p T).filter (fun r=>r<L)=insert p T:=by
        apply filter_true_of_mem
        intro r hr
        rcases mem_insert.mp hr with rfl|h
        · exact inc
        · exact (top _ h).trans inc
      exact ⟨D,by rw [all]; exact eq⟩
    · have missing : ¬p∣M T:=by
        intro dvd
        obtain ⟨r,hr,dv⟩:=(Prime.dvd_finsetProd_iff pp.prime _).mp dvd
        have rp:=top r hr
        have l:=Nat.le_of_dvd (Nat.succ_pos _) dv
        have one:=Nat.odd_iff.mp (pp.odd_of_ne_two ps)
        have two:=Nat.odd_iff.mp ((pT r hr).1.odd_of_ne_two (pT r hr).2)
        omega
      have self : ¬p∣p+1:=fun h=>pp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp h))
      have raw : D*((p+1)*M T)=A*(p*P T):=by
        simpa only [M,P,prod_insert np] using eq
      have dg : p∣D:=by
        have h : p∣D*((p+1)*M T):=raw ▸ (dvd_mul_right p _).mul_left _
        exact (pp.dvd_mul.mp h).resolve_right (fun v=>(pp.dvd_mul.mp v).elim self missing)
      obtain ⟨d,ed⟩:=dg
      have rest : (d*(p+1))*M T=A*P T:=by
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        calc _ = D*((p+1)*M T):=by rw [ed];ring
             _ = A*(p*P T):=raw
             _ = _ := by ring
      have trimmed:=ih pT rest
      simpa only [filter_insert,if_neg inc] using trimmed

/-- Either the bounded prefix contains many actual Mersenne primes or it
already contains a pure dyadic successor path of the prescribed length. -/
theorem bounded_chains {a d u G : ℕ} {S : Finset ℕ} (bounds : ℕ→Finset ℕ) (k m : ℕ)
    (pr : ∀r∈S,r.Prime ∧ r≠2) (co : ∀r∈S,G.Coprime r) (go : G.Coprime 2) (gp : 0<G)
    (bal : (2^a+1)*2^u*M S=2^(a-d)*G*P S)
    (bands : ∀H,2^a<4*scale G (bounds H) ∨ ∃r∈S,H<r ∧ r < endOfBand G (bounds H)) :
    let w:=prefixHorizon G bounds ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
    let T:=S.filter (fun r=>r<w.1)
    2^a<w.2 ∨ m<(mersennes T).card ∨ DyadicChain T k := by
  let n:=(2*m+3*ArithmeticFunction.cardFactors G)*k+1
  let w:=prefixHorizon G bounds n
  let T:=S.filter (fun r=>r<w.1)
  obtain small|many:=many_small_primes bands n
  · exact Or.inl small
  right
  change n≤T.card at many
  obtain ⟨D,cut⟩:=trim_ordinary_source w.1 pr bal
  have sub : T⊆S:=filter_subset _ _
  rcases dyadic_chain_or_few k go gp (fun r hr=>co r (sub hr)) (fun r hr=>pr r (sub hr)) cut with rel|long
  · left
    by_contra! cap
    change (mersennes T).card ≤ m at cap
    have compare:=Nat.mul_le_mul_right k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) (3*ArithmeticFunction.cardFactors G))
    change T.card≤(2*(mersennes T).card+3*ArithmeticFunction.cardFactors G)*k at rel
    change (2*m+3*ArithmeticFunction.cardFactors G)*k+1≤T.card at many
    exact (Nat.not_succ_le_self _) (many.trans (rel.trans compare))
  · exact Or.inr long

end OMA.Weight257Frontier

/- In the restricted 991 forest every exact dyadic step has an odd exponent. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large OMA.QIndex
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def OddDyadicChain (S : Finset ℕ) (k : ℕ) : Prop :=
  ∃v : ℕ→ℕ,(∀i≤k,v i∈S) ∧
    ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,Odd t ∧ v i+1=2^t*v (i+1)

private theorem odd_step {x y t : ℕ} (hx : x%3=1) (hy : y%3=1)
    (step : x+1=2^t*y) : Odd t := by
  rcases Nat.even_or_odd t with ⟨z,hz⟩|odd
  · have tz : t=2*z:=by omega
    have two : (2:ℕ)^t ≡ 1 [MOD 3] :=by
      rw [tz,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow z
    have yy : y ≡ 1 [MOD 3] :=hy
    have prod : (2^t*y)%3=1:=by
      simpa only [Nat.ModEq,one_mul] using two.mul yy
    omega
  · exact odd

theorem odd_of_dyadic {S : Finset ℕ} {k : ℕ} (one : ∀r∈S,r%3=1)
    (path : DyadicChain S k) : OddDyadicChain S k := by
  obtain ⟨f,mem,steps⟩:=path
  refine ⟨f,mem,fun i hi=>?_⟩
  obtain ⟨smaller,t,_,step⟩:=steps i hi
  exact ⟨smaller,t,odd_step (one _ (mem i (by omega))) (one _ (mem (i+1) hi)) step,step⟩

/-- For the fixed companion, every sufficiently large source has many Mersenne
primes or a long pure odd-exponent chain in an explicitly bounded prefix. -/
theorem registered_chains :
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
    ∀k m : ℕ,
      let G:=257^j*w.2
      let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
      let T:=U.filter (fun r=>r<b.1)
      2^a<b.2 ∨ m<(mersennes T).card ∨ OddDyadicChain T k := by
  intro V
  dsimp only
  intro a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have bands:=registered_band V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge
  have pu (r : ℕ) (hr : r∈U) : 607≤r ∧ r.Prime :=
    ⟨(pr r (mem_union_left _ hr)).1,(pr r (mem_union_left _ hr)).2.1⟩
  obtain ⟨raw,_⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have opts : ∀z∈records,Odd z.2 ∧ 0<z.2:=by decide +kernel
  have op:=opts w wr
  have Gpos : 0<257^j*w.2:=Nat.mul_pos (by positivity) op.2
  have oddG : Odd (257^j*w.2):=((by decide : Odd (257:ℕ)).pow (n:=j)).mul op.1
  have copG := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣257^j*w.2 by have h:=Nat.odd_iff.mp oddG;omega))
  have prime (r : ℕ) (hr : r∈U) : r.Prime ∧ r≠2:=⟨(pu _ hr).2,by have:=(pu _ hr).1;omega⟩
  have oneMod (r : ℕ) (hr : r∈U) : r%3=1:=by
    have h:=(pr r (mem_union_left _ hr))
    have nd : ¬3∣r:=by
      intro dv
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three h.2.1).mp dv
      omega
    have succ:=h.2.2.1
    omega
  rcases bounded_chains (d:=(257^j).log2) (u:=w.1) (ordinarySet V) k m prime
    (raw_owners wr pu (fun h=>n991 (mem_union_left _ h)) (fun h=>n1783 (mem_union_left _ h)))
    copG Gpos (by simpa only [Nat.mul_assoc] using raw.1) bands with small|many|path
  · exact Or.inl small
  · exact Or.inr (Or.inl many)
  · exact Or.inr (Or.inr (odd_of_dyadic (fun r hr=>oneMod r (mem_filter.mp hr).1) path))

end OMA.Weight257Frontier

/- Test the descending chain at each starting vertex by removing exactly the two-part. -/
namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 1800000

def dyadicChild (p : ℕ) := (p+1)/2^((p+1).factorization 2)

def chainStarts (A : Finset ℕ) : ℕ→Finset ℕ
  | 0 => A
  | n+1 => A.filter (fun p=>
      Odd ((p+1).factorization 2) ∧ dyadicChild p<p ∧ dyadicChild p∈chainStarts A n)

private theorem identify_child {p q t : ℕ} (qp : 0<q) (qo : ¬2∣q) (step : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q := by
  have v : (p+1).factorization 2=t :=by
    rw [step,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd qo,add_zero]
  exact ⟨v,by rw [dyadicChild,v,step,Nat.mul_div_cancel_left _ (by positivity)]⟩

theorem chainStarts_iff {A : Finset ℕ} (pos : ∀p∈A,0<p) (odd : ∀p∈A,¬2∣p)
    (k p : ℕ) : p∈chainStarts A k ↔ ∃v : ℕ→ℕ,v 0=p ∧ (∀i≤k,v i∈A) ∧
      ∀i<k,v (i+1)<v i ∧ ∃t:ℕ,Odd t ∧ v i+1=2^t*v (i+1) := by
  induction k generalizing p with
  | zero =>
    constructor
    · intro hp
      exact ⟨fun _=>p,rfl,fun _ _=>hp,fun _ h=>(Nat.not_lt_zero _ h).elim⟩
    · rintro ⟨v,rfl,mem,_⟩
      exact mem 0 le_rfl
  | succ k ih =>
    constructor
    · intro hp
      obtain ⟨mp,odd2,smaller,continues⟩:=mem_filter.mp hp
      obtain ⟨v,v0,mem,edges⟩:=(ih _).mp continues
      let f : ℕ→ℕ
        | 0 => p
        | j+1 => v j
      refine ⟨f,rfl,?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact mp
        | succ i => exact mem i (by omega)
      · intro i hi
        cases i with
        | zero =>
          change v 0<p ∧ ∃t:ℕ,Odd t ∧ p+1=2^t*v 0
          rw [v0]
          exact ⟨smaller,_,odd2,(Nat.mul_div_cancel' (Nat.ordProj_dvd (p+1) 2)).symm⟩
        | succ i => exact edges i (by omega)
    · rintro ⟨v,rfl,mem,edges⟩
      have tail:= (ih (v 1)).mpr ⟨fun i=>v (i+1),rfl,
        fun i hi=>mem (i+1) (by omega),fun i hi=>edges (i+1) (by omega)⟩
      obtain ⟨smaller,t,ot,step⟩:=edges 0 (by omega)
      have h1:=mem 1 (by omega)
      obtain ⟨vt,child⟩:=identify_child (pos _ h1) (odd _ h1) step
      exact mem_filter.mpr ⟨mem 0 (by omega),vt ▸ ot,child ▸ smaller,child ▸ tail⟩

theorem chainStarts_nonempty {A : Finset ℕ} (pos : ∀p∈A,0<p) (odd : ∀p∈A,¬2∣p)
    (k : ℕ) : (chainStarts A k).Nonempty ↔ OddDyadicChain A k := by
  constructor
  · rintro ⟨p,mp⟩
    obtain ⟨v,_,mem,edges⟩:=(chainStarts_iff pos odd k p).mp mp
    exact ⟨v,mem,edges⟩
  · rintro ⟨v,mem,edges⟩
    exact ⟨v 0,(chainStarts_iff pos odd k (v 0)).mpr ⟨v,rfl,mem,edges⟩⟩

theorem chain_mono {S A : Finset ℕ} {k : ℕ} (sub : S⊆A) (path : OddDyadicChain S k) :
    OddDyadicChain A k := by
  obtain ⟨v,mem,edge⟩:=path
  exact ⟨v,fun i hi=>sub (mem i hi),edge⟩

end OMA.Weight257Frontier

/- A finite test for the fixed-companion exponent bound. -/

namespace OMA.Weight257Frontier
open Finset OMA.Weight257Large
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

/-- A certificate involving only a fixed finite set of admissible ordinary
primes yields an explicit exponent bound for all sources sharing V. -/
theorem registered_finite_test :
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
    ∀k m : ℕ,
      let G:=257^j*w.2
      let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
      let A:=ordinarySet V b.1
      (mersennes A).card ≤ m → chainStarts A k=∅ → 2^a<b.2 := by
  intro V
  dsimp only
  intro a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m cap empty
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  let G:=257^j*w.2
  let b:=prefixHorizon G (ordinarySet V) ((2*m+3*ArithmeticFunction.cardFactors G)*k+1)
  let T:=U.filter (fun r=>r<b.1)
  let A:=ordinarySet V b.1
  have sub : T⊆A:=by
    intro r hr
    obtain ⟨hu,small⟩:=mem_filter.mp hr
    have ru:=mem_union_left V hu
    have props:=pr r ru
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_lt small,props.2.1⟩,props.1,
      fun v=>Finset.disjoint_left.mp dis hu v,fun e=>n607 (e ▸ ru),fun e=>n991 (e ▸ ru),
      fun e=>n1783 (e ▸ ru),props.2.2⟩
  rcases registered_chains V a U big phase da low ep mult je dis n607 n991 n1783 got4111 got pr wr vr special one two charge k m with small|many|path
  · exact small
  · have msub : mersennes T⊆mersennes A:=filter_subset_filter _ sub
    exact False.elim (Nat.not_lt_of_ge ((card_le_card msub).trans cap) many)
  · have prime (r : ℕ) (hr : r∈A) : r.Prime ∧ 607≤r:=
      ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
    have odd (r : ℕ) (hr : r∈A) : ¬2∣r:=by
      intro dv
      have v:=prime r hr
      have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two v.1).mp dv
      omega
    have actual := (chainStarts_nonempty (fun r hr=>(prime r hr).1.pos) odd k).mpr (chain_mono sub path)
    change chainStarts A k=∅ at empty
    rw [empty] at actual
    exact False.elim (not_nonempty_empty actual)

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.registered_chains
#print axioms OMA.Weight257Frontier.registered_finite_test
