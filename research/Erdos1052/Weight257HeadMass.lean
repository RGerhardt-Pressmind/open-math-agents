import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

/-!
# An effective finite-height criterion for the fixed 991 source of #62857.H4

For a fixed companion V, it is necessary and sufficient to bound the height
of three actual kinds of ordinary prime in U. The first two are parents whose
successor uses the fixed odd factor on the right, or has two ordinary prime
children. The last is a prime p, one modulo five and three modulo four, starting
a Cunningham chain of the second kind of at least four steps, all present in U,
with the last prime dividing the actual binary seed. Its exact order is 16z,
where z>1 divides both a/8 and p-1.

If these three classes lie below H, every ordinary prime is at most
T=2^H H+1 and the exponent is at most shift(V)+(T+1)^2. The proof is finite.
Furthermore it already suffices to bound those structural vertices which begin a
pure regular chain ending at a prime divisor of the seed. Such heads
biject with exactly the ordinary seed primes. Their number plus one is the
number of distinct prime factors of the binary seed. In fact the seed equals 257
times the product of the ordinary endpoint primes. The exponent is at most eight
plus the sum of ord_p(2)-1+ceil(log₂ p) over distinct heads. A height cap H
therefore gives the explicit source-independent upper bound
8+(H-2+ceil(log₂ H))*#{primes in [607,H]}.

The proof uses source recovery for the 991 branch, the ordinary forest valuation,
and the seed-order argument of `Weight257Constraints.seed_order_class`.
-/
namespace OMA.Weight257HeadMass.Raw
def F : Finset ℕ := {4111,7927,8191}
def indicator (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def blockTwos (S : Finset ℕ) : ℕ := 4*indicator 4111 S+3*indicator 7927 S+13*indicator 8191 S
end OMA.Weight257HeadMass.Raw

/- Exact recovery of the pre-normalized sources. A wrong floor loses more than the joint mass permits. -/
namespace OMA.Weight257HeadMass.Arithmetic
open Finset
open OMA.Weight257HeadMass.Raw (F indicator blockTwos)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

abbrev P (S : Finset ℕ) := ∏p∈S,p
abbrev M (S : Finset ℕ) := ∏p∈S,(p+1)
abbrev records : Finset (ℕ×ℕ) :=
  {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
private abbrev eff (g k : ℕ) := (g/991^k)*991^k

private theorem block (S : Finset ℕ) (s : S⊆F) :
    M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by
  have tab : ∀S∈F.powerset,M S=2^blockTwos S*257^(indicator 4111 S)*991^(indicator 7927 S) := by decide +kernel
  exact tab S (mem_powerset.mpr s)

private theorem split (S T : Finset ℕ) (f : ℕ→ℕ) :
    (∏p∈S,f p)=(∏p∈T∩S,f p)*(∏p∈S\T,f p) := by
  calc _ = ∏p∈(S\T)∪(S∩T),f p := by rw [sdiff_union_inter]
       _ = _ := by rw [prod_union (disjoint_sdiff_inter _ _),inter_comm S T]; exact Nat.mul_comm _ _

private theorem attach {S : Finset ℕ} {T h i z g : ℕ} (enough : indicator 4111 (F∩S)≤z)
    (eq : T*2^(h+blockTwos (F∩S))*M (S\F) =
      2^i*257^(z-indicator 4111 (F∩S))*(g/991^(indicator 7927 (F∩S)))*P (F∩S)*P (S\F)) :
    T*2^h*M S=2^i*257^z*eff g (indicator 7927 (F∩S))*P S := by
  let B:=F∩S
  have blockB := block B inter_subset_left
  have sum : 257^z=257^(z-indicator 4111 B)*257^(indicator 4111 B) := by rw [←pow_add,Nat.sub_add_cancel enough]
  have cutM : M S=M B*M (S\F) := split S F (fun p=>p+1)
  have cutP : P S=P B*P (S\F) := split S F (fun p=>p)
  calc _ = (T*2^(h+blockTwos B)*M (S\F))*(257^(indicator 4111 B)*991^(indicator 7927 B)) := by
            rw [cutM,blockB,pow_add]; ring
       _ = _ := by rw [eq,sum,cutP]; unfold eff; change _=2^i*(257^(z-indicator 4111 B)*257^(indicator 4111 B))*((g/991^(indicator 7927 B))*991^(indicator 7927 B))*(P B*P (S\F)); ring

theorem mass_le (S : Finset ℕ) : P S≤M S := prod_le_prod' (fun p _ => Nat.le_succ p)

private theorem mass_pos {S : Finset ℕ} (pr : ∀p∈S,0<p) : 0<P S := prod_pos pr

private theorem mass_global {a e d j h g t : ℕ} {U V : Finset ℕ}
    (da : d≤a) (je : j≤e) (hu : h≤26) (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (left : (2^a+1)*2^h*M U=2^(a-d)*257^j*g*P U)
    (right : (257^e+1)*2^(26-h)*M V=2^(d+1)*257^(e-j)*t*P V) :
    33554432*(M U*M V)<g*t*(P U*P V) := by
  have powers : 2^h*2^(26-h)=2^26 := by rw [←pow_add,Nat.add_sub_of_le hu]
  have I : 2^(a-d)*2^(d+1)=2^(a+1) := by rw [←pow_add]; congr 1; omega
  have J : 257^j*257^(e-j)=257^e := by rw [←pow_add,Nat.add_sub_of_le je]
  have both : (2^a+1)*(257^e+1)*2^26*(M U*M V)=2^(a+1)*257^e*(g*t)*(P U*P V) := by
    calc _ = ((2^a+1)*2^h*M U)*((257^e+1)*2^(26-h)*M V) := by rw [←powers]; ring
         _ = (2^(a-d)*2^(d+1))*(257^j*257^(e-j))*(g*t)*(P U*P V) := by rw [left,right]; ring
         _ = _ := by rw [I,J]
  have mup := lt_of_lt_of_le (mass_pos up) (mass_le U)
  have mvp := lt_of_lt_of_le (mass_pos vp) (mass_le V)
  have gap : 2^a*257^e<(2^a+1)*(257^e+1) := by
    calc _ ≤ 2^a*(257^e+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
         _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(a+1)*257^e)
  calc _ = 2^a*257^e*2^26*(M U*M V) := by rw [pow_succ 2]; ring
       _ < (2^a+1)*(257^e+1)*2^26*(M U*M V) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right gap (by positivity)) (Nat.mul_pos mup mvp)
       _ = _ := by rw [both]; ring

private theorem subset_mass {U V : Finset ℕ} (all : 33554432*(M U*M V)<33572107*(P U*P V)) {S : Finset ℕ} (sub : S⊆U) :
    33554432*M S<33572107*P S := by
  have along : U∩S=S := inter_eq_right.mpr sub
  have pcut : P U=P S*P (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p)
  have mcut : M U=M S*M (U\S) := by simpa [inter_comm S U,along] using split U S (fun p=>p+1)
  by_contra! no
  have left := Nat.mul_le_mul no (Nat.mul_le_mul (mass_le (U\S)) (mass_le V))
  rw [pcut,mcut] at all
  exact (not_lt_of_ge (by simpa only [Nat.mul_assoc] using left)) (by simpa only [Nat.mul_assoc] using all)

abbrev Raw (a e j : ℕ) (U V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*M U=2^(a-(257^j:ℕ).log2)*257^j*w.2*P U ∧
  (257^e+1)*2^(26-w.1)*M V=2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*P V

theorem recover {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (big : 0<j) (da : (257^j:ℕ).log2≤a) (je : j≤e)
    (ej : e=j+∑p∈V,(p+1).factorization 257)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p) (wr : w∈records)
    (l : (2^a+1)*2^(w.1+blockTwos (F∩U))*M (U\F) =
      2^(a-(257^j:ℕ).log2)*257^(j-indicator 4111 (F∩U))*(w.2/991^(indicator 7927 (F∩U)))*P (F∩U)*P (U\F))
    (r : (257^e+1)*2^(26-w.1+blockTwos (F∩V))*M (V\F) =
      2^((257^j:ℕ).log2+1)*257^(e-j-indicator 4111 (F∩V))*((33572107/w.2)/991^(indicator 7927 (F∩V)))*P (F∩V)*P (V\F)) :
    Raw a e j U V w ∧ (∀S⊆U,33554432*M S<33572107*P S) := by
  have hu : indicator 4111 (F∩U)≤j := by unfold indicator; split <;> omega
  have hv : indicator 4111 (F∩V)≤e-j := by
    by_cases m : 4111∈V
    · have charge := single_le_sum (s:=V) (f:=fun p:ℕ=>(p+1).factorization 257) (fun _ _ => Nat.zero_le _) m
      rw [show (4111+1:ℕ).factorization 257=1 by decide +kernel] at charge
      have positive : 1≤e-j := by omega
      simpa [indicator,F,m] using positive
    · simp [indicator,F,m]
  have left := attach hu l
  have right := attach hv r
  have hw : ∀w∈records,w.1≤26 := by decide +kernel
  have mg := mass_global da je (hw _ wr) up vp left right
  have base : P U*P V≤M U*M V := Nat.mul_le_mul (mass_le U) (mass_le V)
  have paid : 33554432<eff w.2 (indicator 7927 (F∩U))*eff (33572107/w.2) (indicator 7927 (F∩V)) := by
    by_contra! lo
    exact (not_lt_of_ge (Nat.mul_le_mul lo base)) mg
  have table : ∀w∈records,∀b∈([0,1]:List ℕ),∀c∈([0,1]:List ℕ),
      33554432<eff w.2 b*eff (33572107/w.2) c →
      eff w.2 b=w.2 ∧ eff (33572107/w.2) c=33572107/w.2 ∧ w.2*(33572107/w.2)=33572107 := by decide +kernel
  have ib (S : Finset ℕ) : indicator 7927 S∈([0,1]:List ℕ) := by unfold indicator; split <;> decide
  obtain ⟨g,h,gh⟩ := table _ wr _ (ib _) _ (ib _) paid
  rw [g] at left
  rw [h] at right
  rw [g,h,gh] at mg
  exact ⟨⟨left,right⟩,fun _ sub => subset_mass mg sub⟩

end OMA.Weight257HeadMass.Arithmetic

namespace OMA.Weight257HeadMass
open Finset OMA.Weight257HeadMass.Arithmetic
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

end OMA.Weight257HeadMass

/- A finite unitary-successor forest either contains a pure dyadic prime chain or has bounded size. -/


namespace OMA.Weight257HeadMass
open Finset OMA.Weight257HeadMass.Arithmetic

set_option maxRecDepth 12000 in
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

def shift991 (V : Finset ℕ) : ℕ :=
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  (257^j).log2+(26-L)

theorem source_fields {V U : Finset ℕ} {a : ℕ} (witness : Source991 V a U) :
    let G:=ledger991 V
    (∀p∈U,p∈admissible991 V) ∧ G.Coprime 2 ∧ 0<G ∧ (∀r∈U,G.Coprime r) ∧
      ∃b i:ℕ,((2^a+1)*2^b)*M U=2^i*G*P U:=by
  obtain ⟨big,phase,da,low,ep,mult,je,dis,n607,n991,n1783,got4111,got,pr,wr,vr,special,one,two,charge⟩:=witness
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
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
    ⟨w.1,a-(257^j).log2,?_⟩⟩
  · intro p hp
    have ru:=mem_union_left V hp
    obtain ⟨hmin,prime,good⟩:=pr p ru
    exact ⟨fun v=>Finset.disjoint_left.mp dis hp v,hmin,prime, fun e=>n607 (e ▸ ru),
      fun e=>n991 (e ▸ ru),fun e=>n1783 (e ▸ ru),good⟩
  · simpa only [ledger991,Nat.mul_assoc] using raw.1


end OMA.Weight257HeadMass

namespace OMA.Weight257HeadMass
open Finset OMA.Weight257HeadMass.Arithmetic
set_option maxHeartbeats 1800000

/- The seed order computation comes from the previous unitary 257 analysis in
`Weight257Constraints.seed_order_class`. -/
private theorem order_witness {a q : ℕ} (ha : a%16=8) (hq : q.Prime) (hs : q∣2^a+1) :
    ∃ d, d ∣ a/8 ∧ orderOf (2 : ZMod q) = 16*d ∧ 32*d ∣ q-1 ∧
      (d=1 → q=257) := by
  have apos : 0 < a := by omega
  have nd : ¬q ∣ 2 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hs)
  have : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have nondiv : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    have he := (orderOf_dvd_iff_pow_eq_one.mp h).symm.trans neg
    apply nz
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) he
         _ = 0 := by ring
  have dbl : orderOf (2:ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 a, pow_mul, neg]
    norm_num
  obtain ⟨k,hk⟩ := dbl
  have kpos : 0 < k := by
    by_contra! z
    have zk : k=0 := by omega
    simp [zk] at hk
    omega
  have kodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    have ke : k = 2*(k/2) := by omega
    apply nondiv
    refine ⟨k/2,?_⟩
    have heq : 2*a = 2*(orderOf (2:ZMod q)*(k/2)) := by
      calc 2*a = orderOf (2:ZMod q)*k := hk
           _ = orderOf (2:ZMod q)*(2*(k/2)) := congrArg (_*·) ke
           _ = _ := by ring
    omega
  have cop : k.Coprime 16 := by
    exact kodd.coprime_two_right.pow_right 4
  have decomp : 2*a = 16*(a/8) := by omega
  have kd : k ∣ a/8 := cop.dvd_of_dvd_mul_left (by
    rw [← decomp,hk]
    exact dvd_mul_left _ _)
  obtain ⟨d,dt⟩ := kd
  have ddiv : d ∣ a/8 := ⟨k,dt.trans (Nat.mul_comm _ _)⟩
  have ord : orderOf (2:ZMod q) = 16*d := by
    apply Nat.eq_of_mul_eq_mul_right kpos
    calc orderOf (2:ZMod q)*k = 2*a := hk.symm
         _ = 16*(a/8) := decomp
         _ = (16*d)*k := by rw [dt]; ring
  have gdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at gdvd
  have qpos := hq.pos
  have mod16 : q%16=1 := by
    have dvd16 : 16 ∣ q-1 := (dvd_mul_right _ _).trans gdvd
    omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (fun e => nd (e ▸ dvd_rfl))).mpr
    (Or.inl (by omega : q%8=1))
  have bnz : b ≠ 0 := by rintro rfl; simp at hb; exact nz hb
  have bf := ZMod.pow_card_sub_one_eq_one bnz
  have half : 2*((q-1)/2) = q-1 := by omega
  have hdbl : orderOf (2:ZMod q) ∣ (q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb, ← sq, ← pow_mul, half]
    exact bf
  rw [ord] at hdbl
  refine ⟨d,ddiv,ord,?_,?_⟩
  · obtain ⟨w,hw⟩ := hdbl
    exact ⟨w,by calc q-1 = 2*((q-1)/2) := half.symm
                     _ = 32*d*w := by rw [hw]; ring⟩
  · rintro rfl
    simp only [mul_one] at ord
    have hred := pow_mod_orderOf (2:ZMod q) a
    rw [ord,ha,neg] at hred
    have h257 : q ∣ 257 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc ((257 : ℕ):ZMod q) = 2^8+1 := by norm_num
           _ = -1+1 := congrArg (·+1) hred
           _ = 0 := by ring
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp h257).resolve_left hq.ne_one


private theorem recovered_binary {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    Even a ∧ ∃b i:ℕ,((2^a+1)*2^b)*M U=2^i*ledger991 V*P U:=by
  have mod16 : a%16=8:=src.2.1
  exact ⟨⟨a/2,by omega⟩,(source_fields src).2.2.2.2⟩

/-- The standard chain of the second kind beginning at p. -/
def cunninghamTerm (p n : ℕ) := 2^n*(p-1)+1

private theorem term_zero {p : ℕ} (pos : 0<p) : cunninghamTerm p 0=p:=by
  simp only [cunninghamTerm,pow_zero,one_mul];omega

private theorem term_step (p n : ℕ) : cunninghamTerm p (n+1)+1=2*cunninghamTerm p n:=by
  simp only [cunninghamTerm,pow_succ];ring

private theorem term_large {p : ℕ} (pos : 2≤p) (k : ℕ) :
    p≤cunninghamTerm p k ∧ k<cunninghamTerm p k:=by
  have hp : 0<p-1:=by omega
  have powp : 0<(2:ℕ)^k:=by positivity
  have start : p-1≤2^k*(p-1):=Nat.le_mul_of_pos_left _ powp
  have exp : 2^k≤2^k*(p-1):=Nat.le_mul_of_pos_right _ hp
  have growth : k<(2:ℕ)^k:=Nat.lt_two_pow_self
  simp only [cunninghamTerm]
  omega

private theorem parent_of_nonseed {G a b i p : ℕ} {U : Finset ℕ}
    (hp : p∈U) (odd : ¬p∣2) (pr : p.Prime) (bal : ((2^a+1)*2^b)*M U=2^i*G*P U)
    (ns : ¬p∣2^a+1) : ∃q∈U,p∣q+1:=by
  have den : p∣2^i*G*P U:=(Finset.dvd_prod_of_mem id hp).mul_left _
  rw [←bal] at den
  obtain base|num:=pr.dvd_mul.mp den
  · obtain left|right:=pr.dvd_mul.mp base
    · exact (ns left).elim
    · exact (odd (pr.dvd_of_dvd_pow right)).elim
  · exact (Prime.dvd_finsetProd_iff pr.prime _).mp num

private theorem parent_higher {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (np : p≠2) (nq : q≠2) (dv : p∣q+1) : p<q:=by
  have pos:=pq.pos
  have ord:=Nat.le_of_dvd (Nat.succ_pos q) dv
  have po:=Nat.odd_iff.mp (pp.odd_of_ne_two np)
  have qo:=Nat.odd_iff.mp (pq.odd_of_ne_two nq)
  by_contra! no
  have eq : p=q:=by omega
  rw [←eq] at dv
  exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr dv)

/-- In a source without a large fork or payer the last vertex of valuation
at least two starts a full Cunningham chain ending at an actual seed divisor.
Its first four unit steps all belong to the same finite source. The odd order
index of its last prime divides both the exponent index and the starting p-1. -/
theorem finite_cunningham_exit {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (existsDeep : ∃r∈U,H<r ∧ 4∣r+1) :
    (∃q∈U,H<q ∧ (¬(ledger991 V).Coprime (q+1) ∨ 2≤(children U q).card)) ∨
    ∃p∈U,∃k≥4,H<p ∧ 4∣p+1 ∧ (∀d≤k,cunninghamTerm p d∈U) ∧
      cunninghamTerm p k∣2^a+1 ∧ ∃z,1<z ∧ z∣a/8 ∧ z∣p-1 ∧
        orderOf (2 : ZMod (cunninghamTerm p k))=16*z:=by
  classical
  by_cases pay:∃q∈U,H<q ∧ (¬(ledger991 V).Coprime (q+1) ∨ 2≤(children U q).card)
  · exact Or.inl pay
  right
  have act:=source_fields src
  have adm:=act.1
  have gp:=act.2.2.1
  have cop:=act.2.2.2.1
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have primes (p : ℕ) (hp : p∈U) : p.Prime ∧ p≠2:=
    ⟨(adm p hp).2.2.1,by have lower:=(adm p hp).2.1;omega⟩
  let D:=U.filter (fun p=>H<p ∧ 4∣p+1)
  obtain ⟨r,mem,gt,res⟩:=existsDeep
  have live : D.Nonempty:=⟨r,mem_filter.mpr ⟨mem,gt,res⟩⟩
  let p:=D.max' live
  obtain ⟨hp,height,four⟩:=mem_filter.mp (show p∈D from D.max'_mem _)
  have floor:=(adm p hp).2.1
  have thin {q : ℕ} (hq : q∈U) (less : p<q) : ¬4∣q+1:=fun h=>by
    have mem : q∈D:=mem_filter.mpr ⟨hq,height.trans less,h⟩
    exact less.not_ge (le_max' D q mem)
  have up {x : ℕ} (hx : x∈U) (le : p≤x) (ns : ¬x∣2^a+1) : ∃q∈U,q+1=2*x:=by
    have pr:=primes x hx
    have nd : ¬x∣2:=fun d=>pr.2 ((Nat.prime_dvd_prime_iff_eq pr.1 Nat.prime_two).mp d)
    obtain ⟨q,hq,dv⟩:=parent_of_nonseed hx nd pr.1 bal ns
    have pq:=primes q hq
    have inc:=parent_higher pr.1 pq.1 pr.2 pq.2 dv
    have above:=lt_of_le_of_lt le inc
    have clean : (ledger991 V).Coprime (q+1):=by
      by_contra h;exact pay ⟨q,hq,height.trans above,Or.inl h⟩
    have only : (children U q).card≤1:=by
      by_contra! fork;exact pay ⟨q,hq,height.trans above,Or.inr (by omega)⟩
    have xc : x∈children U q:=mem_filter.mpr ⟨hx,dv⟩
    obtain ⟨c,eq⟩:=card_eq_one.mp (show (children U q).card=1 by have nz:=card_pos.mpr ⟨x,xc⟩;omega)
    have same : x=c:=by rw [eq] at xc;exact mem_singleton.mp xc
    obtain ⟨t,pos,edge⟩:=(odd_children gp cop primes bal hq clean).2 x (same ▸ eq)
    have one : t=1:=by
      by_contra! neq
      have prod : 2^2∣2^t*x:=(pow_dvd_pow 2 (show 2≤t by omega)).trans (dvd_mul_right _ _)
      exact thin hq above (edge ▸ prod)
    exact ⟨q,hq,by simpa only [one,pow_one] using edge⟩
  let K:=(range (U.sup id+1)).filter (fun k=>∀d≤k,cunninghamTerm p d∈U)
  have has0 : 0∈K:=mem_filter.mpr ⟨mem_range.mpr (by omega),fun d le=>by
    have eq : d=0:=by omega
    rwa [eq,term_zero (show 0<p by omega)]⟩
  let k:=K.max' ⟨0,has0⟩
  have run:=(mem_filter.mp (show k∈K from K.max'_mem _)).2
  have top:=run k le_rfl
  have basep : 2≤p:=by omega
  have root : cunninghamTerm p k∣2^a+1:=by
    by_contra ns
    obtain ⟨q,hq,edge⟩:=up top (term_large basep _).1 ns
    have eq : q=cunninghamTerm p (k+1):=by have e:=term_step p k;omega
    have within : k+1<U.sup id+1:=by
      have qle : q≤U.sup id:=le_sup (f:=id) hq
      have above:=(term_large basep (k+1)).2
      omega
    have extend : k+1∈K:=mem_filter.mpr ⟨mem_range.mpr within,fun d wd=>by
      rcases Nat.eq_or_lt_of_le wd with edge'|lower
      · rwa [edge',←eq]
      · exact run _ (by omega)⟩
    have impossible : k+1≤k:=le_max' K _ extend
    omega
  have amod : a%16=8:=src.2.1
  obtain ⟨z,za,order,div,unique⟩:=order_witness amod (primes _ top).1 root
  have zbig : 1<z:=by
    have zne : z≠0:=by
      rintro rfl
      have zero:=zero_dvd_iff.mp za
      omega
    have one : z≠1:=fun h=>by have l:=(adm _ top).2.1;have e:=unique h;omega
    omega
  have shape : cunninghamTerm p k-1=2^k*(p-1):=by simp [cunninghamTerm]
  have d32 : 32∣2^k*(p-1):=shape ▸ (dvd_mul_right 32 z).trans div
  have deep : 4≤k:=by
    by_contra! bad
    interval_cases k <;> norm_num at d32 <;> omega
  have zm : Odd (a/8):=Nat.odd_iff.mpr (by omega)
  have zo : Odd z:=Odd.of_dvd_nat zm za
  have zd : z∣2^k*(p-1):=shape ▸ (dvd_mul_left z 32).trans div
  have last : z∣p-1:=(zo.coprime_two_right.pow_right k).dvd_of_dvd_mul_left zd
  exact ⟨p,hp,k,deep,height,four,run,root,z,zbig,za,last,order⟩

private theorem chain_color {V U : Finset ℕ} {a p k : ℕ} (src : Source991 V a U)
    (hp : p∈U) (hk : 4≤k) (run : ∀j≤k,cunninghamTerm p j∈U) : p%5=1:=by
  have adm:=(source_fields src).1
  have floor:=(adm p hp).2.1
  have exclusion (d : ℕ) (small : d≤3) : ¬5∣cunninghamTerm p d:=by
    intro dv
    have data:=adm _ (run d (by omega))
    have eq:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) data.2.2.1).mp dv
    have low:=data.2.1
    omega
  have red : p-1 ≡ (p-1)%5 [MOD 5]:=(Nat.mod_mod _ _).symm
  have test (d : ℕ) (hd : d≤3) : (2^d*((p-1)%5)+1)%5≠0:=by
    intro z
    apply exclusion d hd
    apply Nat.dvd_iff_mod_eq_zero.mpr
    exact Eq.trans (show (cunninghamTerm p d)%5=(2^d*((p-1)%5)+1)%5 from
      ((Nat.ModEq.refl (2^d)).mul red).add_right 1) z
  have cases : (p-1)%5=0 ∨ (p-1)%5=1 ∨ (p-1)%5=2 ∨ (p-1)%5=3 ∨ (p-1)%5=4:=by omega
  rcases cases with h|h|h|h|h
  · omega
  · have no:=test 2 (by decide);rw [h] at no;norm_num at no
  · have no:=test 1 (by decide);rw [h] at no;norm_num at no
  · have no:=test 3 (by decide);rw [h] at no;norm_num at no
  · have no:=test 0 (by decide);rw [h] at no;norm_num at no

/-- The ordinary support of each actual source lies below its binary seed. -/
theorem source_prime_ceiling {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U)
    {p : ℕ} (hp : p∈U) : p≤2^a+1:=by
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have adm:=(source_fields src).1
  have up := U.max'_mem ⟨p,hp⟩
  let u:=U.max' ⟨p,hp⟩
  have high:=(adm u up).2.1
  have pu:=(adm u up).2.2.1
  have n2 : u≠2:=by omega
  have seed : u∣2^a+1:=by
    by_contra ns
    have no : ¬u∣2:=fun d=>n2 ((Nat.prime_dvd_prime_iff_eq pu Nat.prime_two).mp d)
    obtain ⟨q,hq,edge⟩:=parent_of_nonseed up no pu bal ns
    have qd:=adm q hq
    have qlow:=qd.2.1
    have higher:=parent_higher pu qd.2.2.1 n2 (by omega) edge
    exact higher.not_ge (le_max' U q hq)
  exact (le_max' U p hp).trans (Nat.le_of_dvd (Nat.succ_pos _) seed)

/-- A ledger-paying vertex, an ordinary fork, or the beginning of a genuine
seed-terminating Cunningham chain of the second kind of at least four steps. -/
def branchingOrCunningham (V U : Finset ℕ) (a p : ℕ) : Prop :=
    ¬(ledger991 V).Coprime (p+1) ∨ 2≤(children U p).card ∨
    (p%5=1 ∧ 4∣p+1 ∧ ∃k≥4,(∀d≤k,cunninghamTerm p d∈U) ∧ cunninghamTerm p k∣2^a+1 ∧
      ∃z,1<z ∧ z∣a/8 ∧ z∣p-1 ∧ orderOf (2:ZMod (cunninghamTerm p k))=16*z)

private theorem no_high_four {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (cap : ∀p∈U,branchingOrCunningham V U a p → p≤H) {p : ℕ} (hp : p∈U)
    (high : H<p) : ¬4∣p+1:=by
  intro deep
  obtain pay|run:=finite_cunningham_exit src ⟨p,hp,high,deep⟩
  · obtain ⟨q,hq,above,paid|fork⟩:=pay
    · exact above.not_ge (cap q hq (Or.inl paid))
    · exact above.not_ge (cap q hq (Or.inr (Or.inl fork)))
  · obtain ⟨r,hr,k,kp,above,four,path,root,index⟩:=run
    exact above.not_ge (cap r hr (Or.inr (Or.inr
      ⟨chain_color src hr kp path,four,k,kp,path,root,index⟩)))

private theorem from_small_root {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (cap : ∀p∈U,branchingOrCunningham V U a p → p≤H) :
    ∀q∈U,∃p∈U,p≤H ∧ ∃k,q=cunninghamTerm p k ∧ ∀j≤k,cunninghamTerm p j∈U:=by
  classical
  have act:=source_fields src
  have adm:=act.1
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have primes (p : ℕ) (hp : p∈U) : p.Prime ∧ p≠2:=
    ⟨(adm p hp).2.2.1,by have low:=(adm p hp).2.1;omega⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih=>
    intro hq
    have qlow:=(adm q hq).2.1
    by_cases small:q≤H
    · refine ⟨q,hq,small,0,(term_zero (show 0<q by omega)).symm,?_⟩
      intro j le
      have eq:j=0:=by omega
      rwa [eq,term_zero (show 0<q by omega)]
    have above : H<q:=by omega
    have nf:=no_high_four src cap hq above
    have free : (ledger991 V).Coprime (q+1):=by
      by_contra no;exact small (cap q hq (Or.inl no))
    have thin : (children U q).card≤1:=by
      by_contra! more;exact small (cap q hq (Or.inr (Or.inl (by omega))))
    have leaves:=odd_children act.2.2.1 act.2.2.2.1 primes bal hq free
    have nc : (children U q).card≠0:=by
      intro nil
      have edge:=(mem_filter.mp (leaves.1 nil)).2
      let e:=Nat.log 2 (q+1)
      change 2^e=q+1 at edge
      by_cases large:2≤e
      · exact nf (edge ▸ (pow_dvd_pow 2 large))
      · have maxPow : (2:ℕ)^e≤2^1:=Nat.pow_le_pow_right (by decide) (by omega)
        omega
    obtain ⟨r,only⟩:=card_eq_one.mp (show (children U q).card=1 by omega)
    have rm : r∈children U q:=only ▸ mem_singleton_self r
    obtain ⟨hr,qr⟩:=mem_filter.mp rm
    have less:=parent_higher (primes _ hr).1 (primes _ hq).1 (primes _ hr).2 (primes _ hq).2 qr
    obtain ⟨t,tp,edge⟩:=leaves.2 r only
    have one : t=1:=by
      by_contra! no
      have d : 2^2∣2^t*r:=(pow_dvd_pow 2 (show 2≤t by omega)).trans (dvd_mul_right _ _)
      exact nf (edge ▸ d)
    rw [one,pow_one] at edge
    obtain ⟨p,hp,hH,k,eq,run⟩:=ih r less hr
    have final : q=cunninghamTerm p (k+1):=by have e:=term_step p k;omega
    refine ⟨p,hp,hH,k+1,final,?_⟩
    intro j smallj
    rcases Nat.eq_or_lt_of_le smallj with same|prior
    · rwa [same,←final]
    · exact run _ (by omega)

private theorem cunningham_length {V U : Finset ℕ} {a p k : ℕ} (src : Source991 V a U)
    (hp : p∈U) (run : ∀j≤k,cunninghamTerm p j∈U) : k<p-1:=by
  have adm:=(source_fields src).1
  have low:=(adm p hp).2.1
  have prime:=(adm p hp).2.2.1
  let : Fact p.Prime:=⟨prime⟩
  have nz : (2:ZMod p)≠0:=by
    intro z
    have dvd:=(ZMod.natCast_eq_zero_iff 2 p).mp z
    exact (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dvd)
  have px : (p:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have fermat:=ZMod.pow_card_sub_one_eq_one nz
  have dv : p∣cunninghamTerm p (p-1):=(ZMod.natCast_eq_zero_iff _ _).mp (by
    simp only [cunninghamTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 1≤p),fermat,one_mul,px];ring)
  by_contra! enough
  have bigger : p<cunninghamTerm p (p-1):=by
    have pow : (2:ℕ)^1≤2^(p-1):=Nat.pow_le_pow_right (by decide) (by omega)
    have scale:=Nat.mul_le_mul_right (p-1) pow
    simp only [cunninghamTerm,pow_one] at *
    omega
  have other:=(adm _ (run _ enough)).2.2.1
  exact bigger.ne ((Nat.prime_dvd_prime_iff_eq prime other).mp dv)

private theorem cunningham_scaled {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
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

/-- If all ledger-paying vertices, forks and indicated Cunningham heads are
bounded by H, both the support and exponent have elementary computable bounds. -/
theorem cunningham_effective {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (cap : ∀p∈U,branchingOrCunningham V U a p → p≤H) :
    let T:=2^H*H+1
    (∀q∈U,q≤T) ∧ a ≤ shift991 V+(T+1)*(T+1):=by
  let T:=2^H*H+1
  have all (q : ℕ) (hq : q∈U) : q≤T:=by
    obtain ⟨p,hp,small,k,eq,run⟩:=from_small_root src cap q hq
    have bound:=cunningham_length src hp run
    rw [eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : k≤H)) (by omega : p-1≤H)) 1
  refine ⟨all,?_⟩
  have members : U⊆range (T+1):=fun q h=>mem_range.mpr (by have upper:=all q h;omega)
  have count : U.card≤T+1:=by simpa only [card_range] using card_le_card members
  have numerator : M U ≤(T+1)^(T+1):=by
    have f : M U≤∏ _q∈U,(T+1):=Finset.prod_le_prod' (fun q h=>Nat.add_le_add_right (all q h) 1)
    rw [prod_const] at f
    exact f.trans (Nat.pow_le_pow_right (by omega) count)
  have bal:=cunningham_scaled src
  have dv : 2^a∣(2^a+1)*(2^(shift991 V)*M U):=by
    rw [←mul_assoc,bal,mul_assoc]
    exact dvd_mul_right _ _
  have co : (2^a).Coprime (2^a+1):=Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have positive : 0<M U:=prod_pos (fun r (_:r∈U)=>Nat.succ_pos r)
  have pa:=Nat.le_of_dvd (Nat.mul_pos (by positivity : 0<(2:ℕ)^(shift991 V)) positive) (co.dvd_of_dvd_mul_left dv)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  calc 2^a ≤ 2^(shift991 V)*M U:=pa
       _ ≤ 2^(shift991 V)*(T+1)^(T+1):=Nat.mul_le_mul_left _ numerator
       _ ≤ 2^(shift991 V)*((2:ℕ)^(T+1))^(T+1):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
       _ = 2^(shift991 V+(T+1)*(T+1)):=by rw [←pow_mul,←pow_add]


/-- A uniform height bound for only these three kinds of vertices is equivalent
to bounding a for the registered fixed 991 companion. -/
theorem cunningham_height_iff (V : Finset ℕ) :
    (∃A:ℕ,∀a U,Source991 V a U → a≤A) ↔
    (∃H:ℕ,∀a U,Source991 V a U → ∀p∈U,branchingOrCunningham V U a p → p≤H):=by
  constructor
  · rintro ⟨A,cap⟩
    exact ⟨2^A+1,fun a U src p hp _=>(source_prime_ceiling src hp).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (cap a U src)) 1)⟩
  · rintro ⟨H,cap⟩
    exact ⟨shift991 V+(2^H*H+2)*(2^H*H+2),fun a U src=>(cunningham_effective src (cap a U src)).2⟩



/-- The exact registered target is equivalent to bounding the three heights at fixed V. -/
theorem registered_cunningham_criterion : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H4 ↔
    ∀ V : Finset ℕ,∃H:ℕ,∀a U,Source991 V a U → ∀p∈U,branchingOrCunningham V U a p → p≤H:=by
  constructor
  · intro original V
    apply (cunningham_height_iff V).mp
    obtain ⟨A,cap⟩:=original V
    refine ⟨A,fun a U src=>?_⟩
    obtain ⟨j0,phase,exp,size,ep,em,je,dis,n607,n991,n1783,h4111,other,primes,row,minimum,special,bin,odd,ledger⟩:=src
    exact cap a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row minimum special bin odd ledger
  · intro bounded V
    obtain ⟨A,cap⟩:=(cunningham_height_iff V).mpr (bounded V)
    refine ⟨A,?_⟩
    intro a U
    dsimp only
    intro j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row minimum special bin odd ledger
    exact cap a U ⟨j0,phase,exp,size,ep,em,je,dis,n607,n991,n1783,h4111,other,primes,row,minimum,special,bin,odd,ledger⟩

/-- The ordinary dyadic single-child rule fails, or the successor is a multiple of four. -/
def structuralVertex (V U : Finset ℕ) (p : ℕ) : Prop :=
  ¬(ledger991 V).Coprime (p+1) ∨ 2≤(children U p).card ∨ 4∣p+1

/-- A structural vertex followed by an unbroken sequence of ordinary unit
edges, each nonstructural, all the way to an actual binary seed prime. -/
def seedHead (V U : Finset ℕ) (a p : ℕ) : Prop :=
  structuralVertex V U p ∧ ∃k,(∀d≤k,cunninghamTerm p d∈U) ∧
    cunninghamTerm p k∣2^a+1 ∧ (∀d,0<d → d≤k → ¬structuralVertex V U (cunninghamTerm p d)) ∧
    (∃z,1<z ∧ z∣a/8 ∧ z∣p-1 ∧ orderOf (2:ZMod (cunninghamTerm p k))=16*z) ∧
    (4∣p+1 → 4≤k ∧ p%5=1)

private theorem actual_top {V U : Finset ℕ} {a p : ℕ} (src : Source991 V a U)
    (hp : p∈U) (unusual : structuralVertex V U p)
    (cleaner : ∀q∈U,p<q → ¬structuralVertex V U q) : seedHead V U a p:=by
  classical
  have act:=source_fields src
  have adm:=act.1
  have gp:=act.2.2.1
  have cop:=act.2.2.2.1
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have primes (n : ℕ) (hn : n∈U) : n.Prime ∧ n≠2:=
    ⟨(adm n hn).2.2.1,by have low:=(adm n hn).2.1;omega⟩
  have floor:=(adm p hp).2.1

  have up {x : ℕ} (hx : x∈U) (le : p≤x) (ns : ¬x∣2^a+1) : ∃q∈U,q+1=2*x:=by
    have pr:=primes x hx
    have nd : ¬x∣2:=fun d=>pr.2 ((Nat.prime_dvd_prime_iff_eq pr.1 Nat.prime_two).mp d)
    obtain ⟨q,hq,dv⟩:=parent_of_nonseed hx nd pr.1 bal ns
    have pq:=primes q hq
    have inc:=parent_higher pr.1 pq.1 pr.2 pq.2 dv
    have above:=lt_of_le_of_lt le inc
    have uncl:=cleaner q hq above
    have clean : (ledger991 V).Coprime (q+1):=by
      by_contra no;exact uncl (Or.inl no)
    have only : (children U q).card≤1:=by
      by_contra! more;exact uncl (Or.inr (Or.inl (by omega)))
    have xc : x∈children U q:=mem_filter.mpr ⟨hx,dv⟩
    obtain ⟨c,eq⟩:=card_eq_one.mp (show (children U q).card=1 by have nz:=card_pos.mpr ⟨x,xc⟩;omega)
    have same : x=c:=by rw [eq] at xc;exact mem_singleton.mp xc
    obtain ⟨t,pos,edge⟩:=(odd_children gp cop primes bal hq clean).2 x (same ▸ eq)
    have one : t=1:=by
      by_contra! neq
      have prod : 2^2∣2^t*x:=(pow_dvd_pow 2 (show 2≤t by omega)).trans (dvd_mul_right _ _)
      exact uncl (Or.inr (Or.inr (edge ▸ prod)))
    exact ⟨q,hq,by simpa only [one,pow_one] using edge⟩
  let K:=(range (U.sup id+1)).filter (fun k=>∀d≤k,cunninghamTerm p d∈U)
  have has0 : 0∈K:=mem_filter.mpr ⟨mem_range.mpr (by omega),fun d le=>by
    have eq : d=0:=by omega
    rwa [eq,term_zero (show 0<p by omega)]⟩
  let k:=K.max' ⟨0,has0⟩
  have run:=(mem_filter.mp (show k∈K from K.max'_mem _)).2
  have top:=run k le_rfl
  have basep : 2≤p:=by omega
  have root : cunninghamTerm p k∣2^a+1:=by
    by_contra ns
    obtain ⟨q,hq,edge⟩:=up top (term_large basep _).1 ns
    have eq : q=cunninghamTerm p (k+1):=by have e:=term_step p k;omega
    have within : k+1<U.sup id+1:=by
      have qle : q≤U.sup id:=le_sup (f:=id) hq
      have above:=(term_large basep (k+1)).2
      omega
    have extend : k+1∈K:=mem_filter.mpr ⟨mem_range.mpr within,fun d wd=>by
      rcases Nat.eq_or_lt_of_le wd with edge'|lower
      · rwa [edge',←eq]
      · exact run _ (by omega)⟩
    have impossible : k+1≤k:=le_max' K _ extend
    omega
  have amod : a%16=8:=src.2.1
  obtain ⟨z,za,order,div,unique⟩:=order_witness amod (primes _ top).1 root
  have zbig : 1<z:=by
    have zne : z≠0:=by
      rintro rfl
      have zero:=zero_dvd_iff.mp za
      omega
    have one : z≠1:=fun h=>by have l:=(adm _ top).2.1;have e:=unique h;omega
    omega
  have shape : cunninghamTerm p k-1=2^k*(p-1):=by simp [cunninghamTerm]
  have d32 : 32∣2^k*(p-1):=shape ▸ (dvd_mul_right 32 z).trans div
  have zm : Odd (a/8):=Nat.odd_iff.mpr (by omega)
  have zo : Odd z:=Odd.of_dvd_nat zm za
  have zd : z∣2^k*(p-1):=shape ▸ (dvd_mul_left z 32).trans div
  have last : z∣p-1:=(zo.coprime_two_right.pow_right k).dvd_of_dvd_mul_left zd
  have all_clean (d : ℕ) (pos : 0<d) (bound : d≤k) : ¬structuralVertex V U (cunninghamTerm p d):=by
    apply cleaner _ (run _ bound)
    have power : (2:ℕ)^1≤2^d:=Nat.pow_le_pow_right (by decide) pos
    have scaled:=Nat.mul_le_mul_right (p-1) power
    simp only [cunninghamTerm,pow_one] at *
    omega
  refine ⟨unusual,k,run,root,all_clean,⟨z,zbig,za,last,order⟩,fun four=>?_⟩
  have deep : 4≤k:=by
    by_contra! bad
    interval_cases k <;> norm_num at d32 <;> omega
  exact ⟨deep,chain_color src hp deep run⟩

/-- Every high structural vertex has a structural vertex at least as large
that is connected to a genuine seed by a purely linear regular terminal segment. -/
theorem seed_head_above {V U : Finset ℕ} {a r : ℕ} (src : Source991 V a U)
    (hr : r∈U) (exceptional : structuralVertex V U r) :
    ∃p∈U,r≤p ∧ seedHead V U a p:=by
  classical
  let S:=U.filter (structuralVertex V U)
  have got : r∈S:=mem_filter.mpr ⟨hr,exceptional⟩
  let p:=S.max' ⟨r,got⟩
  have node:=mem_filter.mp (show p∈S from S.max'_mem _)
  refine ⟨p,node.1,le_max' S r got,actual_top src node.1 node.2 ?_⟩
  intro q hq order nonregular
  exact order.not_ge (le_max' S q (mem_filter.mpr ⟨hq,nonregular⟩))

/-- The elementary exponent and support bounds already follow from a height
bound solely on these distinguished seed-connected vertices. -/
theorem seed_heads_effective {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (cap : ∀p∈U,seedHead V U a p → p≤H) :
    let T:=2^H*H+1
    (∀q∈U,q≤T) ∧ a ≤ shift991 V+(T+1)*(T+1):=by
  apply cunningham_effective src
  intro q hq data
  have mark : structuralVertex V U q:=by
    rcases data with d|d|d
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
    · exact Or.inr (Or.inr d.2.1)
  obtain ⟨p,hp,le,attached⟩:=seed_head_above src hq mark
  exact le.trans (cap p hp attached)

/-- A prime endpoint cannot represent two distinct seed-connected heads. -/
theorem same_root_head {V U : Finset ℕ} {p r k t : ℕ} (p0 : 0<p) (r0 : 0<r)
    (pm : structuralVertex V U p) (rm : structuralVertex V U r)
    (path : ∀j,0<j → j≤k → ¬structuralVertex V U (cunninghamTerm p j))
    (trail : ∀j,0<j → j≤t → ¬structuralVertex V U (cunninghamTerm r j))
    (same : cunninghamTerm p k=cunninghamTerm r t) : p=r ∧ k=t:=by
  have side {x y h n : ℕ} (xp : 0<x) (yp : 0<y) (hm : structuralVertex V U x)
      (clean : ∀j,0<j → j≤n → ¬structuralVertex V U (cunninghamTerm y j))
      (len : h≤n) (eq : cunninghamTerm x h=cunninghamTerm y n) : x=y ∧ h=n:=by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le len
    have rem : 2^h*(x-1)=2^(h+s)*(y-1):=Nat.add_right_cancel eq
    rw [pow_add,Nat.mul_assoc] at rem
    have cancel:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^h) rem
    have node : x=cunninghamTerm y s:=by simp only [cunninghamTerm];omega
    have none : s=0:=by
      by_contra! pos
      exact clean s (by omega) (by omega) (node ▸ hm)
    rw [none,term_zero yp] at node
    exact ⟨node,by omega⟩
  rcases le_total k t with yes|yes
  · exact side p0 r0 pm trail yes same
  · have other:=side r0 p0 rm path yes same.symm
    exact ⟨other.1.symm,other.2.symm⟩

noncomputable def seedHeads (V U : Finset ℕ) (a : ℕ) : Finset ℕ:=by
  classical
  exact U.filter (seedHead V U a)

/-- Different heads inject into different ordinary primes dividing the binary seed. -/
theorem seed_heads_card {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    (seedHeads V U a).card ≤ (U.filter (fun q=>q∣2^a+1)).card:=by
  classical
  let B:=seedHeads V U a
  have extracts (p : ℕ) (hp : p∈B) : ∃k,(∀d≤k,cunninghamTerm p d∈U) ∧
      cunninghamTerm p k∣2^a+1 ∧ (∀d,0<d → d≤k → ¬structuralVertex V U (cunninghamTerm p d)):=by
    obtain ⟨_,k,path,root,clean,_,_⟩:=(show seedHead V U a p from (mem_filter.mp hp).2)
    exact ⟨k,path,root,clean⟩
  let endIx (p : ℕ):=if hp:p∈B then (extracts p hp).choose else 0
  have spec (p : ℕ) (hp : p∈B): (∀d≤endIx p,cunninghamTerm p d∈U) ∧
      cunninghamTerm p (endIx p)∣2^a+1 ∧ (∀d,0<d → d≤endIx p → ¬structuralVertex V U (cunninghamTerm p d)):=by
    simpa only [endIx,dif_pos hp] using (extracts p hp).choose_spec
  apply card_le_card_of_injOn (fun p=>cunninghamTerm p (endIx p))
  · intro p hp
    exact mem_filter.mpr ⟨(spec p hp).1 _ le_rfl,(spec p hp).2.1⟩
  · intro p hp r hr eq
    have pp:=mem_filter.mp (show p∈B from hp)
    have rr:=mem_filter.mp (show r∈B from hr)
    have adm:=(source_fields src).1
    have p0:=(adm p pp.1).2.2.1.pos
    have r0:=(adm r rr.1).2.2.1.pos
    exact (same_root_head p0 r0 pp.2.1 rr.2.1 (spec p hp).2.2 (spec r hr).2.2 eq).1

/-- The registered target itself is equivalent to a height bound only on the
seed-connected heads. All targets and all witness primes are the actual ones. -/
theorem registered_seed_heads : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H4 ↔
    ∀V : Finset ℕ,∃H:ℕ,∀a U,Source991 V a U → ∀p∈U,seedHead V U a p → p≤H:=by
  constructor
  · intro original V
    obtain ⟨A,cap⟩:=original V
    refine ⟨2^A+1,fun a U src p hp _=>?_⟩
    have pBound:=source_prime_ceiling src hp
    obtain ⟨j0,phase,exp,size,ep,em,je,dis,n607,n991,n1783,h4111,other,primes,row,minimum,special,bin,odd,ledger⟩:=src
    have upper:=cap a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row minimum special bin odd ledger
    exact pBound.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) upper) 1)
  · intro bounded V
    obtain ⟨H,cap⟩:=bounded V
    refine ⟨shift991 V+(2^H*H+2)*(2^H*H+2),?_⟩
    intro a U
    dsimp only
    intro j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row minimum special bin odd ledger
    have src : Source991 V a U:=⟨j0,phase,exp,size,ep,em,je,dis,n607,n991,n1783,h4111,other,primes,row,minimum,special,bin,odd,ledger⟩
    exact (seed_heads_effective src (cap a U src)).2

/-- Descend along the unique unit edge until a structural vertex is reached. -/
private theorem trace_down {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    ∀q∈U,∃p∈U,∃k,structuralVertex V U p ∧ q=cunninghamTerm p k ∧
      (∀d≤k,cunninghamTerm p d∈U) ∧ (∀d,0<d → d≤k → ¬structuralVertex V U (cunninghamTerm p d)):=by
  classical
  have act:=source_fields src
  have adm:=act.1
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have primes (p : ℕ) (hp : p∈U) : p.Prime ∧ p≠2:=
    ⟨(adm p hp).2.2.1,by have low:=(adm p hp).2.1;omega⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih=>
    intro hq
    have qlow:=(adm q hq).2.1
    by_cases mark:structuralVertex V U q
    · refine ⟨q,hq,0,mark,(term_zero (show 0<q by omega)).symm,?_,?_⟩
      · intro j le
        have eq : j=0:=by omega
        rwa [eq,term_zero (show 0<q by omega)]
      · intro j pos le;omega
    have nf : ¬4∣q+1:=fun four=>mark (Or.inr (Or.inr four))
    have free : (ledger991 V).Coprime (q+1):=by
      by_contra no;exact mark (Or.inl no)
    have thin : (children U q).card≤1:=by
      by_contra! more;exact mark (Or.inr (Or.inl (by omega)))
    have leaves:=odd_children act.2.2.1 act.2.2.2.1 primes bal hq free
    have nc : (children U q).card≠0:=by
      intro nil
      have edge:=(mem_filter.mp (leaves.1 nil)).2
      let e:=Nat.log 2 (q+1)
      change 2^e=q+1 at edge
      by_cases large:2≤e
      · exact nf (edge ▸ (pow_dvd_pow 2 large))
      · have maxPow : (2:ℕ)^e≤2^1:=Nat.pow_le_pow_right (by decide) (by omega)
        omega
    obtain ⟨r,only⟩:=card_eq_one.mp (show (children U q).card=1 by omega)
    have rm : r∈children U q:=only ▸ mem_singleton_self r
    obtain ⟨hr,qr⟩:=mem_filter.mp rm
    have less:=parent_higher (primes _ hr).1 (primes _ hq).1 (primes _ hr).2 (primes _ hq).2 qr
    obtain ⟨t,tp,edge⟩:=leaves.2 r only
    have one : t=1:=by
      by_contra! no
      have d : 2^2∣2^t*r:=(pow_dvd_pow 2 (show 2≤t by omega)).trans (dvd_mul_right _ _)
      exact nf (edge ▸ d)
    rw [one,pow_one] at edge
    obtain ⟨p,hp,k,pm,eq,run,clean⟩:=ih r less hr
    have final : q=cunninghamTerm p (k+1):=by have e:=term_step p k;omega
    refine ⟨p,hp,k+1,pm,final,?_,?_⟩
    · intro j le
      rcases Nat.eq_or_lt_of_le le with e|l
      · rwa [e,←final]
      · exact run _ (by omega)
    · intro j pos le
      rcases Nat.eq_or_lt_of_le le with e|l
      · rwa [e,←final]
      · exact clean j pos (by omega)

private theorem head_for_terminal {V U : Finset ℕ} {a q : ℕ} (src : Source991 V a U)
    (hq : q∈U) (qd : q∣2^a+1) : ∃p∈seedHeads V U a,∃k,q=cunninghamTerm p k ∧
      ∀d≤k,cunninghamTerm p d∈U:=by
  classical
  obtain ⟨p,hp,k,pm,eq,run,clean⟩:=trace_down src q hq
  have root : cunninghamTerm p k∣2^a+1:=eq ▸ qd
  have top:=run k le_rfl
  have adm:=(source_fields src).1
  have primes (s : ℕ) (hs : s∈U) : s.Prime ∧ s≠2:=
    ⟨(adm s hs).2.2.1,by have low:=(adm s hs).2.1;omega⟩
  have floor:=(adm p hp).2.1
  have amod : a%16=8:=src.2.1
  obtain ⟨z,za,order,div,unique⟩:=order_witness amod (primes _ top).1 root
  have zbig : 1<z:=by
    have zne : z≠0:=by
      rintro rfl
      have zero:=zero_dvd_iff.mp za
      omega
    have one : z≠1:=fun h=>by have l:=(adm _ top).2.1;have e:=unique h;omega
    omega
  have shape : cunninghamTerm p k-1=2^k*(p-1):=by simp [cunninghamTerm]
  have d32 : 32∣2^k*(p-1):=shape ▸ (dvd_mul_right 32 z).trans div
  have zm : Odd (a/8):=Nat.odd_iff.mpr (by omega)
  have zo : Odd z:=Odd.of_dvd_nat zm za
  have zd : z∣2^k*(p-1):=shape ▸ (dvd_mul_left z 32).trans div
  have last : z∣p-1:=(zo.coprime_two_right.pow_right k).dvd_of_dvd_mul_left zd
  refine ⟨p,mem_filter.mpr ⟨hp,pm,k,run,root,clean,⟨z,zbig,za,last,order⟩,fun four=>?_⟩,k,eq,run⟩
  have deep : 4≤k:=by
    by_contra! bad
    interval_cases k <;> norm_num at d32 <;> omega
  exact ⟨deep,chain_color src hp deep run⟩

/-- An ordinary seed divisor has exhausted its unique incoming multiplicity. -/
private theorem seed_has_no_parent {V U : Finset ℕ} {a q : ℕ} (src : Source991 V a U)
    (hq : q∈U) (root : q∣2^a+1) : ∀p∈U,¬q∣p+1:=by
  have act:=source_fields src
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have pr:=(act.1 q hq).2.2.1
  have low:=(act.1 q hq).2.1
  have ng:=pr.coprime_iff_not_dvd.mp (act.2.2.2.1 q hq).symm
  have val : ((2^a+1)*2^b).factorization q+(∑r∈U,(r+1).factorization q)=1:=by
    simpa only [if_pos hq] using (forest_valuation (D:=(2^a+1)*2^b) (i:=i) act.2.2.1 (fun p hp=>(act.1 p hp).2.2.1) bal pr (by omega) ng)
  have used : 0<((2^a+1)*2^b).factorization q:=pr.factorization_pos_of_dvd (by positivity) (root.mul_right _)
  intro p hp div
  have add:=pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
  have le:=single_le_sum (s:=U) (f:=fun r:ℕ=>(r+1).factorization q) (fun _ _=>Nat.zero_le _) hp
  have both : 2≤((2^a+1)*2^b).factorization q+(∑r∈U,(r+1).factorization q):=Nat.add_le_add used (add.trans_le le)
  omega

private theorem terminal_indices_equal {V U : Finset ℕ} {a p k t : ℕ} (src : Source991 V a U)
    (left : ∀j≤k,cunninghamTerm p j∈U) (right : ∀j≤t,cunninghamTerm p j∈U)
    (ld : cunninghamTerm p k∣2^a+1) (rd : cunninghamTerm p t∣2^a+1) : k=t:=by
  have side {b c : ℕ} (smaller : b<c) (run : ∀j≤c,cunninghamTerm p j∈U)
      (dv : cunninghamTerm p b∣2^a+1) : False:=by
    have eq:=term_step p b
    have edge : cunninghamTerm p b∣cunninghamTerm p (b+1)+1:=eq ▸ dvd_mul_left _ _
    exact seed_has_no_parent src (run b smaller.le) dv _ (run (b+1) (by omega)) edge
  rcases lt_trichotomy k t with less|same|more
  · exact (side less right ld).elim
  · exact same
  · exact (side more left rd).elim

/-- Each ordinary seed divisor belongs to a different head. -/
theorem seed_heads_card_eq {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    (seedHeads V U a).card = (U.filter (fun q=>q∣2^a+1)).card:=by
  classical
  refine Nat.le_antisymm (seed_heads_card src) ?_
  let B := U.filter (fun q=>q∣2^a+1)
  have lift (q : ℕ) (hq : q∈B):=head_for_terminal src (mem_filter.mp hq).1 (mem_filter.mp hq).2
  let head (q : ℕ):=if hq:q∈B then (lift q hq).choose else 0
  have selected (q : ℕ) (hq : q∈B) : head q∈seedHeads V U a ∧
      ∃k,q=cunninghamTerm (head q) k ∧ ∀d≤k,cunninghamTerm (head q) d∈U:=by
    simpa only [head,dif_pos hq] using (lift q hq).choose_spec
  apply card_le_card_of_injOn head
  · intro q hq;exact (selected q hq).1
  · intro q hq r hr same
    obtain ⟨k,lq,left⟩:=(selected q hq).2
    obtain ⟨t,rr,right⟩:=(selected r hr).2
    rw [←same] at rr right
    have divq : cunninghamTerm (head q) k∣2^a+1:=lq ▸ (mem_filter.mp hq).2
    have divr : cunninghamTerm (head q) t∣2^a+1:=rr ▸ (mem_filter.mp hr).2
    have eq:=terminal_indices_equal src left right divq divr
    rw [lq,rr,eq]

set_option maxRecDepth 12000

/-- The only prime of the binary seed outside the ordinary finite source is 257. -/
theorem ordinary_seed {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    U.filter (fun q=>q∣2^a+1)=(2^a+1).primeFactors.erase 257:=by
  classical
  have adm:=(source_fields src).1
  have amod : a%16=8:=src.2.1
  obtain ⟨_,b,i,bal⟩:=recovered_binary src
  have fact : 2^a+1≠0:=by positivity
  ext q
  constructor
  · intro item
    obtain ⟨hq,root⟩:=mem_filter.mp item
    have low:=(adm q hq).2.1
    exact mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨(adm q hq).2.2.1,root,fact⟩⟩
  · intro item
    obtain ⟨n257,mem⟩:=mem_erase.mp item
    obtain ⟨qp,div,_⟩:=Nat.mem_primeFactors.mp mem
    refine mem_filter.mpr ⟨?_,div⟩
    obtain ⟨z,_,_,res,_⟩:=order_witness amod qp div
    have thirty : 32∣q-1:=(dvd_mul_right 32 z).trans res
    have qpos:=qp.pos
    have nd : q≠2:=by omega
    have n19 : q≠19:=by omega
    have n991 : q≠991:=by omega
    have n1783 : q≠1783:=by omega
    have noFix : ¬q∣33572107:=by
      intro paid
      have thirds : q∣19*991*1783:=paid
      rcases qp.dvd_mul.mp thirds with first|last
      · rcases qp.dvd_mul.mp first with small|mid
        · exact n19 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 19)).mp small)
        · exact n991 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 991)).mp mid)
      · exact n1783 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 1783)).mp last)
    have den : q∣2^i*ledger991 V*P U:=bal ▸ (div.mul_right (2^b)).mul_right (M U)
    obtain co|pr:=qp.dvd_mul.mp den
    · obtain pow|fixed:=qp.dvd_mul.mp co
      · exact (nd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow pow))).elim
      · let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
        let L:=5*s 19+10*s 991+11*s 1783
        let j:=Nat.log 257 (2^(s 2+L+1))
        let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
        change q∣257^j*w.2 at fixed
        obtain pp|row:=qp.dvd_mul.mp fixed
        · exact (n257 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp (qp.dvd_of_dvd_pow pp))).elim
        · have items : ∀w∈records,w.2∣33572107:=by decide +kernel
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wr,_,_,_,_,_⟩:=src
          exact (noFix (row.trans (items w wr))).elim
    · obtain ⟨r,hr,dv⟩:=(Prime.dvd_finsetProd_iff qp.prime _).mp pr
      exact ((Nat.prime_dvd_prime_iff_eq qp (adm r hr).2.2.1).mp dv).symm ▸ hr

/-- The number of distinct seed-connected structural heads is exactly the
number of distinct binary seed primes other than 257. -/
theorem seed_heads_exact_count {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    (seedHeads V U a).card+1=(2^a+1).primeFactors.card:=by
  rw [seed_heads_card_eq src,ordinary_seed src]
  apply card_erase_add_one
  have phase : a%16=8:=src.2.1
  have mOdd : Odd (a/8):=Nat.odd_iff.mpr (by omega)
  have div : 257∣(256:ℕ)^(a/8)+1:=by simpa only [one_pow] using mOdd.nat_add_dvd_pow_add_pow 256 1
  have same : 2^a=(256:ℕ)^(a/8):=by
    calc 2^a=2^(8*(a/8)):=congrArg (fun k:ℕ=>2^k) (by omega)
         _ = _ :=by rw [pow_mul];rfl
  exact Nat.mem_primeFactors.mpr ⟨by decide,same ▸ div,by positivity⟩

open Raw (F indicator)

private theorem seed_257_val {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    (2^a+1).factorization 257=1:=by
  obtain ⟨big,_,da,_,_,_,je,_,_,_,_,_,_,pr,wr,_,_,one,two,charge⟩:=src
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have pu (r : ℕ) (mr : r∈U) : 607≤r ∧ r.Prime:=
    ⟨(pr _ (mem_union_left _ mr)).1,(pr _ (mem_union_left _ mr)).2.1⟩
  obtain ⟨raw,_⟩:=recover (by omega) da je rfl
    (fun r hr=>(pu r hr).2.pos) (fun r hr=>(pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have cc (S : Finset ℕ) :
      (∑p∈S,(p+1).factorization 257)=indicator 4111 (F∩S)+∑p∈S\F,(p+1).factorization 257:=by
    have tab : ∀B∈F.powerset,(∑p∈B,(p+1).factorization 257)=indicator 4111 B:=by decide +kernel
    calc _=∑p∈(S\F)∪(S∩F),(p+1).factorization 257:=by rw [sdiff_union_inter]
         _=_:=by rw [sum_union (disjoint_sdiff_inter _ _),inter_comm S F,tab _ (mem_powerset.mpr inter_subset_left),Nat.add_comm]
  have paid:=charge
  conv at paid =>
    rhs
    change 1+indicator 4111 (F∩U)+∑p∈U\F,(p+1).factorization 257
    rw [Nat.add_assoc,←cc U]
  change j=1+∑p∈U,(p+1).factorization 257 at paid
  have tab : ∀w∈records,0<w.2 ∧ w.2.factorization 257=0:=by decide +kernel
  obtain ⟨wp,off⟩:=tab w wr
  have qp : Nat.Prime 257:=by decide
  have pos (p : ℕ) (m : p∈U):=(pu p m).2.ne_zero
  have plus (p : ℕ) (_ : p∈U) : p+1≠0:=Nat.succ_ne_zero _
  have zero (r : ℕ) (mr : r∈U) : r.factorization 257=0:=Nat.factorization_eq_zero_of_not_dvd fun h=>by
    have same:=(Nat.prime_dvd_prime_iff_eq qp (pu r mr).2).mp h
    have low:=(pu r mr).1
    omega
  have twos (n : ℕ) : (2^n).factorization 257=0:=
    Nat.factorization_eq_zero_of_not_dvd fun h=>(by decide : ¬257∣2) (qp.dvd_of_dvd_pow h)
  have eq:=congrArg (fun z:ℕ=>z.factorization 257) raw.1
  change (((2^a+1)*2^w.1)*(∏p∈U,(p+1))).factorization 257=
     (((2^(a-(257^j:ℕ).log2)*257^j)*w.2)*(∏p∈U,p)).factorization 257 at eq
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply plus,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) wp.ne') (prod_ne_zero_iff.mpr pos),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) wp.ne',Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pos,
    sum_eq_zero zero,twos,twos,Nat.factorization_pow_self qp,off] at eq
  omega

private theorem ordinary_seed_val {V U : Finset ℕ} {a q : ℕ} (src : Source991 V a U)
    (hq : q∈U) (div : q∣2^a+1) : (2^a+1).factorization q=1:=by
  have act:=source_fields src
  obtain ⟨b,i,bal⟩:=act.2.2.2.2
  have pr:=(act.1 q hq).2.2.1
  have low:=(act.1 q hq).2.1
  have ng:=pr.coprime_iff_not_dvd.mp (act.2.2.2.1 q hq).symm
  have val:=forest_valuation (D:=(2^a+1)*2^b) (i:=i) act.2.2.1 (fun p hp=>(act.1 p hp).2.2.1) bal pr (by omega) ng
  rw [if_pos hq,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply] at val
  have used:=pr.factorization_pos_of_dvd (by positivity : 2^a+1≠0) div
  omega

/-- The two source valuations give the exact squarefree factorization of the binary seed. -/
theorem seed_product {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    2^a+1=257*∏q∈U.filter (fun q=>q∣2^a+1),q:=by
  classical
  have nz : 2^a+1≠0:=by positivity
  have val:=seed_257_val src
  have mem : 257∈(2^a+1).primeFactors:=by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,val]
    decide
  calc 2^a+1=∏q∈(2^a+1).primeFactors,q^(2^a+1).factorization q:=Nat.prod_primeFactors_pow_factorization nz
       _=257^(2^a+1).factorization 257*∏q∈(2^a+1).primeFactors.erase 257,q^(2^a+1).factorization q:=
         (mul_prod_erase _ _ mem).symm
       _=_:=by
         rw [val,pow_one,←ordinary_seed src]
         congr 1
         apply prod_congr rfl
         intro q hq
         rw [ordinary_seed_val src (mem_filter.mp hq).1 (mem_filter.mp hq).2,pow_one]

/-- A run of second-kind Cunningham primes cannot reach the first return of
2 modulo its initial prime. -/
private theorem exact_length {V U : Finset ℕ} {a p k : ℕ} (src : Source991 V a U)
    (hp : p∈U) (run : ∀j≤k,cunninghamTerm p j∈U) :
    k<orderOf (2:ZMod p) ∧ orderOf (2:ZMod p)≤p-1:=by
  have adm:=(source_fields src).1
  have low:=(adm p hp).2.1
  have prime:=(adm p hp).2.2.1
  let : Fact p.Prime:=⟨prime⟩
  have nz : (2:ZMod p)≠0:=by
    intro z
    have dvd:=(ZMod.natCast_eq_zero_iff 2 p).mp z
    exact (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dvd)
  have px : (p:ZMod p)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have od:=orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have pp : 0<p-1:=by omega
  have pos:=Nat.pos_of_dvd_of_pos od pp
  refine ⟨?_,Nat.le_of_dvd pp od⟩
  by_contra! enough
  let t:=orderOf (2:ZMod p)
  have dv : p∣cunninghamTerm p t:=(ZMod.natCast_eq_zero_iff _ _).mp (by
    simp only [cunninghamTerm,t,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 1≤p),pow_orderOf_eq_one,one_mul,px];ring)
  have big : p<cunninghamTerm p t:=by
    have pow : (2:ℕ)^1≤2^t:=Nat.pow_le_pow_right (by decide) pos
    have scaled:=Nat.mul_le_mul_right (p-1) pow
    simp only [cunninghamTerm,pow_one] at *
    omega
  exact big.ne ((Nat.prime_dvd_prime_iff_eq prime (adm _ (run _ enough)).2.2.1).mp dv)

private theorem roots_map {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    let B:=U.filter (fun q=>q∣2^a+1)
    ∃head:ℕ→ℕ,Set.InjOn head B ∧ ∀q∈B,head q∈seedHeads V U a ∧
      ∃k,q=cunninghamTerm (head q) k ∧ ∀d≤k,cunninghamTerm (head q) d∈U:=by
  classical
  let B:=U.filter (fun q=>q∣2^a+1)
  have lift (q : ℕ) (hq : q∈B):=head_for_terminal src (mem_filter.mp hq).1 (mem_filter.mp hq).2
  let head (q : ℕ):=if hq:q∈B then (lift q hq).choose else 0
  have selected (q : ℕ) (hq : q∈B) : head q∈seedHeads V U a ∧
      ∃k,q=cunninghamTerm (head q) k ∧ ∀d≤k,cunninghamTerm (head q) d∈U:=by
    simpa only [head,dif_pos hq] using (lift q hq).choose_spec
  refine ⟨head,?_,selected⟩
  intro q hq r hr same
  obtain ⟨k,lq,left⟩:=(selected q hq).2
  obtain ⟨t,rr,right⟩:=(selected r hr).2
  rw [←same] at rr right
  have divq : cunninghamTerm (head q) k∣2^a+1:=lq ▸ (mem_filter.mp hq).2
  have divr : cunninghamTerm (head q) t∣2^a+1:=rr ▸ (mem_filter.mp hr).2
  rw [lq,rr,terminal_indices_equal src left right divq divr]

/-- The exponent is bounded by a sum over the distinct physical seed heads. The
weight of p uses the first return of 2 modulo p and its binary ceiling logarithm. -/
theorem seed_head_weight {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    a≤8+∑p∈seedHeads V U a,(orderOf (2:ZMod p)-1+Nat.clog 2 p):=by
  classical
  let B:=U.filter (fun q=>q∣2^a+1)
  let cost (p:ℕ):=orderOf (2:ZMod p)-1+Nat.clog 2 p
  obtain ⟨head,inj,pair⟩:=roots_map src
  have im : B.image head=seedHeads V U a:=by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hr
      exact (pair q hq).1
    · rw [card_image_of_injOn inj,seed_heads_card_eq src]
  have bound (q : ℕ) (hq : q∈B) : q≤2^cost (head q):=by
    let p:=head q
    have hp : p∈U:=(mem_filter.mp (pair q hq).1).1
    have pos : 0<p:=((source_fields src).1 p hp).2.2.1.pos
    obtain ⟨k,eq,run⟩:=(pair q hq).2
    have distance:= (exact_length src hp run).1
    change k<orderOf (2:ZMod p) at distance
    have pow : (2:ℕ)^k≤2^(orderOf (2:ZMod p)-1):=Nat.pow_le_pow_right (by decide) (by omega)
    have pp : p≤2^(Nat.clog 2 p):=Nat.le_pow_clog (by decide) p
    calc q=2^k*(p-1)+1:=eq
         _≤2^k*(p-1)+2^k:=Nat.add_le_add_left (Nat.one_le_pow k 2 (by decide)) _
         _=2^k*p:=by rw [←Nat.mul_succ,show (p-1).succ=p by omega]
         _≤2^(orderOf (2:ZMod p)-1)*2^(Nat.clog 2 p):=Nat.mul_le_mul pow pp
         _=_:=(pow_add _ _ _).symm
  have mass : (∏q∈B,q)≤2^(∑p∈seedHeads V U a,cost p):=by
    calc _≤∏q∈B,2^cost (head q):=prod_le_prod' bound
         _=∏p∈B.image head,2^cost p:=(prod_image (s:=B) (f:=fun p:ℕ=>(2:ℕ)^cost p) inj).symm
         _=_:=by rw [im,prod_pow_eq_pow_sum]
  have le : (2:ℕ)^a < 2^(9+∑p∈seedHeads V U a,cost p):=by
    calc (2:ℕ)^a<2^a+1:=by omega
         _=257*∏q∈B,q:=seed_product src
         _≤2^9*2^(∑p∈seedHeads V U a,cost p):=Nat.mul_le_mul (by decide) mass
         _=_:=(pow_add _ _ _).symm
  have small:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp le
  change a≤8+∑p∈seedHeads V U a,cost p
  omega

/-- A bound H solely for the heights of the physical seed heads gives a
polynomial bound for a which is independent of both the source and its ledger. -/
theorem seed_head_polynomial {V U : Finset ℕ} {a H : ℕ} (src : Source991 V a U)
    (cap : ∀p∈U,seedHead V U a p→p≤H) :
    a≤8+(H-2+Nat.clog 2 H)*((Icc 607 H).filter Nat.Prime).card:=by
  classical
  let S:=seedHeads V U a
  let C:=H-2+Nat.clog 2 H
  have bounds (p : ℕ) (hp : p∈S) : 607≤p ∧ p≤H ∧ p.Prime:=by
    obtain ⟨ins,marked⟩:=mem_filter.mp hp
    have adm:=(source_fields src).1 p ins
    exact ⟨adm.2.1,cap p ins marked,adm.2.2.1⟩
  have num : S.card≤((Icc 607 H).filter Nat.Prime).card:=by
    apply card_le_card
    intro p hp
    obtain ⟨low,hi,pr⟩:=bounds p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨low,hi⟩,pr⟩
  have point (p : ℕ) (hp : p∈S) : orderOf (2:ZMod p)-1+Nat.clog 2 p≤C:=by
    obtain ⟨low,hi,pr⟩:=bounds p hp
    let : Fact p.Prime:=⟨pr⟩
    have nz : (2:ZMod p)≠0:=by
      intro zz
      have dv:=(ZMod.natCast_eq_zero_iff 2 p).mp zz
      exact (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dv)
    have small:=Nat.le_of_dvd (show 0<p-1 by omega) (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz))
    have rounded:=Nat.clog_mono_right 2 hi
    dsimp only [C]
    omega
  have sum : (∑p∈S,(orderOf (2:ZMod p)-1+Nat.clog 2 p))≤C*S.card:=by
    calc _≤∑_p∈S,C:=sum_le_sum point
         _=_:=by simp [Nat.mul_comm]
  exact (seed_head_weight src).trans (Nat.add_le_add_left (sum.trans (Nat.mul_le_mul_left C num)) 8)

end OMA.Weight257HeadMass

#print axioms OMA.Weight257HeadMass.seed_product
#print axioms OMA.Weight257HeadMass.seed_heads_exact_count
#print axioms OMA.Weight257HeadMass.seed_head_weight
#print axioms OMA.Weight257HeadMass.seed_head_polynomial
