import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

/-!
# Excluded divisors of the binary exponent index for the 991 branch

Each row (d,q,r) has q dividing 256^d+1 and r dividing q+1. The ordinary
source would contain q if d divided a/8, whereas r is a small prime absent
from every possible right-hand side. Each row excludes a whole progression.
The 991 companion and its numerical index are unrestricted.
-/
namespace OMA.Weight257PrimeProgressions.Raw
def F : Finset ℕ := {4111,7927,8191}
def indicator (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def blockTwos (S : Finset ℕ) : ℕ := 4*indicator 4111 S+3*indicator 7927 S+13*indicator 8191 S
end OMA.Weight257PrimeProgressions.Raw

/- Exact recovery of the pre-normalized sources. A wrong floor loses more than the joint mass permits. -/
namespace OMA.Weight257PrimeProgressions.Arithmetic
open Finset
open OMA.Weight257PrimeProgressions.Raw (F indicator blockTwos)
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

end OMA.Weight257PrimeProgressions.Arithmetic

namespace OMA.Weight257PrimeProgressions
open Finset OMA.Weight257PrimeProgressions.Arithmetic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

end OMA.Weight257PrimeProgressions

/- A finite unitary-successor forest either contains a pure dyadic prime chain or has bounded size. -/


namespace OMA.Weight257PrimeProgressions
open Finset OMA.Weight257PrimeProgressions.Arithmetic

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


end OMA.Weight257PrimeProgressions

namespace OMA.Weight257PrimeProgressions
open Finset OMA.Weight257PrimeProgressions.Arithmetic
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


/-- A small ordinary prime which divides p+1 for an ordinary p would have to
occur in the source denominator; only the explicitly separated constants can
contain such a prime. -/
private theorem small_forbidden {V U : Finset ℕ} {a q r : ℕ} (src : Source991 V a U)
    (hq : q∈U) (rp : r.Prime) (low : r<607) (away : ¬r∣2*257*33572107) (edge : r∣q+1) : False:=by
  have act:=source_fields src
  obtain ⟨b,i,bal⟩:=act.2.2.2.2
  let s:=fun p : ℕ=>∑v∈V,(v+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have fixed : ∀w∈records,w.2∣33572107:=by decide +kernel
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wr,_,_,_,_,_⟩:=src
  have left : r∣M U:=edge.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hq)
  have right : r∣2^i*ledger991 V*P U:=bal ▸ left.mul_left _
  rcases rp.dvd_mul.mp right with fixedRight|reg
  · rcases rp.dvd_mul.mp fixedRight with two|larger
    · exact away (((rp.dvd_of_dvd_pow two).mul_right 257).mul_right 33572107)
    · change r∣257^j*w.2 at larger
      rcases rp.dvd_mul.mp larger with big|factor
      · exact away (((rp.dvd_of_dvd_pow big).mul_left 2).mul_right 33572107)
      · exact away ((factor.trans (fixed w wr)).mul_left (2*257))
  · obtain ⟨v,hv,f⟩:=(Prime.dvd_finsetProd_iff rp.prime _).mp reg
    have same:=(Nat.prime_dvd_prime_iff_eq rp (act.1 v hv).2.2.1).mp f
    have hi:=(act.1 v hv).2.1
    omega

/-- A checkable two-prime chain excludes the entire arithmetic progression
d dividing a/8. The support and the companion index are unrestricted. -/
theorem excludes_divisor {V U : Finset ℕ} {a d q r : ℕ} (src : Source991 V a U)
    (qp : q.Prime) (off : q≠257) (first : q∣256^d+1)
    (rp : r.Prime) (low : r<607) (away : ¬r∣2*257*33572107) (edge : r∣q+1) : ¬d∣a/8:=by
  intro hit
  have phase:=src.2.1
  have om : Odd (a/8):=Nat.odd_iff.mpr (by omega)
  obtain ⟨t,eq⟩:=hit
  have ot:=(Nat.odd_mul.mp (eq ▸ om : Odd (d*t))).2
  have small : 256^d+1∣(256:ℕ)^(a/8)+1:=by
    rw [eq,pow_mul]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (256^d) 1
  have bare : (256:ℕ)^(a/8)+1=2^a+1:=by
    calc (256:ℕ)^(a/8)+1=2^(8*(a/8))+1:=by rw [pow_mul];rfl
         _=2^a+1:=by rw [show 8*(a/8)=a by omega]
  rw [bare] at small
  have root : q∈(2^a+1).primeFactors.erase 257:=
    mem_erase.mpr ⟨off,Nat.mem_primeFactors.mpr ⟨qp,first.trans small,by positivity⟩⟩
  rw [←ordinary_seed src] at root
  exact small_forbidden src (mem_filter.mp root).1 rp low away edge

def rows : List (ℕ×ℕ×ℕ):=[
  (67,4289,3),(103,19777,11),(113,3617,3),(163,41729,3),(191,6113,3),(193,37057,7),
  (211,94529,3),(227,50849,3),(229,43969,5),(233,7457,3),(239,7649,3),(263,58913,3),
  (277,17729,3),(317,40577,3),(353,33889,5),(359,11489,3),(373,23873,3),(397,38113,17),
  (419,80449,5),(443,14177,3),(479,15329,3),(503,16097,3),(613,39233,3),(673,64609,5),
  (701,22433,3),(739,47297,3),(757,72673,7),(827,79393,7),(863,27617,3),(907,58049,3),
  (941,30113,3),(953,30497,3),(1019,32609,3),(1091,34913,3),(1193,38177,3),(1283,41057,3),
  (1499,47969,3),(1511,48353,3),(1553,49697,3),(1571,50273,3),(1721,55073,3),(1733,55457,3),
  (2099,67169,3),(2411,77153,3),(2549,81569,3),(2591,82913,3),(2621,83873,3),(2699,86369,3),
  (2801,89633,3),(3011,96353,3),(3023,96737,3),(3119,99809,3)
]

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

private def bits (d : ℕ):=(List.range 12).reverse.map (fun i=>d.testBit i)
private def exponent (d : ℕ):=(bits d).foldl (fun n b=>2*n+(if b then 1 else 0)) 0
private def residue (d q : ℕ):=(bits d).foldl (fun z b=>z*z*(if b then 256 else 1)%q) 1

private def primeCheck (q : ℕ) : Bool:=
  decide (2≤q) && (List.range (q.sqrt+1)).all (fun d=>decide (d<2 ∨ ¬d∣q))

private theorem primeCheck_sound {q : ℕ} (good : primeCheck q=true) : q.Prime:=by
  obtain ⟨low,rest⟩:=Bool.and_eq_true_iff.mp good
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true low,?_⟩
  intro m two sm
  have entry:=List.all_eq_true.mp rest m (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true entry).resolve_left (by omega)

private def checkRow (v : ℕ×ℕ×ℕ) : Bool :=
  let (d,q,r):=v
  decide (primeCheck q=true ∧ q≠257 ∧ exponent d=d ∧ residue d q=q-1 ∧
    primeCheck r=true ∧ r<607 ∧ ¬r∣2*257*33572107 ∧ r∣q+1)

private theorem fast_div {d q : ℕ} (qp : q.Prime) (he : exponent d=d) (hr : residue d q=q-1) :
    q∣256^d+1:=by
  have value : (256:ZMod q)^d=((q-1:ℕ):ZMod q):=by
    have pow:=fold_sound q 256 (bits d) 0 1 (by simp)
    change ((residue d q:ℕ):ZMod q)=(256:ZMod q)^(exponent d) at pow
    rw [he,hr] at pow
    exact pow.symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  calc ((256^d+1:ℕ):ZMod q)=(256:ZMod q)^d+1:=by push_cast;rfl
       _=((q-1:ℕ):ZMod q)+1:=by rw [value]
       _=((q-1+1:ℕ):ZMod q):=by push_cast;rfl
       _=0:=by rw [Nat.sub_add_cancel qp.one_le,ZMod.natCast_self]

/-- Every prime index in the certified list is absent from a/8. -/
theorem excluded_prime_indices {V U : Finset ℕ} {a d : ℕ} (src : Source991 V a U)
    (hd : d∈rows.map Prod.fst) : ¬d∣a/8:=by
  have table : rows.all checkRow=true:=by decide +kernel
  obtain ⟨⟨v,q,r⟩,hv,rfl⟩:=List.mem_map.mp hd
  obtain ⟨qp,off,he,hr,rp,lo,away,edge⟩:=of_decide_eq_true (List.all_eq_true.mp table (v,q,r) hv)
  exact excludes_divisor src (primeCheck_sound qp) off (fast_div (primeCheck_sound qp) he hr) (primeCheck_sound rp) lo away edge

end OMA.Weight257PrimeProgressions

#print axioms OMA.Weight257PrimeProgressions.excluded_prime_indices
