import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

/-!
# Reconstruction of the complete binary successor forest from its exponent

For a physical #62857.H4 source, start with the ordinary prime factors of
2^a+1, omitting 257. Repeatedly adjoin to each prime p every prime divisor of
p+1 which is at least 607 and differs from 991 and 1783. After a-10 rounds one
gets exactly the whole binary support U. In particular a determines U and also
the companion index j, odd ledger and dyadic shift, independently of V.
-/
namespace OMA.Weight257DeterministicForest.Raw
def F : Finset ℕ := {4111,7927,8191}
def indicator (p : ℕ) (S : Finset ℕ) : ℕ := if p∈S then 1 else 0
def blockTwos (S : Finset ℕ) : ℕ := 4*indicator 4111 S+3*indicator 7927 S+13*indicator 8191 S
end OMA.Weight257DeterministicForest.Raw

/- Exact recovery of the pre-normalized sources. A wrong floor loses more than the joint mass permits. -/
namespace OMA.Weight257DeterministicForest.Arithmetic
open Finset
open OMA.Weight257DeterministicForest.Raw (F indicator blockTwos)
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

end OMA.Weight257DeterministicForest.Arithmetic

namespace OMA.Weight257DeterministicForest
open Finset OMA.Weight257DeterministicForest.Arithmetic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

end OMA.Weight257DeterministicForest

/- A finite unitary-successor forest either contains a pure dyadic prime chain or has bounded size. -/


namespace OMA.Weight257DeterministicForest
open Finset OMA.Weight257DeterministicForest.Arithmetic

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


end OMA.Weight257DeterministicForest

namespace OMA.Weight257DeterministicForest
open Finset OMA.Weight257DeterministicForest.Arithmetic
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

/-- Grow the ordinary prime forest from the binary seed. All exceptional odd
right-hand factors below 607 have already been separated. -/
def layer (a : ℕ) : ℕ→Finset ℕ
  | 0=>(2^a+1).primeFactors.erase 257
  | n+1=>let Q:=layer a n
         Q∪Q.biUnion (fun p=>(p+1).primeFactors.filter (fun q=>607≤q ∧ q≠991 ∧ q≠1783))

def support (a : ℕ) : Finset ℕ:=layer a (a-10)

private theorem included {V U : Finset ℕ} {a p q : ℕ} (src : Source991 V a U)
    (hp : p∈U) (qp : q.Prime) (dv : q∣p+1) (ad : 607≤q ∧ q≠991 ∧ q≠1783) : q∈U:=by
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  let L:=5*s 19+10*s 991+11*s 1783
  let j:=Nat.log 257 (2^(s 2+L+1))
  let w:ℕ×ℕ:=(26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
  have act:=source_fields src
  obtain ⟨b,i,bal⟩:=act.2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wr,_,_,_,_,_⟩:=src
  have own : (257^j*w.2).Coprime q:=by
    apply raw_owners (U:={q}) wr ?_ ?_ ?_ q (mem_singleton_self _)
    · intro r hr
      exact (mem_singleton.mp hr) ▸ ⟨ad.1,qp⟩
    · simpa only [mem_singleton] using Ne.symm ad.2.1
    · simpa only [mem_singleton] using Ne.symm ad.2.2
  have cut : ¬q∣ledger991 V:=qp.coprime_iff_not_dvd.mp own.symm
  have left : q∣M U:=dv.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)
  have right : q∣2^i*ledger991 V*P U:=bal ▸ left.mul_left _
  rcases qp.dvd_mul.mp right with pow|ordinary
  · rcases qp.dvd_mul.mp pow with t|t
    · have small:=Nat.le_of_dvd (by decide : 0<2) (qp.dvd_of_dvd_pow t)
      omega
    · exact (cut t).elim
  · obtain ⟨r,hr,div⟩:=(Prime.dvd_finsetProd_iff qp.prime _).mp ordinary
    have same:=(Nat.prime_dvd_prime_iff_eq qp (act.1 r hr).2.2.1).mp div
    exact same.symm ▸ hr

private theorem layer_inside {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) : ∀n,layer a n⊆U:=by
  intro n
  induction n with
  | zero =>
    rw [layer,←ordinary_seed src]
    exact filter_subset _ _
  | succ n ih =>
    intro q hq
    rcases mem_union.mp hq with old|new
    · exact ih old
    · obtain ⟨p,hp,child⟩:=mem_biUnion.mp new
      obtain ⟨factor,ad⟩:=mem_filter.mp child
      exact included src (ih hp) (Nat.prime_of_mem_primeFactors factor) (Nat.dvd_of_mem_primeFactors factor) ad

private theorem nested (a n : ℕ) : layer a 0⊆layer a n:=by
  induction n with
  | zero => exact fun _ h=>h
  | succ n ih => exact fun q h=>mem_union_left _ (ih h)

private theorem geometric {q p : ℕ} (small : 2≤q) (large : q<p) (edge : q∣p+1) : 2*(q-1)≤p-1:=by
  obtain ⟨k,eq⟩:=edge
  have z : k≠0:=by rintro rfl;simp at eq
  have o : k≠1:=by rintro rfl;rw [mul_one] at eq;omega
  have twice : 2*q≤p+1:=by
    rw [eq,Nat.mul_comm 2 q]
    exact Nat.mul_le_mul_left q (by omega)
  omega

private theorem escaped {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    ∀n q,q∈U→q∉layer a n→∃r∈U,2^(n+1)*(q-1)≤r-1:=by
  have act:=source_fields src
  obtain ⟨b,i,bal⟩:=act.2.2.2.2
  have parent (n q : ℕ) (hq : q∈U) (out : q∉layer a n) :
      ∃p∈U,q∣p+1 ∧ 2*(q-1)≤p-1:=by
    have ad:=act.1 q hq
    have pr:=ad.2.2.1
    have low:=ad.2.1
    have not2 : ¬q∣2:=fun h=>by have z:=Nat.le_of_dvd (by decide : 0<2) h;omega
    have ns : ¬q∣2^a+1:=by
      intro dv
      apply out
      apply nested a n
      change q∈(2^a+1).primeFactors.erase 257
      rw [←ordinary_seed src]
      exact mem_filter.mpr ⟨hq,dv⟩
    obtain ⟨p,hp,dv⟩:=parent_of_nonseed hq not2 pr bal ns
    have ap:=act.1 p hp
    have pl:=ap.2.1
    have lt:=parent_higher pr ap.2.2.1 (by omega) (by omega) dv
    exact ⟨p,hp,dv,geometric (by omega) lt dv⟩
  intro n
  induction n with
  | zero =>
    intro q hq out
    obtain ⟨p,hp,_,grow⟩:=parent 0 q hq out
    exact ⟨p,hp,by simpa only [zero_add,pow_one] using grow⟩
  | succ n ih =>
    intro q hq out
    obtain ⟨p,hp,dv,grow⟩:=parent (n+1) q hq out
    have ad:=act.1 q hq
    have prev : p∉layer a n:=by
      intro inn
      apply out
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨p,inn,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ad.2.2.1,dv,Nat.succ_ne_zero _⟩,
          ad.2.1,ad.2.2.2.2.1,ad.2.2.2.2.2.1⟩⟩
    obtain ⟨r,hr,ex⟩:=ih p hp prev
    refine ⟨r,hr,?_⟩
    calc 2^(n+1+1)*(q-1)=2^(n+1)*(2*(q-1)):=by rw [pow_succ];ring
         _≤2^(n+1)*(p-1):=Nat.mul_le_mul_left _ grow
         _≤r-1:=ex

/-- The full ordinary support is obtained by a bounded computation from the
exponent. The computation never guesses any ordinary prime or its parent. -/
theorem compute_support {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) : U=support a:=by
  apply Subset.antisymm _ (layer_inside src _)
  intro q hq
  by_contra missed
  obtain ⟨r,hr,high⟩:=escaped src (a-10) q hq missed
  have ceil:=source_prime_ceiling src hr
  have low:=((source_fields src).1 q hq).2.1
  have minA : 488≤a:=src.2.2.2.1
  have eq : (2:ℕ)^a=2^(a-10+1)*512:=by
    change 2^a=2^(a-10+1)*2^9
    rw [←pow_add]
    congr 1
    omega
  have grow : 2^a<2^(a-10+1)*(q-1):=by
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  omega

def companionIndex (V : Finset ℕ) : ℕ:=
  let s:=fun p : ℕ=>∑r∈V,(r+1).factorization p
  Nat.log 257 (2^(s 2+(5*s 19+10*s 991+11*s 1783)+1))

def binaryIndex (a : ℕ) : ℕ:=1+∑p∈support a,(p+1).factorization 257

/-- The companion's index is a computable function of the binary exponent. -/
theorem compute_index {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    companionIndex V=binaryIndex a:=by
  have cert:=compute_support src
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,charge⟩:=src
  change companionIndex V=1+Raw.indicator 4111 (Raw.F∩U)+∑p∈U\Raw.F,(p+1).factorization 257 at charge
  have cc (S : Finset ℕ) :
      (∑p∈S,(p+1).factorization 257)=Raw.indicator 4111 (Raw.F∩S)+∑p∈S\Raw.F,(p+1).factorization 257:=by
    have tab : ∀B∈Raw.F.powerset,(∑p∈B,(p+1).factorization 257)=Raw.indicator 4111 B:=by decide +kernel
    calc _=∑p∈(S\Raw.F)∪(S∩Raw.F),(p+1).factorization 257:=by rw [sdiff_union_inter]
         _=_:=by rw [sum_union (disjoint_sdiff_inter _ _),inter_comm S Raw.F,tab _ (mem_powerset.mpr inter_subset_left),Nat.add_comm]
  rw [Nat.add_assoc,←cc U,cert] at charge
  exact charge

def numerator (a : ℕ):=(2^a+1)*M (support a)
def binaryLedger (a : ℕ):=numerator a/(2^((numerator a).factorization 2)*P (support a))
def binaryShift (a : ℕ):=a-(numerator a).factorization 2

/-- The restored odd ledger and its dyadic shift are also functions of a.
No search over the companion or its possible allocation is involved. -/
theorem compute_ledger {V U : Finset ℕ} {a : ℕ} (src : Source991 V a U) :
    ledger991 V=binaryLedger a ∧ shift991 V=binaryShift a:=by
  have supported:=compute_support src
  have act:=source_fields src
  let G:=ledger991 V
  let t:=shift991 V
  let N:=(2^a+1)*M U
  have pp : 0<P U:=prod_pos (fun p hp=>((act.1 p hp).2.2.1.pos))
  have gp : 0<G:=act.2.2.1
  have nn : 0<N:=Nat.mul_pos (by positivity) (prod_pos (fun p _=>Nat.succ_pos p))
  have unev : ¬2∣P U:=by
    intro even
    obtain ⟨r,hr,dv⟩:=(Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp even
    have z:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two (act.1 r hr).2.2.1).mp dv
    have low:=(act.1 r hr).2.1
    omega
  have gnev : ¬2∣G:=Nat.prime_two.coprime_iff_not_dvd.mp act.2.1.symm
  have non : ¬2∣G*P U:=by
    intro div
    rcases Nat.prime_two.dvd_mul.mp div with left|right
    · exact gnev left
    · exact unev right
  have eq : N*2^t=2^a*(G*P U):=by
    calc _=(2^a+1)*2^(shift991 V)*M U:=by dsimp only [N,t];ring
         _=2^a*ledger991 V*P U:=cunningham_scaled src
         _=_:=by dsimp only [G];ring
  have val:=congrArg (fun x:ℕ=>x.factorization 2) eq
  change (N*2^t).factorization 2=(2^a*(G*P U)).factorization 2 at val
  rw [Nat.factorization_mul nn.ne' (by positivity),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (Nat.mul_pos gp pp).ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd non,add_zero] at val
  have full : N=G*(2^(N.factorization 2)*P U):=by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<(2:ℕ)^t)
    calc _=2^a*(G*P U):=eq
         _=_:=by rw [←val,pow_add];ring
  constructor
  · change G=numerator a/(2^((numerator a).factorization 2)*P (support a))
    have raw : numerator a=N:=by rw [numerator,←supported]
    rw [raw,←supported]
    symm
    exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos (by positivity) pp) full
  · change t=a-(numerator a).factorization 2
    have raw : numerator a=N:=by rw [numerator,←supported]
    rw [raw]
    omega

end OMA.Weight257DeterministicForest

#print axioms OMA.Weight257DeterministicForest.compute_support
#print axioms OMA.Weight257DeterministicForest.compute_index
#print axioms OMA.Weight257DeterministicForest.compute_ledger
