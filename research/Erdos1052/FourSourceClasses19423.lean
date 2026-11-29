import PairedSupplierSupport19423

/-! # Wiederholte Quellen auf hoher Zweierstufe bei Rang vier

Unter den vollständigen Versorgungs- und Rangvoraussetzungen kann ab Stufe 20
kein wiederholter Primteiler eine Quellkomponente teilen. Bei Stufe 19 ist
7340033 der einzige mögliche wiederholte Empfänger. Sieben kleine Quellen
liefern ihn bei jedem ungeraden Restexponenten. Neunzehn weitere sowie der
zweite Fermatfaktor liefern ihn genau im Rest 7 modulo 14. Der Schluss
`nineteen_actual_iff` ist eine Äquivalenz für die tatsächlichen wiederholten
Quellen. Der Zertifikatprüfer verarbeitet 5209 Positionen und 57 Kandidaten. -/

section

namespace OMA.Large128.Shared19423
open Finset

private theorem power_order {b e r s : ℕ} (rp : r.Prime) (r2 : r≠2)
    (div : 2^s∣ e) (hit : r∣ b^e+1) : 2^(s+1)∣ r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,de⟩ := div
  have neg : ((b^k:ℕ):ZMod r)^(2^s) = -1 := by
    have z : ((b^e+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [de.trans (Nat.mul_comm _ _),pow_mul] at z
    push_cast at z ⊢
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have order : orderOf ((b^k:ℕ):ZMod r)=2^(s+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=s) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : ((b^k:ℕ):ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact order ▸ ZMod.orderOf_dvd_card_sub_one nz

private theorem number_with_large_order {r : ℕ} (rp : r.Prime) (cap : r≤9050000) (div : 2^20∣ r-1) :
    r=7340033 := by
  obtain ⟨m,eq⟩ := div
  have rp0:=rp.pos
  change r-1=1048576*m at eq
  have size : m≤8 := by omega
  have rEq : r=1048576*m+1 := by omega
  have checked : ∀k∈range 9,k=7 ∨ 1048576*k+1=1 ∨
      ∃d∈({3,5,17,347,727}:Finset ℕ),1< d ∧ d<1048576*k+1 ∧ d∣1048576*k+1 := by decide +kernel
  rcases checked m (mem_range.mpr (by omega)) with seven|one|⟨d,_,dlo,dhi,dv⟩
  · omega
  · have := rp.two_le
    omega
  · rw [←rEq] at dhi dv
    have alt:=(Nat.dvd_prime rp).mp dv
    omega

theorem rank_four_high_receiver {n r b e s : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃u∈S,u∣ p+1) (rm : r∈S) (high : 19≤ s)
    (div : 2^s∣ e) (hit : r∣ b^e+1) : r=7340033 ∧ s=19 := by
  obtain ⟨z,v,_,_,_,_,zc,_,vc,shape,_⟩ := rank_four_support input rank full
  obtain ⟨rp,r2,_⟩ := (input.2.1 r).mp rm
  have order:=power_order rp r2 div hit
  have minimum : 2^20∣ r-1 := (pow_dvd_pow 2 (show 20≤ s+1 by omega)).trans order
  have value : r=7340033 := by
    rw [shape] at rm
    simp only [mem_insert,mem_singleton] at rm
    rcases rm with rfl|rfl|rfl|rfl
    · exact number_with_large_order rp vc minimum
    · exact number_with_large_order rp (zc.trans (by decide)) minimum
    · exact ((by decide +kernel : ¬2^20∣ P-1) minimum).elim
    · exact ((by decide +kernel : ¬2^20∣ Q-1) minimum).elim
  refine ⟨value,?_⟩
  by_contra ne
  have larger := (pow_dvd_pow 2 (show 21≤ s+1 by omega)).trans order
  rw [value] at larger
  exact (by decide +kernel : ¬2^21∣7340033-1) larger

theorem rank_four_zero_cost {n b u : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃v∈S,v∣ p+1) (um : u∈S)
    (div : 2^20∣ n.factorization b) : (b^n.factorization b+1).factorization u=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hit
  have forced:=rank_four_high_receiver input rank full um (by decide : 19≤20) div hit
  omega

theorem rank_four_repeated_cost {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃v∈S,v∣ p+1) (um : u∈S) :
    repeatedCost n u S=∑b∈S.filter (fun b => ¬2^20∣ n.factorization b),(b^n.factorization b+1).factorization u := by
  unfold repeatedCost
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases high : 2^20∣ n.factorization b
  · rw [if_neg (not_not.mpr high)]
    exact rank_four_zero_cost input rank full um high
  · rw [if_pos high]

theorem fully_high_rank_four {n : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃v∈S,v∣ p+1) (high : ∀b∈S,2^20∣ n.factorization b) :
    (∀u∈S,binaryCost n u+(∑p∈remaining n S,(p+1).factorization u)=n.factorization u) ∧
      ∃b∈remaining n S,10411549999≤ b := by
  constructor
  · intro u um
    have cost : repeatedCost n u S=0 :=
      sum_eq_zero fun b bm => rank_four_zero_cost input rank full um (high b bm)
    have eq:=exact_budget input um
    rwa [cost,add_zero] at eq
  · obtain ⟨u,um,_,_,_,p1,p4,_⟩ := paired_front input full
    have pair : paired (remaining n S) u := ⟨p1,p4⟩
    rcases paired_donor input (mem_sdiff.mp um).1 pair full with ⟨b,bm,_,odd,_,_⟩|⟨b,bm,large,_⟩
    · have two : 2∣ n.factorization b := dvd_trans (by decide : 2∣2^20) (high b bm)
      obtain ⟨k,eq⟩ := odd
      omega
    · exact ⟨b,bm,large⟩

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

theorem sole_center_at_nineteen {n : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) (receipt : 7340033∈S) :
    ∃z∈S,26029≤z ∧ z<57279 ∧ z%3=1 ∧ paired (remaining n S) z ∧ S=insert 7340033 {z,P,Q} := by
  obtain ⟨z,v,ne,zp,vp,zl,zc,vl,vc,shape,zPair⟩ := rank_four_support input rank full
  have vEq : v=7340033 := by
    rw [shape] at receipt
    simp only [mem_insert,mem_singleton,P,Q] at receipt
    omega
  subst v
  have noP : ¬paired (remaining n S) 7340033 := by
    intro pair
    obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
    have prime := (data _ pair.1).1
    have divides : 3∣2*7340033-1 := by decide
    exact (by decide : (3:ℕ)≠2*7340033-1) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp divides)
  have only : pairedSupport n S\{P,Q}⊆{z} := by
    intro p pm
    obtain ⟨both,no⟩ := mem_sdiff.mp pm
    obtain ⟨inS,pr⟩ := mem_filter.mp both
    rw [shape] at inS
    rcases mem_insert.mp inS with rfl|rest
    · exact (noP pr).elim
    · rcases mem_insert.mp rest with rfl|core
      · exact mem_singleton_self _
      · exact (no core).elim
  obtain ⟨u,um,mod,cut,_,p1,p4,_⟩ := paired_front input full
  have pair : paired (remaining n S) u := ⟨p1,p4⟩
  have inOnly : u∈pairedSupport n S\{P,Q} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp um).1,pair⟩,(mem_sdiff.mp um).2⟩
  have uz:=mem_singleton.mp (only inOnly)
  subst u
  have one:=card_le_card only
  rw [card_singleton] at one
  exact ⟨z,(mem_sdiff.mp um).1,paired_floor input (mem_sdiff.mp um).1 pair,
    cut.trans_le (Nat.mul_le_mul_left 57279 one),mod,pair,shape⟩

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

def alwaysNineteen : Finset ℕ := {27211,30319,32779,35461,42859,47059,52999}
def sevenNineteen : Finset ℕ :=
  {28429,30781,32359,34501,35089,35149,36781,38281,38569,38821,41611,44119,44449,45979,48589,51169,53881,54151,55291}

private def squarings (b : ℕ) : ℕ → ℕ
  | 0 => b%7340033
  | k+1 => let x:=squarings b k; x*x%7340033

private theorem cast_squarings (b k : ℕ) :
    ((squarings b k:ℕ):ZMod 7340033)=(b:ZMod 7340033)^(2^k) := by
  induction k with
  | zero => simp [squarings,ZMod.natCast_mod]
  | succ k ih => rw [squarings,ZMod.natCast_mod,Nat.cast_mul,ih,pow_succ,pow_mul,pow_two]

private def tbase (b : ℕ) := squarings b 19

def NineteenRow (b : ℕ) :=
  (tbase b)^14%7340033=1 ∧ ∀i∈range 14,((tbase b)^i+1)%7340033=0 ↔
    (b∈alwaysNineteen ∧ i%2=1 ∨ (b=Q ∨ b∈sevenNineteen) ∧ i=7)
instance (b : ℕ) : Decidable (NineteenRow b) := by unfold NineteenRow; infer_instance

theorem nineteen_row_iff {b t : ℕ} (table : NineteenRow b) :
    7340033∣b^(2^19*t)+1 ↔ (b∈alwaysNineteen ∧ t%2=1 ∨ (b=Q ∨ b∈sevenNineteen) ∧ t%14=7) := by
  let x:ZMod 7340033:=tbase b
  have xb : x=(b:ZMod 7340033)^(2^19) := cast_squarings b 19
  have period : x^14=1 := by
    have e:=congrArg (fun w : ℕ => (w:ZMod 7340033)) table.1
    simpa only [x,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using e
  have reduction : x^t=x^(t%14) := by
    calc
      _ = x^(t%14+14*(t/14)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
  have eq : ((b^(2^19*t)+1:ℕ):ZMod 7340033)=(((tbase b)^(t%14)+1:ℕ):ZMod 7340033) := by
    push_cast
    change (b:ZMod 7340033)^(2^19*t)+1=x^(t%14)+1
    rw [pow_mul,←xb,reduction]
  have sym : 7340033∣b^(2^19*t)+1 ↔ ((tbase b)^(t%14)+1)%7340033=0 := by
    rw [←Nat.dvd_iff_mod_eq_zero,←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,eq]
  rw [sym,table.2 _ (mem_range.mpr (Nat.mod_lt _ (by decide))),show t%14%2=t%2 by omega]

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423

private def indexRow (k : ℕ) :=
  let z:=6*k+1
  z.Prime → (2*z-1).Prime → (8*z-1).Prime → NineteenRow z

private def sourceEntry (k w : ℕ) : Bool :=
  let z:=6*k+1
  if w=0 then decide (NineteenRow z)
  else
    let d:=w/3
    let x:=if w%3=0 then z else if w%3=1 then 2*z-1 else 8*z-1
    decide (1<d ∧ d<x ∧ d∣x)

private theorem entry_true {k w : ℕ} (valid : sourceEntry k w=true) : indexRow k := by
  let z:=6*k+1
  change z.Prime → (2*z-1).Prime → (8*z-1).Prime → NineteenRow z
  intro zp p1 p4
  by_cases zero : w=0
  · simpa only [sourceEntry,if_pos zero,decide_eq_true_eq,z] using valid
  · let d:=w/3
    let x:=if w%3=0 then z else if w%3=1 then 2*z-1 else 8*z-1
    have cert : 1<d ∧ d<x ∧ d∣x := by simpa only [sourceEntry,if_neg zero,decide_eq_true_eq,z,d,x] using valid
    have pr : x.Prime := by dsimp [x]; split_ifs <;> assumption
    have which:=(Nat.dvd_prime pr).mp cert.2.2
    omega

private def checkSlice : ℕ → List ℕ → Bool
  | _,[] => true
  | k,w::ws => sourceEntry k w && checkSlice (k+1) ws

private theorem valid_slice {k t : ℕ} {ws : List ℕ} (cl : checkSlice k ws=true)
    (lo : k≤t) (hi : t<k+ws.length) : indexRow t := by
  induction ws generalizing k with
  | nil => simp at hi; omega
  | cons w ws ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp cl
    by_cases equal : k=t
    · exact equal ▸ entry_true first
    · apply ih rest (by omega)
      simp only [List.length_cons] at hi
      omega

private def slab4338 : List ℕ := [0,15,23,17,16,33,15,70,17,16,21,15,129,17,16,671,15,21,17,16,22,15,41,17,16,124,15,22,17,16,23,15,39,17,16,41,15,23,17,16,71,15,123,17,16,21,15,249,17,16,34,15,21,17,16,22,15,40,17,16,33,15,22,17]
private theorem certify4338 {k : ℕ} (lo : 4338≤k) (hi : k≤4401) : indexRow k :=
  valid_slice (k:=4338) (ws:=slab4338) (by decide +kernel) lo (by change k<4402; omega)

private def slab4402 : List ℕ := [16,23,15,1061,17,16,40,15,23,17,16,59,15,177,17,16,21,15,33,17,16,35,15,21,17,16,22,15,57,17,16,201,15,22,17,16,23,15,203,17,16,34,15,23,17,16,39,15,683,17,16,21,15,580,17,16,69,15,21,17,16,22,15,34]
private theorem certify4402 {k : ℕ} (lo : 4402≤k) (hi : k≤4465) : indexRow k :=
  valid_slice (k:=4402) (ws:=slab4402) (by decide +kernel) lo (by change k<4466; omega)

private def slab4466 : List ℕ := [17,16,51,15,22,17,16,23,15,33,17,16,35,15,23,17,16,70,15,51,17,16,21,15,41,17,16,71,15,21,17,16,22,15,35,17,16,41,15,22,17,16,23,15,113,17,16,39,15,23,17,16,413,15,34,17,16,21,15,40,17,16,202,15]
private theorem certify4466 {k : ℕ} (lo : 4466≤k) (hi : k≤4529) : indexRow k :=
  valid_slice (k:=4466) (ws:=slab4466) (by decide +kernel) lo (by change k<4530; omega)

private def slab4530 : List ℕ := [21,17,16,22,15,0,17,16,40,15,22,17,16,23,15,89,17,16,87,15,23,17,16,34,15,35,17,16,21,15,0,17,16,33,15,21,17,16,22,15,51,17,16,69,15,22,17,16,23,15,52,17,16,130,15,23,17,16,35,15,40,17,16,21]
private theorem certify4530 {k : ℕ} (lo : 4530≤k) (hi : k≤4593) : indexRow k :=
  valid_slice (k:=4530) (ws:=slab4530) (by decide +kernel) lo (by change k<4594; omega)

private def slab4594 : List ℕ := [15,202,17,16,53,15,21,17,16,22,15,220,17,16,34,15,22,17,16,23,15,53,17,16,33,15,23,17,16,88,15,0,17,16,21,15,34,17,16,41,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,124,17,16,449,15,23,17,16]
private theorem certify4594 {k : ℕ} (lo : 4594≤k) (hi : k≤4657) : indexRow k :=
  valid_slice (k:=4594) (ws:=slab4594) (by decide +kernel) lo (by change k<4658; omega)

private def slab4658 : List ℕ := [57,15,59,17,16,21,15,35,17,16,40,15,21,17,16,22,15,1049,17,16,220,15,22,17,16,23,15,34,17,16,69,15,23,17,16,87,15,33,17,16,21,15,53,17,16,0,15,21,17,16,22,15,88,17,16,70,15,22,17,16,23,15,35,17]
private theorem certify4658 {k : ℕ} (lo : 4658≤k) (hi : k≤4721) : indexRow k :=
  valid_slice (k:=4658) (ws:=slab4658) (by decide +kernel) lo (by change k<4722; omega)

private def slab4722 : List ℕ := [16,51,15,23,17,16,33,15,94,17,16,21,15,503,17,16,0,15,21,17,16,22,15,213,17,16,89,15,22,17,16,23,15,59,17,16,1061,15,23,17,16,41,15,383,17,16,21,15,305,17,16,34,15,21,17,16,22,15,58,17,16,33,15,22]
private theorem certify4722 {k : ℕ} (lo : 4722≤k) (hi : k≤4785) : indexRow k :=
  valid_slice (k:=4722) (ws:=slab4722) (by decide +kernel) lo (by change k<4786; omega)

private def slab4786 : List ℕ := [17,16,23,15,95,17,16,59,15,23,17,16,40,15,249,17,16,21,15,33,17,16,35,15,21,17,16,22,15,41,17,16,52,15,22,17,16,23,15,39,17,16,34,15,23,17,16,141,15,52,17,16,21,15,339,17,16,113,15,21,17,16,22,15]
private theorem certify4786 {k : ℕ} (lo : 4786≤k) (hi : k≤4849) : indexRow k :=
  valid_slice (k:=4786) (ws:=slab4786) (by decide +kernel) lo (by change k<4850; omega)

private def slab4850 : List ℕ := [34,17,16,53,15,22,17,16,23,15,33,17,16,35,15,23,17,16,545,15,53,17,16,21,15,58,17,16,125,15,21,17,16,22,15,35,17,16,59,15,22,17,16,23,15,69,17,16,160,15,23,17,16,39,15,34,17,16,21,15,51,17,16,58]
private theorem certify4850 {k : ℕ} (lo : 4850≤k) (hi : k≤4913) : indexRow k :=
  valid_slice (k:=4850) (ws:=slab4850) (by decide +kernel) lo (by change k<4914; omega)

private def slab4914 : List ℕ := [15,21,17,16,22,15,52,17,16,327,15,22,17,16,23,15,71,17,16,323,15,23,17,16,34,15,35,17,16,21,15,41,17,16,33,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23,15,93,17,16,39,15,23,17,16,35,15,143,17,16]
private theorem certify4914 {k : ℕ} (lo : 4914≤k) (hi : k≤4977) : indexRow k :=
  valid_slice (k:=4914) (ws:=slab4914) (by decide +kernel) lo (by change k<4978; omega)

private def slab4978 : List ℕ := [21,15,40,17,16,59,15,21,17,16,22,15,237,17,16,34,15,22,17,16,23,15,57,17,16,33,15,23,17,16,58,15,41,17,16,21,15,34,17,16,239,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,70,17,16,57,15,23,17]
private theorem certify4978 {k : ℕ} (lo : 4978≤k) (hi : k≤5041) : indexRow k :=
  valid_slice (k:=4978) (ws:=slab4978) (by decide +kernel) lo (by change k<5042; omega)

private def slab5042 : List ℕ := [16,203,15,40,17,16,21,15,35,17,16,0,15,21,17,16,22,15,124,17,16,51,15,22,17,16,23,15,34,17,16,52,15,23,17,16,59,15,33,17,16,21,15,39,17,16,41,15,21,17,16,22,15,57,17,16,39,15,22,17,16,23,15,35]
private theorem certify5042 {k : ℕ} (lo : 5042≤k) (hi : k≤5105) : indexRow k :=
  valid_slice (k:=5042) (ws:=slab5042) (by decide +kernel) lo (by change k<5106; omega)

private def slab5106 : List ℕ := [17,16,53,15,23,17,16,33,15,141,17,16,21,15,93,17,16,40,15,21,17,16,22,15,0,17,16,57,15,22,17,16,23,15,41,17,16,521,15,23,17,16,51,15,39,17,16,21,15,293,17,16,34,15,21,17,16,22,15,51,17,16,33,15]
private theorem certify5106 {k : ℕ} (lo : 5106≤k) (hi : k≤5169) : indexRow k :=
  valid_slice (k:=5106) (ws:=slab5106) (by decide +kernel) lo (by change k<5170; omega)

private def slab5170 : List ℕ := [22,17,16,23,15,40,17,16,599,15,23,17,16,71,15,130,17,16,21,15,33,17,16,35,15,21,17,16,22,15,123,17,16,88,15,22,17,16,23,15,53,17,16,34,15,23,17,16,41,15,112,17,16,21,15,321,17,16,39,15,21,17,16,22]
private theorem certify5170 {k : ℕ} (lo : 5170≤k) (hi : k≤5233) : indexRow k :=
  valid_slice (k:=5170) (ws:=slab5170) (by decide +kernel) lo (by change k<5234; omega)

private def slab5234 : List ℕ := [15,34,17,16,159,15,22,17,16,23,15,33,17,16,35,15,23,17,16,40,15,58,17,16,21,15,52,17,16,69,15,21,17,16,22,15,35,17,16,87,15,22,17,16,23,15,39,17,16,41,15,23,17,16,70,15,34,17,16,21,15,53,17,16]
private theorem certify5234 {k : ℕ} (lo : 5234≤k) (hi : k≤5297) : indexRow k :=
  valid_slice (k:=5234) (ws:=slab5234) (by decide +kernel) lo (by change k<5298; omega)

private def slab5298 : List ℕ := [71,15,21,17,16,22,15,40,17,16,0,15,22,17,16,23,15,0,17,16,40,15,23,17,16,34,15,35,17,16,21,15,502,17,16,33,15,21,17,16,22,15,413,17,16,292,15,22,17,16,23,15,58,17,16,791,15,23,17,16,35,15,87,17]
private theorem certify5298 {k : ℕ} (lo : 5298≤k) (hi : k≤5361) : indexRow k :=
  valid_slice (k:=5298) (ws:=slab5298) (by decide +kernel) lo (by change k<5362; omega)

private def slab5362 : List ℕ := [16,21,15,131,17,16,93,15,21,17,16,22,15,160,17,16,34,15,22,17,16,23,15,237,17,16,33,15,23,17,16,0,15,304,17,16,21,15,34,17,16,51,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,51,17,16,39,15,23]
private theorem certify5362 {k : ℕ} (lo : 5362≤k) (hi : k≤5425) : indexRow k :=
  valid_slice (k:=5362) (ws:=slab5362) (by decide +kernel) lo (by change k<5426; omega)

private def slab5426 : List ℕ := [17,16,160,15,52,17,16,21,15,35,17,16,201,15,21,17,16,22,15,58,17,16,40,15,22,17,16,23,15,34,17,16,59,15,23,17,16,0,15,33,17,16,21,15,69,17,16,89,15,21,17,16,22,15,393,17,16,58,15,22,17,16,23,15]
private theorem certify5426 {k : ℕ} (lo : 5426≤k) (hi : k≤5489) : indexRow k :=
  valid_slice (k:=5426) (ws:=slab5426) (by decide +kernel) lo (by change k<5490; omega)

private def slab5490 : List ℕ := [35,17,16,69,15,23,17,16,33,15,40,17,16,21,15,51,17,16,472,15,21,17,16,22,15,52,17,16,70,15,22,17,16,23,15,0,17,16,71,15,23,17,16,53,15,382,17,16,21,15,39,17,16,34,15,21,17,16,22,15,53,17,16,33]
private theorem certify5490 {k : ℕ} (lo : 5490≤k) (hi : k≤5553) : indexRow k :=
  valid_slice (k:=5490) (ws:=slab5490) (by decide +kernel) lo (by change k<5554; omega)

private def slab5554 : List ℕ := [15,22,17,16,23,15,89,17,16,87,15,23,17,16,328,15,57,17,16,21,15,33,17,16,35,15,21,17,16,22,15,69,17,16,1043,15,22,17,16,23,15,41,17,16,34,15,23,17,16,214,15,39,17,16,21,15,59,17,16,580,15,21,17,16]
private theorem certify5554 {k : ℕ} (lo : 5554≤k) (hi : k≤5617) : indexRow k :=
  valid_slice (k:=5554) (ws:=slab5554) (by decide +kernel) lo (by change k<5618; omega)

private def slab5618 : List ℕ := [22,15,34,17,16,131,15,22,17,16,23,15,33,17,16,35,15,23,17,16,88,15,129,17,16,21,15,0,17,16,59,15,21,17,16,22,15,35,17,16,51,15,22,17,16,23,15,57,17,16,52,15,23,17,16,41,15,34,17,16,21,15,143,17]
private theorem certify5618 {k : ℕ} (lo : 5618≤k) (hi : k≤5681) : indexRow k :=
  valid_slice (k:=5618) (ws:=slab5618) (by decide +kernel) lo (by change k<5682; omega)

private def slab5682 : List ℕ := [16,39,15,21,17,16,22,15,0,17,16,160,15,22,17,16,23,15,69,17,16,53,15,23,17,16,34,15,35,17,16,21,15,159,17,16,33,15,21,17,16,22,15,41,17,16,0,15,22,17,16,23,15,39,17,16,41,15,23,17,16,35,15,214]
private theorem certify5682 {k : ℕ} (lo : 5682≤k) (hi : k≤5745) : indexRow k :=
  valid_slice (k:=5682) (ws:=slab5682) (by decide +kernel) lo (by change k<5746; omega)

private def slab5746 : List ℕ := [17,16,21,15,0,17,16,52,15,21,17,16,22,15,40,17,16,34,15,22,17,16,23,15,52,17,16,33,15,23,17,16,111,15,125,17,16,21,15,34,17,16,53,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,53,17,16,239,15]
private theorem certify5746 {k : ℕ} (lo : 5746≤k) (hi : k≤5809) : indexRow k :=
  valid_slice (k:=5746) (ws:=slab5746) (by decide +kernel) lo (by change k<5810; omega)

private def slab5810 : List ℕ := [23,17,16,39,15,69,17,16,21,15,35,17,16,0,15,21,17,16,22,15,130,17,16,93,15,22,17,16,23,15,34,17,16,395,15,23,17,16,0,15,33,17,16,21,15,41,17,16,0,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23]
private theorem certify5810 {k : ℕ} (lo : 5810≤k) (hi : k≤5873) : indexRow k :=
  valid_slice (k:=5810) (ws:=slab5810) (by decide +kernel) lo (by change k<5874; omega)

private def slab5874 : List ℕ := [15,35,17,16,39,15,23,17,16,33,15,0,17,16,21,15,40,17,16,57,15,21,17,16,22,15,304,17,16,40,15,22,17,16,23,15,0,17,16,51,15,23,17,16,142,15,41,17,16,21,15,219,17,16,34,15,21,17,16,22,15,202,17,16]
private theorem certify5874 {k : ℕ} (lo : 5874≤k) (hi : k≤5937) : indexRow k :=
  valid_slice (k:=5874) (ws:=slab5874) (by decide +kernel) lo (by change k<5938; omega)

private def slab5938 : List ℕ := [33,15,22,17,16,23,15,419,17,16,161,15,23,17,16,69,15,40,17,16,21,15,33,17,16,35,15,21,17,16,22,15,94,17,16,688,15,22,17,16,23,15,159,17,16,34,15,23,17,16,57,15,59,17,16,21,15,39,17,16,41,15,21,17]
private theorem certify5938 {k : ℕ} (lo : 5938≤k) (hi : k≤6001) : indexRow k :=
  valid_slice (k:=5938) (ws:=slab5938) (by decide +kernel) lo (by change k<6002; omega)

private def slab6002 : List ℕ := [16,22,15,34,17,16,39,15,22,17,16,23,15,33,17,16,35,15,23,17,16,213,15,52,17,16,21,15,95,17,16,40,15,21,17,16,22,15,35,17,16,53,15,22,17,16,23,15,41,17,16,58,15,23,17,16,418,15,34,17,16,21,15,220]
private theorem certify6002 {k : ℕ} (lo : 6002≤k) (hi : k≤6065) : indexRow k :=
  valid_slice (k:=6002) (ws:=slab6002) (by decide +kernel) lo (by change k<6066; omega)

private def slab6066 : List ℕ := [17,16,69,15,21,17,16,22,15,491,17,16,0,15,22,17,16,23,15,40,17,16,130,15,23,17,16,34,15,35,17,16,21,15,51,17,16,33,15,21,17,16,22,15,52,17,16,129,15,22,17,16,23,15,814,17,16,59,15,23,17,16,35,15]
private theorem certify6066 {k : ℕ} (lo : 6066≤k) (hi : k≤6129) : indexRow k :=
  valid_slice (k:=6066) (ws:=slab6066) (by decide +kernel) lo (by change k<6130; omega)

private def slab6130 : List ℕ := [0,17,16,21,15,250,17,16,39,15,21,17,16,22,15,53,17,16,34,15,22,17,16,23,15,700,17,16,33,15,23,17,16,40,15,213,17,16,21,15,34,17,16,599,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,39,17,16,41]
private theorem certify6130 {k : ℕ} (lo : 6130≤k) (hi : k≤6193) : indexRow k :=
  valid_slice (k:=6130) (ws:=slab6130) (by decide +kernel) lo (by change k<6194; omega)

private def slab6194 : List ℕ := [15,23,17,16,89,15,142,17,16,21,15,35,17,16,70,15,21,17,16,22,15,40,17,16,59,15,22,17,16,23,15,34,17,16,40,15,23,17,16,447,15,33,17,16,21,15,310,17,16,58,15,21,17,16,22,15,538,17,16,51,15,22,17,16]
private theorem certify6194 {k : ℕ} (lo : 6194≤k) (hi : k≤6257) : indexRow k :=
  valid_slice (k:=6194) (ws:=slab6194) (by decide +kernel) lo (by change k<6258; omega)

private def slab6258 : List ℕ := [23,15,35,17,16,52,15,23,17,16,33,15,51,17,16,21,15,59,17,16,95,15,21,17,16,22,15,89,17,16,87,15,22,17,16,23,15,321,17,16,53,15,23,17,16,130,15,88,17,16,21,15,41,17,16,34,15,21,17,16,22,15,39,17]
private theorem certify6258 {k : ℕ} (lo : 6258≤k) (hi : k≤6321) : indexRow k :=
  valid_slice (k:=6258) (ws:=slab6258) (by decide +kernel) lo (by change k<6322; omega)

private def slab6322 : List ℕ := [16,33,15,22,17,16,23,15,57,17,16,39,15,23,17,16,51,15,95,17,16,21,15,33,17,16,35,15,21,17,16,22,15,51,17,16,40,15,22,17,16,23,15,52,17,16,34,15,23,17,16,94,15,41,17,16,21,15,0,17,16,53,15,21]
private theorem certify6322 {k : ℕ} (lo : 6322≤k) (hi : k≤6385) : indexRow k :=
  valid_slice (k:=6322) (ws:=slab6322) (by decide +kernel) lo (by change k<6386; omega)

private def slab6386 : List ℕ := [17,16,22,15,34,17,16,267,15,22,17,16,23,15,33,17,16,35,15,23,17,16,59,15,40,17,16,21,15,70,17,16,291,15,21,17,16,22,15,35,17,16,0,15,22,17,16,23,15,94,17,16,70,15,23,17,16,201,15,34,17,16,21,15]
private theorem certify6386 {k : ℕ} (lo : 6386≤k) (hi : k≤6449) : indexRow k :=
  valid_slice (k:=6386) (ws:=slab6386) (by decide +kernel) lo (by change k<6450; omega)

private def slab6450 : List ℕ := [39,17,16,41,15,21,17,16,22,15,249,17,16,39,15,22,17,16,23,15,0,17,16,520,15,23,17,16,34,15,35,17,16,21,15,53,17,16,33,15,21,17,16,22,15,95,17,16,381,15,22,17,16,23,15,41,17,16,51,15,23,17,16,35]
private theorem certify6450 {k : ℕ} (lo : 6450≤k) (hi : k≤6513) : indexRow k :=
  valid_slice (k:=6450) (ws:=slab6450) (by decide +kernel) lo (by change k<6514; omega)

private def slab6514 : List ℕ := [15,39,17,16,21,15,57,17,16,1061,15,21,17,16,22,15,70,17,16,34,15,22,17,16,23,15,40,17,16,33,15,23,17,16,303,15,250,17,16,21,15,34,17,16,57,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,89,17,16]
private theorem certify6514 {k : ℕ} (lo : 6514≤k) (hi : k≤6577) : indexRow k :=
  valid_slice (k:=6514) (ws:=slab6514) (by decide +kernel) lo (by change k<6578; omega)

private def slab6578 : List ℕ := [87,15,23,17,16,41,15,58,17,16,21,15,35,17,16,39,15,21,17,16,22,15,125,17,16,52,15,22,17,16,23,15,34,17,16,0,15,23,17,16,40,15,33,17,16,21,15,322,17,16,215,15,21,17,16,22,15,41,17,16,53,15,22,17]
private theorem certify6578 {k : ℕ} (lo : 6578≤k) (hi : k≤6641) : indexRow k :=
  valid_slice (k:=6578) (ws:=slab6578) (by decide +kernel) lo (by change k<6642; omega)

private def slab6642 : List ℕ := [16,23,15,35,17,16,41,15,23,17,16,33,15,53,17,16,21,15,267,17,16,112,15,21,17,16,22,15,40,17,16,179,15,22,17,16,23,15,58,17,16,40,15,23,17,16,52,15,130,17,16,21,15,51,17,16,34,15,21,17,16,22,15,52]
private theorem certify6642 {k : ℕ} (lo : 6642≤k) (hi : k≤6705) : indexRow k :=
  valid_slice (k:=6642) (ws:=slab6642) (by decide +kernel) lo (by change k<6706; omega)

private def slab6706 : List ℕ := [17,16,33,15,22,17,16,23,15,129,17,16,58,15,23,17,16,39,15,0,17,16,21,15,33,17,16,35,15,21,17,16,22,15,53,17,16,95,15,22,17,16,23,15,59,17,16,34,15,23,17,16,69,15,70,17,16,21,15,41,17,16,724,15]
private theorem certify6706 {k : ℕ} (lo : 6706≤k) (hi : k≤6769) : indexRow k :=
  valid_slice (k:=6706) (ws:=slab6706) (by decide +kernel) lo (by change k<6770; omega)

private def slab6770 : List ℕ := [21,17,16,22,15,34,17,16,41,15,22,17,16,23,15,33,17,16,35,15,23,17,16,71,15,185,17,16,21,15,40,17,16,755,15,21,17,16,22,15,35,17,16,40,15,22,17,16,23,15,453,17,16,124,15,23,17,16,159,15,34,17,16,21]
private theorem certify6770 {k : ℕ} (lo : 6770≤k) (hi : k≤6833) : indexRow k :=
  valid_slice (k:=6770) (ws:=slab6770) (by decide +kernel) lo (by change k<6834; omega)

private def slab6834 : List ℕ := [15,239,17,16,94,15,21,17,16,22,15,59,17,16,51,15,22,17,16,23,15,143,17,16,52,15,23,17,16,34,15,35,17,16,21,15,58,17,16,33,15,21,17,16,22,15,0,17,16,59,15,22,17,16,23,15,268,17,16,53,15,23,17,16]
private theorem certify6834 {k : ℕ} (lo : 6834≤k) (hi : k≤6897) : indexRow k :=
  valid_slice (k:=6834) (ws:=slab6834) (by decide +kernel) lo (by change k<6898; omega)

private def slab6898 : List ℕ := [35,15,57,17,16,21,15,39,17,16,41,15,21,17,16,22,15,113,17,16,34,15,22,17,16,23,15,111,17,16,33,15,23,17,16,51,15,0,17,16,21,15,34,17,16,40,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,41,17]
private theorem certify6898 {k : ℕ} (lo : 6898≤k) (hi : k≤6961) : indexRow k :=
  valid_slice (k:=6898) (ws:=slab6898) (by decide +kernel) lo (by change k<6962; omega)

private def slab6962 : List ℕ := [16,123,15,23,17,16,179,15,39,17,16,21,15,35,17,16,53,15,21,17,16,22,15,328,17,16,69,15,22,17,16,23,15,34,17,16,238,15,23,17,16,58,15,33,17,16,21,15,89,17,16,70,15,21,17,16,22,15,184,17,16,71,15,22]
private theorem certify6962 {k : ℕ} (lo : 6962≤k) (hi : k≤7025) : indexRow k :=
  valid_slice (k:=6962) (ws:=slab6962) (by decide +kernel) lo (by change k<7026; omega)

private def slab7026 : List ℕ := [17,16,23,15,35,17,16,57,15,23,17,16,33,15,159,17,16,21,15,52,17,16,39,15,21,17,16,22,15,94,17,16,0,15,22,17,16,23,15,448,17,16,89,15,23,17,16,40,15,178,17,16,21,15,53,17,16,34,15,21,17,16,22,15]
private theorem certify7026 {k : ℕ} (lo : 7026≤k) (hi : k≤7089) : indexRow k :=
  valid_slice (k:=7026) (ws:=slab7026) (by decide +kernel) lo (by change k<7090; omega)

private def slab7090 : List ℕ := [41,17,16,33,15,22,17,16,23,15,39,17,16,41,15,23,17,16,0,15,111,17,16,21,15,33,17,16,35,15,21,17,16,22,15,40,17,16,57,15,22,17,16,23,15,93,17,16,34,15,23,17,16,0,15,129,17,16,21,15,718,17,16,395]
private theorem certify7090 {k : ℕ} (lo : 7090≤k) (hi : k≤7153) : indexRow k :=
  valid_slice (k:=7090) (ws:=slab7090) (by decide +kernel) lo (by change k<7154; omega)

private def slab7154 : List ℕ := [15,21,17,16,22,15,34,17,16,130,15,22,17,16,23,15,33,17,16,35,15,23,17,16,39,15,201,17,16,21,15,57,17,16,51,15,21,17,16,22,15,35,17,16,52,15,22,17,16,23,15,51,17,16,95,15,23,17,16,89,15,34,17,16]
private theorem certify7154 {k : ℕ} (lo : 7154≤k) (hi : k≤7217) : indexRow k :=
  valid_slice (k:=7154) (ws:=slab7154) (by decide +kernel) lo (by change k<7218; omega)

private def slab7218 : List ℕ := [21,15,41,17,16,57,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23,15,503,17,16,39,15,23,17,16,34,15,35,17,16,21,15,40,17,16,33,15,21,17,16,22,15,725,17,16,40,15,22,17,16,23,15,202,17,16,143,15,23,17]
private theorem certify7218 {k : ℕ} (lo : 7218≤k) (hi : k≤7281) : indexRow k :=
  valid_slice (k:=7218) (ws:=slab7218) (by decide +kernel) lo (by change k<7282; omega)

private def slab7282 : List ℕ := [16,35,15,41,17,16,21,15,51,17,16,851,15,21,17,16,22,15,52,17,16,34,15,22,17,16,23,15,69,17,16,33,15,23,17,16,53,15,40,17,16,21,15,34,17,16,142,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15,58]
private theorem certify7282 {k : ℕ} (lo : 7282≤k) (hi : k≤7345) : indexRow k :=
  valid_slice (k:=7282) (ws:=slab7282) (by decide +kernel) lo (by change k<7346; omega)

private def slab7346 : List ℕ := [17,16,0,15,23,17,16,0,15,0,17,16,21,15,35,17,16,41,15,21,17,16,22,15,178,17,16,39,15,22,17,16,23,15,34,17,16,58,15,23,17,16,203,15,33,17,16,21,15,413,17,16,40,15,21,17,16,22,15,185,17,16,0,15]
private theorem certify7346 {k : ℕ} (lo : 7346≤k) (hi : k≤7409) : indexRow k :=
  valid_slice (k:=7346) (ws:=slab7346) (by decide +kernel) lo (by change k<7410; omega)

private def slab7410 : List ℕ := [22,17,16,23,15,35,17,16,141,15,23,17,16,33,15,39,17,16,21,15,327,17,16,113,15,21,17,16,22,15,58,17,16,51,15,22,17,16,23,15,40,17,16,52,15,23,17,16,94,15,51,17,16,21,15,88,17,16,34,15,21,17,16,22]
private theorem certify7410 {k : ℕ} (lo : 7410≤k) (hi : k≤7473) : indexRow k :=
  valid_slice (k:=7410) (ws:=slab7410) (by decide +kernel) lo (by change k<7474; omega)

private def slab7474 : List ℕ := [15,671,17,16,33,15,22,17,16,23,15,161,17,16,53,15,23,17,16,41,15,160,17,16,21,15,33,17,16,35,15,21,17,16,22,15,59,17,16,143,15,22,17,16,23,15,94,17,16,34,15,23,17,16,40,15,328,17,16,21,15,58,17,16]
private theorem certify7474 {k : ℕ} (lo : 7474≤k) (hi : k≤7537) : indexRow k :=
  valid_slice (k:=7474) (ws:=slab7474) (by decide +kernel) lo (by change k<7538; omega)

private def slab7538 : List ℕ := [52,15,21,17,16,22,15,34,17,16,59,15,22,17,16,23,15,33,17,16,35,15,23,17,16,69,15,57,17,16,21,15,159,17,16,53,15,21,17,16,22,15,35,17,16,519,15,22,17,16,23,15,53,17,16,40,15,23,17,16,71,15,34,17]
private theorem certify7538 {k : ℕ} (lo : 7538≤k) (hi : k≤7601) : indexRow k :=
  valid_slice (k:=7538) (ws:=slab7538) (by decide +kernel) lo (by change k<7602; omega)

private def slab7602 : List ℕ := [16,21,15,59,17,16,323,15,21,17,16,22,15,0,17,16,113,15,22,17,16,23,15,112,17,16,111,15,23,17,16,34,15,35,17,16,21,15,52,17,16,33,15,21,17,16,22,15,591,17,16,141,15,22,17,16,23,15,57,17,16,0,15,23]
private theorem certify7602 {k : ℕ} (lo : 7602≤k) (hi : k≤7665) : indexRow k :=
  valid_slice (k:=7602) (ws:=slab7602) (by decide +kernel) lo (by change k<7666; omega)

private def slab7666 : List ℕ := [17,16,35,15,1043,17,16,21,15,41,17,16,69,15,21,17,16,22,15,39,17,16,34,15,22,17,16,23,15,322,17,16,33,15,23,17,16,70,15,249,17,16,21,15,34,17,16,71,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23,15]
private theorem certify7666 {k : ℕ} (lo : 7666≤k) (hi : k≤7729) : indexRow k :=
  valid_slice (k:=7666) (ws:=slab7666) (by decide +kernel) lo (by change k<7730; omega)

private def slab7730 : List ℕ := [131,17,16,214,15,23,17,16,59,15,41,17,16,21,15,35,17,16,125,15,21,17,16,22,15,57,17,16,923,15,22,17,16,23,15,34,17,16,94,15,23,17,16,112,15,33,17,16,21,15,268,17,16,51,15,21,17,16,22,15,129,17,16,52]
private theorem certify7730 {k : ℕ} (lo : 7730≤k) (hi : k≤7793) : indexRow k :=
  valid_slice (k:=7730) (ws:=slab7730) (by decide +kernel) lo (by change k<7794; omega)

private def slab7794 : List ℕ := [15,22,17,16,23,15,35,17,16,113,15,23,17,16,33,15,52,17,16,21,15,39,17,16,41,15,21,17,16,22,15,87,17,16,39,15,22,17,16,23,15,159,17,16,393,15,23,17,16,0,15,53,17,16,21,15,57,17,16,34,15,21,17,16]
private theorem certify7794 {k : ℕ} (lo : 7794≤k) (hi : k≤7857) : indexRow k :=
  valid_slice (k:=7794) (ws:=slab7794) (by decide +kernel) lo (by change k<7858; omega)

private def slab7858 : List ℕ := [22,15,0,17,16,33,15,22,17,16,23,15,41,17,16,291,15,23,17,16,52,15,39,17,16,21,15,33,17,16,35,15,21,17,16,22,15,52,17,16,1103,15,22,17,16,23,15,40,17,16,34,15,23,17,16,53,15,58,17,16,21,15,71,17]
private theorem certify7858 {k : ℕ} (lo : 7858≤k) (hi : k≤7921) : indexRow k :=
  valid_slice (k:=7858) (ws:=slab7858) (by decide +kernel) lo (by change k<7922; omega)

private def slab7922 : List ℕ := [16,94,15,21,17,16,22,15,34,17,16,70,15,22,17,16,23,15,33,17,16,35,15,23,17,16,41,15,0,17,16,21,15,177,17,16,39,15,21,17,16,22,15,35,17,16,293,15,22,17,16,23,15,327,17,16,881,15,23,17,16,40,15,34]
private theorem certify7922 {k : ℕ} (lo : 7922≤k) (hi : k≤7985) : indexRow k :=
  valid_slice (k:=7922) (ws:=slab7922) (by decide +kernel) lo (by change k<7986; omega)

private def slab7986 : List ℕ := [17,16,21,15,573,17,16,597,15,21,17,16,22,15,41,17,16,93,15,22,17,16,23,15,39,17,16,41,15,23,17,16,34,15,35,17,16,21,15,70,17,16,33,15,21,17,16,22,15,40,17,16,51,15,22,17,16,23,15,88,17,16,40,15]
private theorem certify7986 {k : ℕ} (lo : 7986≤k) (hi : k≤8049) : indexRow k :=
  valid_slice (k:=7986) (ws:=slab7986) (by decide +kernel) lo (by change k<8050; omega)

private def slab8050 : List ℕ := [23,17,16,35,15,51,17,16,21,15,411,17,16,303,15,21,17,16,22,15,123,17,16,34,15,22,17,16,23,15,59,17,16,33,15,23,17,16,39,15,773,17,16,21,15,34,17,16,0,15,21,17,16,22,15,33,17,16,35,15,22,17,16,23]
private theorem certify8050 {k : ℕ} (lo : 8050≤k) (hi : k≤8113) : indexRow k :=
  valid_slice (k:=8050) (ws:=slab8050) (by decide +kernel) lo (by change k<8114; omega)

private def slab8114 : List ℕ := [15,69,17,16,59,15,23,17,16,51,15,203,17,16,21,15,35,17,16,52,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23,15,34,17,16,39,15,23,17,16,93,15,33,17,16,21,15,40,17,16,53,15,21,17,16,22,15,59,17,16]
private theorem certify8114 {k : ℕ} (lo : 8114≤k) (hi : k≤8177) : indexRow k :=
  valid_slice (k:=8114) (ws:=slab8114) (by decide +kernel) lo (by change k<8178; omega)

private def slab8178 : List ℕ := [40,15,22,17,16,23,15,35,17,16,219,15,23,17,16,33,15,41,17,16,21,15,58,17,16,131,15,21,17,16,22,15,113,17,16,59,15,22,17,16,23,15,93,17,16,221,15,23,17,16,89,15,40,17,16,21,15,52,17,16,34,15,21,17]
private theorem certify8178 {k : ℕ} (lo : 8178≤k) (hi : k≤8241) : indexRow k :=
  valid_slice (k:=8178) (ws:=slab8178) (by decide +kernel) lo (by change k<8242; omega)

private def slab8242 : List ℕ := [16,22,15,183,17,16,33,15,22,17,16,23,15,70,17,16,124,15,23,17,16,129,15,71,17,16,21,15,33,17,16,35,15,21,17,16,22,15,161,17,16,39,15,22,17,16,23,15,160,17,16,34,15,23,17,16,0,15,310,17,16,21,15,305]
private theorem certify8242 {k : ℕ} (lo : 8242≤k) (hi : k≤8305) : indexRow k :=
  valid_slice (k:=8242) (ws:=slab8242) (by decide +kernel) lo (by change k<8306; omega)

private def slab8306 : List ℕ := [17,16,40,15,21,17,16,22,15,34,17,16,87,15,22,17,16,23,15,33,17,16,35,15,23,17,16,58,15,39,17,16,21,15,124,17,16,160,15,21,17,16,22,15,35,17,16,1643,15,22,17,16,23,15,40,17,16,57,15,23,17,16,69,15]
private theorem certify8306 {k : ℕ} (lo : 8306≤k) (hi : k≤8369) : indexRow k :=
  valid_slice (k:=8306) (ws:=slab8306) (by decide +kernel) lo (by change k<8370; omega)

private def slab8370 : List ℕ := [34,17,16,21,15,93,17,16,51,15,21,17,16,22,15,0,17,16,52,15,22,17,16,23,15,51,17,16,123,15,23,17,16,34,15,35,17,16,21,15,130,17,16,33,15,21,17,16,22,15,57,17,16,53,15,22,17,16,23,15,521,17,16,251]
private theorem certify8370 {k : ℕ} (lo : 8370≤k) (hi : k≤8433) : indexRow k :=
  valid_slice (k:=8370) (ws:=slab8370) (by decide +kernel) lo (by change k<8434; omega)

private def slab8434 : List ℕ := [15,23,17,16,35,15,53,17,16,21,15,125,17,16,95,15,21,17,16,22,15,41,17,16,34,15,22,17,16,23,15,39,17,16,33,15,23,17,16,52,15,633,17,16,21,15,34,17,16,69,15,21,17,16,22,15,33,17,16,35,15,22,17,16]
private theorem certify8434 {k : ℕ} (lo : 8434≤k) (hi : k≤8497) : indexRow k :=
  valid_slice (k:=8434) (ws:=slab8434) (by decide +kernel) lo (by change k<8498; omega)

private def slab8498 : List ℕ := [23,15,143,17,16,40,15,23,17,16,53,15,95,17,16,21,15,35,17,16,71,15,21,17,16,22,15,53,17,16,0,15,22,17,16,23,15,34,17,16,88,15,23,17,16,39,15,33,17,16,21,15,87,17,16,57,15,21,17,16,22,15,418,17]
private theorem certify8498 {k : ℕ} (lo : 8498≤k) (hi : k≤8561) : indexRow k :=
  valid_slice (k:=8498) (ws:=slab8498) (by decide +kernel) lo (by change k<8562; omega)

private def slab8562 : List ℕ := [16,573,15,22,17,16,23,15,35,17,16,239,15,23,17,16,33,15,58,17,16,21,15,41,17,16,221,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23,15,89,17,16,39,15,23,17,16,1205,15,202,17,16,21,15,40,17,16,34,15,21]
private theorem certify8562 {k : ℕ} (lo : 8562≤k) (hi : k≤8625) : indexRow k :=
  valid_slice (k:=8562) (ws:=slab8562) (by decide +kernel) lo (by change k<8626; omega)

private def slab8626 : List ℕ := [17,16,22,15,159,17,16,33,15,22,17,16,23,15,141,17,16,52,15,23,17,16,57,15,41,17,16,21,15,33,17,16,35,15,21,17,16,22,15,95,17,16,124,15,22,17,16,23,15,58,17,16,34,15,23,17,16,88,15,40,17,16,21,15]
private theorem certify8626 {k : ℕ} (lo : 8626≤k) (hi : k≤8689) : indexRow k :=
  valid_slice (k:=8626) (ws:=slab8626) (by decide +kernel) lo (by change k<8690; omega)

private def slab8690 : List ℕ := [69,17,16,129,15,21,17,16,22,15,34,17,16,237,15,22,17,16,23,15,33,17,16,35,15,23,17,16,51,15,269,17,16,21,15,39,17,16,41,15,21,17,16,22,15,35,17,16,39,15,22,17,16,23,15,52,17,16,71,15,23,17,16,87]
private theorem certify8690 {k : ℕ} (lo : 8690≤k) (hi : k≤8753) : indexRow k :=
  valid_slice (k:=8690) (ws:=slab8690) (by decide +kernel) lo (by change k<8754; omega)

private def slab8754 : List ℕ := [15,34,17,16,21,15,94,17,16,40,15,21,17,16,22,15,58,17,16,125,15,22,17,16,23,15,41,17,16,59,15,23,17,16,34,15,35,17,16,21,15,203,17,16,33,15,21,17,16,22,15,69,17,16,58,15,22,17,16,23,15,40,17,16]
private theorem certify8754 {k : ℕ} (lo : 8754≤k) (hi : k≤8817) : indexRow k :=
  valid_slice (k:=8754) (ws:=slab8754) (by decide +kernel) lo (by change k<8818; omega)

private def slab8818 : List ℕ := [471,15,23,17,16,35,15,412,17,16,21,15,52,17,16,0,15,21,17,16,22,15,59,17,16,34,15,22,17,16,23,15,184,17,16,33,15,23,17,16,41,15,311,17,16,21,15,34,17,16,39,15,21,17,16,22,15,33,17,16,35,15,22,17]
private theorem certify8818 {k : ℕ} (lo : 8818≤k) (hi : k≤8881) : indexRow k :=
  valid_slice (k:=8818) (ws:=slab8818) (by decide +kernel) lo (by change k<8882; omega)

private def slab8882 : List ℕ := [16,23,15,267,17,16,51,15,23,17,16,40,15,57,17,16,21,15,35,17,16,58,15,21,17,16,22,15,41,17,16,95,15,22,17,16,23,15,34,17,16,41,15,23,17,16,0,15,33,17,16,21,15,59,17,16,293,15,21,17,16,22,15,40]
private theorem certify8882 {k : ℕ} (lo : 8882≤k) (hi : k≤8945) : indexRow k :=
  valid_slice (k:=8882) (ws:=slab8882) (by decide +kernel) lo (by change k<8946; omega)

private def slab8946 : List ℕ := [17,16,159,15,22,17,16,23,15,35,17,16,40,15,23,17,16,33,15,1961,17,16,21,15,143,17,16,51,15,21,17,16,22,15,0,17,16,52,15,22,17,16,23,15,51,17,16,934,15,23,17,16,39,15,52,17,16,21,15,213,17,16,34,15]
private theorem certify8946 {k : ℕ} (lo : 8946≤k) (hi : k≤9009) : indexRow k :=
  valid_slice (k:=8946) (ws:=slab8946) (by decide +kernel) lo (by change k<9010; omega)

private def slab9010 : List ℕ := [21,17,16,22,15,754,17,16,33,15,22,17,16,23,15,0,17,16,57,15,23,17,16,179,15,53,17,16,21,15,33,17,16,35,15,21,17,16,22,15,39,17,16,41,15,22,17,16,23,15,70,17,16,34,15,23,17,16,52,15,71,17,16,21]
private theorem certify9010 {k : ℕ} (lo : 9010≤k) (hi : k≤9073) : indexRow k :=
  valid_slice (k:=9010) (ws:=slab9010) (by decide +kernel) lo (by change k<9074; omega)

private def slab9074 : List ℕ := [15,40,17,16,124,15,21,17,16,22,15,34,17,16,40,15,22,17,16,23,15,33,17,16,35,15,23,17,16,53,15,41,17,16,21,15,141,17,16,185,15,21,17,16,22,15,35,17,16,57,15,22,17,16,23,15,87,17,16,0,15,23,17,16]
private theorem certify9074 {k : ℕ} (lo : 9074≤k) (hi : k≤9137) : indexRow k :=
  valid_slice (k:=9074) (ws:=slab9074) (by decide +kernel) lo (by change k<9138; omega)

private def slab9138 : List ℕ := [160,15,34,17,16,21,15,111,17,16,393,15,21,17,16,22,15,184,17,16,143,15,22,17,16,23,15,269,17,16,473,15,23,17,16,34,15,35,17,16,21,15,39,17,16,33,15,21,17,16,22,15,201,17,16,39,15,22,17,16,23,15,340,17]
private theorem certify9138 {k : ℕ} (lo : 9138≤k) (hi : k≤9201) : indexRow k :=
  valid_slice (k:=9138) (ws:=slab9138) (by decide +kernel) lo (by change k<9202; omega)

private def slab9202 : List ℕ := [16,0,15,23,17,16,35,15,179,17,16,21,15,0,17,16,40,15,21,17,16,22,15,94,17,16,34,15,22,17,16,23,15,41,17,16,33,15,23,17,16,89,15,39,17,16,21,15,34,17,16,112,15,21,17,16,22,15,33,17,16,35,15,22]
private theorem certify9202 {k : ℕ} (lo : 9202≤k) (hi : k≤9265) : indexRow k :=
  valid_slice (k:=9202) (ws:=slab9202) (by decide +kernel) lo (by change k<9266; omega)

private def slab9266 : List ℕ := [17,16,23,15,40,17,16,53,15,23,17,16,131,15,580,17,16,21,15,35,17,16,69,15,21,17,16,22,15,129,17,16,141,15,22,17,16,23,15,34,17,16,329,15,23,17,16,41,15,33,17,16,21,15,113,17,16,39,15,21,17,16,22,15]
private theorem certify9266 {k : ℕ} (lo : 9266≤k) (hi : k≤9329) : indexRow k :=
  valid_slice (k:=9266) (ws:=slab9266) (by decide +kernel) lo (by change k<9330; omega)

private def slab9330 : List ℕ := [51,17,16,87,15,22,17,16,23,15,35,17,16,183,15,23,17,16,33,15,88,17,16,21,15,815,17,16,53,15,21,17,16,22,15,41,17,16,238,15,22,17,16,23,15,39,17,16,41,15,23,17,16,328,15,0,17,16,21,15,309,17,16,34]
private theorem certify9330 {k : ℕ} (lo : 9330≤k) (hi : k≤9393) : indexRow k :=
  valid_slice (k:=9330) (ws:=slab9330) (by decide +kernel) lo (by change k<9394; omega)

private def slab9394 : List ℕ := [15,21,17,16,22,15,40,17,16,33,15,22,17,16,23,15,59,17,16,40,15,23,17,16,185,15,87,17,16,21,15,33,17,16,35,15,21,17,16,22,15,58,17,16,71,15,22,17,16,23,15,0,17,16,34,15,23,17,16,39,15,250,17,16]
private theorem certify9394 {k : ℕ} (lo : 9394≤k) (hi : k≤9457) : indexRow k :=
  valid_slice (k:=9394) (ws:=slab9394) (by decide +kernel) lo (by change k<9458; omega)

private def slab9458 : List ℕ := [21,15,53,17,16,0,15,21,17,16,22,15,34,17,16,58,15,22,17,16,23,15,33,17,16,35,15,23,17,16,124,15,142,17,16,21,15,41,17,16,491,15,21,17,16,22,15,35,17,16,41,15,22,17,16,23,15,111,17,16,39,15,23,17]
private theorem certify9458 {k : ℕ} (lo : 9458≤k) (hi : k≤9521) : indexRow k :=
  valid_slice (k:=9458) (ws:=slab9458) (by decide +kernel) lo (by change k<9522; omega)

private def slab9522 : List ℕ := [16,995,15,34,17,16,21,15,40,17,16,89,15,21,17,16,22,15,185,17,16,40,15,22,17]
private theorem certify9522 {k : ℕ} (lo : 9522≤k) (hi : k≤9546) : indexRow k :=
  valid_slice (k:=9522) (ws:=slab9522) (by decide +kernel) lo (by change k<9547; omega)

theorem bound_nineteen_rows {z : ℕ} (lo : 26029≤z) (hi : z<57279) (mod : z%3=1)
    (zp : z.Prime) (p1 : (2*z-1).Prime) (p4 : (8*z-1).Prime) : NineteenRow z := by
  have odd:=Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  let k:=z/6
  have eq : 6*k+1=z := by dsimp [k]; omega
  have l : 4338≤k := by omega
  have h : k≤9546 := by omega
  have val : indexRow k := by
    by_cases t6962 : k<6962
    · by_cases t5618 : k<5618
      · by_cases t4978 : k<4978
        · by_cases t4658 : k<4658
          · by_cases t4466 : k<4466
            · by_cases t4402 : k<4402
              · exact certify4338 (by omega) (by omega)
              · exact certify4402 (by omega) (by omega)
            · by_cases t4530 : k<4530
              · exact certify4466 (by omega) (by omega)
              · by_cases t4594 : k<4594
                · exact certify4530 (by omega) (by omega)
                · exact certify4594 (by omega) (by omega)
          · by_cases t4786 : k<4786
            · by_cases t4722 : k<4722
              · exact certify4658 (by omega) (by omega)
              · exact certify4722 (by omega) (by omega)
            · by_cases t4850 : k<4850
              · exact certify4786 (by omega) (by omega)
              · by_cases t4914 : k<4914
                · exact certify4850 (by omega) (by omega)
                · exact certify4914 (by omega) (by omega)
        · by_cases t5298 : k<5298
          · by_cases t5106 : k<5106
            · by_cases t5042 : k<5042
              · exact certify4978 (by omega) (by omega)
              · exact certify5042 (by omega) (by omega)
            · by_cases t5170 : k<5170
              · exact certify5106 (by omega) (by omega)
              · by_cases t5234 : k<5234
                · exact certify5170 (by omega) (by omega)
                · exact certify5234 (by omega) (by omega)
          · by_cases t5426 : k<5426
            · by_cases t5362 : k<5362
              · exact certify5298 (by omega) (by omega)
              · exact certify5362 (by omega) (by omega)
            · by_cases t5490 : k<5490
              · exact certify5426 (by omega) (by omega)
              · by_cases t5554 : k<5554
                · exact certify5490 (by omega) (by omega)
                · exact certify5554 (by omega) (by omega)
      · by_cases t6258 : k<6258
        · by_cases t5938 : k<5938
          · by_cases t5746 : k<5746
            · by_cases t5682 : k<5682
              · exact certify5618 (by omega) (by omega)
              · exact certify5682 (by omega) (by omega)
            · by_cases t5810 : k<5810
              · exact certify5746 (by omega) (by omega)
              · by_cases t5874 : k<5874
                · exact certify5810 (by omega) (by omega)
                · exact certify5874 (by omega) (by omega)
          · by_cases t6066 : k<6066
            · by_cases t6002 : k<6002
              · exact certify5938 (by omega) (by omega)
              · exact certify6002 (by omega) (by omega)
            · by_cases t6130 : k<6130
              · exact certify6066 (by omega) (by omega)
              · by_cases t6194 : k<6194
                · exact certify6130 (by omega) (by omega)
                · exact certify6194 (by omega) (by omega)
        · by_cases t6578 : k<6578
          · by_cases t6386 : k<6386
            · by_cases t6322 : k<6322
              · exact certify6258 (by omega) (by omega)
              · exact certify6322 (by omega) (by omega)
            · by_cases t6450 : k<6450
              · exact certify6386 (by omega) (by omega)
              · by_cases t6514 : k<6514
                · exact certify6450 (by omega) (by omega)
                · exact certify6514 (by omega) (by omega)
          · by_cases t6770 : k<6770
            · by_cases t6642 : k<6642
              · exact certify6578 (by omega) (by omega)
              · by_cases t6706 : k<6706
                · exact certify6642 (by omega) (by omega)
                · exact certify6706 (by omega) (by omega)
            · by_cases t6834 : k<6834
              · exact certify6770 (by omega) (by omega)
              · by_cases t6898 : k<6898
                · exact certify6834 (by omega) (by omega)
                · exact certify6898 (by omega) (by omega)
    · by_cases t8242 : k<8242
      · by_cases t7602 : k<7602
        · by_cases t7282 : k<7282
          · by_cases t7090 : k<7090
            · by_cases t7026 : k<7026
              · exact certify6962 (by omega) (by omega)
              · exact certify7026 (by omega) (by omega)
            · by_cases t7154 : k<7154
              · exact certify7090 (by omega) (by omega)
              · by_cases t7218 : k<7218
                · exact certify7154 (by omega) (by omega)
                · exact certify7218 (by omega) (by omega)
          · by_cases t7410 : k<7410
            · by_cases t7346 : k<7346
              · exact certify7282 (by omega) (by omega)
              · exact certify7346 (by omega) (by omega)
            · by_cases t7474 : k<7474
              · exact certify7410 (by omega) (by omega)
              · by_cases t7538 : k<7538
                · exact certify7474 (by omega) (by omega)
                · exact certify7538 (by omega) (by omega)
        · by_cases t7922 : k<7922
          · by_cases t7730 : k<7730
            · by_cases t7666 : k<7666
              · exact certify7602 (by omega) (by omega)
              · exact certify7666 (by omega) (by omega)
            · by_cases t7794 : k<7794
              · exact certify7730 (by omega) (by omega)
              · by_cases t7858 : k<7858
                · exact certify7794 (by omega) (by omega)
                · exact certify7858 (by omega) (by omega)
          · by_cases t8050 : k<8050
            · by_cases t7986 : k<7986
              · exact certify7922 (by omega) (by omega)
              · exact certify7986 (by omega) (by omega)
            · by_cases t8114 : k<8114
              · exact certify8050 (by omega) (by omega)
              · by_cases t8178 : k<8178
                · exact certify8114 (by omega) (by omega)
                · exact certify8178 (by omega) (by omega)
      · by_cases t8882 : k<8882
        · by_cases t8562 : k<8562
          · by_cases t8370 : k<8370
            · by_cases t8306 : k<8306
              · exact certify8242 (by omega) (by omega)
              · exact certify8306 (by omega) (by omega)
            · by_cases t8434 : k<8434
              · exact certify8370 (by omega) (by omega)
              · by_cases t8498 : k<8498
                · exact certify8434 (by omega) (by omega)
                · exact certify8498 (by omega) (by omega)
          · by_cases t8690 : k<8690
            · by_cases t8626 : k<8626
              · exact certify8562 (by omega) (by omega)
              · exact certify8626 (by omega) (by omega)
            · by_cases t8754 : k<8754
              · exact certify8690 (by omega) (by omega)
              · by_cases t8818 : k<8818
                · exact certify8754 (by omega) (by omega)
                · exact certify8818 (by omega) (by omega)
        · by_cases t9202 : k<9202
          · by_cases t9010 : k<9010
            · by_cases t8946 : k<8946
              · exact certify8882 (by omega) (by omega)
              · exact certify8946 (by omega) (by omega)
            · by_cases t9074 : k<9074
              · exact certify9010 (by omega) (by omega)
              · by_cases t9138 : k<9138
                · exact certify9074 (by omega) (by omega)
                · exact certify9138 (by omega) (by omega)
          · by_cases t9394 : k<9394
            · by_cases t9266 : k<9266
              · exact certify9202 (by omega) (by omega)
              · by_cases t9330 : k<9330
                · exact certify9266 (by omega) (by omega)
                · exact certify9330 (by omega) (by omega)
            · by_cases t9458 : k<9458
              · exact certify9394 (by omega) (by omega)
              · by_cases t9522 : k<9522
                · exact certify9458 (by omega) (by omega)
                · exact certify9522 (by omega) (by omega)
  unfold indexRow at val
  rw [eq] at val
  exact val zp p1 p4

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

theorem nineteen_actual_iff {n b t : ℕ} {S : Finset ℕ} (input : Physical n S) (rank : S.card=4)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) (rm : 7340033∈S) (bm : b∈S) (odd : Odd t) :
    7340033∣b^(2^19*t)+1 ↔ b∈alwaysNineteen ∨ (b=Q ∨ b∈sevenNineteen) ∧ t%14=7 := by
  by_cases self : b=7340033
  · subst b
    have tpos := odd.pos
    have powdiv : 7340033∣7340033^(2^19*t) := dvd_pow_self _ (Nat.mul_pos (by decide) tpos).ne'
    constructor
    · intro hit
      exact ((by decide : ¬7340033∣1) ((Nat.dvd_add_iff_right powdiv).mpr hit)).elim
    · rintro (member|⟨which,_⟩)
      · exact ((by decide +kernel : 7340033∉alwaysNineteen) member).elim
      · rcases which with eq|m
        · exact ((by decide : (7340033:ℕ)≠Q) eq).elim
        · exact ((by decide +kernel : 7340033∉sevenNineteen) m).elim
  obtain ⟨z,zm,lo,hi,mod,pair,shape⟩ := sole_center_at_nineteen input rank full rm
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  have table : NineteenRow b := by
    rw [shape] at bm
    rcases mem_insert.mp bm with eq|rest
    · exact (self eq).elim
    · rcases mem_insert.mp rest with rfl|cores
      · exact bound_nineteen_rows lo hi mod ((input.2.1 _).mp zm).1 (data _ pair.1).1 (data _ pair.2).1
      · rcases mem_insert.mp cores with rfl|q
        · decide +kernel
        · obtain rfl:=mem_singleton.mp q
          decide +kernel
  rw [nineteen_row_iff table]
  simp only [Nat.odd_iff.mp odd,and_true]

theorem actual_high_classification {n b r s t : ℕ} {S : Finset ℕ} (input : Physical n S)
    (rank : S.card=4) (full : ∀p∈remaining n S,∃u∈S,u∣p+1) (bm : b∈S) (rm : r∈S)
    (high : 19≤ s) (odd : Odd t) (hit : r∣b^(2^s*t)+1) :
    r=7340033 ∧ s=19 ∧ (b∈alwaysNineteen ∨ (b=Q ∨ b∈sevenNineteen) ∧ t%14=7) := by
  obtain ⟨rv,sv⟩ := rank_four_high_receiver input rank full rm high (dvd_mul_right _ _) hit
  subst r
  subst s
  exact ⟨rfl,rfl,(nineteen_actual_iff input rank full rm bm odd).mp hit⟩

end OMA.Large128.Shared19423

end
