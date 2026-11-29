import OrdinarySupplierCover19423

/-! # Zwei gewöhnliche Nachfolger derselben wiederholten Primzahl

Vollständige Versorgung erzwingt eine Quelle u außerhalb der zwei Fermatprimzahlen,
für die 2u−1 und 8u−1 beide gewöhnliche Primzahlen sind. Diese Quellen haben eine
Kehrwertsumme über 1/57279. Der Primteiler 8u−1 erzwingt eine weitere Quelle von
ungeradem Exponenten oder einen gewöhnlichen Primteiler ab 10411549999.
Bei Rang vier sind sämtliche wiederholten Primteiler gemeinsam beschränkt. -/

section

namespace OMA.Large128.Shared19423
open Finset

def paired (T : Finset ℕ) (u : ℕ) := 2*u-1∈T ∧ 8*u-1∈T
instance (T : Finset ℕ) (u : ℕ) : Decidable (paired T u) := by unfold paired; infer_instance

theorem pair_caps {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S) :
    let T:=remaining n S
    let m:=∑p∈recipients T u,1/(p:ℚ)
    m≤(135/100)/((2*u-1:ℕ):ℚ) ∧ (¬paired T u → m≤(11/10)/((2*u-1:ℕ):ℚ)) := by
  let T:=remaining n S
  let m:=∑p∈recipients T u,1/(p:ℚ)
  let c:ℚ:=((2*u-1:ℕ):ℚ)
  have floor := (input.2.2.1 u um).1
  have up:=((input.2.1 u).mp um).1
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  have cpos : 0<c := by dsimp only [c]; exact_mod_cast (show 0<2*u-1 by omega)
  have third {j : ℕ} (div : 3∣2*u*j-1) : 2*u*j-1∉T := by
    intro pm
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three (data _ pm).1).mp div
    have := (data _ pm).2
    omega
  have test (H : Finset ℕ) (sm : ∀j∈H,SmallCofactor j) (miss : ∀j∈H,2*u*j-1∉T)
      (B : ℚ) (num : 20106/10000-(∑j∈H,1/(j:ℚ))≤B) : m≤B/c :=
    (omitted_fiber input um sm miss).trans (div_le_div_of_nonneg_right num cpos.le)
  by_cases mod : u%3=1
  · refine ⟨test {2,8,32,128} (by decide +kernel) ?_ _ (by decide +kernel),?_⟩
    · intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl|rfl <;> apply third <;> omega
    · intro notboth
      by_cases first : 2*u-1∈T
      · apply test {2,4,8,32,128} (by decide +kernel) _ _ (by decide +kernel)
        intro j jm
        simp only [mem_insert,mem_singleton] at jm
        rcases jm with rfl|rfl|rfl|rfl|rfl
        · apply third; omega
        · rw [show 2*u*4=8*u by omega]
          exact fun sec => notboth ⟨first,sec⟩
        · apply third; omega
        · apply third; omega
        · apply third; omega
      · apply test {1,2} (by decide +kernel) _ _ (by decide +kernel)
        intro j jm
        simp only [mem_insert,mem_singleton] at jm
        rcases jm with rfl|rfl
        · simpa only [mul_one] using first
        · apply third; omega
  · have d3 : ¬3∣u := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp d; omega
    have mod2 : u%3=2 := by omega
    have small : m≤(11/10)/c := test {1,4} (by decide +kernel) (by
      intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl <;> apply third <;> omega) _ (by decide +kernel)
    exact ⟨small.trans (div_le_div_of_nonneg_right (by norm_num) cpos.le),fun _ => small⟩

private theorem support_weight {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    (∑u∈S,1/(u:ℚ))≤1/25000 := by
  have lower (A : Finset ℕ) : 1+5*(∑u∈A,1/(u:ℚ))≤∏u∈A,(1+5/(u:ℚ)) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert u A fresh ih =>
      rw [sum_insert fresh,prod_insert fresh]
      have i:=mul_le_mul_of_nonneg_left ih (by positivity : (0:ℚ)≤1+5/u)
      have nn : (0:ℚ)≤(1/(u:ℚ))*(∑r∈A,1/(r:ℚ)) := by positivity
      rw [show 5/(u:ℚ)=5*(1/(u:ℚ)) by ring] at i ⊢
      linarith only [nn,i]
  have thin:=input.2.2.2.2.2.2.1
  have cap:=(lower S).trans thin
  linarith

def pairedSupport (n : ℕ) (S : Finset ℕ) := S.filter (paired (remaining n S))

theorem paired_mass {n : ℕ} {S : Finset ℕ} (input : Physical n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    (1:ℚ)/57279<∑u∈pairedSupport n S\{P,Q},1/(u:ℚ) := by
  let T:=remaining n S
  let f (u : ℕ):=∑p∈recipients T u,1/(p:ℚ)
  let g:ℚ:=25000/49999
  have point (u : ℕ) (um : u∈S) :
      f u≤(11/10)*g*(1/(u:ℚ))+(1/4)*g*(if paired T u then 1/(u:ℚ) else 0) := by
    obtain ⟨big,low⟩ := pair_caps input um
    have ub:=(input.2.2.1 u um).1
    have uq : (25000:ℚ)≤u := by exact_mod_cast ub
    have cc : ((2*u-1:ℕ):ℚ)=2*(u:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1≤2*u)]
      push_cast
      rfl
    have comparison : 1/((2*u-1:ℕ):ℚ)≤g*(1/(u:ℚ)) := by
      have uqpos : 0<(u:ℚ) := by linarith
      rw [cc,show g*(1/(u:ℚ))=25000/(49999*u) by dsimp [g]; ring,
        div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    by_cases pair : paired T u
    · rw [if_pos pair]
      calc
        f u ≤ (135/100)/((2*u-1:ℕ):ℚ) := big
        _ = (135/100)*(1/((2*u-1:ℕ):ℚ)) := by ring
        _ ≤ (135/100)*(g*(1/(u:ℚ))) := mul_le_mul_of_nonneg_left comparison (by norm_num)
        _ = _ := by ring
    · rw [if_neg pair, mul_zero,add_zero]
      calc
        f u ≤ (11/10)/((2*u-1:ℕ):ℚ) := low pair
        _ = (11/10)*(1/((2*u-1:ℕ):ℚ)) := by ring
        _ ≤ (11/10)*(g*(1/(u:ℚ))) := mul_le_mul_of_nonneg_left comparison (by norm_num)
        _ = _ := by ring
  have total:=(residual_reciprocals input).trans ((covered_mass full).trans (sum_le_sum point))
  rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_filter] at total
  let V:=pairedSupport n S
  let C:Finset ℕ:={P,Q}
  change reciprocalFloor≤(11/10)*g*(∑u∈S,1/(u:ℚ))+(1/4)*g*(∑u∈V,1/(u:ℚ)) at total
  have cap:=support_weight input
  have eq:=sum_sdiff (inter_subset_left (s₁:=V) (s₂:=C)) (f:=fun u : ℕ => 1/(u:ℚ))
  have rem : V\(V∩C)=V\C := by ext u; simp
  rw [rem] at eq
  have coreSum := sum_le_sum_of_subset_of_nonneg (f:=fun u : ℕ => 1/(u:ℚ))
    (inter_subset_right (s₁:=V) (s₂:=C)) (fun _ _ _ => by positivity)
  have tiny : (∑u∈C,1/(u:ℚ))≤1/1000000000000000 := by decide +kernel
  have dec:=coreSum.trans tiny
  change (1:ℚ)/57279<∑u∈V\C,1/(u:ℚ)
  dsimp [g,reciprocalFloor] at total
  linarith only [total,cap,eq,dec]

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

theorem paired_floor {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S)
    (pair : paired (remaining n S) u) : 26029≤u := by
  have floor:=(input.2.2.1 u um).1
  have up:=((input.2.1 u).mp um).1
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  have no3 : ¬3∣u := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp d; omega
  have mod : u%3=1 := by
    by_contra ne
    have m : u%3=2 := by omega
    have dv : 3∣2*u-1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (data _ pair.1).1).mp dv
    omega
  by_contra! small
  have low : 25843≤u := by
    by_contra! tooSmall
    have c1 : ((2*u-1:ℕ):ℚ)≤51683 := by exact_mod_cast (show 2*u-1≤51683 by omega)
    have c4 : ((8*u-1:ℕ):ℚ)≤206735 := by exact_mod_cast (show 8*u-1≤206735 by omega)
    have pos1 : 0<((2*u-1:ℕ):ℚ) := by exact_mod_cast (show 0<2*u-1 by omega)
    have pos4 : 0<((8*u-1:ℕ):ℚ) := by exact_mod_cast (show 0<8*u-1 by omega)
    have vals:=add_le_add (div_le_div_of_nonneg_left zero_le_one pos1 c1)
      (div_le_div_of_nonneg_left zero_le_one pos4 c4)
    have sites : ({2*u-1,8*u-1}:Finset ℕ)⊆remaining n S :=
      insert_subset_iff.mpr ⟨pair.1,singleton_subset_iff.mpr pair.2⟩
    have cap:=reciprocal_subset input sites
    rw [sum_insert (by simpa only [mem_singleton] using (show 2*u-1≠8*u-1 by omega)),sum_singleton] at cap
    exact (by decide +kernel : ¬(1:ℚ)/51683+1/206735≤241853/10000000000) (vals.trans cap)
  have which:=three_prime_sieve low (by omega) mod up (data _ pair.1).1 (data _ pair.2).1
  omega

theorem paired_front {n : ℕ} {S : Finset ℕ} (input : Physical n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    ∃u∈S\{P,Q},u%3=1 ∧ u<57279*(pairedSupport n S\{P,Q}).card ∧ u<P ∧
      (2*u-1)∈remaining n S ∧ (8*u-1)∈remaining n S ∧
      2+binaryCost n u+repeatedCost n u S≤n.factorization u := by
  let V:=pairedSupport n S\{P,Q}
  let T:=remaining n S
  have mass : (1:ℚ)/57279<∑u∈V,1/(u:ℚ) := paired_mass input full
  have exists_small : ∃u∈V,u<57279*V.card := by
    by_contra! large
    have card : 0<V.card := by
      by_contra! zero
      have empty : V=∅:=card_eq_zero.mp (by omega)
      rw [empty,sum_empty] at mass
      norm_num at mass
    have pos : 0<(V.card:ℚ) := by exact_mod_cast card
    have term (u : ℕ) (um : u∈V) : 1/(u:ℚ)≤1/(57279*(V.card:ℚ)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact_mod_cast large u um
    have cap:=sum_le_sum term
    rw [sum_const,nsmul_eq_mul,show (V.card:ℚ)*(1/(57279*V.card))=1/57279 by field_simp] at cap
    exact (not_lt_of_ge cap) mass
  obtain ⟨u,um,cut⟩ := exists_small
  obtain ⟨pair,no⟩ := mem_sdiff.mp um
  obtain ⟨uS,p1,p4⟩ := mem_filter.mp pair
  have floor := (input.2.2.1 u uS).1
  have up:=((input.2.1 u).mp uS).1
  obtain ⟨_,high,_,_,_,_,_,data,_,_,_⟩ := structural input
  have mod : u%3=1 := by
    have no3 : ¬3∣u := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three up).mp d; omega
    by_contra ne
    have value : u%3=2 := by omega
    have div : 3∣2*u-1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (data _ p1).1).mp div
    omega
  have sub : V⊆S:=sdiff_subset.trans (filter_subset _ _)
  have abs:=cut.trans_le (Nat.mul_le_mul_left _ ((card_le_card sub).trans high))
  have limit : u<P := abs.trans (by decide +kernel)
  have pairsub : ({2*u-1,8*u-1}:Finset ℕ)⊆recipients T u := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨p1,?_⟩,singleton_subset_iff.mpr (mem_filter.mpr ⟨p4,?_⟩)⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact dvd_mul_left _ _
    · rw [Nat.sub_add_cancel (by omega)]
      exact dvd_mul_left _ _
  have two:=card_le_card pairsub
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using (show 2*u-1≠8*u-1 by omega)),card_singleton] at two
  have enough:=two.trans (degree_available input uS)
  have eq:=exact_budget input uS
  unfold available at enough
  exact ⟨u,mem_sdiff.mpr ⟨uS,no⟩,mod,cut,limit,p1,p4,by omega⟩

theorem registered_paired_front {n : ℕ} {S : Finset ℕ} (reg : registered n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    ∃u∈S\{P,Q},u%3=1 ∧ u<57279*(pairedSupport n S\{P,Q}).card ∧ u<P ∧
      (2*u-1)∈remaining n S ∧ (8*u-1)∈remaining n S ∧
      2+binaryCost n u+repeatedCost n u S≤n.factorization u := by
  obtain ⟨h,hs,size,fd,rem,adm,_,thin,pS,_,_,_,qS,_,_,_,_,_,loc,off,hit⟩ := reg
  exact paired_front ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩ full

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

theorem rank_four_support {n : ℕ} {S : Finset ℕ} (input : Physical n S) (four : S.card=4)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    ∃z v : ℕ,z≠v ∧ z.Prime ∧ v.Prime ∧ 25000≤z ∧ z≤83142 ∧ 25000≤v ∧ v≤9050000 ∧
      S=insert v {z,P,Q} ∧ (paired (remaining n S) z ∨ paired (remaining n S) v) := by
  obtain ⟨z,zm,zc,_,v,vm,vc,_⟩ := two_small_suppliers input full
  obtain ⟨zs,zo⟩ := mem_sdiff.mp zm
  obtain ⟨vS,vo⟩ := mem_sdiff.mp vm
  have pS:=input.2.2.2.2.2.2.2.1
  have qS:=input.2.2.2.2.2.2.2.2.1
  have sub : insert v {z,P,Q}⊆S := insert_subset_iff.mpr ⟨vS,insert_subset_iff.mpr
    ⟨zs,insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩⟩⟩
  have size : (insert v ({z,P,Q}:Finset ℕ)).card=4 := by
    rw [card_insert_of_notMem vo,card_insert_of_notMem zo]
    decide
  have shape : S=insert v {z,P,Q} := (eq_of_subset_of_card_le sub (by rw [size,four])).symm
  obtain ⟨u,um,_,_,_,p1,p4,_⟩ := paired_front input full
  have us:=(mem_sdiff.mp um).1
  have uo:=(mem_sdiff.mp um).2
  rw [shape] at us
  have which : paired (remaining n S) z ∨ paired (remaining n S) v := by
    rcases mem_insert.mp us with rfl|other
    · exact Or.inr ⟨p1,p4⟩
    · rcases mem_insert.mp other with rfl|core
      · exact Or.inl ⟨p1,p4⟩
      · exact (uo core).elim
  have ne : z≠v := fun eq => vo (eq ▸ mem_insert_self _ _)
  simp only [four] at zc vc
  exact ⟨z,v,ne,((input.2.1 z).mp zs).1,((input.2.1 v).mp vS).1,
    (input.2.2.1 z zs).1,zc,(input.2.2.1 v vS).1,vc,shape,which⟩

theorem finite_rank_four_supports :
    ∃L : Finset (Finset ℕ),∀n S,registered n S → S.card=4 →
      (∀p∈remaining n S,∃u∈S,u∣p+1) → S∈L := by
  refine ⟨(insert P (insert Q (range 9050001))).powerset,?_⟩
  intro n S reg four full
  obtain ⟨h,hs,size,fd,rem,adm,_,thin,pS,_,_,_,qS,_,_,_,_,_,loc,off,hit⟩ := reg
  have input : Physical n S := ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩
  obtain ⟨z,v,_,_,_,_,zc,_,vc,shape,_⟩ := rank_four_support input four full
  rw [mem_powerset,shape]
  intro u um
  simp only [mem_insert,mem_singleton] at um
  rcases um with rfl|rfl|rfl|rfl
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_range.mpr (by omega)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_range.mpr (by omega)))
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_self _ _)

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

theorem seven_source {u b e r : ℕ} (large : 1≤u) (eq : r=8*u-1) (rp : r.Prime)
    (dv : r∣b^e+1) : Odd e ∧ b≠2 ∧ b≠u ∧ ¬IsSquare (b:ZMod r) := by
  let : Fact r.Prime := ⟨rp⟩
  have r7 : r%8=7 := by omega
  have r3 : r%4=3 := by omega
  have rn : r≠2 := by omega
  have minus : ¬IsSquare (-1:ZMod r) := fun m => (ZMod.exists_sq_eq_neg_one_iff.mp m) r3
  have val : (b:ZMod r)^e+1=0 := by
    have cast:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using cast
  have eqpow : (b:ZMod r)^e=-1 := eq_neg_of_add_eq_zero_left val
  have nonsquare : ¬IsSquare (b:ZMod r) := fun sq => minus (eqpow ▸ sq.pow e)
  have odd : Odd e := by
    rcases Nat.even_or_odd e with ev|odd
    · obtain ⟨k,hk⟩ := ev
      apply False.elim
      apply minus
      rw [←eqpow,hk,pow_add]
      exact ⟨_,rfl⟩
    · exact odd
  have sq2 : IsSquare (2:ZMod r) := (ZMod.exists_sq_eq_two_iff rn).mpr (Or.inr r7)
  have natural : 8*u=r+1 := by omega
  have inverse : (2:ZMod r)^3*(u:ZMod r)=1 := by
    rw [show (2:ZMod r)^3=(8:ℕ) by norm_num,←Nat.cast_mul,natural,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_self,zero_add]
  have squ : IsSquare (u:ZMod r) := by
    obtain ⟨a,aa⟩ := sq2.pow 3
    refine ⟨a*(u:ZMod r),?_⟩
    rw [aa] at inverse
    calc
      _ = ((a*a)*(u:ZMod r))*u := by rw [inverse,one_mul]
      _ = _ := by ring
  exact ⟨odd,fun b2 => nonsquare (b2 ▸ sq2),fun bu => nonsquare (bu ▸ squ),nonsquare⟩

theorem paired_donor {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S)
    (pair : paired (remaining n S) u) (full : ∀p∈remaining n S,∃v∈S,v∣p+1) :
    let r:=8*u-1
    (∃b∈S,b≠u ∧ Odd (n.factorization b) ∧ ¬IsSquare (b:ZMod r) ∧ r∣b^n.factorization b+1) ∨
      (∃b∈remaining n S,10411549999≤b ∧ ∃v∈S,2*v*r∣b+1) := by
  let r:=8*u-1
  let T:=remaining n S
  have rm : r∈T := pair.2
  have ul:=paired_floor input um pair
  have details:=With19423.extras_data input.1 input.2.1 (mem_erase.mp rm).2
  obtain ⟨rp,r2,rn,re,_⟩ := details
  have rl : 208231≤r := by dsimp only [r]; omega
  have rOff : r∉S := (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp rm).2).1).2
  have divides : r∣∏b∈n.primeFactors,(1+b^n.factorization b) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul input.1]
    exact rn.trans (dvd_mul_left _ _)
  obtain ⟨b,bm,source⟩ := (rp.prime.dvd_finsetProd_iff _).mp divides
  rw [add_comm] at source
  obtain ⟨odd,b2,bu,square⟩ := seven_source (by omega : 1≤u) (by rfl : r=8*u-1) rp source
  by_cases bS : b∈S
  · exact Or.inl ⟨b,bS,bu,odd,square,source⟩
  have bn:=Nat.mem_primeFactors.mp bm
  have bp:=bn.1
  have ep:=bp.factorization_pos_of_dvd input.1.2.ne' bn.2.1
  have simple : n.factorization b=1 := by
    by_contra ne
    exact bS ((input.2.1 b).mpr ⟨bp,b2,(bp.pow_dvd_iff_le_factorization input.1.2.ne').mpr (by omega)⟩)
  rw [simple,pow_one] at source
  have one := Nat.le_of_dvd (Nat.succ_pos b) source
  have fixedSmall : ∀f∈Mass.fixed,f≤8191 := by decide +kernel
  have bf : b∉Mass.fixed := fun m => by have := fixedSmall b m; omega
  have bT : b∈T := mem_erase.mpr ⟨by omega,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨b2,bm⟩,bS⟩,bf⟩⟩
  obtain ⟨v,vm,dv⟩ := full b bT
  obtain ⟨vp,v2,_⟩ := (input.2.1 v).mp vm
  have vl:=(input.2.2.1 v vm).1
  have cop : v.Coprime (2*r) := vp.coprime_iff_not_dvd.mpr (fun d => (vp.dvd_mul.mp d).elim
    (fun d2 => v2 ((Nat.prime_dvd_prime_iff_eq vp Nat.prime_two).mp d2))
    (fun dr => rOff (((Nat.prime_dvd_prime_iff_eq vp rp).mp dr) ▸ vm)))
  have two:=With19423.twice_dvd bp b2 rp r2 source
  have total : 2*v*r∣b+1 := by
    rw [show 2*v*r=v*(2*r) by ring]
    exact cop.mul_dvd_of_dvd_of_dvd dv two
  have cutoff : 2*25000*208231≤b+1 := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 vl) rl).trans
    (Nat.le_of_dvd (Nat.succ_pos _) total)
  exact Or.inr ⟨b,bT,by omega,v,vm,total⟩

theorem registered_paired_donor {n : ℕ} {S : Finset ℕ} (reg : registered n S)
    (full : ∀p∈remaining n S,∃v∈S,v∣p+1) :
    ∃u∈S\{P,Q},26029≤u ∧ u<57279*(pairedSupport n S\{P,Q}).card ∧ paired (remaining n S) u ∧
      ((∃b∈S,b≠u ∧ Odd (n.factorization b) ∧ ¬IsSquare (b:ZMod (8*u-1)) ∧
        8*u-1∣b^n.factorization b+1) ∨
      (∃b∈remaining n S,10411549999≤b ∧ ∃v∈S,2*v*(8*u-1)∣b+1)) := by
  obtain ⟨h,hs,size,fd,rem,adm,_,thin,pS,_,_,_,qS,_,_,_,_,_,loc,off,hit⟩ := reg
  have input : Physical n S := ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩
  obtain ⟨u,um,_,bound,_,p1,p4,_⟩ := paired_front input full
  have pair : paired (remaining n S) u := ⟨p1,p4⟩
  exact ⟨u,um,paired_floor input (mem_sdiff.mp um).1 pair,bound,pair,
    paired_donor input (mem_sdiff.mp um).1 pair full⟩

end OMA.Large128.Shared19423

end
