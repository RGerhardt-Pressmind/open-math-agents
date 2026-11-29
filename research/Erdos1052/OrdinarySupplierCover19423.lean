import SupplierResidualDegrees19423

/-! # Gewöhnliche Nachfolger im Fall 19423

Für jede wiederholte Primzahl liegt die Summe der Kehrwerte ihrer gewöhnlichen
Empfänger unter 2407/100000000. Außerhalb der beiden Fermatquellen und einer
beliebigen dritten wiederholten Quelle liegt noch mehr als 1/9000000 Masse.
Bei genau drei wiederholten ungeraden Primzahlen ergibt das einen gewöhnlichen
Nachfolger ohne wiederholten Teiler. Vollständige Versorgung erfordert zwei
weitere tatsächlich belegte Quellen, die beide kleiner als die erste Fermatquelle sind.
Der letzte Satz verwendet die vollständigen registrierten Voraussetzungen. -/

section

namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

def reciprocalFloor : ℚ := 46973841/1942446973841

theorem residual_reciprocals {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    reciprocalFloor≤∑p∈remaining n S,1/(p:ℚ) := by
  let X:=remaining n S
  obtain ⟨_,_,_,mass,_,_,_,data,_,_,_⟩ := structural input
  by_contra! small
  have lt : (∑p∈X,1/(p:ℚ))<1 := small.trans (by norm_num [reciprocalFloor])
  have up:=OMA.WeightedLeaf128.product_from_sum X (fun p => 1/(p:ℚ)) (fun _ _ => by positivity) lt le_rfl
  have eq : (∏p∈X,(1+(p:ℚ))/p)=∏p∈X,(1+1/(p:ℚ)) := by
    refine prod_congr rfl ?_
    intro p pm
    have positive : 0<(p:ℚ) := by exact_mod_cast (data p pm).1.pos
    field_simp
    ring
  change (1942446973841:ℚ)/1942400000000≤∏p∈X,(1+(p:ℚ))/p at mass
  rw [eq] at mass
  have contradiction := mass.trans up
  rw [le_div_iff₀ (by linarith : 0<1-(∑p∈X,1/(p:ℚ)))] at contradiction
  change (∑p∈X,1/(p:ℚ))<46973841/1942446973841 at small
  linarith

def sourceCofactor (u p : ℕ) := (p+1)/(2*u)

theorem cofactor_data {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S) :
    let R:=recipients (remaining n S) u
    (∀p∈R,2*u*sourceCofactor u p=p+1) ∧
    (∀p∈R,0<sourceCofactor u p) ∧ Set.InjOn (sourceCofactor u) (R:Set ℕ) ∧
    (∀p∈R,(2*u-1)*sourceCofactor u p≤p) := by
  let R:=recipients (remaining n S) u
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  obtain ⟨up,u2,_⟩ := (input.2.1 u).mp um
  have fact (p : ℕ) (pm : p∈R) : 2*u*sourceCofactor u p=p+1 := by
    obtain ⟨pT,dp⟩ := mem_filter.mp pm
    obtain ⟨pp,pl⟩ := data p pT
    exact Nat.mul_div_cancel' (With19423.twice_dvd pp (by omega) up u2 dp)
  have pos (p : ℕ) (pm : p∈R) : 0<sourceCofactor u p := by
    have := fact p pm
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at this
    omega
  refine ⟨fact,pos,fun {p} pm {q} qm eq => ?_,fun p pm => ?_⟩
  · have first:=fact p pm
    have second:=fact q qm
    rw [eq] at first
    omega
  · have ub := up.pos
    have eq:=fact p pm
    nth_rw 1 [show 2*u=(2*u-1)+1 by omega] at eq
    rw [add_mul,one_mul] at eq
    have := pos p pm
    omega

theorem fiber_reciprocal_bound {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S)
    {B : ℚ} (cap : (∑j∈(recipients (remaining n S) u).image (sourceCofactor u),1/(j:ℚ))≤ B) :
    (∑p∈recipients (remaining n S) u,1/(p:ℚ))≤ B/((2*u-1:ℕ):ℚ) := by
  let R:=recipients (remaining n S) u
  obtain ⟨_,pos,inj,lower⟩ := cofactor_data input um
  have up:=((input.2.1 u).mp um).1.pos
  have cz : 0<((2*u-1:ℕ):ℚ) := by exact_mod_cast (show 0<2*u-1 by omega)
  have one (p : ℕ) (pm : p∈R) :
      1/(p:ℚ)≤1/((2*u-1:ℕ):ℚ)*(1/(sourceCofactor u p:ℚ)) := by
    rw [one_div_mul_one_div]
    have jp : 0<(sourceCofactor u p:ℚ) := by exact_mod_cast pos p pm
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos cz jp) (by exact_mod_cast lower p pm)
  have bound:=sum_le_sum one
  rw [←mul_sum] at bound
  rw [sum_image inj] at cap
  exact bound.trans ((mul_le_mul_of_nonneg_left cap (by positivity : 0≤1/((2*u-1:ℕ):ℚ))).trans_eq
    (by ring))

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

def oddSourceSupport (n : ℕ) (S : Finset ℕ) := (With19423.heads∪S)∪remaining n S
def eulerWeight (r : ℕ) : ℚ := (r:ℚ)/(r-1)

private theorem front_info : ∀r∈With19423.heads,r.Prime ∧ r≠2 ∧ r≤19423 := by
  intro r rm
  simp only [With19423.heads,mem_insert,mem_singleton] at rm
  rcases rm with rfl|rfl|rfl|rfl <;> norm_num

theorem allowed_odd_sources {n p r : ℕ} {S : Finset ℕ} (input : Physical n S)
    (pm : p∈remaining n S) (rp : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
    r∈oddSourceSupport n S := by
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  obtain ⟨h,hs,sz,fd,_,_,_,_,_,_,_,hit⟩ := input
  rcases With19423.free_successor h hs (fun u m => (sz u m).1) fd hit (mem_erase.mp pm).2
    (data p pm).2 rp r2 dv with f|s|⟨t,_⟩
  · exact mem_union_left _ (mem_union_left _ f)
  · exact mem_union_left _ (mem_union_right _ s)
  · exact mem_union_right _ t

theorem odd_support_info {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    ∀r∈oddSourceSupport n S,r.Prime ∧ r≠2 := by
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  intro r rm
  rcases mem_union.mp rm with fs|t
  · rcases mem_union.mp fs with f|s
    · exact ⟨(front_info _ f).1,(front_info _ f).2.1⟩
    · obtain ⟨rp,r2,_⟩ := (input.2.1 r).mp s
      exact ⟨rp,r2⟩
  · have := data r t
    exact ⟨this.1,by omega⟩

theorem odd_euler_bound {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    ∏r∈oddSourceSupport n S,eulerWeight r≤ 10053/10000 := by
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  obtain ⟨h,hs,sz,fd,_,_,thin,_,_,_,_,_⟩ := input
  let T:=remaining n S
  have extra (p : ℕ) (pm : p∈T) := With19423.extras_data h hs (mem_erase.mp pm).2
  have simple := extra_product h hs (fun u m => (sz u m).1) fd
    (show Disjoint fixed T from disjoint_left.mpr (fun {p} pf pm => (extra p pm).2.2.2.2 pf))
    (fun p pm => ⟨(extra p pm).1,(extra p pm).2.2.1,(extra p pm).2.2.2.1⟩)
  have rep : ∏r∈S,eulerWeight r≤5001/5000 := by
    refine (prod_le_prod (fun r rm => ?_) (fun r rm => ?_)).trans thin
    · have ge : (25000:ℚ)≤r := by exact_mod_cast (sz r rm).1
      exact div_nonneg (by linarith) (by linarith)
    · have ge : (25000:ℚ)≤r := by exact_mod_cast (sz r rm).1
      unfold eulerWeight
      rw [div_le_iff₀ (by linarith)]
      field_simp
      linarith
  have ord : ∏r∈T,eulerWeight r≤(4398379319617/4398046511104)^2 := by
    have loc (r : ℕ) (rm : r∈T) : eulerWeight r≤(weight r)^2 := by
      have ge : (50000:ℚ)≤r := by exact_mod_cast (data r rm).2
      unfold eulerWeight weight
      rw [div_le_iff₀ (by linarith)]
      field_simp
      nlinarith
    have nonneg (r : ℕ) (rm : r∈T) : 0≤eulerWeight r := by
      have : (50000:ℚ)≤r := by exact_mod_cast (data r rm).2
      exact div_nonneg (by linarith) (by linarith)
    have left:=prod_le_prod nonneg loc
    rw [prod_pow] at left
    exact left.trans (pow_le_pow_left₀ (prod_nonneg fun r _ => by unfold weight; positivity) simple _)
  have hfs : Disjoint With19423.heads S := by
    apply disjoint_left.mpr
    intro p f m
    have := (front_info p f).2.2
    have := (sz p m).1
    omega
  have hfst : Disjoint (With19423.heads∪S) T := by
    apply disjoint_left.mpr
    intro p fs t
    rcases mem_union.mp fs with f|m
    · have := (front_info p f).2.2
      have := (data p t).2
      omega
    · exact (mem_sdiff.mp (mem_sdiff.mp (mem_erase.mp t).2).1).2 m
  have front : (∏r∈With19423.heads,eulerWeight r)≤100494/100000 := by decide +kernel
  have rp : 0≤∏r∈S,eulerWeight r := prod_nonneg fun r m => by
    have : (25000:ℚ)≤r := by exact_mod_cast (sz r m).1
    exact div_nonneg (by linarith) (by linarith)
  have op : 0≤∏r∈T,eulerWeight r := prod_nonneg fun r m => by
    have : (50000:ℚ)≤r := by exact_mod_cast (data r m).2
    exact div_nonneg (by linarith) (by linarith)
  unfold oddSourceSupport
  rw [prod_union hfst,prod_union hfs]
  exact (mul_le_mul (mul_le_mul front rep rp (by norm_num)) ord op (by norm_num)).trans (by norm_num)

def AdmissibleCofactor (n : ℕ) (S : Finset ℕ) (j : ℕ) :=
  j≠0 ∧ ∀r : ℕ,r.Prime → r∣j → r∈insert 2 (oddSourceSupport n S)

theorem cofactor_euler {n : ℕ} {S J : Finset ℕ} (input : Physical n S)
    (good : ∀j∈J, AdmissibleCofactor n S j) : (∑j∈J,1/(j:ℚ))≤20106/10000 := by
  let Z:=insert 2 (oddSourceSupport n S)
  have info:=odd_support_info input
  have not2 : 2∉oddSourceSupport n S := fun m => (info 2 m).2 rfl
  have prime (r : ℕ) (rm : r∈Z) : r.Prime := by
    rcases mem_insert.mp rm with rfl|m
    · exact Nat.prime_two
    · exact (info r m).1
  have e:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.smooth_recip Z prime J good
  change (∑j∈J,1/(j:ℚ))≤∏r∈insert 2 (oddSourceSupport n S),eulerWeight r at e
  rw [prod_insert not2,show eulerWeight 2=2 by norm_num [eulerWeight]] at e
  linarith [odd_euler_bound input]

def restrictedCofactors (n : ℕ) (S : Finset ℕ) (u : ℕ) :=
  (recipients (remaining n S) u).image (sourceCofactor u)

theorem ordinary_of_cofactor {n u j : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S)
    (jm : j∈restrictedCofactors n S u) : 2*u*j-1∈remaining n S := by
  obtain ⟨p,pm,rfl⟩ := mem_image.mp jm
  rw [(cofactor_data input um).1 p pm]
  exact (mem_filter.mp pm).1

def SmallCofactor (j : ℕ) := j≠0 ∧ ∀r∈j.primeFactors,r∈({2,223}:Finset ℕ)
instance (j : ℕ) : Decidable (SmallCofactor j) := by unfold SmallCofactor; infer_instance

theorem omitted_fiber {n u : ℕ} {S H : Finset ℕ} (input : Physical n S) (um : u∈S)
    (small : ∀j∈H,SmallCofactor j) (missing : ∀j∈H,2*u*j-1∉remaining n S) :
    (∑p∈recipients (remaining n S) u,1/(p:ℚ))≤
      (20106/10000-(∑j∈H,1/(j:ℚ)))/((2*u-1:ℕ):ℚ) := by
  let J:=restrictedCofactors n S u
  apply fiber_reciprocal_bound input um
  have ok (j : ℕ) (jm : j∈H∪J) : AdmissibleCofactor n S j := by
    rcases mem_union.mp jm with h|c
    · obtain ⟨nz,allowed⟩ := small j h
      refine ⟨nz,fun r rp rd => ?_⟩
      have which:=allowed r (Nat.mem_primeFactors.mpr ⟨rp,rd,nz⟩)
      simp only [mem_insert,mem_singleton] at which
      rcases which with rfl|rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (by decide : 223∈With19423.heads)))
    · obtain ⟨p,pm,rfl⟩ := mem_image.mp c
      obtain ⟨factor,pos,_,_⟩ := cofactor_data input um
      refine ⟨(pos p pm).ne',fun r rp rd => ?_⟩
      by_cases r2 : r=2
      · exact r2 ▸ mem_insert_self _ _
      · apply mem_insert_of_mem
        apply allowed_odd_sources input (mem_filter.mp pm).1 rp r2
        rw [←factor p pm]
        exact rd.trans (dvd_mul_left _ _)
  have dis : Disjoint H J := disjoint_left.mpr fun {_} h j => (missing _ h) (ordinary_of_cofactor input um j)
  have bound:=cofactor_euler input ok
  rw [sum_union dis] at bound
  change (∑j∈J,1/(j:ℚ))≤20106/10000-(∑j∈H,1/(j:ℚ))
  linarith

theorem uniform_fiber {n u : ℕ} {S : Finset ℕ} (input : Physical n S) (um : u∈S) :
    (∑p∈recipients (remaining n S) u,1/(p:ℚ))≤(20106/10000)/((2*u-1:ℕ):ℚ) := by
  simpa using omitted_fiber (H:=∅) input um (by simp) (by simp)

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

theorem covered_mass {X V : Finset ℕ} (full : ∀p∈X,∃u∈V,u∣p+1) :
    (∑p∈X,1/(p:ℚ))≤∑u∈V,∑p∈recipients X u,1/(p:ℚ) := by
  calc
    _ ≤ ∑p∈X,∑u∈V,if u∣p+1 then 1/(p:ℚ) else 0 := by
      apply sum_le_sum
      intro p pm
      obtain ⟨u,um,dp⟩ := full p pm
      calc
        _ = (if u∣p+1 then 1/(p:ℚ) else 0) := (if_pos dp).symm
        _ ≤ _ := single_le_sum (f:=fun i => if i∣p+1 then 1/(p:ℚ) else 0)
          (fun i (_ : i∈V) => by split_ifs <;> positivity) um
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      simp [recipients,sum_filter]

private theorem product_above_sum (X : Finset ℕ) :
    1+(∑p∈X,1/(p:ℚ))≤∏p∈X,(1+1/(p:ℚ)) := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X pX ih =>
    rw [sum_insert pX,prod_insert pX]
    have prod := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℚ)≤1+1/(p:ℚ))
    have nonneg : (0:ℚ)≤1/(p:ℚ)*(∑q∈X,1/(q:ℚ)) := by positivity
    linarith only [prod,nonneg]

theorem residual_upper {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    (∑p∈remaining n S,1/(p:ℚ))≤241853/10000000000 := by
  obtain ⟨h,hs,size,fd,_,_,_,_,_,_,_,hit⟩ := input
  let X:=extras n S
  have info (p : ℕ) (pm : p∈X) := With19423.extras_data h hs pm
  have dis : Disjoint fixed X := disjoint_left.mpr fun {p} f m => (info p m).2.2.2.2 f
  have bound:=extra_product h hs (fun u um => (size u um).1) fd dis
    (fun p pm => ⟨(info p pm).1,(info p pm).2.2.1,(info p pm).2.2.2.1⟩)
  have non : 19423∉S := fun m => by have := (size 19423 m).1; omega
  have sm : 19423∈X := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num1,hit,h.2.ne'⟩⟩,non⟩,by decide⟩
  rw [←mul_prod_erase X weight sm,show weight 19423=19424/19423 by norm_num [weight]] at bound
  change 19424/19423*(∏p∈remaining n S,weight p)≤_ at bound
  have form : (∏p∈remaining n S,weight p)=∏p∈remaining n S,(1+1/(p:ℚ)) := by
    apply prod_congr rfl
    intro p pm
    have pp := (info p (mem_erase.mp pm).2).1.pos
    have : 0<(p:ℚ) := by exact_mod_cast pp
    unfold weight
    field_simp
    ring
  rw [form] at bound
  linarith [product_above_sum (remaining n S)]

def minimumSlope : ℚ := 2407/100000000

theorem cofactor_threshold {n z : ℕ} {S H : Finset ℕ} (input : Physical n S) (zS : z∈S)
    (low : minimumSlope≤∑p∈recipients (remaining n S) z,1/(p:ℚ))
    (sm : ∀j∈H,SmallCofactor j) (miss : ∀j∈H,2*z*j-1∉remaining n S) :
    minimumSlope*((2*z-1:ℕ):ℚ)≤20106/10000-(∑j∈H,1/(j:ℚ)) := by
  have rem:=low.trans (omitted_fiber input zS sm miss)
  have zp := ((input.2.1 z).mp zS).1.pos
  have pos : 0<((2*z-1:ℕ):ℚ) := by exact_mod_cast (show 0<2*z-1 by omega)
  exact (le_div_iff₀ pos).mp rem

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset OMA.Large128.Mass

theorem reciprocal_subset {n : ℕ} {S V : Finset ℕ} (input : Physical n S) (sub : V⊆remaining n S) :
    (∑p∈V,1/(p:ℚ))≤241853/10000000000 :=
  (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)) sub (fun _ _ _ => by positivity)).trans
    (residual_upper input)

theorem forced_pair {n z : ℕ} {S : Finset ℕ} (input : Physical n S)
    (zS : z∈S) (abundant : minimumSlope≤∑p∈recipients (remaining n S) z,1/(p:ℚ)) :
    z%3=1 ∧ (2*z-1)∈remaining n S ∧ (8*z-1)∈remaining n S ∧ 25843≤z ∧ z≤27971 := by
  let T:=remaining n S
  have floor := (input.2.2.1 z zS).1
  have zp := ((input.2.1 z).mp zS).1
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  have third {j : ℕ} (div : 3∣2*z*j-1) : 2*z*j-1∉T := by
    intro pm
    have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three (data _ pm).1).mp div
    have := (data _ pm).2
    omega
  have test (H : Finset ℕ) (sm : ∀j∈H,SmallCofactor j) (miss : ∀j∈H,2*z*j-1∉T) :=
    cofactor_threshold input zS abundant sm miss
  have base : (6:ℚ)/5< minimumSlope*((2*z-1:ℕ):ℚ) := by
    have ge : (49999:ℚ)≤((2*z-1:ℕ):ℚ) := by exact_mod_cast (show 49999≤2*z-1 by omega)
    exact lt_of_lt_of_le (by decide +kernel : (6:ℚ)/5< minimumSlope*49999)
      (mul_le_mul_of_nonneg_left ge (by decide +kernel))
  have no3 : ¬3∣z := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three zp).mp d; omega
  have mod : z%3=1 := by
    by_contra n
    have m : z%3=2 := by omega
    have cap:=test {1,4} (by decide +kernel) (by
      intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl <;> apply third <;> omega)
    exact (by decide +kernel : ¬(6:ℚ)/5<20106/10000-(∑j∈({1,4}:Finset ℕ),1/(j:ℚ))) (base.trans_le cap)
  have p1 : 2*z-1∈T := by
    by_contra notmem
    have cap:=test {1,2} (by decide +kernel) (by
      intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl
      · simpa only [mul_one] using notmem
      · apply third
        omega)
    exact (by decide +kernel : ¬(6:ℚ)/5<20106/10000-(∑j∈({1,2}:Finset ℕ),1/(j:ℚ))) (base.trans_le cap)
  have p4 : 8*z-1∈T := by
    by_contra notmem
    have cap:=test {2,4,8} (by decide +kernel) (by
      intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl
      · apply third
        omega
      · rwa [show 2*z*4=8*z by omega]
      · apply third
        omega)
    exact (by decide +kernel : ¬(6:ℚ)/5<20106/10000-(∑j∈({2,4,8}:Finset ℕ),1/(j:ℚ))) (base.trans_le cap)
  have upper : z≤27971 := by
    have cap:=test {2,8,32,128} (by decide +kernel) (by
      intro j jm
      simp only [mem_insert,mem_singleton] at jm
      rcases jm with rfl|rfl|rfl|rfl <;> apply third <;> omega)
    have val : (∑j∈({2,8,32,128}:Finset ℕ),1/(j:ℚ))=85/128 := by decide +kernel
    rw [val] at cap
    have h : ((2*z-1:ℕ):ℚ)<55943 := by
      unfold minimumSlope at cap
      linarith only [cap]
    have hn : 2*z-1<55943 := by exact_mod_cast h
    omega
  have lower : 25843≤z := by
    by_contra! bad
    have c1 : ((2*z-1:ℕ):ℚ)≤51683 := by exact_mod_cast (show 2*z-1≤51683 by omega)
    have c4 : ((8*z-1:ℕ):ℚ)≤206735 := by exact_mod_cast (show 8*z-1≤206735 by omega)
    have pos1 : 0<((2*z-1:ℕ):ℚ) := by exact_mod_cast (show 0<2*z-1 by omega)
    have pos4 : 0<((8*z-1:ℕ):ℚ) := by exact_mod_cast (show 0<8*z-1 by omega)
    have sum:=add_le_add (div_le_div_of_nonneg_left zero_le_one pos1 c1)
      (div_le_div_of_nonneg_left zero_le_one pos4 c4)
    have sub : ({2*z-1,8*z-1}:Finset ℕ)⊆T := insert_subset_iff.mpr ⟨p1,singleton_subset_iff.mpr p4⟩
    have cap:=reciprocal_subset input sub
    rw [sum_insert (by simpa only [mem_singleton] using (show 2*z-1≠8*z-1 by omega)),sum_singleton] at cap
    exact (by decide +kernel : ¬(1:ℚ)/51683+1/206735≤241853/10000000000) (sum.trans cap)
  exact ⟨mod,p1,p4,lower,upper⟩

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

private def goodIndex (k : ℕ) :=
  let z:=3*k+1
  z.Prime → (2*z-1).Prime → (8*z-1).Prime → z=26029 ∨ z=27211 ∨ z=27361 ∨ z=27751

private def entry (k w : ℕ) : Bool :=
  let z:=3*k+1
  if w=0 then decide (z=26029 ∨ z=27211 ∨ z=27361 ∨ z=27751)
  else
    let d:=w/3
    let x:=if w%3=0 then z else if w%3=1 then 2*z-1 else 8*z-1
    decide (1<d ∧ d<x ∧ d∣x)

private theorem entry_sound {k w : ℕ} (valid : entry k w=true) : goodIndex k := by
  let z:=3*k+1
  change z.Prime → (2*z-1).Prime → (8*z-1).Prime → z=26029 ∨ z=27211 ∨ z=27361 ∨ z=27751
  intro zp p1 p4
  by_cases zero : w=0
  · simpa only [entry,if_pos zero,decide_eq_true_eq,z] using valid
  · let d:=w/3
    let x:=if w%3=0 then z else if w%3=1 then 2*z-1 else 8*z-1
    have cert : 1<d ∧ d<x ∧ d∣x := by
      simpa only [entry,if_neg zero,decide_eq_true_eq,z,d,x] using valid
    have pr : x.Prime := by
      dsimp [x]
      split_ifs
      · exact zp
      · exact p1
      · exact p4
    have which:=(Nat.dvd_prime pr).mp cert.2.2
    omega

private def checked : ℕ → List ℕ → Bool
  | _,[] => true
  | k,w::ws => entry k w && checked (k+1) ws

private theorem covered {k t : ℕ} {ws : List ℕ} (cl : checked k ws=true)
    (lo : k≤t) (hi : t<k+ws.length) : goodIndex t := by
  induction ws generalizing k with
  | nil => simp at hi; omega
  | cons w ws ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp cl
    by_cases equal : k=t
    · exact equal ▸ entry_sound first
    · apply ih rest (by omega)
      simp only [List.length_cons] at hi
      omega

private def witnesses8614 : List ℕ := [16,6,41,6,15,6,33,6,17,6,16,6,21,6,15,6,51,6,17,6,16,6,39,6,15,6,21,6,17,6,16,6]
private theorem row8614 {k : ℕ} (lo : 8614≤k) (hi : k≤8645) : goodIndex k :=
  covered (k:=8614) (ws:=witnesses8614) (by decide +kernel) lo
    (by change k<8646; omega)

private def witnesses8646 : List ℕ := [22,6,15,6,52,6,17,6,16,6,311,6,15,6,22,6,17,6,16,6,23,6,15,6,35,6,17,6,16,6,0,6]
private theorem row8646 {k : ℕ} (lo : 8646≤k) (hi : k≤8677) : goodIndex k :=
  covered (k:=8646) (ws:=witnesses8646) (by decide +kernel) lo
    (by change k<8678; omega)

private def witnesses8678 : List ℕ := [15,6,23,6,17,6,16,6,33,6,15,6,70,6,17,6,16,6,21,6,15,6,129,6,17,6,16,6,671,6,15,6]
private theorem row8678 {k : ℕ} (lo : 8678≤k) (hi : k≤8709) : goodIndex k :=
  covered (k:=8678) (ws:=witnesses8678) (by decide +kernel) lo
    (by change k<8710; omega)

private def witnesses8710 : List ℕ := [21,6,17,6,16,6,22,6,15,6,41,6,17,6,16,6,124,6,15,6,22,6,17,6,16,6,23,6,15,6,39,6]
private theorem row8710 {k : ℕ} (lo : 8710≤k) (hi : k≤8741) : goodIndex k :=
  covered (k:=8710) (ws:=witnesses8710) (by decide +kernel) lo
    (by change k<8742; omega)

private def witnesses8742 : List ℕ := [17,6,16,6,41,6,15,6,23,6,17,6,16,6,71,6,15,6,123,6,17,6,16,6,21,6,15,6,249,6,17,6]
private theorem row8742 {k : ℕ} (lo : 8742≤k) (hi : k≤8773) : goodIndex k :=
  covered (k:=8742) (ws:=witnesses8742) (by decide +kernel) lo
    (by change k<8774; omega)

private def witnesses8774 : List ℕ := [16,6,34,6,15,6,21,6,17,6,16,6,22,6,15,6,40,6,17,6,16,6,33,6,15,6,22,6,17,6,16,6]
private theorem row8774 {k : ℕ} (lo : 8774≤k) (hi : k≤8805) : goodIndex k :=
  covered (k:=8774) (ws:=witnesses8774) (by decide +kernel) lo
    (by change k<8806; omega)

private def witnesses8806 : List ℕ := [23,6,15,6,1061,6,17,6,16,6,40,6,15,6,23,6,17,6,16,6,59,6,15,6,177,6,17,6,16,6,21,6]
private theorem row8806 {k : ℕ} (lo : 8806≤k) (hi : k≤8837) : goodIndex k :=
  covered (k:=8806) (ws:=witnesses8806) (by decide +kernel) lo
    (by change k<8838; omega)

private def witnesses8838 : List ℕ := [15,6,33,6,17,6,16,6,35,6,15,6,21,6,17,6,16,6,22,6,15,6,57,6,17,6,16,6,201,6,15,6]
private theorem row8838 {k : ℕ} (lo : 8838≤k) (hi : k≤8869) : goodIndex k :=
  covered (k:=8838) (ws:=witnesses8838) (by decide +kernel) lo
    (by change k<8870; omega)

private def witnesses8870 : List ℕ := [22,6,17,6,16,6,23,6,15,6,203,6,17,6,16,6,34,6,15,6,23,6,17,6,16,6,39,6,15,6,683,6]
private theorem row8870 {k : ℕ} (lo : 8870≤k) (hi : k≤8901) : goodIndex k :=
  covered (k:=8870) (ws:=witnesses8870) (by decide +kernel) lo
    (by change k<8902; omega)

private def witnesses8902 : List ℕ := [17,6,16,6,21,6,15,6,580,6,17,6,16,6,69,6,15,6,21,6,17,6,16,6,22,6,15,6,34,6,17,6]
private theorem row8902 {k : ℕ} (lo : 8902≤k) (hi : k≤8933) : goodIndex k :=
  covered (k:=8902) (ws:=witnesses8902) (by decide +kernel) lo
    (by change k<8934; omega)

private def witnesses8934 : List ℕ := [16,6,51,6,15,6,22,6,17,6,16,6,23,6,15,6,33,6,17,6,16,6,35,6,15,6,23,6,17,6,16,6]
private theorem row8934 {k : ℕ} (lo : 8934≤k) (hi : k≤8965) : goodIndex k :=
  covered (k:=8934) (ws:=witnesses8934) (by decide +kernel) lo
    (by change k<8966; omega)

private def witnesses8966 : List ℕ := [70,6,15,6,51,6,17,6,16,6,21,6,15,6,41,6,17,6,16,6,71,6,15,6,21,6,17,6,16,6,22,6]
private theorem row8966 {k : ℕ} (lo : 8966≤k) (hi : k≤8997) : goodIndex k :=
  covered (k:=8966) (ws:=witnesses8966) (by decide +kernel) lo
    (by change k<8998; omega)

private def witnesses8998 : List ℕ := [15,6,35,6,17,6,16,6,41,6,15,6,22,6,17,6,16,6,23,6,15,6,113,6,17,6,16,6,39,6,15,6]
private theorem row8998 {k : ℕ} (lo : 8998≤k) (hi : k≤9029) : goodIndex k :=
  covered (k:=8998) (ws:=witnesses8998) (by decide +kernel) lo
    (by change k<9030; omega)

private def witnesses9030 : List ℕ := [23,6,17,6,16,6,413,6,15,6,34,6,17,6,16,6,21,6,15,6,40,6,17,6,16,6,202,6,15,6,21,6]
private theorem row9030 {k : ℕ} (lo : 9030≤k) (hi : k≤9061) : goodIndex k :=
  covered (k:=9030) (ws:=witnesses9030) (by decide +kernel) lo
    (by change k<9062; omega)

private def witnesses9062 : List ℕ := [17,6,16,6,22,6,15,6,0,6,17,6,16,6,40,6,15,6,22,6,17,6,16,6,23,6,15,6,89,6,17,6]
private theorem row9062 {k : ℕ} (lo : 9062≤k) (hi : k≤9093) : goodIndex k :=
  covered (k:=9062) (ws:=witnesses9062) (by decide +kernel) lo
    (by change k<9094; omega)

private def witnesses9094 : List ℕ := [16,6,87,6,15,6,23,6,17,6,16,6,34,6,15,6,35,6,17,6,16,6,21,6,15,6,0,6,17,6,16,6]
private theorem row9094 {k : ℕ} (lo : 9094≤k) (hi : k≤9125) : goodIndex k :=
  covered (k:=9094) (ws:=witnesses9094) (by decide +kernel) lo
    (by change k<9126; omega)

private def witnesses9126 : List ℕ := [33,6,15,6,21,6,17,6,16,6,22,6,15,6,51,6,17,6,16,6,69,6,15,6,22,6,17,6,16,6,23,6]
private theorem row9126 {k : ℕ} (lo : 9126≤k) (hi : k≤9157) : goodIndex k :=
  covered (k:=9126) (ws:=witnesses9126) (by decide +kernel) lo
    (by change k<9158; omega)

private def witnesses9158 : List ℕ := [15,6,52,6,17,6,16,6,130,6,15,6,23,6,17,6,16,6,35,6,15,6,40,6,17,6,16,6,21,6,15,6]
private theorem row9158 {k : ℕ} (lo : 9158≤k) (hi : k≤9189) : goodIndex k :=
  covered (k:=9158) (ws:=witnesses9158) (by decide +kernel) lo
    (by change k<9190; omega)

private def witnesses9190 : List ℕ := [202,6,17,6,16,6,53,6,15,6,21,6,17,6,16,6,22,6,15,6,220,6,17,6,16,6,34,6,15,6,22,6]
private theorem row9190 {k : ℕ} (lo : 9190≤k) (hi : k≤9221) : goodIndex k :=
  covered (k:=9190) (ws:=witnesses9190) (by decide +kernel) lo
    (by change k<9222; omega)

private def witnesses9222 : List ℕ := [17,6,16,6,23,6,15,6,53,6,17,6,16,6,33,6,15,6,23,6,17,6,16,6,88,6,15,6,0,6,17,6]
private theorem row9222 {k : ℕ} (lo : 9222≤k) (hi : k≤9253) : goodIndex k :=
  covered (k:=9222) (ws:=witnesses9222) (by decide +kernel) lo
    (by change k<9254; omega)

private def witnesses9254 : List ℕ := [16,6,21,6,15,6,34,6,17,6,16,6,41,6,15,6,21,6,17,6,16,6,22,6,15,6,33]
private theorem row9254 {k : ℕ} (lo : 9254≤k) (hi : k≤9280) : goodIndex k :=
  covered (k:=9254) (ws:=witnesses9254) (by decide +kernel) lo
    (by change k<9281; omega)

private theorem initial_sieve {z : ℕ} (low : 25843≤z) (high : z≤27841) (mod : z%3=1)
    (zp : z.Prime) (p1 : (2*z-1).Prime) (p4 : (8*z-1).Prime) :
    z=26029 ∨ z=27211 ∨ z=27361 ∨ z=27751 := by
  let k:=z/3
  have eq : 3*k+1=z := by dsimp [k]; omega
  have lowK : 8614≤k := by omega
  have highK : k≤9280 := by omega
  have test : goodIndex k := by
    by_cases h8934 : k<8934
    · by_cases h8774 : k<8774
      · by_cases h8678 : k<8678
        · by_cases h8646 : k<8646
          · exact row8614 (by omega) (by omega)
          · exact row8646 (by omega) (by omega)
        · by_cases h8710 : k<8710
          · exact row8678 (by omega) (by omega)
          · by_cases h8742 : k<8742
            · exact row8710 (by omega) (by omega)
            · exact row8742 (by omega) (by omega)
      · by_cases h8838 : k<8838
        · by_cases h8806 : k<8806
          · exact row8774 (by omega) (by omega)
          · exact row8806 (by omega) (by omega)
        · by_cases h8870 : k<8870
          · exact row8838 (by omega) (by omega)
          · by_cases h8902 : k<8902
            · exact row8870 (by omega) (by omega)
            · exact row8902 (by omega) (by omega)
    · by_cases h9094 : k<9094
      · by_cases h8998 : k<8998
        · by_cases h8966 : k<8966
          · exact row8934 (by omega) (by omega)
          · exact row8966 (by omega) (by omega)
        · by_cases h9030 : k<9030
          · exact row8998 (by omega) (by omega)
          · by_cases h9062 : k<9062
            · exact row9030 (by omega) (by omega)
            · exact row9062 (by omega) (by omega)
      · by_cases h9190 : k<9190
        · by_cases h9126 : k<9126
          · exact row9094 (by omega) (by omega)
          · by_cases h9158 : k<9158
            · exact row9126 (by omega) (by omega)
            · exact row9158 (by omega) (by omega)
        · by_cases h9222 : k<9222
          · exact row9190 (by omega) (by omega)
          · by_cases h9254 : k<9254
            · exact row9222 (by omega) (by omega)
            · exact row9254 (by omega) (by omega)
  unfold goodIndex at test
  rw [eq] at test
  exact test zp p1 p4

private def witnesses9281 : List ℕ := [6,17,6,16,6,35,6,15,6,22,6,17,6,16,6,23,6,15,6,124,6,17,6,16,6,449,6,15,6,23,6,17]
private theorem row9281 {k : ℕ} (lo : 9281≤k) (hi : k≤9312) : goodIndex k :=
  covered (k:=9281) (ws:=witnesses9281) (by decide +kernel) lo
    (by change k<9313; omega)

private def witnesses9313 : List ℕ := [6,16,6,57,6,15,6,59,6,17,6]
private theorem row9313 {k : ℕ} (lo : 9313≤k) (hi : k≤9323) : goodIndex k :=
  covered (k:=9313) (ws:=witnesses9313) (by decide +kernel) lo
    (by change k<9324; omega)

theorem three_prime_sieve {z : ℕ} (low : 25843≤z) (high : z≤27971) (mod : z%3=1)
    (zp : z.Prime) (p1 : (2*z-1).Prime) (p4 : (8*z-1).Prime) :
    z=26029 ∨ z=27211 ∨ z=27361 ∨ z=27751 := by
  by_cases small : z≤27841
  · exact initial_sieve low small mod zp p1 p4
  let k:=z/3
  have eq : 3*k+1=z := by dsimp [k]; omega
  have ok : goodIndex k := by
    by_cases split : k≤9312
    · exact row9281 (by omega) split
    · exact row9313 (by omega) (by omega)
  unfold goodIndex at ok
  rw [eq] at ok
  exact ok zp p1 p4

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

private theorem contradict_prime {x : ℕ} (pr : x.Prime) {D : Finset ℕ}
    (w : ∃d∈D,1<d ∧ d<x ∧ d∣x) : False := by
  obtain ⟨d,_,one,lt,dv⟩ := w
  have either:=(Nat.dvd_prime pr).mp dv
  omega

theorem single_supplier_ceiling {n z : ℕ} {S : Finset ℕ} (input : Physical n S) (zS : z∈S) :
    (∑p∈recipients (remaining n S) z,1/(p:ℚ))< minimumSlope := by
  by_contra! abundant
  obtain ⟨_,_,_,_,_,_,_,data,_,_,_⟩ := structural input
  obtain ⟨mod,p1,p4,small,large⟩ := forced_pair input zS abundant
  have zp := ((input.2.1 z).mp zS).1
  have four:=three_prime_sieve small large mod zp (data _ p1).1 (data _ p4).1
  rcases four with rfl|other
  · let H:Finset ℕ:={2,8,16,32,64,128,223,256,446,512,892,1024,1784,2048}
    have off : 2*26029*16-1∉remaining n S := by
      intro still
      have subset : ({52057,208231,832927}:Finset ℕ)⊆remaining n S :=
        insert_subset_iff.mpr ⟨p1,insert_subset_iff.mpr ⟨p4,singleton_subset_iff.mpr still⟩⟩
      exact (by decide +kernel : ¬(∑p∈({52057,208231,832927}:Finset ℕ),1/(p:ℚ))≤241853/10000000000)
        (reciprocal_subset input subset)
    have failed : ∀j∈H,j=16 ∨ ∃d∈({3,5,7,17,19,2657}:Finset ℕ),1<d ∧ d<2*26029*j-1 ∧ d∣2*26029*j-1 :=
      by decide +kernel
    have no (j : ℕ) (jm : j∈H) : 2*26029*j-1∉remaining n S := by
      rcases failed j jm with rfl|w
      · exact off
      · exact fun pm => contradict_prime (data _ pm).1 w
    have cap:=cofactor_threshold input zS abundant (H:=H) (by decide +kernel) no
    exact (by decide +kernel : ¬ minimumSlope*((2*26029-1:ℕ):ℚ)≤20106/10000-(∑j∈H,1/(j:ℚ))) cap
  · have member : z∈({27211,27361,27751}:Finset ℕ) := by simpa using other
    have floor : 27211≤z := by rcases other with rfl|rfl|rfl <;> decide
    let H:Finset ℕ:={2,8,16,32,128}
    have failed : ∀s∈({27211,27361,27751}:Finset ℕ),∀j∈H,
         ∃d∈({3,7,17,151}:Finset ℕ),1<d ∧ d<2*s*j-1 ∧ d∣2*s*j-1 := by decide +kernel
    have no (j : ℕ) (jm : j∈H) : 2*z*j-1∉remaining n S :=
      fun pm => contradict_prime (data _ pm).1 (failed z member j jm)
    have cap:=cofactor_threshold input zS abundant (H:=H) (by decide +kernel) no
    have lower : ((2*27211-1:ℕ):ℚ)≤((2*z-1:ℕ):ℚ) := by exact_mod_cast (show 2*27211-1≤2*z-1 by omega)
    exact (by decide +kernel : ¬ minimumSlope*((2*27211-1:ℕ):ℚ)≤20106/10000-(∑j∈H,1/(j:ℚ)))
      ((mul_le_mul_of_nonneg_left lower (by decide +kernel : 0≤ minimumSlope)).trans cap)

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

def unserved (T V : Finset ℕ) := T.filter (fun p => ∀u∈V,¬u∣p+1)

theorem split_coverage (T V : Finset ℕ) :
    (∑p∈T,1/(p:ℚ))≤(∑p∈unserved T V,1/(p:ℚ))+(∑u∈V,∑p∈recipients T u,1/(p:ℚ)) := by
  let O:=unserved T V
  let A:=T\O
  have sub : A⊆T := sdiff_subset
  have cover (p : ℕ) (pm : p∈A) : ∃u∈V,u∣p+1 := by
    obtain ⟨t,no⟩ := mem_sdiff.mp pm
    by_contra! missing
    exact no (mem_filter.mpr ⟨t,missing⟩)
  have mono (u : ℕ) (_ : u∈V) : (∑p∈recipients A u,1/(p:ℚ))≤∑p∈recipients T u,1/(p:ℚ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) (fun _ _ _ => by positivity)
  have bound := (covered_mass cover).trans (sum_le_sum mono)
  have eq:=sum_sdiff (filter_subset (fun p => ∀u∈V,¬u∣p+1) T) (f:=fun p : ℕ => 1/(p:ℚ))
  change (∑p∈A,1/(p:ℚ))+(∑p∈O,1/(p:ℚ))=∑p∈T,1/(p:ℚ) at eq
  change _≤(∑p∈O,1/(p:ℚ))+_
  linarith

theorem core_ceiling {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    (∑u∈({P,Q}:Finset ℕ),∑p∈recipients (remaining n S) u,1/(p:ℚ))≤1/1000000000000000 := by
  rw [sum_insert (by decide : P∉({Q}:Finset ℕ)),sum_singleton]
  exact (add_le_add (uniform_fiber input input.2.2.2.2.2.2.2.1)
    (uniform_fiber input input.2.2.2.2.2.2.2.2.1)).trans (by decide +kernel)

theorem core_free_mass {n : ℕ} {S : Finset ℕ} (input : Physical n S) :
    (20106/10000:ℚ)/(2*41571)<∑p∈unserved (remaining n S) {P,Q},1/(p:ℚ) := by
  have mass:=(residual_reciprocals input).trans (split_coverage (remaining n S) {P,Q})
  have core:=core_ceiling input
  have gap : (20106/10000:ℚ)/(2*41571)+1/1000000000000000<reciprocalFloor := by decide +kernel
  linarith

theorem three_supplier_free_mass {n z : ℕ} {S : Finset ℕ} (input : Physical n S) (zS : z∈S)
    (outside : z∉({P,Q}:Finset ℕ)) :
    (1:ℚ)/9000000<∑p∈unserved (remaining n S) {z,P,Q},1/(p:ℚ) := by
  let f (u : ℕ) := ∑p∈recipients (remaining n S) u,1/(p:ℚ)
  have mass:=(residual_reciprocals input).trans (split_coverage (remaining n S) {z,P,Q})
  change reciprocalFloor≤(∑p∈unserved (remaining n S) {z,P,Q},1/(p:ℚ))+(∑u∈({z,P,Q}:Finset ℕ),f u) at mass
  rw [sum_insert outside] at mass
  have cap : f z< minimumSlope := single_supplier_ceiling input zS
  have core : (∑u∈({P,Q}:Finset ℕ),f u)≤1/1000000000000000 := core_ceiling input
  have gap : (1:ℚ)/9000000+minimumSlope+1/1000000000000000<reciprocalFloor := by decide +kernel
  linarith

theorem three_supplier_uncovered {n z : ℕ} {S : Finset ℕ} (input : Physical n S) (zS : z∈S)
    (outside : z∉({P,Q}:Finset ℕ)) : ∃p∈remaining n S,∀u∈({z,P,Q}:Finset ℕ),¬u∣p+1 := by
  have mass:=three_supplier_free_mass input zS outside
  have non : (unserved (remaining n S) {z,P,Q}).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro empty
    rw [empty,sum_empty] at mass
    norm_num at mass
  obtain ⟨p,pm⟩ := non
  exact ⟨p,(mem_filter.mp pm).1,(mem_filter.mp pm).2⟩

theorem rank_three_uncovered {n : ℕ} {S : Finset ℕ} (input : Physical n S) (three : S.card=3) :
    ∃p∈remaining n S,∀u∈S,¬u∣p+1 := by
  obtain ⟨_,_,_,_,_,shape,_,_,_,_,_⟩ := structural input
  obtain ⟨z,zS,_,upper,eq⟩ := shape three
  have out : z∉({P,Q}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,P,Q]
    omega
  obtain ⟨p,pm,no⟩ := three_supplier_uncovered input zS out
  exact ⟨p,pm,eq ▸ no⟩

theorem rank_three_free_front {n : ℕ} {S : Finset ℕ} (input : Physical n S) (three : S.card=3) :
    ∃p∈unserved (remaining n S) S,p<9000000*(unserved (remaining n S) S).card := by
  obtain ⟨_,_,_,_,_,shape,_,_,_,_,_⟩ := structural input
  obtain ⟨z,zS,_,upper,eq⟩ := shape three
  have out : z∉({P,Q}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton,P,Q]
    omega
  let U:=unserved (remaining n S) S
  have mass : (1:ℚ)/9000000<∑p∈U,1/(p:ℚ) := by
    have result:=three_supplier_free_mass input zS out
    change _<∑p∈unserved (remaining n S) S,1/(p:ℚ)
    simpa only [←eq] using result
  by_contra! large
  have card : 0<U.card := by
    by_contra! zero
    have nil : U=∅ := card_eq_zero.mp (by omega)
    rw [nil,sum_empty] at mass
    norm_num at mass
  have pos : 0<(U.card:ℚ) := by exact_mod_cast card
  have term (p : ℕ) (pm : p∈U) : 1/(p:ℚ)≤1/(9000000*(U.card:ℚ)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact_mod_cast large p pm
  have bound:=sum_le_sum term
  rw [sum_const,nsmul_eq_mul,show (U.card:ℚ)*(1/(9000000*U.card))=1/9000000 by field_simp] at bound
  exact (not_lt_of_ge bound) mass

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

private theorem small_active {n M : ℕ} {S A V : Finset ℕ} (input : Physical n S) (m0 : 0<M)
    (subA : A⊆remaining n S) (vs : V⊆S) (cover : ∀p∈A,∃u∈V,u∣p+1)
    (mass : (20106/10000:ℚ)/(2*M)<∑p∈A,1/(p:ℚ)) :
    ∃u∈V,u≤M*V.card ∧ ∃p∈A,u∣p+1 := by
  by_contra! bad
  let K:ℚ:=20106/10000
  let lim:ℚ:=K/(2*M*V.card+1)
  have mp : 0<(M:ℚ) := by exact_mod_cast m0
  have card : (0:ℚ)≤V.card := by positivity
  have divPos : (0:ℚ)<2*M*V.card+1 := by positivity
  have kp : 0≤K := by norm_num [K]
  have point (u : ℕ) (um : u∈V) : (∑p∈recipients A u,1/(p:ℚ))≤lim := by
    by_cases has : (recipients A u).Nonempty
    · obtain ⟨p,pm⟩ := has
      obtain ⟨pa,dvd⟩ := mem_filter.mp pm
      have high : M*V.card<u := by
        by_contra! le
        exact bad u um le p pa dvd
      have natural : 2*M*V.card+1≤2*u-1 := by
        rw [mul_assoc]
        omega
      have cast : (2*(M:ℚ)*V.card+1)≤((2*u-1:ℕ):ℚ) := by exact_mod_cast natural
      have sub : recipients A u⊆recipients (remaining n S) u := filter_subset_filter _ subA
      exact (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)) sub (fun _ _ _ => by positivity)).trans
        ((uniform_fiber input (vs um)).trans (div_le_div_of_nonneg_left kp divPos cast))
    · rw [not_nonempty_iff_eq_empty.mp has,sum_empty]
      exact div_nonneg kp divPos.le
  have total := (covered_mass cover).trans (sum_le_sum point)
  rw [sum_const,nsmul_eq_mul] at total
  have cmp : (V.card:ℚ)*lim≤K/(2*M) := by
    change (V.card:ℚ)*(K/(2*M*V.card+1))≤K/(2*M)
    rw [←mul_div_assoc,div_le_div_iff₀ divPos (by positivity)]
    nlinarith
  exact (not_lt_of_ge (total.trans cmp)) mass

private theorem covered_elsewhere {n : ℕ} {S W : Finset ℕ}
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    ∀p∈unserved (remaining n S) W,∃u∈S\W,u∣p+1 := by
  intro p pm
  obtain ⟨inT,off⟩ := mem_filter.mp pm
  obtain ⟨u,um,dp⟩ := full p inT
  exact ⟨u,mem_sdiff.mpr ⟨um,fun uw => off u uw dp⟩,dp⟩

theorem two_small_suppliers {n : ℕ} {S : Finset ℕ} (input : Physical n S)
    (full : ∀p∈remaining n S,∃u∈S,u∣p+1) :
    ∃z∈S\{P,Q},z≤41571*(S.card-2) ∧ (∃p∈remaining n S,z∣p+1) ∧
      ∃v∈S\{z,P,Q},v≤9050000*(S.card-3) ∧ ∃q∈remaining n S,v∣q+1 := by
  let T:=remaining n S
  have pS:=input.2.2.2.2.2.2.2.1
  have qS:=input.2.2.2.2.2.2.2.2.1
  have sub0 : ({P,Q}:Finset ℕ)⊆S := insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩
  obtain ⟨z,zm,cut,p,pm,dp⟩ := small_active input (by decide : 0<41571)
    (filter_subset _ _) (show S\{P,Q}⊆S from sdiff_subset) (covered_elsewhere full) (core_free_mass input)
  have k2 : (S\{P,Q}).card=S.card-2 := by
    rw [card_sdiff_of_subset sub0,show ({P,Q}:Finset ℕ).card=2 by decide]
  rw [k2] at cut
  have zS:=(mem_sdiff.mp zm).1
  have no:=(mem_sdiff.mp zm).2
  have mass := three_supplier_free_mass input zS no
  have lo : (20106/10000:ℚ)/(2*9050000)<1/9000000 := by decide +kernel
  obtain ⟨v,vm,vc,q,qm,dq⟩ := small_active input (by decide : 0<9050000)
    (filter_subset _ _) (show S\{z,P,Q}⊆S from sdiff_subset) (covered_elsewhere full) (lo.trans mass)
  have sub1 : ({z,P,Q}:Finset ℕ)⊆S := insert_subset_iff.mpr ⟨zS,sub0⟩
  have k3 : ({z,P,Q}:Finset ℕ).card=3 := by
    rw [card_insert_of_notMem no]
    decide
  rw [card_sdiff_of_subset sub1,k3] at vc
  exact ⟨z,zm,cut,⟨p,(mem_filter.mp pm).1,dp⟩,v,vm,vc,q,(mem_filter.mp qm).1,dq⟩

end OMA.Large128.Shared19423

end

section

namespace OMA.Large128.Shared19423
open Finset

private theorem from_registered {n : ℕ} {S : Finset ℕ} (r : registered n S) : Physical n S := by
  obtain ⟨h,hs,size,fd,rem,adm,_,thin,pS,_,_,_,qS,_,_,_,_,_,loc,off,hit⟩ := r
  exact ⟨h,hs,size,fd,rem,adm,thin,pS,qS,loc,off,hit⟩

theorem registered_rank_three_free {n : ℕ} {S : Finset ℕ} (r : registered n S) (three : S.card=3) :
    ∃p∈remaining n S,∀u∈S,¬u∣p+1 := rank_three_uncovered (from_registered r) three

theorem registered_supplier_alternative {n : ℕ} {S : Finset ℕ} (r : registered n S) :
    (∃p∈remaining n S,∀u∈S,¬u∣p+1) ∨
      (4≤S.card ∧ ∃z∈S\{P,Q},z≤41571*(S.card-2) ∧ z<P ∧ (∃p∈remaining n S,z∣p+1) ∧
        ∃v∈S\{z,P,Q},v≤9050000*(S.card-3) ∧ v<P ∧ ∃q∈remaining n S,v∣q+1) := by
  let input:=from_registered r
  by_cases missing : ∃p∈remaining n S,∀u∈S,¬u∣p+1
  · exact Or.inl missing
  right
  have full : ∀p∈remaining n S,∃u∈S,u∣p+1 := by simpa using missing
  obtain ⟨z,zm,zc,hit,v,vm,vc,vhit⟩ := two_small_suppliers input full
  obtain ⟨floor,high,_,_,_,_,_,_,_,_,_⟩ := structural input
  have four : 4≤S.card := by
    by_contra! small
    exact missing (rank_three_uncovered input (by omega))
  have zabs := zc.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans high))
  have vabs := vc.trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans high))
  exact ⟨four,z,zm,zc,zabs.trans_lt (by decide +kernel),hit,v,vm,vc,vabs.trans_lt (by decide +kernel),vhit⟩

end OMA.Large128.Shared19423

end
