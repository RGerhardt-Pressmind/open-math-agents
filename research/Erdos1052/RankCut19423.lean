import BoundedKernel19423

/-! Rank-sensitive bounds for an additional repeated prime in the 19423 branch. -/
namespace OMA.Large128.Refined19423
open Finset OMA.Large128.Kernel19423

abbrev firstPrime : ℕ := 59649589127497217
abbrev secondPrime : ℕ := 5704689200685129054721
def core : Finset ℕ := {firstPrime,secondPrime}

private theorem pieces {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S) :
    core⊆S ∧ core.card=2 ∧ (S\core)∪core=S :=
  ⟨insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩,by decide,
    sdiff_union_of_subset (insert_subset_iff.mpr ⟨pS,singleton_subset_iff.mpr qS⟩)⟩

theorem rank_cut {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S\core,z≤500004191228*(S.card-2) := by
  classical
  let T:=S\core
  let wt := fun z : ℕ => (1:ℚ)+5/(z:ℚ)
  obtain ⟨sub,size,joined⟩ := pieces pS qS
  have count : T.card=S.card-2 := by rw [card_sdiff_of_subset sub,size]
  have prod : (∏z∈S,wt z)=(∏z∈T,wt z)*(∏z∈core,wt z) := by
    rw [←prod_union sdiff_disjoint,joined]
  change epsBound<∏z∈S,wt z at mass
  rw [prod] at mass
  have nz : 0<T.card := by
    by_contra! h
    have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [empty,prod_empty,one_mul] at mass
    exact (by decide +kernel : ¬epsBound<∏z∈core,(1+5/(z:ℚ))) mass
  change ∃z∈T,z≤500004191228*(S.card-2)
  rw [←count]
  by_contra! large
  have tpos : (0:ℚ)<T.card := by exact_mod_cast nz
  have per (z : ℕ) (mem : z∈T) :
      5/(z:ℚ)≤5/(500004191228*(T.card:ℚ)) := by
    have bound : (500004191228:ℚ)*T.card≤z := by exact_mod_cast (large z mem).le
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) bound
  have total : (∑z∈T,5/(z:ℚ)) ≤ 5/500004191228 := by
    calc
      _ ≤ ∑_z∈T,5/(500004191228*(T.card:ℚ)) := sum_le_sum per
      _ = _ := by rw [sum_const,nsmul_eq_mul];field_simp
  have cap := OMA.WeightedLeaf128.product_from_sum T (fun z => 5/(z:ℚ))
    (fun _ _ => by positivity) (by norm_num : (5:ℚ)/500004191228<1) total
  have sign : 0≤∏z∈core,wt z := prod_nonneg (fun _ _ => by dsimp [wt];positivity)
  have endp : (1/(1-5/500004191228))*(∏z∈core,(1+5/(z:ℚ))) ≤ epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right cap sign))

set_option maxHeartbeats 1800000 in
theorem exact_three {S : Finset ℕ} (pS : firstPrime∈S) (qS : secondPrime∈S)
    (rank : S.card=3) (floor : ∀p∈S,25000≤p) (mass : epsBound<∏p∈S,(1+5/(p:ℚ))) :
    ∃z∈S,25000≤z ∧ z≤500004191222 ∧ z∉core ∧ S=insert z core := by
  obtain ⟨sub,size,_⟩ := pieces pS qS
  obtain ⟨z,mz,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : core.card<S.card)
  have eqS : insert z core=S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨mz,sub⟩)
    (by rw [rank,card_insert_of_notMem fresh,size])
  refine ⟨z,mz,floor z mz,?_,fresh,eqS.symm⟩
  by_contra! big
  have rat : (500004191223:ℚ)≤z := by exact_mod_cast big
  have point : (1:ℚ)+5/(z:ℚ)≤1+5/500004191223 := add_le_add (le_refl _) 
    (div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤5) (by norm_num : (0:ℚ)<500004191223) rat)
  have sign : 0≤∏z∈core,(1+5/(z:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  rw [←eqS,prod_insert fresh] at mass
  have endp : (1+5/500004191223)*(∏z∈core,(1+5/(z:ℚ)))≤epsBound := by decide +kernel
  exact (not_lt_of_ge endp) (mass.trans_le (mul_le_mul_of_nonneg_right point sign))

end OMA.Large128.Refined19423
#print axioms OMA.Large128.Refined19423.rank_cut
#print axioms OMA.Large128.Refined19423.exact_three
