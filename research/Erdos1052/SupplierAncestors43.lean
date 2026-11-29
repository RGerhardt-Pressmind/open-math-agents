import SupplierQuotient43

/-! Distinct incoming branches of the variable 43 supplier. -/
namespace OMA.SupplierQuotient43
open Finset Thirteen43Other Thirteen43Odd

abbrev trail (V : Finset ℕ) (u v : ℕ) :=
  Relation.ReflTransGen (fun x y : ℕ => y∈V ∧ x ∣ y+1) u v

private theorem excluded_small {q r : ℕ} (ok : allowed q r) : r≠2 ∧ r≠3 ∧ 19 < r := by
  have small : ∀i:Fin 20,¬Thirteen43ResidualPhases.permitted i.val := by decide +kernel
  have low : 19<r := by
    by_contra! bad
    exact small ⟨r,by omega⟩ ⟨ok.1,ok.2.1⟩
  exact ⟨by omega,by omega,low⟩

private theorem supported {a q r v : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (rp : r.Prime) (r2 : r≠2)
    (r3 : r≠3) (rq : r≠q) (vm : v∈V) (rd : r ∣ v+1) : r∈V := by
  by_contra off
  have val := ledger qp edge pr eqn r2
  simp only [if_neg r3.symm,if_neg rq.symm,if_neg off,add_zero] at val
  have pos : 0 < (v+1).factorization r := rp.factorization_pos_of_dvd (n:=v+1) (Nat.succ_ne_zero _) rd
  have cap := single_le_sum (f:=fun j : ℕ => (j+1).factorization r) (fun _ _ => Nat.zero_le _) vm
  omega

private theorem unique_next {a q x u v : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (xm : x∈V) (um : u∈V) (vm : v∈V)
    (xu : x ∣ u+1) (xv : x ∣ v+1) : u=v := by
  by_contra ne
  obtain ⟨x2,x3,_⟩ := excluded_small (pr _ xm)
  have val := ledger qp edge pr eqn x2
  simp only [if_neg x3.symm,if_neg (pr _ xm).2.2.symm,if_pos xm,zero_add] at val
  have one : 0 < (u+1).factorization x := (pr _ xm).1.factorization_pos_of_dvd (n:=u+1) (Nat.succ_ne_zero _) xu
  have two : 0 < (v+1).factorization x := (pr _ xm).1.factorization_pos_of_dvd (n:=v+1) (Nat.succ_ne_zero _) xv
  have cap := single_le_sum (f:=fun j : ℕ => (j+1).factorization x) (fun _ _ => Nat.zero_le _)
    (show v∈V.erase u from mem_erase.mpr ⟨Ne.symm ne,vm⟩)
  have sum := sum_erase_add V (fun j : ℕ => (j+1).factorization x) um
  omega

private theorem common_start {a q x r s : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (xm : x∈V) (rm : r∈ordinary q)
    (sm : s∈ordinary q) (one : trail V x r) (two : trail V x s) : r=s := by
  induction one using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain same|⟨c,step,_⟩ := two.cases_head
    · exact same
    · exact ((allocated qp edge pr eqn _ rm).2.2.2 c step.1 step.2).elim
  | @head x c step _ ih =>
    obtain same|⟨d,next,walk⟩ := two.cases_head
    · subst x
      exact ((allocated qp edge pr eqn _ sm).2.2.2 c step.1 step.2).elim
    · have same := unique_next qp edge pr eqn xm step.1 next.1 step.2 next.2
      subst d
      exact ih step.1 walk

private theorem leaf_exists {a q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (rm : r∈V) (rq : r < q) :
    ∃x∈V,trail V x r ∧ x ≤ r ∧ (3 ∣ x+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ x+1=2^h) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨r2,_,low⟩ := excluded_small (pr _ rm)
    have rp := (pr _ rm).1
    by_cases paid : 3 ∣ r+1
    · exact ⟨r,rm,.refl,le_rfl,Or.inl paid⟩
    obtain ⟨h,y,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*y at shape
    by_cases pure : y=1
    · have val : r+1=2^h := by simpa [pure] using shape
      have high : 5 ≤ h := by
        by_contra! narrow
        have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : h ≤ 4)
        omega
      have re : 2^h-1=r := by omega
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) (re ▸ rp)).2
      exact ⟨r,rm,.refl,le_rfl,Or.inr ⟨h,high,hp.odd_of_ne_two (by omega),val⟩⟩
    · obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd pure
      have p2 : p≠2 := by rintro rfl;obtain ⟨k,hk⟩ := odd;omega
      have rd : p ∣ r+1 := div.trans (shape ▸ dvd_mul_left y _)
      have p3 : p≠3 := fun same => paid (same ▸ rd)
      have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le pp p2 rp r2 rd
      have smaller : p < r := by have := pp.two_le;omega
      have pq : p < q := smaller.trans rq
      have pm := supported qp edge pr eqn pp p2 p3 pq.ne rm rd
      obtain ⟨x,m,w,le,alt⟩ := ih p smaller pm pq
      exact ⟨x,m,w.tail ⟨rm,rd⟩,le.trans smaller.le,alt⟩

/-- The distinct quotient primes have different ordinary predecessors.
Each predecessor either consumes a factor of three, or is a Mersenne prime. -/
theorem quotient_ancestors {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    ∃f : ℕ → ℕ, Set.InjOn f (ordinary q) ∧ ∀r∈ordinary q,
      f r∈V ∧ trail V (f r) r ∧ f r ≤ r ∧
      (3 ∣ f r+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ f r+1=2^h) := by
  classical
  have find (r : ℕ) (m : r∈ordinary q) := by
    have val := (Nat.mem_primeFactors.mp (mem_erase.mp (mem_erase.mp m).2).2).2
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero val.2) val.1
    have rq : r < q := by change r ≤ (q+1)/43 at le;omega
    exact leaf_exists qp edge pr eqn (allocated qp edge pr eqn r m).1 rq
  let f (r : ℕ) := if m : r∈ordinary q then (find r m).choose else 0
  have ok (r : ℕ) (m : r∈ordinary q) : f r∈V ∧ trail V (f r) r ∧ f r ≤ r ∧
      (3 ∣ f r+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ f r+1=2^h) := by
    simpa only [f,dif_pos m] using (find r m).choose_spec
  refine ⟨f,?_,ok⟩
  intro x mx y my same
  have wy := (ok y my).2.1
  rw [←same] at wy
  exact common_start qp edge pr eqn (ok x mx).1 mx my (ok x mx).2.1 wy

/-- After charging each non-Mersenne predecessor to a real factor of three,
the remaining m quotient branches require a product of size at least
2^(m(m+3)). The bound uses the actual ternary costs of q and of the seed. -/
theorem quotient_branch_mass {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    let m := (ordinary q).card - (8-(share q).factorization 3-(2^a+1).factorization 3)
    2^(m*(m+3)) ≤ ∏r∈ordinary q,r := by
  classical
  let P := ordinary q
  obtain ⟨f,inj,ok⟩ := quotient_ancestors qp size edge pr eqn
  let B := P.filter fun r => 3 ∣ f r+1
  let C := P\B
  let F := V.filter fun x => 3 ∣ x+1
  have bs : B⊆P := filter_subset _ _
  have cs : C⊆P := sdiff_subset
  have im : B.image f ⊆ F := by
    intro x xm
    obtain ⟨r,rm,rfl⟩ := mem_image.mp xm
    exact mem_filter.mpr ⟨(ok _ (bs rm)).1,(mem_filter.mp rm).2⟩
  have countB : (B.image f).card=B.card :=
    card_image_of_injOn (fun _ m _ n same => inj (bs m) (bs n) same)
  have budget : F.card ≤ ∑v∈V,(v+1).factorization 3 := by
    calc
      F.card = ∑x∈F,1 := by simp
      _ ≤ ∑x∈F,(x+1).factorization 3 := by
        apply sum_le_sum; intro x xm
        exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp xm).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have used := three_budget qp size edge pr eqn
  have bcap : B.card ≤ 8-(share q).factorization 3-(2^a+1).factorization 3 := by
    have less := card_le_card im
    omega
  have ex (r : ℕ) (m : r∈C) : ∃j : ℕ,5 ≤ j ∧ Odd j ∧ f r+1=2^j := by
    rcases (ok r (cs m)).2.2.2 with pay|pure
    · exact False.elim ((mem_sdiff.mp m).2 (mem_filter.mpr ⟨cs m,pay⟩))
    · exact pure
  let h (r : ℕ) := if m : r∈C then (ex r m).choose else 0
  have spec (r : ℕ) (m : r∈C) : 5 ≤ h r ∧ Odd (h r) ∧ f r+1=2^(h r) := by
    simpa only [h,dif_pos m] using (ex r m).choose_spec
  have hinj : Set.InjOn h C := by
    intro x mx y my eq
    apply inj (cs mx) (cs my)
    have equal : f x+1=f y+1 := (spec x mx).2.2.trans (eq ▸ (spec y my).2.2.symm)
    omega
  let H := C.image h
  have hcount : H.card=C.card := card_image_of_injOn hinj
  have separated := distinct_mersenne_exponents (H:=H) (fun j m => by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact ⟨(spec r mr).1,(spec r mr).2.1⟩)
  have hsum : (∑j∈H,j)=∑r∈C,h r := sum_image (fun _ mx _ my e => hinj mx my e)
  have sh : (∑r∈C,(h r-1))+C.card = ∑r∈C,h r := by
    calc
      (∑r∈C,(h r-1))+C.card = (∑r∈C,(h r-1))+(∑r∈C,1) := by simp
      _ = ∑r∈C,(h r-1+1) := sum_add_distrib.symm
      _ = _ := sum_congr rfl (fun r m => by have := (spec r m).1;omega)
  rw [hcount,hsum] at separated
  have exponent : C.card*(C.card+3) ≤ ∑r∈C,(h r-1) := by nlinarith only [sh,separated]
  have cardC : C.card=P.card-B.card := card_sdiff_of_subset bs
  let m := P.card-(8-(share q).factorization 3-(2^a+1).factorization 3)
  have inc : m ≤ C.card := by dsimp [m];omega
  change 2^(m*(m+3)) ≤ ∏r∈P,r
  calc
    2^(m*(m+3)) ≤ 2^(∑r∈C,(h r-1)) := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul inc (Nat.add_le_add_right inc 3)).trans exponent)
    _ = ∏r∈C,2^(h r-1) := (prod_pow_eq_pow_sum C (fun r => h r-1) 2).symm
    _ ≤ ∏r∈C,r := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro r mr
      have step := (spec r mr).2.2
      have floor := (spec r mr).1
      have comp : h r=h r-1+1 := by omega
      have double : 2^(h r)=2^(h r-1)*2 := by
        calc
          2^(h r)=2^(h r-1+1) := congrArg (fun j : ℕ => (2:ℕ)^j) comp
          _=_ := pow_succ _ _
      have pos : 0 < (2:ℕ)^(h r-1) := by positivity
      have le := (ok r (cs mr)).2.2.1
      omega
    _ ≤ _ := prod_le_prod_of_subset_of_one_le cs (fun _ _ => Nat.zero_le _)
      (fun r mr _ => (pr r (allocated qp edge pr eqn r mr).1).1.pos)

end OMA.SupplierQuotient43
#print axioms OMA.SupplierQuotient43.quotient_ancestors
#print axioms OMA.SupplierQuotient43.quotient_branch_mass
