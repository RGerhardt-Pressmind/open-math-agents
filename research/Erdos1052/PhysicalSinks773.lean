import Thirteen43OddRootBounds

/-! The ordinary successors in the 773 residual have unique terminal primes.
The terminal classes give disjoint subsets of actual prime denominators. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

abbrev Walk (V : Finset ℕ) (x y : ℕ) :=
  Relation.ReflTransGen (fun x y : ℕ=> y∈V ∧ x∣y+1) x y

abbrev End (a : ℕ) (V : Finset ℕ) (r : ℕ) := r∈V ∧ r∣2^a+1

private theorem exclusions {x : ℕ} (h : permitted x) : x≠2 ∧ x≠3 ∧ x≠773 :=
  ⟨by rintro rfl;exact h.2 (by decide),by rintro rfl;exact h.2 (by decide),by rintro rfl;exact h.2 (by decide)⟩

theorem terminal_has_no_child {a r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (ended : End a V r) : ∀p∈V,¬r∣p+1 := by
  obtain ⟨p2,p3,p773⟩ := exclusions (pr _ ended.1)
  exact (seed_terminal (by decide +kernel) (fun p m=>(pr p m).1) eqn
    (pr _ ended.1).1 p2 p3 p773 ended.2).2.2

theorem terminal_unique {a x r s : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (xm : x∈insert 773 V)
    (rEnd : End a V r) (sEnd : End a V s) (one : Walk V x r) (two : Walk V x s) : r=s := by
  induction one using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain same|⟨c,step,_⟩ := two.cases_head
    · exact same
    · exact (terminal_has_no_child pr eqn rEnd c step.1 step.2).elim
  | @head x c step _ ih =>
    obtain same|⟨d,next,walk⟩ := two.cases_head
    · subst x
      exact (terminal_has_no_child pr eqn sEnd c step.1 step.2).elim
    · have eq := unique_supported_shift (Or.inr rfl) pr eqn xm step.1 next.1 step.2 next.2
      subst d
      exact ih (mem_insert_of_mem step.1) walk

private theorem successor {a c : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (cm : c∈V) (ns : ¬c∣2^a+1) : ∃p∈V, c∣p+1 := by
  have cp := (pr _ cm).1
  have right : c∣2^(a+1)*(3^6*773)*(∏p∈V,p) := dvd_mul_of_dvd_right (dvd_prod_of_mem id cm) _
  rw [←eqn] at right
  rcases cp.dvd_mul.mp right with first|rest
  · rcases cp.dvd_mul.mp first with seed|two
    · exact (ns seed).elim
    · exact ((exclusions (pr _ cm)).1 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp (cp.dvd_of_dvd_pow two))).elim
  · exact cp.prime.exists_mem_finset_dvd rest

theorem terminal_exists {a c : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (cm : c∈V) : ∃r, End a V r ∧ Walk V c r := by
  let M := V.sup id+1
  generalize he : M-c=n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases done : c∣2^a+1
    · exact ⟨c,⟨cm,done⟩,.refl⟩
    obtain ⟨p,pm,edge⟩ := successor pr eqn cm done
    have incr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ cm).1 (exclusions (pr _ cm)).1
      (pr _ pm).1 (exclusions (pr _ pm)).1 edge
    have first := (pr _ cm).1.two_le
    have last : p≤V.sup id := Finset.le_sup (f:=id) pm
    have dec : M-p<n := by dsimp only [M] at *;omega
    obtain ⟨r,sink,path⟩ := ih _ dec pm rfl
    exact ⟨r,sink,path.head ⟨pm,edge⟩⟩

noncomputable def basin (V : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact V.filter fun c=>Walk V c r

@[simp] theorem mem_basin {V : Finset ℕ} {c r : ℕ} : c∈basin V r ↔ c∈V ∧ Walk V c r := by
  classical
  exact mem_filter

theorem basin_subset {V : Finset ℕ} {r : ℕ} : basin V r⊆V := fun _ m=>(mem_basin.mp m).1

theorem disjoint_basins {a r s : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (first : End a V r) (second : End a V s) (ne : r≠s) :
    Disjoint (basin V r) (basin V s) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨pm,one⟩ := mem_basin.mp m
  exact ne (terminal_unique pr eqn (mem_insert_of_mem pm) first second one (mem_basin.mp n).2)

end OMA.Thirteen43Sinks773
