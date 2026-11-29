import Thirteen43OddIndices

/-! Restoration of the variable 43 supplier and descent when its prime is the full primitive source. -/
namespace OMA.Thirteen43Other
open Finset

abbrev allowed (q p : ℕ) := p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q
abbrev balance (a q : ℕ) (V : Finset ℕ) := (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p)

theorem previous_allowed {q p : ℕ} (ok : allowed q p) : Thirteen43Component.Allowed p := by
  obtain ⟨prime,off,_⟩ := ok
  simp only [mem_insert,mem_singleton,not_or] at off
  exact ⟨prime,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩

theorem restored {a q : ℕ} {V : Finset ℕ} (qprime : q.Prime) (qsize : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    (∀p∈insert q V,Thirteen43Component.Allowed p) ∧ Thirteen43Component.Balance a (insert q V) := by
  have fresh : q∉V := fun m=>(pr _ m).2.2 rfl
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  constructor
  · intro p m
    rcases mem_insert.mp m with rfl|pm
    · exact ⟨qprime,by omega,by omega,by omega,by simp only [mem_insert,mem_singleton];omega⟩
    · exact previous_allowed (pr p pm)
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by calc
        _ = (2^a+1)*2^19*(q+1)*(∏p∈V,(p+1)) := by ring
        _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈V,(p+1)) := by rw [restore]
        _ = _ := by ring
      _ = _ := by rw [eqn];ring

theorem descent {a q m D : ℕ} {V : Finset ℕ} (positive : 0<q) (mle : m≤a) (edge : 43∣q+1)
    (value : D*q=2^a+1) (shape : D*(q+1)=2^m*(2^(a-m)+1)) (eqn : balance a q V) :
    Thirteen43Component.Balance (a-m) V ∧ 43∣2^(a-m)+1 := by
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  have shift : 2^m*2^((a-m)+1)=2^(a+1) := by rw [←pow_add];congr 1;omega
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0<q*2^m by positivity)
    calc
      _ = q*(D*(q+1))*2^19*(∏p∈V,(p+1)) := by rw [shape];ring
      _ = (D*q)*(43*((q+1)/43))*2^19*(∏p∈V,(p+1)) := by rw [restore];ring
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by rw [value];ring
      _ = q*(2^m*2^((a-m)+1))*(3^8*43)*(∏p∈V,p) := by rw [shift,eqn];ring
      _ = _ := by ring
  · have dvd : 43∣2^m*(2^(a-m)+1) := shape ▸ dvd_mul_of_dvd_right edge _
    rcases (show Nat.Prime 43 by decide).dvd_mul.mp dvd with two|yes
    · have d := (show Nat.Prime 43 by decide).dvd_of_dvd_pow two
      exact ((by decide : ¬43∣2) d).elim
    · exact yes

theorem lowered_impossible {a q m D : ℕ} {V : Finset ℕ} (positive : 0<q) (lower : 16≤a-m) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (value : D*q=2^a+1)
    (shape : D*(q+1)=2^m*(2^(a-m)+1)) : False := by
  obtain ⟨bal,forbidden⟩ := descent positive (by omega) edge value shape eqn
  have old := fun p m=>previous_allowed (pr p m)
  have sieve := Thirteen43Component.forbidden_small_indices old bal
  exact Thirteen43.no_seed_43 old bal lower (fun d m=>sieve d ((by decide : ({21,35,63,77,91}:Finset ℕ)⊆{2,4,9,11,13,16,21,32,35,63,64,77,91}) m)) forbidden

/-- The supplying prime is never the entire binary source or the entire odd primitive quotient. -/
theorem proper_supplier {a q : ℕ} {V : Finset ℕ} (floor : 18≤a) (qsize : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) : q≠2^a+1 ∧ 3*q≠2^a+1 := by
  have A : 2^a=2*2^(a-1) := by rw [←pow_succ'];congr 1;omega
  have B : 2^a=4*2^(a-2) := by rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  constructor
  · intro v
    exact lowered_impossible (D:=1) (m:=1) (by omega) (by omega) edge pr eqn (by omega) (by omega)
  · intro v
    exact lowered_impossible (D:=3) (m:=2) (by omega) (by omega) edge pr eqn v (by omega)

end OMA.Thirteen43Other
