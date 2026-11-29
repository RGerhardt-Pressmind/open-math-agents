import Thirteen43TwoLeaves

/-! In the 47-only companion branch, every residual has at least three ordinary leaves. -/
namespace OMA.Thirteen43TwoLeaves
open Finset OMA.QIndex OMA.QSquare OMA.PrimeBlock OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def high_bound (r : ℕ) : ℚ := if r<61 then 31/30 else B r

private theorem high_le_B {r : ℕ} (floor : 47≤r) : high_bound r≤B r := by
  by_cases small : r<61
  · rw [high_bound,if_pos small]
    calc (31:ℚ)/30=B 61 := by norm_num [B]
         _ ≤ B r := B_anti (by omega) (by omega)
  · exact le_of_eq (if_neg small)

private theorem no_small_step {c r : ℕ} (cp : c.Prime) (range : 47≤c ∧ c<61) (rp : r.Prime)
    (r2 : r≠2) (edge : c∣r+1) : 4*c≤r+1 := by
  have choices : c=47 ∨ c=53 ∨ c=59 := by
    have finite : ∀x∈List.range 61,47≤x → x.Prime → x=47 ∨ x=53 ∨ x=59 := by decide +kernel
    exact finite _ (List.mem_range.mpr range.2) range.1 cp
  have lo := two_mul_le cp (by omega) rp r2 edge
  have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  obtain ⟨k,eq⟩ := edge
  by_contra! small
  have bad : r=93 ∨ r=105 ∨ r=117 := by rcases choices with rfl|rfl|rfl <;> omega
  rcases bad with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime 93) rp
  · exact (by decide : ¬Nat.Prime 105) rp
  · exact (by decide : ¬Nat.Prime 117) rp

theorem three_if_large {D G n : ℕ} {R : Finset ℕ} (pg : 0<G)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ ¬r∣G) (low : ∀r∈R,47≤r)
    (bal : D*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r)) (high : (15:ℚ)/14 < mass R) :
    3≤(leaves R).card := by
  have cost (r : ℕ) (m : r∈R) : 0≤high_bound r ∧ high_bound r≤31/30 := by
    by_cases small : r<61
    · rw [high_bound,if_pos small];norm_num
    · rw [high_bound,if_neg small]
      have lower := low r m
      have rr : (47:ℚ)≤r := by exact_mod_cast lower
      refine ⟨div_nonneg (by positivity) (by linarith),?_⟩
      calc B r ≤ B 61 := B_anti (by decide) (by omega)
           _ = _ := by norm_num [B]
  have term (r : ℕ) (m : r∈R) : 1+1/(r:ℚ)≤high_bound r := by
    by_cases small : r<61
    · rw [high_bound,if_pos small]
      have eq : (30:ℚ)≤r := by exact_mod_cast (show 30≤r by have := low r m;omega)
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<30) eq
      linarith
    · rw [high_bound,if_neg small];exact one_add_le_B (pr r m).1.two_le
  have step (c : ℕ) (cm : c∈R) (r : ℕ) (rm : r∈R) (edge : c∣r+1) :
      (1+1/(c:ℚ))*high_bound r≤high_bound c := by
    by_cases small : c<61
    · rw [show high_bound c=31/30 from if_pos small]
      have lo := low c cm
      have gap := no_small_step (pr c cm).1 ⟨lo,small⟩ (pr r rm).1 (pr r rm).2.1 edge
      have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<47) (show (47:ℚ)≤c by exact_mod_cast lo)
      have rb := (high_le_B (low r rm)).trans (B_anti (a:=187) (by decide) (by omega))
      calc
        _ ≤ (1+1/(47:ℚ))*B 187 := mul_le_mul (by linarith) rb (cost r rm).1 (by norm_num)
        _ ≤ _ := by norm_num [B]
    · rw [show high_bound c=B c from if_neg small]
      calc
        _ ≤ (1+1/(c:ℚ))*B r := mul_le_mul_of_nonneg_left (high_le_B (low r rm)) (by positivity)
        _ ≤ B c := B_step (pr c cm).1.two_le (two_mul_le (pr c cm).1 (pr c cm).2.1 (pr r rm).1 (pr r rm).2.1 edge)
  have cap := path_cap pg pr bal high_bound (31/30) cost term step
  by_contra! small
  have top := pow_le_pow_right₀ (by norm_num : 1≤(31:ℚ)/30) (show (leaves R).card≤2 by omega)
  have bad := cap.trans top
  norm_num at bad
  linarith

theorem raw_three_leaves {a G : ℕ} {V : Finset ℕ} (pool : G=3^7*257 ∨ G=3^6*773)
    (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*G*(∏r∈V,r))
    (no23 : 23∉V) (no31 : 31∉V) : 3≤(leaves V).card := by
  obtain ⟨pg,rp,_,hi⟩ := raw_data pool floor pr bal
  have block {r c : ℕ} (m : r∈V) (cp : c.Prime) (c2 : c≠2) (g : ¬c∣G)
      (dv : c∣r+1) (banned : c∈({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)) : False := by
    have cm := source_member (fun x h => (rp x h).1) bal cp c2 g
      ((dv.trans (dvd_prod_of_mem (fun y : ℕ => y+1) m)).mul_left _)
    exact (pr c cm).2 banned
  have low (r : ℕ) (m : r∈V) : 47≤r := by
    by_contra! small
    have choices : ∀x∈List.range 47,permitted x → x=23 ∨ x=29 ∨ x=31 ∨ x=37 ∨ x=41 := by decide +kernel
    rcases choices r (List.mem_range.mpr small) (pr r m) with rfl|rfl|rfl|rfl|rfl
    · exact no23 m
    · exact block (c:=5) m (by decide) (by decide) (by rcases pool with rfl|rfl <;> decide) (by decide) (by decide)
    · exact no31 m
    · exact block (c:=19) m (by decide) (by decide) (by rcases pool with rfl|rfl <;> decide) (by decide) (by decide)
    · exact block (c:=7) m (by decide) (by decide) (by rcases pool with rfl|rfl <;> decide) (by decide) (by decide)
  exact three_if_large pg rp low bal hi

end OMA.Thirteen43TwoLeaves
#print axioms OMA.Thirteen43TwoLeaves.three_if_large
#print axioms OMA.Thirteen43TwoLeaves.raw_three_leaves
