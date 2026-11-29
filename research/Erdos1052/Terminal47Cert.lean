import Terminal47Table

/-! Ends of the bounded shift paths starting at 127. The modular exponentiation proof
is adapted from @MatriX- in OMA PR #42675. -/

namespace OMA.Eleven47.Terminal127.Pow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.Eleven47.Terminal127.Pow

namespace OMA.Eleven47.Terminal127

private def finalOK (r : ℕ) : Bool :=
  if (r-1)%32=0 then
    ((r-1)/32).primeFactorsList.all (fun p =>
      decide (p<53 ∨ Pow.modPow r 2 20 (8*p)≠r-1 ∨
        (r=1149857 ∧ p=35933) ∨ (r=1293857 ∧ p=40433)))
  else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem ends_checked : nodes.all finalOK=true := by decide +kernel

private theorem source_mod {r e : ℕ} (hr : 1<r) (src : r∣2^e+1) : 2^e%r=r-1 := by
  have zero := Nat.mod_eq_zero_of_dvd src
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at zero
  have smallMod := Nat.mod_lt (2^e) (by omega : 0<r)
  by_contra ne
  rw [Nat.mod_eq_of_lt (by omega : 2^e%r+1<r)] at zero
  omega

theorem terminal_pairs {S : Finset ℕ} (data : ∀q∈S,127<q ∧ q.Prime)
    (shift : ∀q∈S,∀c : ℕ,c.Prime → c≤127 → c∣q+1 → c∈small)
    {r p : ℕ} (walk : Walk S 127 r) (cap : r≤2000000) (pr : p.Prime) (lo : 53≤p)
    (dv : 32*p∣r-1) (src : r∣2^(8*p)+1) :
    (r=1149857 ∧ p=35933) ∨ (r=1293857 ∧ p=40433) := by
  obtain ⟨rlo,_,mem⟩ := walk_nodes data shift walk
  have upper := Nat.le_of_dvd (show 0<r-1 by omega) dv
  have d32 : 32∣r-1 := dvd_trans (dvd_mul_right 32 p) dv
  obtain ⟨k,eq⟩ := dv
  have dp : p∣(r-1)/32 := ⟨k,by rw [eq,Nat.mul_assoc];omega⟩
  have factor : p∈((r-1)/32).primeFactorsList :=
    (Nat.mem_primeFactorsList_iff_dvd (by omega) pr).mpr dp
  have row := List.all_eq_true.mp ends_checked r (mem cap)
  simp only [finalOK,Nat.mod_eq_zero_of_dvd d32,if_true] at row
  have either := of_decide_eq_true (List.all_eq_true.mp row p factor)
  have correct := Pow.modPow_correct r 2 20 (8*p) (by omega) (by norm_num;omega)
  exact (either.resolve_left (by omega)).resolve_left (not_not_intro (correct.trans (source_mod (by omega) src)))

private def predOK (u : ℕ) : Bool :=
  decide ((u∣1149857+1 → u=127) ∧ (u∣1293857+1 → u=71881))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
private theorem pred_checked : nodes.all predOK=true := by decide +kernel

theorem terminal_last_edge {S : Finset ℕ} (data : ∀q∈S,127<q ∧ q.Prime)
    (shift : ∀q∈S,∀c : ℕ,c.Prime → c≤127 → c∣q+1 → c∈small)
    {u r p : ℕ} (walk : Walk S 127 u) (step : r∈S ∧ u∣r+1)
    (cap : r≤2000000) (pr : p.Prime) (lo : 53≤p) (dv : 32*p∣r-1) (src : r∣2^(8*p)+1) :
    (r=1149857 ∧ p=35933 ∧ u=127) ∨ (r=1293857 ∧ p=40433 ∧ u=71881) := by
  obtain ⟨ulo,upr,mem⟩ := walk_nodes data shift walk
  obtain ⟨rlo,rpr⟩ := data r step.1
  have oddR := Nat.odd_iff.mp (rpr.odd_of_ne_two (by omega))
  have d2 : 2*u∣r+1 := (upr.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega) step.2
  have less := Nat.le_of_dvd (Nat.succ_pos r) d2
  have prev := of_decide_eq_true (List.all_eq_true.mp pred_checked u (mem (by omega)))
  rcases terminal_pairs data shift (walk.tail step) cap pr lo dv src with ⟨hr,hp⟩|⟨hr,hp⟩
  · subst r
    exact Or.inl ⟨rfl,hp,prev.1 step.2⟩
  · subst r
    exact Or.inr ⟨rfl,hp,prev.2 step.2⟩

end OMA.Eleven47.Terminal127

