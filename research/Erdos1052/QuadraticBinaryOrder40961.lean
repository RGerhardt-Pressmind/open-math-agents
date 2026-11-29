import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
The binary-source transfer for #81219.H1.
The three-order sieve and double-supplier exclusions are due to @JacksonAHannan,
note #347746. The modular powering implementation follows the OMA Pratt
certificates. Every residual or divisor certificate is checked by the kernel.
-/
-- uses note #347746
namespace OMA.RepeatedQuadraticBinary
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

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

private def P (z : ℕ) : ℕ := (z^2+1)/2

private def Survives (z : ℕ) : Prop := z=40961 ∨ z=114689 ∨ z=163841

private def row (z t : ℕ) : Bool :=
  decide (z<2622 ∨ 250100≤z ∨ z=40961 ∨ z=114689 ∨ z=163841) ||
  decide (1<t ∧ t<z ∧ z%t=0) || decide (1<t ∧ t<P z ∧ P z%t=0) ||
  (decide (t%2=1 ∧ 128*t<2^48) && (modPow (P z) 2 48 (128*t) == 1))

private theorem one_iff {m e : ℕ} (big : 1 < m) (fuel : e<2^48) :
    (2:ZMod m)^e=1 ↔ modPow m 2 48 e=1 := by
  have eq := ZMod.natCast_eq_natCast_iff (2^e) 1 m
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at eq
  rw [eq,modPow_correct _ _ _ _ (by omega) fuel]
  change (2^e)%m=1%m ↔ (2^e)%m=1
  rw [Nat.mod_eq_of_lt big]

private theorem nonone {m e : ℕ} (big : 1 < m) (fuel : e<2^48)
    (cert : modPow m 2 48 e≠1) : (2:ZMod m)^e≠1 := (one_iff big fuel).not.mpr cert

private theorem neg_of_dvd {m e : ℕ} (dv : m∣2^e+1) : (2:ZMod m)^e= -1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private theorem row_sound {z t a : ℕ} (lo : 2622≤z) (hi : z<250100) (zp : z.Prime)
    (pp : (P z).Prime) (large : 2<P z) (da : 128∣a) (hit : P z∣2^a+1)
    (cert : row z t=true) : Survives z := by
  simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at cert
  rcases cert with (((cut|hs)|hs)|⟨⟨od,cap⟩,pow⟩)
  · rcases cut with bad|bad|r
    · omega
    · omega
    · exact r
  · obtain ⟨lt,upper,h⟩ := hs
    rcases (Nat.dvd_prime zp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  · obtain ⟨lt,upper,h⟩ := hs
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  · have neg := neg_of_dvd hit
    have powOne := (one_iff (by omega : 1<P z) cap).2 pow
    obtain ⟨k,hk⟩ := da
    have h : ((2:ZMod (P z))^a)^t=1 := by
      rw [←pow_mul,hk,show 128*k*t=128*t*k by ring,pow_mul,powOne,one_pow]
    rw [neg,(Nat.odd_iff.mpr od).neg_one_pow] at h
    exact False.elim (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.neg_one_ne_one large h)

private def sweep (k : ℕ) : List (ℕ×ℕ) → Bool
  | [] => true
  | (r,s)::xs => row (256*k+1) r && row (256*k+255) s && sweep (k+1) xs

private def Checked (k : ℕ) : Prop :=
  (∃t, row (256*k+1) t=true) ∧ ∃t, row (256*k+255) t=true

private theorem sweep_sound {k j : ℕ} {L : List (ℕ×ℕ)} (test : sweep k L=true)
    (lo : k≤j) (hi : j<k+L.length) : Checked j := by
  induction L generalizing k with
  | nil => simp at hi; omega
  | cons h L ih =>
    obtain ⟨r,s⟩ := h
    simp only [sweep,Bool.and_eq_true] at test
    simp only [List.length_cons] at hi
    by_cases eq : j=k
    · subst j
      exact ⟨⟨r,test.1.1⟩,s,test.1.2⟩
    · exact ih test.2 (by omega) (by omega)

private theorem block10 {j : ℕ} (lo : 10≤j) (hi : j<42) : Checked j :=
  sweep_sound (L:=[(0, 5),(3, 37),(7, 3),(21645, 5),(3, 11),(23, 3),(17, 19),(3, 17),(11, 3),(5, 97),(3, 5),(19, 3),(43, 7),(3, 5),(5, 3),(37, 5),(3, 13),(31, 3),(67, 13),(3, 7),(57615, 3),(5, 41),(3, 5),(7, 3),(5, 17),(3, 5),(13, 3),(5, 71),(3, 67),(5, 3),(7, 5),(3, 13)]) (k:=10) (by decide +kernel) lo hi

private theorem block42 {j : ℕ} (lo : 42≤j) (hi : j<74) : Checked j :=
  sweep_sound (L:=[(5, 3),(101, 7),(3, 259155),(41, 3),(5, 53),(3, 11),(181, 3),(5, 61),(3, 5),(11, 3),(5, 5),(3, 23),(5, 3),(3733, 5),(3, 13),(5, 3),(31, 11),(3, 193),(13, 3),(7, 59),(3, 5),(127, 3),(5, 7),(3, 5),(61, 3),(17, 13),(3, 17),(5, 3),(313635, 5),(3, 7),(5, 3),(11, 19)]) (k:=42) (by decide +kernel) lo hi

private theorem block74 {j : ℕ} (lo : 74≤j) (hi : j<106) : Checked j :=
  sweep_sound (L:=[(3, 73),(7, 3),(5, 23),(3, 41),(19, 3),(5, 829),(3, 5),(89, 3),(7, 5),(3, 5),(5, 3),(47, 5),(3, 1861),(5, 3),(13, 5),(3, 17),(13, 3),(5, 11),(3, 7),(29, 3),(5, 83),(3, 5),(7, 3),(19, 5),(3, 5),(5, 3),(320025, 5),(3, 89),(5, 3),(7, 79),(3, 13),(17, 3)]) (k:=74) (by decide +kernel) lo hi

private theorem block106 {j : ℕ} (lo : 106≤j) (hi : j<138) : Checked j :=
  sweep_sound (L:=[(11, 7),(3, 5),(43, 3),(5, 29),(3, 5),(157, 3),(53, 5),(3, 7),(5, 3),(59, 5),(3, 61),(7, 3),(17, 41),(3, 13),(31, 3),(5, 13),(3, 23),(293, 3),(5, 11),(3, 5),(5, 3),(13, 7),(3, 5),(5, 3),(23, 5),(3, 53),(47, 3),(79, 5),(3, 7),(17, 3),(37, 17),(3, 5)]) (k:=106) (by decide +kernel) lo hi

private theorem block138 {j : ℕ} (lo : 138≤j) (hi : j<170) : Checked j :=
  sweep_sound (L:=[(7, 3),(5, 3697),(3, 5),(5, 3),(5, 5),(3, 191),(5, 3),(7, 5),(3, 11),(5, 3),(17, 7),(3, 19),(11, 3),(29, 167),(3, 53),(13, 3),(5, 41),(3, 5),(5, 3),(5, 11),(3, 13),(5, 3),(0, 5),(3, 113),(67, 3),(41, 5),(3, 41),(53, 3),(7, 17),(3, 29),(41, 3),(5, 7)]) (k:=138) (by decide +kernel) lo hi

private theorem block170 {j : ℕ} (lo : 170≤j) (hi : j<202) : Checked j :=
  sweep_sound (L:=[(3, 5),(5, 3),(11, 67),(3, 5),(5, 3),(71, 5),(3, 7),(113, 3),(11257, 5),(3, 11),(7, 3),(5, 29),(3, 79),(11, 3),(5, 13),(3, 5),(17, 3),(7, 17),(3, 5),(5, 3),(127, 5),(3, 23),(13, 3),(4768065, 5),(3, 37),(29, 3),(5, 29),(3, 7),(173, 3),(5, 13),(3, 5),(7, 3)]) (k:=170) (by decide +kernel) lo hi

private theorem block202 {j : ℕ} (lo : 202≤j) (hi : j<234) : Checked j :=
  sweep_sound (L:=[(5, 157),(3, 5),(5, 3),(11, 5),(3, 19),(197, 3),(7, 5),(3, 2822295),(37, 3),(19, 7),(3, 11),(31, 3),(5, 23),(3, 5),(11, 3),(73, 5),(3, 7),(5, 3),(17, 5),(3, 17),(7, 3),(29, 11),(3, 239),(229, 3),(47, 53),(3, 5),(2749, 3),(5, 97),(3, 5),(13, 3),(5, 7),(3, 37)]) (k:=202) (by decide +kernel) lo hi

private theorem block234 {j : ℕ} (lo : 234≤j) (hi : j<266) : Checked j :=
  sweep_sound (L:=[(5, 3),(7069035, 5),(3, 13),(17, 3),(11, 17),(3, 7),(373, 3),(103, 41),(3, 5),(7, 3),(5, 19),(3, 5),(71, 3),(37, 5),(3, 5),(5, 3),(7, 5),(3, 31),(5, 3),(239, 7),(3, 29),(97, 3),(5, 11),(3, 5),(257, 3),(5, 101),(3, 5),(109, 3),(5, 13),(3, 19),(5, 3),(179, 5)]) (k:=234) (by decide +kernel) lo hi

private theorem block266 {j : ℕ} (lo : 266≤j) (hi : j<298) : Checked j :=
  sweep_sound (L:=[(3, 677),(29, 3),(19, 5),(3, 29),(13, 3),(7, 179),(3, 17),(47, 3),(5, 7),(3, 5),(5, 3),(5, 5),(3, 11),(5, 3),(43, 5),(3, 7),(11, 3),(13, 23),(3, 241),(7, 3),(211, 13),(3, 5),(17, 3),(5, 11),(3, 5),(23, 3),(7, 107),(3, 73),(5, 3),(173, 5),(3, 11290455),(139, 3)]) (k:=266) (by decide +kernel) lo hi

private theorem block298 {j : ℕ} (lo : 298≤j) (hi : j<330) : Checked j :=
  sweep_sound (L:=[(13, 5),(3, 61),(157, 3),(251, 13),(3, 7),(53, 3),(5, 28621),(3, 5),(7, 3),(5, 37),(3, 5),(5, 3),(61, 5),(3, 11),(5, 3),(7, 31),(3, 13),(11, 3),(5, 7),(3, 127),(17, 3),(5, 17),(3, 5),(37, 3),(13, 11),(3, 7),(5, 3),(19, 5),(3, 97),(7, 3),(233, 5),(3, 23)]) (k:=298) (by decide +kernel) lo hi

private theorem block330 {j : ℕ} (lo : 330≤j) (hi : j<362) : Checked j :=
  sweep_sound (L:=[(6969765, 3),(5, 113),(3, 5),(163, 3),(5, 191),(3, 5),(5, 3),(11, 7),(3, 5),(5, 3),(29, 5),(3, 29),(5, 3),(277, 83),(3, 7),(53, 3),(101, 211),(3, 5),(7, 3),(5, 7839825),(3, 5),(59, 3),(97, 23),(3, 13),(5, 3),(7, 5),(3, 59),(5, 3),(37, 7),(3, 157),(23, 3),(13, 17)]) (k:=330) (by decide +kernel) lo hi

private theorem block362 {j : ℕ} (lo : 362≤j) (hi : j<394) : Checked j :=
  sweep_sound (L:=[(3, 5),(19, 3),(5, 41),(3, 5),(43, 3),(47, 5),(3, 5),(5, 3),(11, 5),(3, 2161),(5, 3),(17, 67),(3, 17),(18000375, 3),(7, 103),(3, 11),(41, 3),(5, 7),(3, 5),(11, 3),(19, 5),(3, 197),(5, 3),(13, 5),(3, 7),(13, 3),(71, 11),(3, 9734205),(7, 3),(199, 17),(3, 13),(37, 3)]) (k:=362) (by decide +kernel) lo hi

private theorem block394 {j : ℕ} (lo : 394≤j) (hi : j<426) : Checked j :=
  sweep_sound (L:=[(5, 13),(3, 5),(5, 3),(7, 139),(3, 23),(5, 3),(13, 5),(3, 317),(5, 3),(11, 5),(3, 199),(20995605, 3),(23, 31),(3, 7),(149, 3),(5, 10758195),(3, 5),(7, 3),(29, 5),(3, 5),(5, 3),(131, 5),(3, 13),(5, 3),(7, 13),(3, 79),(19, 3),(5, 7),(3, 5),(22903335, 3),(5, 12101),(3, 5)]) (k:=394) (by decide +kernel) lo hi

private theorem block426 {j : ℕ} (lo : 426≤j) (hi : j<458) : Checked j :=
  sweep_sound (L:=[(13, 3),(5, 5),(3, 7),(5, 3),(31, 5),(3, 13),(7, 3),(97, 5),(3, 19),(193, 3),(11, 617),(3, 31),(61, 3),(5, 73),(3, 5),(17, 3),(5, 7),(3, 11),(5, 3),(17, 5),(3, 41),(11, 3),(0, 137),(3, 7),(13, 3),(263, 251),(3, 89),(7, 3),(5, 11),(3, 5),(107, 3),(5, 13)]) (k:=426) (by decide +kernel) lo hi

private theorem block458 {j : ℕ} (lo : 458≤j) (hi : j<490) : Checked j :=
  sweep_sound (L:=[(3, 5),(5, 3),(7, 5),(3, 101),(5, 3),(13, 7),(3, 27676335),(13, 3),(5, 67153),(3, 23),(173, 3),(5, 4421),(3, 5),(5, 3),(5, 19),(3, 5),(5, 3),(17, 5),(3, 11),(19, 3),(13, 47),(3, 103),(11, 3),(7, 163),(3, 61),(53, 3),(5, 7),(3, 5),(83, 3),(5, 11),(3, 5),(5, 3)]) (k:=458) (by decide +kernel) lo hi

private theorem block490 {j : ℕ} (lo : 490≤j) (hi : j<522) : Checked j :=
  sweep_sound (L:=[(73, 5),(3, 7),(17, 3),(61, 17),(3, 13),(7, 3),(19, 13),(3, 5),(23, 3),(5, 31),(3, 5),(5, 3),(7, 5),(3, 5),(5, 3),(17, 5),(3, 107),(5, 3),(47, 5),(3, 11),(137, 3),(5, 13),(3, 7),(11, 3),(5, 17),(3, 5),(7, 3),(13, 5),(3, 5),(5, 3),(1949, 5),(3, 64153)]) (k:=490) (by decide +kernel) lo hi

private theorem block522 {j : ℕ} (lo : 522≤j) (hi : j<554) : Checked j :=
  sweep_sound (L:=[(5, 3),(7, 53),(3, 13),(35280525, 3),(17, 7),(3, 17),(29, 3),(5, 19),(3, 5),(5, 3),(5, 5),(3, 7),(5, 3),(11, 5),(3, 23),(7, 3),(43, 5),(3, 9331065),(9331335, 3),(5, 89),(3, 11),(13, 3),(5, 17),(3, 5),(11, 3),(233, 7),(3, 13),(5, 3),(103, 5),(3, 1289),(251, 3),(19, 11)]) (k:=522) (by decide +kernel) lo hi

private theorem block554 {j : ℕ} (lo : 554≤j) (hi : j<586) : Checked j :=
  sweep_sound (L:=[(3, 7),(47, 3),(13, 113),(3, 211),(7, 3),(5, 23),(3, 5),(5, 3),(5, 101),(3, 5),(5, 3),(7, 5),(3, 37),(23, 3),(11, 7),(3, 41),(337, 3),(127, 127),(3, 47),(383, 3),(5, 13),(3, 5),(5, 3),(17, 79),(3, 17),(5, 3),(37, 5),(3, 21678045),(13, 3),(41, 5),(3, 98873),(31, 3)]) (k:=554) (by decide +kernel) lo hi

private theorem block586 {j : ℕ} (lo : 586≤j) (hi : j<618) : Checked j :=
  sweep_sound (L:=[(7, 11),(3, 13),(109, 3),(5, 7),(3, 5),(19, 3),(5, 31),(3, 5),(5, 3),(13, 5),(3, 7),(5, 3),(17, 5),(3, 269),(7, 3),(11, 37),(3, 29),(46542555, 3),(5, 61),(3, 5),(5, 3),(7, 317),(3, 11),(5, 3),(19, 5),(3, 13),(11, 3),(23, 13),(3, 313),(29, 3),(31, 17),(3, 7)]) (k:=586) (by decide +kernel) lo hi

private theorem block618 {j : ℕ} (lo : 618≤j) (hi : j<650) : Checked j :=
  sweep_sound (L:=[(19801, 3),(5, 11),(3, 5),(7, 3),(5, 43),(3, 31),(5, 3),(50000625, 5),(3, 13),(151, 3),(7, 23),(3, 17),(29, 3),(67, 7),(3, 131),(347, 3),(5, 149),(3, 5),(23, 3),(313, 5),(3, 7),(5, 3),(0, 5),(3, 11),(7, 3),(97, 19),(3, 163),(11, 3),(59, 17),(3, 5),(19, 3),(5, 27039675)]) (k:=618) (by decide +kernel) lo hi

private theorem block650 {j : ℕ} (lo : 650≤j) (hi : j<682) : Checked j :=
  sweep_sound (L:=[(3, 5),(5, 3),(83, 7),(3, 5),(5, 3),(73, 5),(3, 79),(5, 3),(13, 73),(3, 7),(13, 3),(5, 53),(3, 19),(7, 3),(5, 577),(3, 5),(5, 3),(11, 5),(3, 5),(5, 3),(7, 5),(3, 61),(71, 3),(13, 7),(3, 11),(13, 3),(61, 71),(3, 37),(11, 3),(5, 37),(3, 5),(5, 3)]) (k:=650) (by decide +kernel) lo hi

private theorem block682 {j : ℕ} (lo : 682≤j) (hi : j<714) : Checked j :=
  sweep_sound (L:=[(23, 53),(3, 5),(5, 3),(113, 5),(3, 397),(5, 3),(13, 5),(3, 29),(30470745, 3),(7, 13),(3, 41),(37, 3),(5, 7),(3, 5),(17, 3),(109, 17),(3, 127),(5, 3),(11, 5),(3, 7),(29, 3),(63259455, 229),(3, 13),(7, 3),(149, 241),(3, 11),(211, 3),(5, 2017),(3, 5),(11, 3),(7, 349),(3, 47)]) (k:=682) (by decide +kernel) lo hi

private theorem block714 {j : ℕ} (lo : 714≤j) (hi : j<746) : Checked j :=
  sweep_sound (L:=[(5, 3),(65437515, 5),(3, 31),(173, 3),(269, 11),(3, 19),(877, 3),(5, 109),(3, 7),(13, 3),(5, 89),(3, 5),(7, 3),(5, 227),(3, 431),(5, 3),(17, 5),(3, 17),(5, 3),(7, 41),(3, 69148065),(83, 3),(5, 7),(3, 5),(13, 3),(5, 64333),(3, 5),(5, 3),(41, 5),(3, 7),(5, 3),(269, 5)]) (k:=714) (by decide +kernel) lo hi

private theorem block746 {j : ℕ} (lo : 746≤j) (hi : j<778) : Checked j :=
  sweep_sound (L:=[(3, 71424405),(7, 3),(53, 17),(3, 37),(101, 3),(13, 11),(3, 5),(43, 3),(5, 347),(3, 5),(103, 3),(5, 7),(3, 83),(5, 3),(29, 5),(3, 17),(19, 3),(37, 131),(3, 7),(37, 3),(11, 23),(3, 421),(7, 3),(5, 13),(3, 5),(31, 3),(257, 5),(3, 11),(5, 3),(7, 5),(3, 19),(11, 3)]) (k:=746) (by decide +kernel) lo hi

private theorem block778 {j : ℕ} (lo : 778≤j) (hi : j<810) : Checked j :=
  sweep_sound (L:=[(151, 7),(3, 41),(233, 3),(17, 61),(3, 13),(41, 3),(5, 11),(3, 5),(311, 3),(5, 61),(3, 37),(5, 3),(13, 5),(3, 29),(5, 3),(89, 181),(3, 43),(271, 3),(7, 373),(3, 281),(17, 3),(5, 7),(3, 5),(53, 3),(31, 199),(3, 5),(5, 3),(13, 5),(3, 7),(5, 3),(131, 13),(3, 31)]) (k:=778) (by decide +kernel) lo hi

private theorem block810 {j : ℕ} (lo : 810≤j) (hi : j<842) : Checked j :=
  sweep_sound (L:=[(7, 3),(191, 97),(3, 23),(84604845, 3),(5, 19),(3, 5),(13, 3),(7, 11),(3, 71),(5, 3),(23, 5),(3, 13),(163, 3),(59, 5),(3, 11897),(127, 3),(5, 109),(3, 7),(17, 3),(5, 17),(3, 5),(7, 3),(11, 5),(3, 17),(5, 3),(181, 5),(3, 353),(47, 3),(7, 5),(3, 11),(359, 3),(5, 7)]) (k:=810) (by decide +kernel) lo hi

private theorem block842 {j : ℕ} (lo : 842≤j) (hi : j<874) : Checked j :=
  sweep_sound (L:=[(3, 67),(11, 3),(5, 91394355),(3, 5),(5, 3),(29, 13),(3, 7),(5, 3),(167, 5),(3, 41),(7, 3),(139, 5),(3, 47),(13, 3),(419, 41),(3, 5),(47114925, 3),(5, 137),(3, 5),(227, 3),(5, 7),(3, 29),(5, 3),(11, 5),(3, 81509),(5, 3),(13, 269),(3, 7),(283, 3),(5, 19),(3, 11),(7, 3)]) (k:=842) (by decide +kernel) lo hi

private theorem block874 {j : ℕ} (lo : 874≤j) (hi : j<906) : Checked j :=
  sweep_sound (L:=[(5, 17497),(3, 5),(11, 3),(5, 73),(3, 5),(5, 3),(7, 5),(3, 23),(43, 3),(17, 7),(3, 17),(71, 3),(5, 13),(3, 59),(281, 3),(5, 71),(3, 5),(5, 3),(5, 29),(3, 79),(5, 3),(19, 5),(3, 73),(277, 3),(11, 5),(3, 13),(17, 3),(7, 17),(3, 31),(104373255, 3),(5, 7),(3, 5)]) (k:=874) (by decide +kernel) lo hi

private theorem block906 {j : ℕ} (lo : 906≤j) (hi : j<938) : Checked j :=
  sweep_sound (L:=[(41, 3),(13, 191),(3, 97),(5, 3),(401, 5),(3, 7),(23, 3),(37, 5),(3, 13),(7, 3),(421, 11),(3, 5),(13, 3),(5, 229),(3, 5),(137, 3),(7, 5),(3, 43),(5, 3),(43, 5),(3, 307),(5, 3),(353, 19),(3, 15497),(17, 3),(11, 17),(3, 7),(13, 3),(5, 107),(3, 5),(7, 3),(5, 109)]) (k:=906) (by decide +kernel) lo hi

private theorem block938 {j : ℕ} (lo : 938≤j) (hi : j<970) : Checked j :=
  sweep_sound (L:=[(3, 11),(5, 3),(39937, 5),(3, 239),(11, 3),(7, 5),(3, 853),(114308145, 3),(13, 7),(3, 19),(13, 3),(5, 11),(3, 5),(17, 3),(19, 17),(3, 7),(5, 3),(17, 5),(3, 409),(7, 3),(23, 383),(3, 277),(53, 3),(5, 59227935),(3, 5),(29, 3),(5, 13),(3, 5),(67, 3),(5, 7),(3, 5),(5, 3)]) (k:=938) (by decide +kernel) lo hi

private theorem block970 {j : ℕ} (lo : 970≤j) (hi : j<977) : Checked j :=
  sweep_sound (L:=[(239, 5),(3, 11),(13, 3),(997, 23),(3, 7),(11, 3),(5, 0)]) (k:=970) (by decide +kernel) lo hi

private theorem checked {j : ℕ} (lo : 10≤j) (hi : j<977) : Checked j := by
  by_cases b42 : j<42
  · exact block10 (by omega) b42
  by_cases b74 : j<74
  · exact block42 (by omega) b74
  by_cases b106 : j<106
  · exact block74 (by omega) b106
  by_cases b138 : j<138
  · exact block106 (by omega) b138
  by_cases b170 : j<170
  · exact block138 (by omega) b170
  by_cases b202 : j<202
  · exact block170 (by omega) b202
  by_cases b234 : j<234
  · exact block202 (by omega) b234
  by_cases b266 : j<266
  · exact block234 (by omega) b266
  by_cases b298 : j<298
  · exact block266 (by omega) b298
  by_cases b330 : j<330
  · exact block298 (by omega) b330
  by_cases b362 : j<362
  · exact block330 (by omega) b362
  by_cases b394 : j<394
  · exact block362 (by omega) b394
  by_cases b426 : j<426
  · exact block394 (by omega) b426
  by_cases b458 : j<458
  · exact block426 (by omega) b458
  by_cases b490 : j<490
  · exact block458 (by omega) b490
  by_cases b522 : j<522
  · exact block490 (by omega) b522
  by_cases b554 : j<554
  · exact block522 (by omega) b554
  by_cases b586 : j<586
  · exact block554 (by omega) b586
  by_cases b618 : j<618
  · exact block586 (by omega) b618
  by_cases b650 : j<650
  · exact block618 (by omega) b650
  by_cases b682 : j<682
  · exact block650 (by omega) b682
  by_cases b714 : j<714
  · exact block682 (by omega) b714
  by_cases b746 : j<746
  · exact block714 (by omega) b746
  by_cases b778 : j<778
  · exact block746 (by omega) b778
  by_cases b810 : j<810
  · exact block778 (by omega) b810
  by_cases b842 : j<842
  · exact block810 (by omega) b842
  by_cases b874 : j<874
  · exact block842 (by omega) b874
  by_cases b906 : j<906
  · exact block874 (by omega) b906
  by_cases b938 : j<938
  · exact block906 (by omega) b938
  by_cases b970 : j<970
  · exact block938 (by omega) b970
  exact block970 (by omega) hi

private theorem classify {z a : ℕ} (zp : z.Prime) (lo : 2622≤z) (hi : z<250100)
    (pp : (P z).Prime) (large : 2<P z) (da : 128∣a) (hit : P z∣2^a+1) : Survives z := by
  have bp := binary_phase pp large da hit
  have half : 2*P z=z^2+1 := by
    have ed := ((zp.odd_of_ne_two (by omega)).pow (n:=2)).add_one.two_dvd
    dsimp [P]
    omega
  have zmod : z^2%512=1 := by omega
  have tt : ∀x : Fin 512, x.val^2%512=1 → x.val%256=1 ∨ x.val%256=255 := by decide +kernel
  rw [Nat.pow_mod] at zmod
  have zz := tt ⟨z%512,Nat.mod_lt _ (by decide)⟩ zmod
  dsimp only at zz
  rw [Nat.mod_mod_of_dvd z (by decide : 256∣512)] at zz
  have seen := checked (j:=z/256) (by omega) (by omega)
  rcases zz with r|r
  · obtain ⟨t,ht⟩:=seen.1
    rw [show 256*(z/256)+1=z by omega] at ht
    exact row_sound lo hi zp pp large da hit ht
  · obtain ⟨t,ht⟩:=seen.2
    rw [show 256*(z/256)+255=z by omega] at ht
    exact row_sound lo hi zp pp large da hit ht

private theorem lift_half_order {m t a : ℕ} (large : 2 < m)
    (ord : orderOf (2:ZMod m)=2*t) (hit : m∣2^a+1) : 2^t+1∣2^a+1 := by
  have neg := neg_of_dvd hit
  have plus : (2:ZMod m)^(2*a)=1 := by rw [mul_comm,pow_mul,neg]; norm_num
  have dv := orderOf_dvd_of_pow_eq_one plus
  rw [ord] at dv
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<(2:ℕ)) dv
  have ko : Odd k := by
    rcases Nat.even_or_odd k with ⟨s,es⟩|od
    · have ae : a=(2*t)*s := by rw [hk,es]; ring
      have pos : (2:ZMod m)^a=1 := by rw [ae,pow_mul,←ord,pow_orderOf_eq_one,one_pow]
      exact False.elim (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.neg_one_ne_one large (neg.symm.trans pos))
    · exact od
  rw [hk,pow_mul]
  simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (2^t) 1

private theorem divides_power_plus {m t : ℕ} (large : 1 < m) (fuel : t<2^48)
    (cert : modPow m 2 48 t+1=m) : m∣2^t+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mod_eq_of_lt large,←modPow_correct _ _ _ _ (by omega) fuel,cert,Nat.mod_self]

private theorem binary_component {n : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (positive : 0<padicValNat 2 n) : 2^(padicValNat 2 n)+1∣n := by
  have m := Nat.prime_two.mem_primeFactors (dvd_of_one_le_padicValNat positive) good.2.ne'
  have h := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) m
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul good,Nat.factorization_def n Nat.prime_two,add_comm] at h
  have od : Odd (2^(padicValNat 2 n)+1) :=
    ((by decide : Even (2:ℕ)).pow_of_ne_zero positive.ne').add_one
  exact od.coprime_two_right.dvd_of_dvd_mul_left h

private theorem double_source {n z c s q : ℕ} {S : Finset ℕ}
    (good : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (minz : ∀p∈S,z≤p) (cp : c.Prime) (sp : s.Prime) (qp : q.Prime)
    (c2 : c≠2) (s2 : s≠2) (q2 : q≠2) (cz : c<z) (sz : s<z) (qz : q<z)
    (cd : c∣n) (sd : s∣n) (qd : q∣n) (ne : q≠s) (cs : c∣s+1) (cq : c∣q+1) : False := by
  have mc := cp.mem_primeFactors cd good.2.ne'
  have ms := sp.mem_primeFactors sd good.2.ne'
  have mq := qp.mem_primeFactors qd good.2.ne'
  have once := below_min good hs minz
  apply unique_supply good cp c2 (once _ mc c2 cz) ms mq ne
  · simpa only [once _ ms s2 sz,pow_one] using cs
  · simpa only [once _ mq q2 qz,pow_one] using cq


private theorem order40961 : orderOf (2:ZMod 838901761)=104862720 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · exact (one_iff (by decide) (by decide)).2 (by decide +kernel)
  · intro r rp rd
    have mem := Nat.mem_primeFactors.mpr ⟨rp,rd,(by decide : (104862720:ℕ)≠0)⟩
    have fac : (104862720:ℕ).primeFactors=({2,3,5,6827}:Finset ℕ) := by decide +kernel
    rw [fac] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> exact nonone (by decide) (by decide) (by decide +kernel)

private theorem order114689 : orderOf (2:ZMod 6576783361)=411048960 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · exact (one_iff (by decide) (by decide)).2 (by decide +kernel)
  · intro r rp rd
    have mem := Nat.mem_primeFactors.mpr ⟨rp,rd,(by decide : (411048960:ℕ)≠0)⟩
    have fac : (411048960:ℕ).primeFactors=({2,3,5,7,3823}:Finset ℕ) := by decide +kernel
    rw [fac] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact nonone (by decide) (by decide) (by decide +kernel)

private theorem order163841 : orderOf (2:ZMod 13421936641)=39946240 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · exact (one_iff (by decide) (by decide)).2 (by decide +kernel)
  · intro r rp rd
    have mem := Nat.mem_primeFactors.mpr ⟨rp,rd,(by decide : (39946240:ℕ)≠0)⟩
    have fac : (39946240:ℕ).primeFactors=({2,5,47,83}:Finset ℕ) := by decide +kernel
    rw [fac] at mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> exact nonone (by decide) (by decide) (by decide +kernel)

theorem transfer : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z n S zp lo hi good hs minz da seeds pp hit
  let a:=padicValNat 2 n
  change P z∣2^a+1 at hit
  change (P z).Prime at pp
  have large : 2<P z := by
    have zz := Nat.mul_le_mul lo lo
    dsimp [P]; rw [pow_two]; clear * - zz; omega
  have apos : 0<a := by
    by_contra! zero
    have az : a=0 := Nat.eq_zero_of_le_zero zero
    rw [az,pow_zero] at hit
    exact (not_le_of_gt large) (Nat.le_of_dvd (by decide : 0<1+1) hit)
  have full := binary_component good apos
  change 2^a+1∣n at full
  have classes := classify zp lo hi pp large da hit
  rcases classes with e|e|e
  · subst z
    change 838901761∣2^a+1 at hit
    exact ⟨rfl,(lift_half_order (by decide) (show orderOf (2:ZMod 838901761)=2*52431360 from order40961) hit).trans full⟩
  · subst z
    change 6576783361∣2^a+1 at hit
    have fixed := lift_half_order (by decide) (show orderOf (2:ZMod 6576783361)=2*205524480 from order114689) hit
    have qn := ((divides_power_plus (m:=61441) (t:=205524480) (by decide) (by decide) (by decide +kernel)).trans fixed).trans full
    exact False.elim (double_source (c:=31) (s:=991) (q:=61441) good hs minz
      (by norm_num1) (by norm_num1) (by norm_num1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (seeds 31 (by decide)) (seeds 991 (by decide)) qn
      (by decide) (by decide) (by decide))
  · subst z
    change 13421936641∣2^a+1 at hit
    have fixed := lift_half_order (by decide) (show orderOf (2:ZMod 13421936641)=2*19973120 from order163841) hit
    have qn := ((divides_power_plus (m:=40961) (t:=19973120) (by decide) (by decide) (by decide +kernel)).trans fixed).trans full
    exact False.elim (double_source (c:=3) (s:=5) (q:=40961) good hs minz
      (by norm_num1) (by norm_num1) (by norm_num1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (seeds 3 (by decide)) (seeds 5 (by decide)) qn
      (by decide) (by decide) (by decide))

end OMA.RepeatedQuadraticBinary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := OMA.RepeatedQuadraticBinary.transfer
