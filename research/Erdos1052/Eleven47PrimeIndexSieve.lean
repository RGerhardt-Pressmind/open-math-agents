import Mathlib

/-! Prime-index exclusions in the normalized 31,47 branch of #50486.H4.
Every prime divisor of a/8 is at least 241. Between 53 and 397, explicit
successor chains exclude all primes apart from 241, 293, 311, and 349.
The source factors were identified in the Cunningham Project tables and
FactorDB. All powers, prime certificates, and successor divisibilities are
checked here in Lean. -/

/- Closure of ordinary prime divisors under the literal 31,47 equation of #50486.H4. -/
namespace OMA.Eleven47Index
open Finset

abbrev Allowed (r : ℕ) : Prop := 47<r ∧ r.Prime ∧ r≠2 ∧
  r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)

abbrev Balance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^27*(47+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*47)*(∏r∈R,r)

abbrev Unused (R : Finset ℕ) : Prop := ∀r∈R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1

abbrev Budget (R : Finset ℕ) : Prop := (∑r∈R,(r+1).factorization 3)+(47+1).factorization 3=5

abbrev Sieve (a : ℕ) : Prop := ∀d:ℕ,1≤d → d≤400 →
  d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) → a%(2*d)≠d

private theorem support {a c : ℕ} {R : Finset ℕ} (pr : ∀r∈R,Allowed r) (bal : Balance a R)
    (pc : c.Prime) (cop : c.Coprime (2*3*257*37*31*47))
    (dv : c∣(2^a+1)*2^27*(47+1)*(∏r∈R,(r+1))) : c∈R := by
  rw [bal] at dv
  have off {x : ℕ} (fx : x∣2*3*257*37*31*47) : ¬c∣x :=
    fun h => pc.coprime_iff_not_dvd.mp cop (h.trans fx)
  obtain left|right := pc.dvd_mul.mp dv
  · rcases pc.dvd_mul.mp left with a2|fixed
    · exact (off (by decide) (pc.dvd_of_dvd_pow a2)).elim
    · simp only [Nat.Prime.dvd_mul pc] at fixed
      rcases fixed with (((h3|h257)|h37)|h31)|h47
      · exact (off (by decide) (pc.dvd_of_dvd_pow h3)).elim
      · exact (off (by decide) h257).elim
      · exact (off (by decide) h37).elim
      · exact (off (by decide) h31).elim
      · exact (off (by decide) h47).elim
  · obtain ⟨r,mem,rd⟩ := pc.prime.exists_mem_finset_dvd right
    exact (Nat.prime_dvd_prime_iff_eq pc (pr r mem).2.1).mp rd ▸ mem

theorem seed {a c : ℕ} {R : Finset ℕ} (pr : ∀r∈R,Allowed r) (bal : Balance a R)
    (pc : c.Prime) (cop : c.Coprime (2*3*257*37*31*47)) (dv : c∣2^a+1) : c∈R :=
  support pr bal pc cop (((dv.mul_right _).mul_right _).mul_right _)

theorem child {a c r : ℕ} {R : Finset ℕ} (pr : ∀r∈R,Allowed r) (bal : Balance a R)
    (pc : c.Prime) (cop : c.Coprime (2*3*257*37*31*47)) (hr : r∈R) (dv : c∣r+1) : c∈R :=
  support pr bal pc cop ((dv.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hr)).mul_left _)

theorem sub_seed {a i : ℕ} (h8 : a%16=8) (di : i∣a/8) : 2^(8*i)+1∣2^a+1 := by
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  obtain ⟨k,hk⟩ := di
  have ok : Odd k := (Nat.odd_mul.mp (hk ▸ odd)).2
  have eq : a=(8*i)*k := by
    calc a=8*(a/8) := by omega
         _=(8*i)*k := by rw [hk]; ring
  have h := ok.nat_add_dvd_pow_add_pow ((2:ℕ)^(8*i)) 1
  simpa only [one_pow,eq,pow_mul] using h

theorem small_divisors {a i : ℕ} (h8 : a%16=8) (prime : i.Prime) (di : i∣a/8)
    (sieve : Sieve a) : 53 ≤ i := by
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  obtain ⟨k,hk⟩ := di
  have ⟨o1,o2⟩ := Nat.odd_mul.mp (hk ▸ odd)
  obtain ⟨t,ht⟩ := o2
  have min := prime.two_le
  have ne : i≠2 := fun e => (by decide : ¬Odd 2) (e ▸ o1)
  have oddIndex : a=8*i+(2*(8*i))*t := calc
    a=8*(a/8) := by omega
    _=_ := by rw [hk,ht]; ring
  have spec : a%(2*(8*i))=8*i := by
    rw [oddIndex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 8*i<2*(8*i))]
  by_contra! low
  have scan : ∀z : Fin 53,z.val.Prime → z.val≤47 := by decide +kernel
  have hi : i ≤ 47 := scan ⟨i,low⟩ prime
  apply sieve (8*i) (by omega) (by omega) _ spec
  intro h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  omega

end OMA.Eleven47Index

section

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

namespace OMA.Eleven47Pow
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

end OMA.Eleven47Pow

namespace OMA.Eleven47Pratt
open OMA.Eleven47Pow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.Eleven47Pratt



namespace OMA.Eleven47Certs

open OMA.Eleven47Pratt

theorem c2 : Nat.Prime 2 := by norm_num

theorem c3 : Nat.Prime 3 := by norm_num

theorem c5 : Nat.Prime 5 := by norm_num

theorem c7 : Nat.Prime 7 := by norm_num

theorem c11 : Nat.Prime 11 := by norm_num

theorem c13 : Nat.Prime 13 := by norm_num

theorem c17 : Nat.Prime 17 := by norm_num

theorem c19 : Nat.Prime 19 := by norm_num

theorem c23 : Nat.Prime 23 := by norm_num

theorem c29 : Nat.Prime 29 := by norm_num

theorem c31 : Nat.Prime 31 := by norm_num

theorem c37 : Nat.Prime 37 := by norm_num

theorem c41 : Nat.Prime 41 := by norm_num

theorem c43 : Nat.Prime 43 := by norm_num

theorem c47 : Nat.Prime 47 := by norm_num

theorem c53 : Nat.Prime 53 := by norm_num

theorem c59 : Nat.Prime 59 := by norm_num

theorem c61 : Nat.Prime 61 := by norm_num

theorem c67 : Nat.Prime 67 := by norm_num

theorem c71 : Nat.Prime 71 := by norm_num

theorem c73 : Nat.Prime 73 := by norm_num

theorem c79 : Nat.Prime 79 := by norm_num

theorem c83 : Nat.Prime 83 := by norm_num

theorem c89 : Nat.Prime 89 := by norm_num

theorem c97 : Nat.Prime 97 := by norm_num

theorem c101 : Nat.Prime 101 := by norm_num

theorem c103 : Nat.Prime 103 := by norm_num

theorem c107 : Nat.Prime 107 := by norm_num

theorem c109 : Nat.Prime 109 := by norm_num

theorem c113 : Nat.Prime 113 := by norm_num

theorem c127 : Nat.Prime 127 := by norm_num

theorem c131 : Nat.Prime 131 := by norm_num

theorem c137 : Nat.Prime 137 := by norm_num

theorem c139 : Nat.Prime 139 := by norm_num

theorem c149 : Nat.Prime 149 := by norm_num

theorem c151 : Nat.Prime 151 := by norm_num

theorem c157 : Nat.Prime 157 := by norm_num

theorem c163 : Nat.Prime 163 := by norm_num

theorem c167 : Nat.Prime 167 := by norm_num

theorem c173 : Nat.Prime 173 := by norm_num

theorem c179 : Nat.Prime 179 := by norm_num

theorem c181 : Nat.Prime 181 := by norm_num

theorem c193 : Nat.Prime 193 := by norm_num

theorem c197 : Nat.Prime 197 := by norm_num

theorem c199 : Nat.Prime 199 := by norm_num

theorem c211 : Nat.Prime 211 := by norm_num

theorem c223 : Nat.Prime 223 := by norm_num

theorem c227 : Nat.Prime 227 := by norm_num

theorem c229 : Nat.Prime 229 := by norm_num

theorem c233 : Nat.Prime 233 := by norm_num

theorem c239 : Nat.Prime 239 := by norm_num

theorem c241 : Nat.Prime 241 := by norm_num

theorem c251 : Nat.Prime 251 := by norm_num

theorem c257 : Nat.Prime 257 := by norm_num

theorem c263 : Nat.Prime 263 := by norm_num

theorem c269 : Nat.Prime 269 := by norm_num

theorem c271 : Nat.Prime 271 := by norm_num

theorem c277 : Nat.Prime 277 := by norm_num

theorem c281 : Nat.Prime 281 := by norm_num

theorem c283 : Nat.Prime 283 := by norm_num

theorem c307 : Nat.Prime 307 := by norm_num

theorem c311 : Nat.Prime 311 := by norm_num

theorem c313 : Nat.Prime 313 := by norm_num

theorem c317 : Nat.Prime 317 := by norm_num

theorem c331 : Nat.Prime 331 := by norm_num

theorem c337 : Nat.Prime 337 := by norm_num

theorem c347 : Nat.Prime 347 := by norm_num

theorem c353 : Nat.Prime 353 := by norm_num

theorem c359 : Nat.Prime 359 := by norm_num

theorem c367 : Nat.Prime 367 := by norm_num

theorem c379 : Nat.Prime 379 := by norm_num

theorem c383 : Nat.Prime 383 := by norm_num

theorem c389 : Nat.Prime 389 := by norm_num

theorem c397 : Nat.Prime 397 := by norm_num

theorem c421 : Nat.Prime 421 := by norm_num

theorem c431 : Nat.Prime 431 := by norm_num

theorem c461 : Nat.Prime 461 := by norm_num

theorem c509 : Nat.Prime 509 := by norm_num

theorem c571 : Nat.Prime 571 := by norm_num

theorem c613 : Nat.Prime 613 := by norm_num

theorem c659 : Nat.Prime 659 := by norm_num

theorem c677 : Nat.Prime 677 := by norm_num

theorem c683 : Nat.Prime 683 := by norm_num

theorem c709 : Nat.Prime 709 := by norm_num

theorem c719 : Nat.Prime 719 := by norm_num

theorem c727 : Nat.Prime 727 := by norm_num

theorem c757 : Nat.Prime 757 := by norm_num

theorem c773 : Nat.Prime 773 := by norm_num

theorem c787 : Nat.Prime 787 := by norm_num

theorem c881 : Nat.Prime 881 := by norm_num

theorem c887 : Nat.Prime 887 := by norm_num

theorem c907 : Nat.Prime 907 := by norm_num

theorem c937 : Nat.Prime 937 := by norm_num

theorem c1009 : Nat.Prime 1009 := by norm_num

theorem c1019 : Nat.Prime 1019 := by norm_num

theorem c1049 : Nat.Prime 1049 := by norm_num

theorem c1051 : Nat.Prime 1051 := by norm_num

theorem c1091 : Nat.Prime 1091 := by norm_num

theorem c1129 : Nat.Prime 1129 := by norm_num

theorem c1153 : Nat.Prime 1153 := by norm_num

theorem c1187 : Nat.Prime 1187 := by norm_num

theorem c1381 : Nat.Prime 1381 := by norm_num

theorem c1567 : Nat.Prime 1567 := by norm_num

theorem c1669 : Nat.Prime 1669 := by norm_num

theorem c1879 : Nat.Prime 1879 := by norm_num

theorem c2087 : Nat.Prime 2087 := by norm_num

theorem c2113 : Nat.Prime 2113 := by norm_num

theorem c2281 : Nat.Prime 2281 := by norm_num

theorem c2437 : Nat.Prime 2437 := by norm_num

theorem c2543 : Nat.Prime 2543 := by norm_num

theorem c2687 : Nat.Prime 2687 := by norm_num

theorem c2711 : Nat.Prime 2711 := by norm_num

theorem c2797 : Nat.Prime 2797 := by norm_num

theorem c2927 : Nat.Prime 2927 := by norm_num

theorem c3121 : Nat.Prime 3121 := by norm_num

theorem c3221 : Nat.Prime 3221 := by norm_num

theorem c3373 : Nat.Prime 3373 := by norm_num

theorem c3581 : Nat.Prime 3581 := by norm_num

theorem c3617 : Nat.Prime 3617 := by norm_num

theorem c3823 : Nat.Prime 3823 := by norm_num

theorem c3919 : Nat.Prime 3919 := by norm_num

theorem c4177 : Nat.Prime 4177 := by norm_num

theorem c4289 : Nat.Prime 4289 := by norm_num

theorem c4513 : Nat.Prime 4513 := by norm_num

theorem c4637 : Nat.Prime 4637 := by norm_num

theorem c4943 : Nat.Prime 4943 := by norm_num

theorem c5171 : Nat.Prime 5171 := by norm_num

theorem c5441 : Nat.Prime 5441 := by norm_num

theorem c5483 : Nat.Prime 5483 := by norm_num

theorem c5527 : Nat.Prime 5527 := by norm_num

theorem c5737 : Nat.Prime 5737 := by norm_num

theorem c5791 : Nat.Prime 5791 := by norm_num

theorem c6113 : Nat.Prime 6113 := by norm_num

theorem c6301 : Nat.Prime 6301 := by norm_num

theorem c6763 : Nat.Prime 6763 := by norm_num

theorem c6863 : Nat.Prime 6863 := by norm_num

theorem c7043 : Nat.Prime 7043 := by norm_num

theorem c7457 : Nat.Prime 7457 := by norm_num

theorem c7649 : Nat.Prime 7649 := by norm_num

theorem c8363 : Nat.Prime 8363 := by norm_num

theorem c11171 : Nat.Prime 11171 := by norm_num

theorem c11489 : Nat.Prime 11489 := by norm_num

theorem c11941 : Nat.Prime 11941 := by norm_num

theorem c12437 : Nat.Prime 12437 := by norm_num

theorem c14303 : Nat.Prime 14303 := by norm_num

theorem c15361 : Nat.Prime 15361 := by norm_num

theorem c15809 : Nat.Prime 15809 := by norm_num

theorem c17729 : Nat.Prime 17729 := by norm_num

theorem c17989 : Nat.Prime 17989 := by norm_num

theorem c19267 : Nat.Prime 19267 := by norm_num

theorem c19777 : Nat.Prime 19777 := by norm_num

theorem c20327 : Nat.Prime 20327 := by norm_num

theorem c20627 : Nat.Prime 20627 := by norm_num

theorem c20753 : Nat.Prime 20753 := by norm_num

theorem c20897 : Nat.Prime 20897 := by norm_num

theorem c21341 : Nat.Prime 21341 := by norm_num

theorem c21397 : Nat.Prime 21397 := by norm_num

theorem c22739 : Nat.Prime 22739 := by norm_num

theorem c23417 : Nat.Prime 23417 := by norm_num

theorem c23873 : Nat.Prime 23873 := by norm_num

theorem c25391 : Nat.Prime 25391 := by norm_num

theorem c28607 : Nat.Prime 28607 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c33889 : Nat.Prime 33889 := by
  apply certify 33889 13 16 [2,2,2,2,2,3,353] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,353]:List ℕ), q=2 ∨ q=3 ∨ q=353 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c353
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c35153 : Nat.Prime 35153 := by
  apply certify 35153 3 16 [2,2,2,2,13,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,13,13,13]:List ℕ), q=2 ∨ q=13 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c13
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c36781 : Nat.Prime 36781 := by
  apply certify 36781 2 16 [2,2,3,5,613] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,5,613]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=613 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c613
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c37057 : Nat.Prime 37057 := by
  apply certify 37057 5 16 [2,2,2,2,2,2,3,193] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,193]:List ℕ), q=2 ∨ q=3 ∨ q=193 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c193
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c38113 : Nat.Prime 38113 := by
  apply certify 38113 7 16 [2,2,2,2,2,3,397] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,397]:List ℕ), q=2 ∨ q=3 ∨ q=397 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c397
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c38219 : Nat.Prime 38219 := by
  apply certify 38219 2 16 [2,97,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,97,197]:List ℕ), q=2 ∨ q=97 ∨ q=197 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c97
    · exact c197
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c40577 : Nat.Prime 40577 := by
  apply certify 40577 3 16 [2,2,2,2,2,2,2,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,317]:List ℕ), q=2 ∨ q=317 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c317
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c40879 : Nat.Prime 40879 := by
  apply certify 40879 6 16 [2,3,3,3,757] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,3,757]:List ℕ), q=2 ∨ q=3 ∨ q=757 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c757
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c41729 : Nat.Prime 41729 := by
  apply certify 41729 3 16 [2,2,2,2,2,2,2,2,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,163]:List ℕ), q=2 ∨ q=163 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c163
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c41771 : Nat.Prime 41771 := by
  apply certify 41771 2 16 [2,5,4177] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,4177]:List ℕ), q=2 ∨ q=5 ∨ q=4177 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c4177
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c43441 : Nat.Prime 43441 := by
  apply certify 43441 11 16 [2,2,2,2,3,5,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,3,5,181]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=181 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c181
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c43609 : Nat.Prime 43609 := by
  apply certify 43609 14 16 [2,2,2,3,23,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,23,79]:List ℕ), q=2 ∨ q=3 ∨ q=23 ∨ q=79 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c23
    · exact c79
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c43969 : Nat.Prime 43969 := by
  apply certify 43969 11 16 [2,2,2,2,2,2,3,229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,229]:List ℕ), q=2 ∨ q=3 ∨ q=229 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c229
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c45131 : Nat.Prime 45131 := by
  apply certify 45131 2 16 [2,5,4513] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,4513]:List ℕ), q=2 ∨ q=5 ∨ q=4513 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c4513
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c47459 : Nat.Prime 47459 := by
  apply certify 47459 2 16 [2,61,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,61,389]:List ℕ), q=2 ∨ q=61 ∨ q=389 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c61
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c48989 : Nat.Prime 48989 := by
  apply certify 48989 2 16 [2,2,37,331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,37,331]:List ℕ), q=2 ∨ q=37 ∨ q=331 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c37
    · exact c331
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c50849 : Nat.Prime 50849 := by
  apply certify 50849 3 16 [2,2,2,2,2,7,227] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,7,227]:List ℕ), q=2 ∨ q=7 ∨ q=227 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c227
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c58913 : Nat.Prime 58913 := by
  apply certify 58913 3 16 [2,2,2,2,2,7,263] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,7,263]:List ℕ), q=2 ∨ q=7 ∨ q=263 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c263
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c66701 : Nat.Prime 66701 := by
  apply certify 66701 3 17 [2,2,5,5,23,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,5,5,23,29]:List ℕ), q=2 ∨ q=5 ∨ q=23 ∨ q=29 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c23
    · exact c29
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c69439 : Nat.Prime 69439 := by
  apply certify 69439 3 17 [2,3,71,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,71,163]:List ℕ), q=2 ∨ q=3 ∨ q=71 ∨ q=163 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c71
    · exact c163
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c77069 : Nat.Prime 77069 := by
  apply certify 77069 2 17 [2,2,19267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,19267]:List ℕ), q=2 ∨ q=19267 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c19267
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c80833 : Nat.Prime 80833 := by
  apply certify 80833 5 17 [2,2,2,2,2,2,3,421] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,421]:List ℕ), q=2 ∨ q=3 ∨ q=421 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c421
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c85819 : Nat.Prime 85819 := by
  apply certify 85819 2 17 [2,3,14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,14303]:List ℕ), q=2 ∨ q=3 ∨ q=14303 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c14303
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c90263 : Nat.Prime 90263 := by
  apply certify 90263 5 17 [2,45131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,45131]:List ℕ), q=2 ∨ q=45131 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c45131
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c92657 : Nat.Prime 92657 := by
  apply certify 92657 3 17 [2,2,2,2,5791] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,5791]:List ℕ), q=2 ∨ q=5791 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c5791
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c94529 : Nat.Prime 94529 := by
  apply certify 94529 3 17 [2,2,2,2,2,2,7,211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,7,211]:List ℕ), q=2 ∨ q=7 ∨ q=211 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c211
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c100297 : Nat.Prime 100297 := by
  apply certify 100297 13 17 [2,2,2,3,3,7,199] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,3,7,199]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=199 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c199
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c113153 : Nat.Prime 113153 := by
  apply certify 113153 3 17 [2,2,2,2,2,2,2,2,2,13,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,13,17]:List ℕ), q=2 ∨ q=13 ∨ q=17 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c17
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c120047 : Nat.Prime 120047 := by
  apply certify 120047 5 17 [2,193,311] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,193,311]:List ℕ), q=2 ∨ q=193 ∨ q=311 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c193
    · exact c311
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c121327 : Nat.Prime 121327 := by
  apply certify 121327 3 17 [2,3,73,277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,73,277]:List ℕ), q=2 ∨ q=3 ∨ q=73 ∨ q=277 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c73
    · exact c277
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c122561 : Nat.Prime 122561 := by
  apply certify 122561 3 17 [2,2,2,2,2,2,5,383] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,5,383]:List ℕ), q=2 ∨ q=5 ∨ q=383 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c383
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c135637 : Nat.Prime 135637 := by
  apply certify 135637 2 18 [2,2,3,89,127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,89,127]:List ℕ), q=2 ∨ q=3 ∨ q=89 ∨ q=127 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c89
    · exact c127
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c149377 : Nat.Prime 149377 := by
  apply certify 149377 5 18 [2,2,2,2,2,2,2,3,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,389]:List ℕ), q=2 ∨ q=3 ∨ q=389 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c166081 : Nat.Prime 166081 := by
  apply certify 166081 19 18 [2,2,2,2,2,2,3,5,173] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,5,173]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=173 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c173
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c203617 : Nat.Prime 203617 := by
  apply certify 203617 13 18 [2,2,2,2,2,3,3,7,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,3,7,101]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=101 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c101
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c209333 : Nat.Prime 209333 := by
  apply certify 209333 2 18 [2,2,59,887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,59,887]:List ℕ), q=2 ∨ q=59 ∨ q=887 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c59
    · exact c887
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c214457 : Nat.Prime 214457 := by
  apply certify 214457 6 18 [2,2,2,11,2437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,11,2437]:List ℕ), q=2 ∨ q=11 ∨ q=2437 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c2437
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c217439 : Nat.Prime 217439 := by
  apply certify 217439 29 18 [2,13,8363] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,13,8363]:List ℕ), q=2 ∨ q=13 ∨ q=8363 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c8363
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c275393 : Nat.Prime 275393 := by
  apply certify 275393 3 19 [2,2,2,2,2,2,13,331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,13,331]:List ℕ), q=2 ∨ q=13 ∨ q=331 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c331
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c290497 : Nat.Prime 290497 := by
  apply certify 290497 5 19 [2,2,2,2,2,2,3,17,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,17,89]:List ℕ), q=2 ∨ q=3 ∨ q=17 ∨ q=89 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c17
    · exact c89
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c356299 : Nat.Prime 356299 := by
  apply certify 356299 2 19 [2,3,43,1381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,43,1381]:List ℕ), q=2 ∨ q=3 ∨ q=43 ∨ q=1381 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c43
    · exact c1381
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c415061 : Nat.Prime 415061 := by
  apply certify 415061 2 19 [2,2,5,20753] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,5,20753]:List ℕ), q=2 ∨ q=5 ∨ q=20753 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c20753
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c421661 : Nat.Prime 421661 := by
  apply certify 421661 2 19 [2,2,5,29,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,5,29,727]:List ℕ), q=2 ∨ q=5 ∨ q=29 ∨ q=727 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c29
    · exact c727
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c457229 : Nat.Prime 457229 := by
  apply certify 457229 2 19 [2,2,151,757] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,151,757]:List ℕ), q=2 ∨ q=151 ∨ q=757 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c151
    · exact c757
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c509071 : Nat.Prime 509071 := by
  apply certify 509071 6 19 [2,3,5,71,239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,71,239]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=71 ∨ q=239 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c71
    · exact c239
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c522827 : Nat.Prime 522827 := by
  apply certify 522827 2 19 [2,73,3581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,73,3581]:List ℕ), q=2 ∨ q=73 ∨ q=3581 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c73
    · exact c3581
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c541579 : Nat.Prime 541579 := by
  apply certify 541579 2 20 [2,3,90263] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,90263]:List ℕ), q=2 ∨ q=3 ∨ q=90263 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c90263
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c603131 : Nat.Prime 603131 := by
  apply certify 603131 2 20 [2,5,11,5483] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,11,5483]:List ℕ), q=2 ∨ q=5 ∨ q=11 ∨ q=5483 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c11
    · exact c5483
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c647617 : Nat.Prime 647617 := by
  apply certify 647617 15 20 [2,2,2,2,2,2,3,3373] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,3373]:List ℕ), q=2 ∨ q=3 ∨ q=3373 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c3373
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c744721 : Nat.Prime 744721 := by
  apply certify 744721 33 20 [2,2,2,2,3,5,29,107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,3,5,29,107]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=107 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c29
    · exact c107
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c782209 : Nat.Prime 782209 := by
  apply certify 782209 17 20 [2,2,2,2,2,2,2,3,3,7,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,3,7,97]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=97 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c97
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c784961 : Nat.Prime 784961 := by
  apply certify 784961 3 20 [2,2,2,2,2,2,5,11,223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,5,11,223]:List ℕ), q=2 ∨ q=5 ∨ q=11 ∨ q=223 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c11
    · exact c223
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1071241 : Nat.Prime 1071241 := by
  apply certify 1071241 7 21 [2,2,2,3,5,79,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,5,79,113]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=79 ∨ q=113 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c79
    · exact c113
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1146421 : Nat.Prime 1146421 := by
  apply certify 1146421 6 21 [2,2,3,3,3,5,11,193] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,3,3,5,11,193]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=193 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c11
    · exact c193
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1211489 : Nat.Prime 1211489 := by
  apply certify 1211489 3 21 [2,2,2,2,2,17,17,131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,17,17,131]:List ℕ), q=2 ∨ q=17 ∨ q=131 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c17
    · exact c131
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1489441 : Nat.Prime 1489441 := by
  apply certify 1489441 11 21 [2,2,2,2,2,3,5,29,107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,5,29,107]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=107 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c29
    · exact c107
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1742677 : Nat.Prime 1742677 := by
  apply certify 1742677 2 21 [2,2,3,13,11171] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,13,11171]:List ℕ), q=2 ∨ q=3 ∨ q=13 ∨ q=11171 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c13
    · exact c11171
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1954639 : Nat.Prime 1954639 := by
  apply certify 1954639 3 21 [2,3,3,3,7,5171] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,3,7,5171]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=5171 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c5171
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2054113 : Nat.Prime 2054113 := by
  apply certify 2054113 5 21 [2,2,2,2,2,3,21397] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,21397]:List ℕ), q=2 ∨ q=3 ∨ q=21397 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c21397
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2371351 : Nat.Prime 2371351 := by
  apply certify 2371351 3 22 [2,3,5,5,15809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,5,15809]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=15809 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c15809
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2607359 : Nat.Prime 2607359 := by
  apply certify 2607359 29 22 [2,13,17,17,347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,13,17,17,347]:List ℕ), q=2 ∨ q=13 ∨ q=17 ∨ q=347 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c17
    · exact c347
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2643581 : Nat.Prime 2643581 := by
  apply certify 2643581 2 22 [2,2,5,131,1009] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,5,131,1009]:List ℕ), q=2 ∨ q=5 ∨ q=131 ∨ q=1009 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c131
    · exact c1009
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2690041 : Nat.Prime 2690041 := by
  apply certify 2690041 11 22 [2,2,2,3,5,29,773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,5,29,773]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=773 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c29
    · exact c773
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2938057 : Nat.Prime 2938057 := by
  apply certify 2938057 5 22 [2,2,2,3,11,31,359] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,11,31,359]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=31 ∨ q=359 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c31
    · exact c359
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3610693 : Nat.Prime 3610693 := by
  apply certify 3610693 2 22 [2,2,3,3,100297] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,3,100297]:List ℕ), q=2 ∨ q=3 ∨ q=100297 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c100297
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4032409 : Nat.Prime 4032409 := by
  apply certify 4032409 7 22 [2,2,2,3,19,37,239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,19,37,239]:List ℕ), q=2 ∨ q=3 ∨ q=19 ∨ q=37 ∨ q=239 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c19
    · exact c37
    · exact c239
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4443181 : Nat.Prime 4443181 := by
  apply certify 4443181 10 23 [2,2,3,5,7,71,149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,5,7,71,149]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=71 ∨ q=149 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c7
    · exact c71
    · exact c149
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c5332111 : Nat.Prime 5332111 := by
  apply certify 5332111 7 23 [2,3,5,7,25391] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,7,25391]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=25391 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c7
    · exact c25391
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c6925153 : Nat.Prime 6925153 := by
  apply certify 6925153 5 23 [2,2,2,2,2,3,13,31,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,13,31,179]:List ℕ), q=2 ∨ q=3 ∨ q=13 ∨ q=31 ∨ q=179 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c13
    · exact c31
    · exact c179
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c9046459 : Nat.Prime 9046459 := by
  apply certify 9046459 2 24 [2,3,3,3,233,719] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,3,233,719]:List ℕ), q=2 ∨ q=3 ∨ q=233 ∨ q=719 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c233
    · exact c719
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c10272247 : Nat.Prime 10272247 := by
  apply certify 10272247 3 24 [2,3,83,20627] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,83,20627]:List ℕ), q=2 ∨ q=3 ∨ q=83 ∨ q=20627 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c83
    · exact c20627
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c11795239 : Nat.Prime 11795239 := by
  apply certify 11795239 6 24 [2,3,3,7,13,19,379] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,7,13,19,379]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=19 ∨ q=379 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c13
    · exact c19
    · exact c379
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c12062621 : Nat.Prime 12062621 := by
  apply certify 12062621 2 24 [2,2,5,603131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,5,603131]:List ℕ), q=2 ∨ q=5 ∨ q=603131 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c603131
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c13762841 : Nat.Prime 13762841 := by
  apply certify 13762841 12 24 [2,2,2,5,7,13,19,199] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,5,7,13,19,199]:List ℕ), q=2 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=19 ∨ q=199 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c7
    · exact c13
    · exact c19
    · exact c199
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c15751691 : Nat.Prime 15751691 := by
  apply certify 15751691 2 24 [2,5,17,92657] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,17,92657]:List ℕ), q=2 ∨ q=5 ∨ q=17 ∨ q=92657 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c17
    · exact c92657
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c17504303 : Nat.Prime 17504303 := by
  apply certify 17504303 5 25 [2,229,38219] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,229,38219]:List ℕ), q=2 ∨ q=229 ∨ q=38219 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c229
    · exact c38219
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c19419649 : Nat.Prime 19419649 := by
  apply certify 19419649 11 25 [2,2,2,2,2,2,2,2,2,3,47,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,47,269]:List ℕ), q=2 ∨ q=3 ∨ q=47 ∨ q=269 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c47
    · exact c269
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c20597041 : Nat.Prime 20597041 := by
  apply certify 20597041 7 25 [2,2,2,2,3,3,5,28607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,3,3,5,28607]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=28607 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c28607
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c24403009 : Nat.Prime 24403009 := by
  apply certify 24403009 39 25 [2,2,2,2,2,2,3,7,67,271] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,7,67,271]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=67 ∨ q=271 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c67
    · exact c271
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c24649357 : Nat.Prime 24649357 := by
  apply certify 24649357 2 25 [2,2,3,2054113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,2054113]:List ℕ), q=2 ∨ q=3 ∨ q=2054113 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2054113
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c30237091 : Nat.Prime 30237091 := by
  apply certify 30237091 2 25 [2,3,5,13,31,41,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,13,31,41,61]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=31 ∨ q=41 ∨ q=61 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c13
    · exact c31
    · exact c41
    · exact c61
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c31722973 : Nat.Prime 31722973 := by
  apply certify 31722973 5 25 [2,2,3,2643581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,2643581]:List ℕ), q=2 ∨ q=3 ∨ q=2643581 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2643581
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c41088989 : Nat.Prime 41088989 := by
  apply certify 41088989 2 26 [2,2,10272247] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,10272247]:List ℕ), q=2 ∨ q=10272247 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c10272247
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c54788053 : Nat.Prime 54788053 := by
  apply certify 54788053 5 26 [2,2,3,11,415061] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,11,415061]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=415061 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c415061
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c59593691 : Nat.Prime 59593691 := by
  apply certify 59593691 2 26 [2,5,13,19,23,1049] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,13,19,23,1049]:List ℕ), q=2 ∨ q=5 ∨ q=13 ∨ q=19 ∨ q=23 ∨ q=1049 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c13
    · exact c19
    · exact c23
    · exact c1049
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c91121281 : Nat.Prime 91121281 := by
  apply certify 91121281 23 27 [2,2,2,2,2,2,2,3,5,47459] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,5,47459]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=47459 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c47459
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c95096321 : Nat.Prime 95096321 := by
  apply certify 95096321 3 27 [2,2,2,2,2,2,2,2,2,5,11,11,307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,5,11,11,307]:List ℕ), q=2 ∨ q=5 ∨ q=11 ∨ q=307 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c11
    · exact c307
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c173624569 : Nat.Prime 173624569 := by
  apply certify 173624569 7 28 [2,2,2,3,13,97,5737] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,13,97,5737]:List ℕ), q=2 ∨ q=3 ∨ q=13 ∨ q=97 ∨ q=5737 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c13
    · exact c97
    · exact c5737
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c212312431 : Nat.Prime 212312431 := by
  apply certify 212312431 3 28 [2,3,3,5,11,214457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,11,214457]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=214457 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c11
    · exact c214457
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c231388057 : Nat.Prime 231388057 := by
  apply certify 231388057 5 28 [2,2,2,3,3,3,1071241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,3,3,1071241]:List ℕ), q=2 ∨ q=3 ∨ q=1071241 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c1071241
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c286314449 : Nat.Prime 286314449 := by
  apply certify 286314449 3 29 [2,2,2,2,7,7,7,7,29,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,7,7,7,7,29,257]:List ℕ), q=2 ∨ q=7 ∨ q=29 ∨ q=257 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c29
    · exact c257
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c328728319 : Nat.Prime 328728319 := by
  apply certify 328728319 3 29 [2,3,54788053] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,54788053]:List ℕ), q=2 ∨ q=3 ∨ q=54788053 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c54788053
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c330590881 : Nat.Prime 330590881 := by
  apply certify 330590881 17 29 [2,2,2,2,2,3,3,5,19,43,281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,3,5,19,43,281]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=19 ∨ q=43 ∨ q=281 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c19
    · exact c43
    · exact c281
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c371316733 : Nat.Prime 371316733 := by
  apply certify 371316733 2 29 [2,2,3,47,571,1153] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,47,571,1153]:List ℕ), q=2 ∨ q=3 ∨ q=47 ∨ q=571 ∨ q=1153 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c47
    · exact c571
    · exact c1153
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c609912029 : Nat.Prime 609912029 := by
  apply certify 609912029 2 30 [2,2,11,59,103,2281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,11,59,103,2281]:List ℕ), q=2 ∨ q=11 ∨ q=59 ∨ q=103 ∨ q=2281 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c59
    · exact c103
    · exact c2281
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c819892943 : Nat.Prime 819892943 := by
  apply certify 819892943 5 30 [2,11,3121,11941] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,11,3121,11941]:List ℕ), q=2 ∨ q=11 ∨ q=3121 ∨ q=11941 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c3121
    · exact c11941
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1126551269 : Nat.Prime 1126551269 := by
  apply certify 1126551269 2 31 [2,2,19,131,113153] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,19,131,113153]:List ℕ), q=2 ∨ q=19 ∨ q=131 ∨ q=113153 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c19
    · exact c131
    · exact c113153
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1835550529 : Nat.Prime 1835550529 := by
  apply certify 1835550529 11 31 [2,2,2,2,2,2,3,7,199,6863] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,7,199,6863]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=199 ∨ q=6863 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c199
    · exact c6863
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1849934249 : Nat.Prime 1849934249 := by
  apply certify 1849934249 3 31 [2,2,2,199,397,2927] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,199,397,2927]:List ℕ), q=2 ∨ q=199 ∨ q=397 ∨ q=2927 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c199
    · exact c397
    · exact c2927
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1869149729 : Nat.Prime 1869149729 := by
  apply certify 1869149729 3 31 [2,2,2,2,2,17,53,241,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,17,53,241,269]:List ℕ), q=2 ∨ q=17 ∨ q=53 ∨ q=241 ∨ q=269 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c17
    · exact c53
    · exact c241
    · exact c269
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3909843799 : Nat.Prime 3909843799 := by
  apply certify 3909843799 3 32 [2,3,7,37,509,4943] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,7,37,509,4943]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=37 ∨ q=509 ∨ q=4943 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c37
    · exact c509
    · exact c4943
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4139098693 : Nat.Prime 4139098693 := by
  apply certify 4139098693 6 32 [2,2,3,2543,135637] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,2543,135637]:List ℕ), q=2 ∨ q=3 ∨ q=2543 ∨ q=135637 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2543
    · exact c135637
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c7889479657 : Nat.Prime 7889479657 := by
  apply certify 7889479657 5 33 [2,2,2,3,328728319] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,328728319]:List ℕ), q=2 ∨ q=3 ∨ q=328728319 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c328728319
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c14254355329 : Nat.Prime 14254355329 := by
  apply certify 14254355329 13 34 [2,2,2,2,2,2,2,3,71,522827] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,71,522827]:List ℕ), q=2 ∨ q=3 ∨ q=71 ∨ q=522827 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c71
    · exact c522827
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c21163672769 : Nat.Prime 21163672769 := by
  apply certify 21163672769 3 35 [2,2,2,2,2,2,7,79,283,2113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,7,79,283,2113]:List ℕ), q=2 ∨ q=7 ∨ q=79 ∨ q=283 ∨ q=2113 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c79
    · exact c283
    · exact c2113
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c23913791599 : Nat.Prime 23913791599 := by
  apply certify 23913791599 3 35 [2,3,97,41088989] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,97,41088989]:List ℕ), q=2 ∨ q=3 ∨ q=97 ∨ q=41088989 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c97
    · exact c41088989
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c28903012993 : Nat.Prime 28903012993 := by
  apply certify 28903012993 11 35 [2,2,2,2,2,2,2,3,3,7,7,7,193,379] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,3,7,7,7,193,379]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=193 ∨ q=379 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c193
    · exact c379
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c30003977429 : Nat.Prime 30003977429 := by
  apply certify 30003977429 2 35 [2,2,107,1051,66701] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,107,1051,66701]:List ℕ), q=2 ∨ q=107 ∨ q=1051 ∨ q=66701 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c107
    · exact c1051
    · exact c66701
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c33137243899 : Nat.Prime 33137243899 := by
  apply certify 33137243899 2 35 [2,3,11,113,4443181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,11,113,4443181]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=113 ∨ q=4443181 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c113
    · exact c4443181
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c35790914947 : Nat.Prime 35790914947 := by
  apply certify 35790914947 2 36 [2,3,17,53,431,15361] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,17,53,431,15361]:List ℕ), q=2 ∨ q=3 ∨ q=17 ∨ q=53 ∨ q=431 ∨ q=15361 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c17
    · exact c53
    · exact c431
    · exact c15361
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c67878331813 : Nat.Prime 67878331813 := by
  apply certify 67878331813 5 36 [2,2,3,3,137,13762841] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,3,137,13762841]:List ℕ), q=2 ∨ q=3 ∨ q=137 ∨ q=13762841 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c137
    · exact c13762841
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c131101681409 : Nat.Prime 131101681409 := by
  apply certify 131101681409 3 37 [2,2,2,2,2,2,2,2,127,4032409] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,127,4032409]:List ℕ), q=2 ∨ q=127 ∨ q=4032409 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c127
    · exact c4032409
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c132025508897 : Nat.Prime 132025508897 := by
  apply certify 132025508897 3 37 [2,2,2,2,2,43,1187,80833] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,43,1187,80833]:List ℕ), q=2 ∨ q=43 ∨ q=1187 ∨ q=80833 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c43
    · exact c1187
    · exact c80833
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c205719441953 : Nat.Prime 205719441953 := by
  apply certify 205719441953 3 38 [2,2,2,2,2,2711,2371351] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2711,2371351]:List ℕ), q=2 ∨ q=2711 ∨ q=2371351 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c2711
    · exact c2371351
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c281508753527 : Nat.Prime 281508753527 := by
  apply certify 281508753527 7 39 [2,7,11,13,3823,36781] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,7,11,13,3823,36781]:List ℕ), q=2 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=3823 ∨ q=36781 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c11
    · exact c13
    · exact c3823
    · exact c36781
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c286297736737 : Nat.Prime 286297736737 := by
  apply certify 286297736737 7 39 [2,2,2,2,2,3,11,79,79,43441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,11,79,79,43441]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=79 ∨ q=43441 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c79
    · exact c43441
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c457024161409 : Nat.Prime 457024161409 := by
  apply certify 457024161409 11 39 [2,2,2,2,2,2,2,3,19,137,457229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,19,137,457229]:List ℕ), q=2 ∨ q=3 ∨ q=19 ∨ q=137 ∨ q=457229 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c19
    · exact c137
    · exact c457229
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c934309676929 : Nat.Prime 934309676929 := by
  apply certify 934309676929 11 40 [2,2,2,2,2,2,2,3,139,17504303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,139,17504303]:List ℕ), q=2 ∨ q=3 ∨ q=139 ∨ q=17504303 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c139
    · exact c17504303
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1456962739937 : Nat.Prime 1456962739937 := by
  apply certify 1456962739937 3 41 [2,2,2,2,2,11,4139098693] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,11,4139098693]:List ℕ), q=2 ∨ q=11 ∨ q=4139098693 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c4139098693
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c7070469846317 : Nat.Prime 7070469846317 := by
  apply certify 7070469846317 2 43 [2,2,85819,20597041] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,85819,20597041]:List ℕ), q=2 ∨ q=85819 ∨ q=20597041 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c85819
    · exact c20597041
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c17599749180031 : Nat.Prime 17599749180031 := by
  apply certify 17599749180031 3 45 [2,3,3,5,683,286314449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,683,286314449]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=683 ∨ q=286314449 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c683
    · exact c286314449
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c20481089189573 : Nat.Prime 20481089189573 := by
  apply certify 20481089189573 2 45 [2,2,11,59,7889479657] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,11,59,7889479657]:List ℕ), q=2 ∨ q=11 ∨ q=59 ∨ q=7889479657 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c59
    · exact c7889479657
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c26766067896961 : Nat.Prime 26766067896961 := by
  apply certify 26766067896961 17 45 [2,2,2,2,2,2,2,3,5,7,181,313,35153] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,5,7,181,313,35153]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=181 ∨ q=313 ∨ q=35153 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c7
    · exact c181
    · exact c313
    · exact c35153
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c29039512946627 : Nat.Prime 29039512946627 := by
  apply certify 29039512946627 2 45 [2,7,13,13,7043,1742677] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,7,13,13,7043,1742677]:List ℕ), q=2 ∨ q=7 ∨ q=13 ∨ q=7043 ∨ q=1742677 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c13
    · exact c7043
    · exact c1742677
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c39654649898881 : Nat.Prime 39654649898881 := by
  apply certify 39654649898881 11 46 [2,2,2,2,2,2,2,3,5,17,103,11795239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,5,17,103,11795239]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=17 ∨ q=103 ∨ q=11795239 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c17
    · exact c103
    · exact c11795239
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c47907670228193 : Nat.Prime 47907670228193 := by
  apply certify 47907670228193 3 46 [2,2,2,2,2,367,2087,1954639] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,367,2087,1954639]:List ℕ), q=2 ∨ q=367 ∨ q=2087 ∨ q=1954639 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c367
    · exact c2087
    · exact c1954639
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c195748758767437 : Nat.Prime 195748758767437 := by
  apply certify 195748758767437 5 48 [2,2,3,7,30237091,77069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,7,30237091,77069]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=77069 ∨ q=30237091 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c77069
    · exact c30237091
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c981444652784527 : Nat.Prime 981444652784527 := by
  apply certify 981444652784527 5 50 [2,3,7,937,48989,509071] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,7,937,48989,509071]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=937 ∨ q=48989 ∨ q=509071 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c937
    · exact c48989
    · exact c509071
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2692629810207157 : Nat.Prime 2692629810207157 := by
  apply certify 2692629810207157 2 52 [2,2,3,120047,1869149729] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,120047,1869149729]:List ℕ), q=2 ∨ q=3 ∨ q=120047 ∨ q=1869149729 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c120047
    · exact c1869149729
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c5316192419977633 : Nat.Prime 5316192419977633 := by
  apply certify 5316192419977633 5 53 [2,2,2,2,2,3,41,347,709,1009,5441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,41,347,709,1009,5441]:List ℕ), q=2 ∨ q=3 ∨ q=41 ∨ q=347 ∨ q=709 ∨ q=1009 ∨ q=5441 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c41
    · exact c347
    · exact c709
    · exact c1009
    · exact c5441
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c71469409281476993 : Nat.Prime 71469409281476993 := by
  apply certify 71469409281476993 3 56 [2,2,2,2,2,2,2,29,43,269,461,3610693] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,29,43,269,461,3610693]:List ℕ), q=2 ∨ q=29 ∨ q=43 ∨ q=269 ∨ q=461 ∨ q=3610693 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c29
    · exact c43
    · exact c269
    · exact c461
    · exact c3610693
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c346637541139803649 : Nat.Prime 346637541139803649 := by
  apply certify 346637541139803649 17 59 [2,2,2,2,2,2,2,2,2,3,3,7,107,257,3221,121327] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,3,7,107,257,3221,121327]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=107 ∨ q=257 ∨ q=3221 ∨ q=121327 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c107
    · exact c257
    · exact c3221
    · exact c121327
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2024020769633129857 : Nat.Prime 2024020769633129857 := by
  apply certify 2024020769633129857 5 61 [2,2,2,2,2,2,2,3,83,157,907,20897,21341] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,83,157,907,20897,21341]:List ℕ), q=2 ∨ q=3 ∨ q=83 ∨ q=157 ∨ q=907 ∨ q=20897 ∨ q=21341 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c83
    · exact c157
    · exact c907
    · exact c20897
    · exact c21341
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply certify 4382485688481880477 5 62 [2,2,3,7,7,7,47,97,3919,59593691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,7,7,7,47,97,3919,59593691]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=47 ∨ q=97 ∨ q=3919 ∨ q=59593691 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c47
    · exact c97
    · exact c3919
    · exact c59593691
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c32871186029052837857 : Nat.Prime 32871186029052837857 := by
  apply certify 32871186029052837857 3 65 [2,2,2,2,2,13,73,163,209333,31722973] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,13,73,163,209333,31722973]:List ℕ), q=2 ∨ q=13 ∨ q=73 ∨ q=163 ∨ q=209333 ∨ q=31722973 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c73
    · exact c163
    · exact c209333
    · exact c31722973
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply certify 601209015715120237651 3 70 [2,3,3,5,5,127,659,647617,24649357] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,5,127,659,647617,24649357]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=659 ∨ q=647617 ∨ q=24649357 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c127
    · exact c659
    · exact c647617
    · exact c24649357
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  apply certify 3508428556083287152033 5 72 [2,2,2,2,2,3,71,83,151,2607359,15751691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,71,83,151,2607359,15751691]:List ℕ), q=2 ∨ q=3 ∨ q=71 ∨ q=83 ∨ q=151 ∨ q=2607359 ∨ q=15751691 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c71
    · exact c83
    · exact c151
    · exact c2607359
    · exact c15751691
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  apply certify 25342605037666235678081 3 75 [2,2,2,2,2,2,2,5,59,69439,41771,231388057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,5,59,69439,41771,231388057]:List ℕ), q=2 ∨ q=5 ∨ q=59 ∨ q=41771 ∨ q=69439 ∨ q=231388057 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c59
    · exact c41771
    · exact c69439
    · exact c231388057
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  apply certify 34905874893880942231853 2 75 [2,2,11,13,22739,20327,132025508897] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,11,13,22739,20327,132025508897]:List ℕ), q=2 ∨ q=11 ∨ q=13 ∨ q=20327 ∨ q=22739 ∨ q=132025508897 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c13
    · exact c20327
    · exact c22739
    · exact c132025508897
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  apply certify 127686990171183173306497 5 77 [2,2,2,2,2,2,2,3,3,3,73,149,193,17599749180031] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,3,3,73,149,193,17599749180031]:List ℕ), q=2 ∨ q=3 ∨ q=73 ∨ q=149 ∨ q=193 ∨ q=17599749180031 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c73
    · exact c149
    · exact c193
    · exact c17599749180031
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  apply certify 255373980342366346612993 5 78 [2,2,2,2,2,2,2,2,3,3,3,73,149,193,17599749180031] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,3,3,3,73,149,193,17599749180031]:List ℕ), q=2 ∨ q=3 ∨ q=73 ∨ q=149 ∨ q=193 ∨ q=17599749180031 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c73
    · exact c149
    · exact c193
    · exact c17599749180031
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply certify 4664179543917902803696459 3 82 [2,3,3,431,601209015715120237651] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,431,601209015715120237651]:List ℕ), q=2 ∨ q=3 ∨ q=431 ∨ q=601209015715120237651 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c431
    · exact c601209015715120237651
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply certify 6542463879821190980177083 2 83 [2,3,3,197,421,4382485688481880477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,197,421,4382485688481880477]:List ℕ), q=2 ∨ q=3 ∨ q=197 ∨ q=421 ∨ q=4382485688481880477 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c197
    · exact c421
    · exact c4382485688481880477
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := by
  apply certify 16655723119873239323195041 21 84 [2,2,2,2,2,3,5,13,197,1879,19419649,371316733] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,5,13,197,1879,19419649,371316733]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=197 ∨ q=1879 ∨ q=19419649 ∨ q=371316733 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c13
    · exact c197
    · exact c1879
    · exact c19419649
    · exact c371316733
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c59741803560483780592286849 : Nat.Prime 59741803560483780592286849 := by
  apply certify 59741803560483780592286849 3 86 [2,2,2,2,2,2,2,11,67,337,17989,1146421,91121281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,11,67,337,17989,1146421,91121281]:List ℕ), q=2 ∨ q=11 ∨ q=67 ∨ q=337 ∨ q=17989 ∨ q=1146421 ∨ q=91121281 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c67
    · exact c337
    · exact c17989
    · exact c1146421
    · exact c91121281
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c96446510542122002718622007 : Nat.Prime 96446510542122002718622007 := by
  apply certify 96446510542122002718622007 5 87 [2,19,19,217439,421661,1456962739937] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,19,19,217439,421661,1456962739937]:List ℕ), q=2 ∨ q=19 ∨ q=217439 ∨ q=421661 ∨ q=1456962739937 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c19
    · exact c217439
    · exact c421661
    · exact c1456962739937
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply certify 143934205356066201563895827 2 87 [2,11,6542463879821190980177083] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,11,6542463879821190980177083]:List ℕ), q=2 ∨ q=11 ∨ q=6542463879821190980177083 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c6542463879821190980177083
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  apply certify 406910649418155548474076559 3 89 [2,3,3,19,30003977429,39654649898881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,19,30003977429,39654649898881]:List ℕ), q=2 ∨ q=3 ∨ q=19 ∨ q=30003977429 ∨ q=39654649898881 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c19
    · exact c30003977429
    · exact c39654649898881
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  apply certify 17547835073985096343806660481 11 94 [2,2,2,2,2,2,2,3,3,5,109,881,2687,356299,33137243899] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,3,3,5,109,881,2687,356299,33137243899]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=109 ∨ q=881 ∨ q=2687 ∨ q=356299 ∨ q=33137243899 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c109
    · exact c881
    · exact c2687
    · exact c356299
    · exact c33137243899
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c128272710617725286334033004951 : Nat.Prime 128272710617725286334033004951 := by
  apply certify 128272710617725286334033004951 3 97 [2,3,3,5,5,157,1849934249,981444652784527] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,5,157,1849934249,981444652784527]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=157 ∨ q=1849934249 ∨ q=981444652784527 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c157
    · exact c1849934249
    · exact c981444652784527
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 := by
  apply certify 53058511043237064262021661839681 19 106 [2,2,2,2,2,2,3,3,3,5,7,151,677,1381,173624569,35790914947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,3,3,5,7,151,677,1381,173624569,35790914947]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=151 ∨ q=677 ∨ q=1381 ∨ q=173624569 ∨ q=35790914947 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c7
    · exact c151
    · exact c677
    · exact c1381
    · exact c173624569
    · exact c35790914947
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply certify 248411481702484405280107514962673 3 108 [2,2,2,2,31,12437,205719441953,195748758767437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,31,12437,205719441953,195748758767437]:List ℕ), q=2 ∨ q=31 ∨ q=12437 ∨ q=205719441953 ∨ q=195748758767437 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c31
    · exact c12437
    · exact c205719441953
    · exact c195748758767437
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c566730690847710689882932836040799 : Nat.Prime 566730690847710689882932836040799 := by
  apply certify 566730690847710689882932836040799 19 109 [2,2938057,96446510542122002718622007] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2938057,96446510542122002718622007]:List ℕ), q=2 ∨ q=2938057 ∨ q=96446510542122002718622007 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c2938057
    · exact c96446510542122002718622007
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 := by
  apply certify 314001128134468111824455232504871308929 3 128 [2,2,2,2,2,2,2,53,181,4637,20481089189573,2692629810207157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,53,181,4637,20481089189573,2692629810207157]:List ℕ), q=2 ∨ q=53 ∨ q=181 ∨ q=4637 ∨ q=20481089189573 ∨ q=2692629810207157 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c53
    · exact c181
    · exact c4637
    · exact c20481089189573
    · exact c2692629810207157
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c162572854498429799226432792434768268308737 : Nat.Prime 162572854498429799226432792434768268308737 := by
  apply certify 162572854498429799226432792434768268308737 7 137 [2,2,2,2,2,2,2,2,3,23,67,251,2797,23417,9046459,819892943,1126551269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,2,2,3,23,67,251,2797,23417,9046459,819892943,1126551269]:List ℕ), q=2 ∨ q=3 ∨ q=23 ∨ q=67 ∨ q=251 ∨ q=2797 ∨ q=23417 ∨ q=9046459 ∨ q=819892943 ∨ q=1126551269 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c23
    · exact c67
    · exact c251
    · exact c2797
    · exact c23417
    · exact c9046459
    · exact c819892943
    · exact c1126551269
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  apply certify 981624360245576690649742817048370330199387 2 140 [2,3,103,1567,29039512946627,34905874893880942231853] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,103,1567,29039512946627,34905874893880942231853]:List ℕ), q=2 ∨ q=3 ∨ q=103 ∨ q=1567 ∨ q=29039512946627 ∨ q=34905874893880942231853 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c103
    · exact c1567
    · exact c29039512946627
    · exact c34905874893880942231853
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  apply certify 151170151477818810360060393825449030850705599 11 147 [2,7,11,981624360245576690649742817048370330199387] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,7,11,981624360245576690649742817048370330199387]:List ℕ), q=2 ∨ q=7 ∨ q=11 ∨ q=981624360245576690649742817048370330199387 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c11
    · exact c981624360245576690649742817048370330199387
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c109857033950628973150800380121227622775122904993 : Nat.Prime 109857033950628973150800380121227622775122904993 := by
  apply certify 109857033950628973150800380121227622775122904993 5 157 [2,2,2,2,2,3,167,787,67878331813,128272710617725286334033004951] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,167,787,67878331813,128272710617725286334033004951]:List ℕ), q=2 ∨ q=3 ∨ q=167 ∨ q=787 ∨ q=67878331813 ∨ q=128272710617725286334033004951 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c167
    · exact c787
    · exact c67878331813
    · exact c128272710617725286334033004951
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  apply certify 172636312987669081431188969748662793231505794059 2 157 [2,571,151170151477818810360060393825449030850705599] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,571,151170151477818810360060393825449030850705599]:List ℕ), q=2 ∨ q=571 ∨ q=151170151477818810360060393825449030850705599 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c571
    · exact c151170151477818810360060393825449030850705599
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  apply certify 1035817877926014488587133818491976759389034764353 3 160 [2,2,2,2,2,2,23,29,61,40879,23913791599,406910649418155548474076559] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,23,29,61,40879,23913791599,406910649418155548474076559]:List ℕ), q=2 ∨ q=23 ∨ q=29 ∨ q=61 ∨ q=40879 ∨ q=23913791599 ∨ q=406910649418155548474076559 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c23
    · exact c29
    · exact c61
    · exact c40879
    · exact c23913791599
    · exact c406910649418155548474076559
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply certify 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 338 [2,2,2,7,5527,7070469846317,4664179543917902803696459,143934205356066201563895827,248411481702484405280107514962673] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,7,5527,7070469846317,4664179543917902803696459,143934205356066201563895827,248411481702484405280107514962673]:List ℕ), q=2 ∨ q=7 ∨ q=5527 ∨ q=7070469846317 ∨ q=4664179543917902803696459 ∨ q=143934205356066201563895827 ∨ q=248411481702484405280107514962673 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c5527
    · exact c7070469846317
    · exact c4664179543917902803696459
    · exact c143934205356066201563895827
    · exact c248411481702484405280107514962673
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply certify 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 406 [2,2,2,2,2,53,281,2690041,212312431,364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,53,281,2690041,212312431,364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057]:List ℕ), q=2 ∨ q=53 ∨ q=281 ∨ q=2690041 ∨ q=212312431 ∨ q=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c53
    · exact c281
    · exact c2690041
    · exact c212312431
    · exact c364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
  · decide +kernel

end OMA.Eleven47Certs
end

/- Direct H4 exclusions from the 31,47 balance. Candidate factors are from the Cunningham Project and FactorDB. All prime, power and successor checks are verified by Lean. -/

namespace OMA.Eleven47Index
open Finset OMA.Eleven47Certs

private theorem no53 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬53∣a/8 := by
  intro di
  have m0 := seed pr bal c99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide +kernel) ((show 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273∣2^(8*53)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c1129 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no59 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬59∣a/8 := by
  intro di
  have m0 := seed pr bal c25342605037666235678081 (by decide +kernel) ((show 25342605037666235678081∣2^(8*59)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c29 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 29) (pr _ m1)

private theorem no61 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬61∣a/8 := by
  intro di
  have m0 := seed pr bal c1035817877926014488587133818491976759389034764353 (by decide +kernel) ((show 1035817877926014488587133818491976759389034764353∣2^(8*61)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c172636312987669081431188969748662793231505794059 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no67 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬67∣a/8 := by
  intro di
  have m0 := seed pr bal c4289 (by decide +kernel) ((show 4289∣2^(8*67)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no71 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬71∣a/8 := by
  intro di
  have m0 := seed pr bal c14254355329 (by decide +kernel) ((show 14254355329∣2^(8*71)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no73 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬73∣a/8 := by
  intro di
  have m0 := seed pr bal c32871186029052837857 (by decide +kernel) ((show 32871186029052837857∣2^(8*73)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no79 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬79∣a/8 := by
  intro di
  have m0 := seed pr bal c286297736737 (by decide +kernel) ((show 286297736737∣2^(8*79)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c13 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 13) (pr _ m1)

private theorem no83 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬83∣a/8 := by
  intro di
  have m0 := seed pr bal c3508428556083287152033 (by decide +kernel) ((show 3508428556083287152033∣2^(8*83)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c12062621 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c11 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m2)

private theorem no89 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬89∣a/8 := by
  intro di
  have m0 := seed pr bal c290497 (by decide +kernel) ((show 290497∣2^(8*89)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c13 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 13) (pr _ m1)

private theorem no97 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬97∣a/8 := by
  intro di
  have m0 := seed pr bal c782209 (by decide +kernel) ((show 782209∣2^(8*97)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no101 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬101∣a/8 := by
  intro di
  have m0 := seed pr bal c203617 (by decide +kernel) ((show 203617∣2^(8*101)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c1669 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no103 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬103∣a/8 := by
  intro di
  have m0 := seed pr bal c19777 (by decide +kernel) ((show 19777∣2^(8*103)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c11 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m1)

private theorem no107 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬107∣a/8 := by
  intro di
  have m0 := seed pr bal c1489441 (by decide +kernel) ((show 1489441∣2^(8*107)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c744721 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c11 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m2)

private theorem no109 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬109∣a/8 := by
  intro di
  have m0 := seed pr bal c17547835073985096343806660481 (by decide +kernel) ((show 17547835073985096343806660481∣2^(8*109)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c11 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m1)

private theorem no113 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬113∣a/8 := by
  intro di
  have m0 := seed pr bal c3617 (by decide +kernel) ((show 3617∣2^(8*113)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c67 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 67) (pr _ m1)

private theorem no127 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬127∣a/8 := by
  intro di
  have m0 := seed pr bal c131101681409 (by decide +kernel) ((show 131101681409∣2^(8*127)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no131 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬131∣a/8 := by
  intro di
  have m0 := seed pr bal c1211489 (by decide +kernel) ((show 1211489∣2^(8*131)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no137 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬137∣a/8 := by
  intro di
  have m0 := seed pr bal c457024161409 (by decide +kernel) ((show 457024161409∣2^(8*137)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no139 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬139∣a/8 := by
  intro di
  have m0 := seed pr bal c934309676929 (by decide +kernel) ((show 934309676929∣2^(8*139)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no149 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬149∣a/8 := by
  intro di
  have m0 := seed pr bal c255373980342366346612993 (by decide +kernel) ((show 255373980342366346612993∣2^(8*149)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c127686990171183173306497 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c13 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 13) (pr _ m2)

private theorem no151 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬151∣a/8 := by
  intro di
  have m0 := seed pr bal c53058511043237064262021661839681 (by decide +kernel) ((show 53058511043237064262021661839681∣2^(8*151)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c609912029 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no157 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬157∣a/8 := by
  intro di
  have m0 := seed pr bal c2024020769633129857 (by decide +kernel) ((show 2024020769633129857∣2^(8*157)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c167 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c7 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m2)

private theorem no163 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬163∣a/8 := by
  intro di
  have m0 := seed pr bal c41729 (by decide +kernel) ((show 41729∣2^(8*163)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no167 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬167∣a/8 := by
  intro di
  have m0 := seed pr bal c109857033950628973150800380121227622775122904993 (by decide +kernel) ((show 109857033950628973150800380121227622775122904993∣2^(8*167)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no173 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬173∣a/8 := by
  intro di
  have m0 := seed pr bal c166081 (by decide +kernel) ((show 166081∣2^(8*173)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no179 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬179∣a/8 := by
  intro di
  have m0 := seed pr bal c6925153 (by decide +kernel) ((show 6925153∣2^(8*179)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c17 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 17) (pr _ m1)

private theorem no181 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬181∣a/8 := by
  intro di
  have m0 := seed pr bal c314001128134468111824455232504871308929 (by decide +kernel) ((show 314001128134468111824455232504871308929∣2^(8*181)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no191 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬191∣a/8 := by
  intro di
  have m0 := seed pr bal c6113 (by decide +kernel) ((show 6113∣2^(8*191)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c1019 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no193 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬193∣a/8 := by
  intro di
  have m0 := seed pr bal c37057 (by decide +kernel) ((show 37057∣2^(8*193)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no197 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬197∣a/8 := by
  intro di
  have m0 := seed pr bal c16655723119873239323195041 (by decide +kernel) ((show 16655723119873239323195041∣2^(8*197)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c281508753527 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c3909843799 (by decide +kernel) m1 (by decide +kernel)
  exact (unused _ m2).1 (by decide +kernel)

private theorem no199 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬199∣a/8 := by
  intro di
  have m0 := seed pr bal c1835550529 (by decide +kernel) ((show 1835550529∣2^(8*199)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no211 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬211∣a/8 := by
  intro di
  have m0 := seed pr bal c94529 (by decide +kernel) ((show 94529∣2^(8*211)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no223 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬223∣a/8 := by
  intro di
  have m0 := seed pr bal c784961 (by decide +kernel) ((show 784961∣2^(8*223)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c43609 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no227 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬227∣a/8 := by
  intro di
  have m0 := seed pr bal c50849 (by decide +kernel) ((show 50849∣2^(8*227)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no229 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬229∣a/8 := by
  intro di
  have m0 := seed pr bal c43969 (by decide +kernel) ((show 43969∣2^(8*229)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no233 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬233∣a/8 := by
  intro di
  have m0 := seed pr bal c7457 (by decide +kernel) ((show 7457∣2^(8*233)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c11 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m1)

private theorem no239 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬239∣a/8 := by
  intro di
  have m0 := seed pr bal c7649 (by decide +kernel) ((show 7649∣2^(8*239)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no251 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬251∣a/8 := by
  intro di
  have m0 := seed pr bal c162572854498429799226432792434768268308737 (by decide +kernel) ((show 162572854498429799226432792434768268308737∣2^(8*251)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c566730690847710689882932836040799 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no257 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬257∣a/8 := by
  intro di
  have m0 := seed pr bal c346637541139803649 (by decide +kernel) ((show 346637541139803649∣2^(8*257)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no263 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬263∣a/8 := by
  intro di
  have m0 := seed pr bal c58913 (by decide +kernel) ((show 58913∣2^(8*263)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c1091 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c7 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m2)

private theorem no269 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬269∣a/8 := by
  intro di
  have m0 := seed pr bal c71469409281476993 (by decide +kernel) ((show 71469409281476993∣2^(8*269)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c6301 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c23 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 23) (pr _ m2)

private theorem no271 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬271∣a/8 := by
  intro di
  have m0 := seed pr bal c24403009 (by decide +kernel) ((show 24403009∣2^(8*271)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no277 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬277∣a/8 := by
  intro di
  have m0 := seed pr bal c17729 (by decide +kernel) ((show 17729∣2^(8*277)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no281 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬281∣a/8 := by
  intro di
  have m0 := seed pr bal c330590881 (by decide +kernel) ((show 330590881∣2^(8*281)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c5332111 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c151 (by decide +kernel) m1 (by decide +kernel)
  exact (unused _ m2).2.1 (by decide +kernel)

private theorem no283 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬283∣a/8 := by
  intro di
  have m0 := seed pr bal c21163672769 (by decide +kernel) ((show 21163672769∣2^(8*283)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no307 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬307∣a/8 := by
  intro di
  have m0 := seed pr bal c95096321 (by decide +kernel) ((show 95096321∣2^(8*307)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c89 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no313 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬313∣a/8 := by
  intro di
  have m0 := seed pr bal c26766067896961 (by decide +kernel) ((show 26766067896961∣2^(8*313)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c541579 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).1 (by decide +kernel)

private theorem no317 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬317∣a/8 := by
  intro di
  have m0 := seed pr bal c40577 (by decide +kernel) ((show 40577∣2^(8*317)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c6763 (by decide +kernel) m0 (by decide +kernel)
  exact (unused _ m1).2.1 (by decide +kernel)

private theorem no331 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬331∣a/8 := by
  intro di
  have m0 := seed pr bal c275393 (by decide +kernel) ((show 275393∣2^(8*331)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no337 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬337∣a/8 := by
  intro di
  have m0 := seed pr bal c59741803560483780592286849 (by decide +kernel) ((show 59741803560483780592286849∣2^(8*337)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no347 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬347∣a/8 := by
  intro di
  have m0 := seed pr bal c5316192419977633 (by decide +kernel) ((show 5316192419977633∣2^(8*347)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c13 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 13) (pr _ m1)

private theorem no353 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬353∣a/8 := by
  intro di
  have m0 := seed pr bal c33889 (by decide +kernel) ((show 33889∣2^(8*353)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no359 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬359∣a/8 := by
  intro di
  have m0 := seed pr bal c11489 (by decide +kernel) ((show 11489∣2^(8*359)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).1 (by decide +kernel)

private theorem no367 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬367∣a/8 := by
  intro di
  have m0 := seed pr bal c47907670228193 (by decide +kernel) ((show 47907670228193∣2^(8*367)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c7 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 7) (pr _ m1)

private theorem no373 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬373∣a/8 := by
  intro di
  have m0 := seed pr bal c23873 (by decide +kernel) ((show 23873∣2^(8*373)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c23 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 23) (pr _ m1)

private theorem no379 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬379∣a/8 := by
  intro di
  have m0 := seed pr bal c28903012993 (by decide +kernel) ((show 28903012993∣2^(8*379)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c197 (by decide +kernel) m0 (by decide +kernel)
  have m2 := child pr bal c11 (by decide +kernel) m1 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m2)

private theorem no383 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) : ¬383∣a/8 := by
  intro di
  have m0 := seed pr bal c122561 (by decide +kernel) ((show 122561∣2^(8*383)+1 by decide +kernel).trans (sub_seed h8 di))
  have m1 := child pr bal c11 (by decide +kernel) m0 (by decide +kernel)
  exact (by decide +kernel : ¬Allowed 11) (pr _ m1)

private theorem no389 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬389∣a/8 := by
  intro di
  have m0 := seed pr bal c149377 (by decide +kernel) ((show 149377∣2^(8*389)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).2.1 (by decide +kernel)

private theorem no397 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) : ¬397∣a/8 := by
  intro di
  have m0 := seed pr bal c38113 (by decide +kernel) ((show 38113∣2^(8*397)+1 by decide +kernel).trans (sub_seed h8 di))
  exact (unused _ m0).2.1 (by decide +kernel)

def excludedIndices : Finset ℕ := {53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,251,257,263,269,271,277,281,283,307,313,317,331,337,347,353,359,367,373,379,383,389,397}

set_option maxRecDepth 32768 in
theorem excluded_from_index {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) :
    ∀p∈excludedIndices, ¬p∣a/8 := by
  intro p hp
  simp only [excludedIndices,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no53 h8 pr bal unused
  · exact no59 h8 pr bal
  · exact no61 h8 pr bal unused
  · exact no67 h8 pr bal unused
  · exact no71 h8 pr bal unused
  · exact no73 h8 pr bal
  · exact no79 h8 pr bal
  · exact no83 h8 pr bal
  · exact no89 h8 pr bal
  · exact no97 h8 pr bal unused
  · exact no101 h8 pr bal unused
  · exact no103 h8 pr bal
  · exact no107 h8 pr bal
  · exact no109 h8 pr bal
  · exact no113 h8 pr bal
  · exact no127 h8 pr bal unused
  · exact no131 h8 pr bal unused
  · exact no137 h8 pr bal unused
  · exact no139 h8 pr bal unused
  · exact no149 h8 pr bal
  · exact no151 h8 pr bal unused
  · exact no157 h8 pr bal
  · exact no163 h8 pr bal unused
  · exact no167 h8 pr bal
  · exact no173 h8 pr bal
  · exact no179 h8 pr bal
  · exact no181 h8 pr bal unused
  · exact no191 h8 pr bal unused
  · exact no193 h8 pr bal
  · exact no197 h8 pr bal unused
  · exact no199 h8 pr bal unused
  · exact no211 h8 pr bal unused
  · exact no223 h8 pr bal unused
  · exact no227 h8 pr bal unused
  · exact no229 h8 pr bal unused
  · exact no233 h8 pr bal
  · exact no239 h8 pr bal unused
  · exact no251 h8 pr bal unused
  · exact no257 h8 pr bal unused
  · exact no263 h8 pr bal
  · exact no269 h8 pr bal
  · exact no271 h8 pr bal unused
  · exact no277 h8 pr bal unused
  · exact no281 h8 pr bal unused
  · exact no283 h8 pr bal unused
  · exact no307 h8 pr bal unused
  · exact no313 h8 pr bal unused
  · exact no317 h8 pr bal unused
  · exact no331 h8 pr bal
  · exact no337 h8 pr bal unused
  · exact no347 h8 pr bal
  · exact no353 h8 pr bal unused
  · exact no359 h8 pr bal unused
  · exact no367 h8 pr bal
  · exact no373 h8 pr bal
  · exact no379 h8 pr bal
  · exact no383 h8 pr bal
  · exact no389 h8 pr bal unused
  · exact no397 h8 pr bal unused

set_option maxRecDepth 40000 in
/-- Every prime divisor of a/8 is at least 241 in the literal H4 branch q=47. -/
theorem prime_index_floor {a p : ℕ} {R : Finset ℕ}
    (h8 : a%16=8) (sieve : Sieve a) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R)
    (prime : p.Prime) (di : p∣a/8) : 241≤p := by
  have lo := small_divisors h8 prime di sieve
  by_contra! low
  have table : ∀v : Fin 241, 53≤v.val → v.val.Prime → v.val∈excludedIndices := by decide +kernel
  exact excluded_from_index h8 pr bal unused p (table ⟨p,low⟩ lo prime) di

/-- In particular every even exponent in this branch is at least 1928, and a square index gives 464648. -/
theorem shape_floors {a p : ℕ} {R : Finset ℕ} (h8 : a%16=8)
    (sieve : Sieve a) (pr : ∀r∈R,Allowed r) (bal : Balance a R) (unused : Unused R) (prime : p.Prime)
    (shape : a=8*p ∨ a=8*p^2) : 241≤p ∧ 1928≤a ∧ (a=8*p^2 → 464648≤a) := by
  have di : p∣a/8 := by
    rcases shape with e|e
    · rw [e,Nat.mul_div_cancel_left _ (by decide : 0<8)]
    · rw [e,Nat.mul_div_cancel_left _ (by decide : 0<8)]
      exact dvd_pow_self p (by decide)
  have lb := prime_index_floor h8 sieve pr bal unused prime di
  have sq := Nat.mul_le_mul lb lb
  change 241*241≤p*p at sq
  rw [←pow_two p] at sq
  refine ⟨lb,?_,?_⟩
  · rcases shape with e|e <;> omega
  · intro e
    omega

end OMA.Eleven47Index
#print axioms OMA.Eleven47Index.excluded_from_index
#print axioms OMA.Eleven47Index.prime_index_floor
#print axioms OMA.Eleven47Index.shape_floors
