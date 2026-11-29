import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2

/-!
For the branch with a repeated factor 17, a prime in its odd source is
either repeated or has exponent one and contributes its successor.
Two distinct ordinary sources cannot supply a simple prime twice.
The finite cases below combine this observation with the unique prime
of odd exponent congruent to two modulo three.
The factors used at the indices 8 and 11 were listed by FactorDB for
17^256+1 and 17^2048+1. The modular and Lucas certificates below
independently verify their divisibility and primality.
-/
namespace OMA.SeventeenSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n

structure Data (n : ℕ) (S : Finset ℕ) (q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  kernel : Kernel n S
  seventeen : 17∈S
  qclass : q%9=5
  uniq : ∀y∈n.primeFactors,y%3=2 → n.factorization y%2=1 → y=q

private theorem component {n r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime) (dr : r∣n) :
    (1+r^(n.factorization r))∣2*n := by
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr,dr,h.2.ne'⟩)

private theorem from_component {n r c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r∣n) (pc : c.Prime) (c2 : c≠2) (dv : c∣r^(n.factorization r)+1) : c∣n := by
  have prod := dv.trans (Nat.add_comm .. ▸ component h pr dr)
  exact (pc.dvd_mul.mp prod).resolve_left (fun hit => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp hit))

private theorem dyadic_divisor {b e : ℕ} (pos : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  let u := e/2^(e.factorization 2)
  have nd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two pos.ne'
  have eq : 2^(padicValNat 2 e)*u=e := by
    simpa only [u,Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.odd_iff.mpr (by omega)
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,eq] at d

theorem root {n q s p : ℕ} {S : Finset ℕ} (h : Data n S q)
    (phase : padicValNat 2 (n.factorization 17)=s) (pp : p.Prime) (p2 : p≠2)
    (edge : p∣17^(2^s)+1) : p∣n := by
  have pr : Nat.Prime 17 := by decide
  have d : 17∣n := (dvd_pow_self 17 (by decide : 2≠0)).trans ((h.kernel 17).mp h.seventeen).2.2
  have base := dyadic_divisor (b:=17) (pr.factorization_pos_of_dvd h.perfect.2.ne' d)
  exact from_component h.perfect pr d pp p2 (edge.trans (phase ▸ base))

private theorem simple {n q z p : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (pp : p.Prime) (p2 : p≠2) (pn : p∣n) (n17 : p≠17) (nz : p≠z) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.perfect.2.ne' pn
  have small : ¬2≤n.factorization p := by
    intro le
    have ins := (h.kernel p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr le⟩
    simp [pair,n17,nz] at ins
  omega

private theorem successor {n r p : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime) (rn : r∣n)
    (one : n.factorization r=1) (pp : p.Prime) (p2 : p≠2) (d : p∣r+1) : p∣n :=
  from_component h rp rn pp p2 (by simpa only [one,pow_one] using d)

private theorem mod9_repeated {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (p2 : p≠2) (pn : p∣n) (cl : p%9=2 ∨ p%9=8) : p∈S := by
  have c3 : p%3=2 := by omega
  exact mem_S_of h.perfect h.kernel h.uniq pp p2 c3 (by rintro rfl; have := h.qclass; omega) pn

private theorem exceptional {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (pn : p∣n) (cl : p%3=2) (one : n.factorization p=1) : p=q :=
  h.uniq p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cl (by simp [one])

private theorem square_at_one {n p : ℕ} (hp : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (one : n.factorization p=1) (dv : p^2∣2*n) (odd : p≠2) : False := by
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2
  have bad := (pr.pow_dvd_iff_le_factorization hp.2.ne').mp (cop.dvd_of_dvd_mul_left dv)
  omega

private theorem repeat_from_square {n r y : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime)
    (rn : r∣n) (one : n.factorization r=1) (w : y^2∣r+1) : y^2∣2*n := by
  exact w.trans (by simpa only [one,pow_one,Nat.add_comm] using component h rp rn)

private theorem repeat_from_pair {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (ro : n.factorization r=1) (so : n.factorization s=1) (yr : y∣r+1) (ys : y∣s+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,ro,so,pow_one,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (p : ℕ) : ℕ → ℕ
  | 0 => 17%p
  | s+1 => (residue p s * residue p s)%p

private theorem residue_eq (p s : ℕ) : 17^(2^s)%p=residue p s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [show 2^(s+1)=2^s*2 by rw [pow_succ],pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem divides_phase {p s : ℕ} (big : 1<p) (cert : (residue p s+1)%p=0) :
    p∣17^(2^s)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,residue_eq,Nat.mod_eq_of_lt big]
  exact cert

/- Binary Lucas certificates follow the verified 19423 prime catalogue. -/
namespace SeventeenPratt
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



end SeventeenPratt

private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime41 : Nat.Prime 41 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime79 : Nat.Prime 79 := by decide +kernel

private theorem prime89 : Nat.Prime 89 := by decide +kernel

private theorem prime101 : Nat.Prime 101 := by decide +kernel

private theorem prime109 : Nat.Prime 109 := by decide +kernel

private theorem prime113 : Nat.Prime 113 := by decide +kernel

private theorem prime151 : Nat.Prime 151 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime167 : Nat.Prime 167 := by decide +kernel

private theorem prime173 : Nat.Prime 173 := by decide +kernel

private theorem prime181 : Nat.Prime 181 := by decide +kernel

private theorem prime197 : Nat.Prime 197 := by decide +kernel

private theorem prime199 : Nat.Prime 199 := by decide +kernel

private theorem prime233 : Nat.Prime 233 := by decide +kernel

private theorem prime251 : Nat.Prime 251 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime347 : Nat.Prime 347 := by decide +kernel

private theorem prime353 : Nat.Prime 353 := by decide +kernel

private theorem prime463 : Nat.Prime 463 := by decide +kernel

private theorem prime509 : Nat.Prime 509 := by decide +kernel

private theorem prime523 : Nat.Prime 523 := by decide +kernel

private theorem prime541 : Nat.Prime 541 := by decide +kernel

private theorem prime563 : Nat.Prime 563 := by decide +kernel

private theorem prime601 : Nat.Prime 601 := by decide +kernel

private theorem prime647 : Nat.Prime 647 := by decide +kernel

private theorem prime709 : Nat.Prime 709 := by decide +kernel

private theorem prime769 : Nat.Prime 769 := by decide +kernel

private theorem prime1093 : Nat.Prime 1093 := by decide +kernel

private theorem prime1301 : Nat.Prime 1301 := by decide +kernel

private theorem prime1409 : Nat.Prime 1409 := by decide +kernel

private theorem prime1429 : Nat.Prime 1429 := by decide +kernel

private theorem prime1709 : Nat.Prime 1709 := by decide +kernel

private theorem prime1789 : Nat.Prime 1789 := by decide +kernel

private theorem prime1877 : Nat.Prime 1877 := by decide +kernel

private theorem prime3329 : Nat.Prime 3329 := by
  apply SeventeenPratt.certify 3329 3 12 [2,2,2,2,2,2,2,2,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,13] : List ℕ), r=2 ∨ r=13 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime13
  · decide +kernel

private theorem prime5519 : Nat.Prime 5519 := by
  apply SeventeenPratt.certify 5519 13 13 [2,31,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,31,89] : List ℕ), r=2 ∨ r=31 ∨ r=89 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime31
    · exact prime89
  · decide +kernel

private theorem prime5717 : Nat.Prime 5717 := by
  apply SeventeenPratt.certify 5717 2 13 [2,2,1429] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,1429] : List ℕ), r=2 ∨ r=1429 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime1429
  · decide +kernel

private theorem prime8329 : Nat.Prime 8329 := by
  apply SeventeenPratt.certify 8329 7 14 [2,2,2,3,347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,3,347] : List ℕ), r=2 ∨ r=3 ∨ r=347 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime347
  · decide +kernel

private theorem prime9091 : Nat.Prime 9091 := by
  apply SeventeenPratt.certify 9091 3 14 [2,3,3,5,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,3,3,5,101] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=101 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime101
  · decide +kernel

private theorem prime9811 : Nat.Prime 9811 := by
  apply SeventeenPratt.certify 9811 3 14 [2,3,3,5,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,3,3,5,109] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=109 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime109
  · decide +kernel

private theorem prime13121 : Nat.Prime 13121 := by
  apply SeventeenPratt.certify 13121 7 14 [2,2,2,2,2,2,5,41] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,5,41] : List ℕ), r=2 ∨ r=5 ∨ r=41 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime41
  · decide +kernel

private theorem prime17783 : Nat.Prime 17783 := by
  apply SeventeenPratt.certify 17783 5 15 [2,17,523] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,17,523] : List ℕ), r=2 ∨ r=17 ∨ r=523 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime17
    · exact prime523
  · decide +kernel

private theorem prime18913 : Nat.Prime 18913 := by
  apply SeventeenPratt.certify 18913 7 15 [2,2,2,2,2,3,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,3,197] : List ℕ), r=2 ∨ r=3 ∨ r=197 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime197
  · decide +kernel

private theorem prime19447 : Nat.Prime 19447 := by
  apply SeventeenPratt.certify 19447 3 15 [2,3,7,463] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,3,7,463] : List ℕ), r=2 ∨ r=3 ∨ r=7 ∨ r=463 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime463
  · decide +kernel

private theorem prime41761 : Nat.Prime 41761 := by
  apply SeventeenPratt.certify 41761 19 16 [2,2,2,2,2,3,3,5,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,3,3,5,29] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=29 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
  · decide +kernel

private theorem prime43721 : Nat.Prime 43721 := by
  apply SeventeenPratt.certify 43721 3 16 [2,2,2,5,1093] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,5,1093] : List ℕ), r=2 ∨ r=5 ∨ r=1093 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime1093
  · decide +kernel

private theorem prime49537 : Nat.Prime 49537 := by
  apply SeventeenPratt.certify 49537 10 16 [2,2,2,2,2,2,2,3,3,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,3,3,43] : List ℕ), r=2 ∨ r=3 ∨ r=43 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime43
  · decide +kernel

private theorem prime65537 : Nat.Prime 65537 := by
  apply SeventeenPratt.certify 65537 3 17 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] : List ℕ), r=2 := by decide +kernel
    rcases hs r hr with rfl
    exact prime2
  · decide +kernel

private theorem prime74561 : Nat.Prime 74561 := by
  apply SeventeenPratt.certify 74561 3 17 [2,2,2,2,2,2,5,233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,5,233] : List ℕ), r=2 ∨ r=5 ∨ r=233 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime233
  · decide +kernel

private theorem prime87443 : Nat.Prime 87443 := by
  apply SeventeenPratt.certify 87443 2 17 [2,43721] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,43721] : List ℕ), r=2 ∨ r=43721 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime43721
  · decide +kernel

private theorem prime138497 : Nat.Prime 138497 := by
  apply SeventeenPratt.certify 138497 3 18 [2,2,2,2,2,2,2,2,541] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,541] : List ℕ), r=2 ∨ r=541 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime541
  · decide +kernel

private theorem prime146477 : Nat.Prime 146477 := by
  apply SeventeenPratt.certify 146477 2 18 [2,2,11,3329] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,11,3329] : List ℕ), r=2 ∨ r=11 ∨ r=3329 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime11
    · exact prime3329
  · decide +kernel

private theorem prime165569 : Nat.Prime 165569 := by
  apply SeventeenPratt.certify 165569 3 18 [2,2,2,2,2,2,13,199] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,13,199] : List ℕ), r=2 ∨ r=13 ∨ r=199 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime13
    · exact prime199
  · decide +kernel

private theorem prime184417 : Nat.Prime 184417 := by
  apply SeventeenPratt.certify 184417 10 18 [2,2,2,2,2,3,17,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,3,17,113] : List ℕ), r=2 ∨ r=3 ∨ r=17 ∨ r=113 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime113
  · decide +kernel

private theorem prime272257 : Nat.Prime 272257 := by
  apply SeventeenPratt.certify 272257 5 19 [2,2,2,2,2,2,2,3,709] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,3,709] : List ℕ), r=2 ∨ r=3 ∨ r=709 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime709
  · decide +kernel

private theorem prime395459 : Nat.Prime 395459 := by
  apply SeventeenPratt.certify 395459 2 19 [2,7,47,601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,7,47,601] : List ℕ), r=2 ∨ r=7 ∨ r=47 ∨ r=601 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime7
    · exact prime47
    · exact prime601
  · decide +kernel

private theorem prime544513 : Nat.Prime 544513 := by
  apply SeventeenPratt.certify 544513 5 20 [2,2,2,2,2,2,2,2,3,709] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,3,709] : List ℕ), r=2 ∨ r=3 ∨ r=709 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime709
  · decide +kernel

private theorem prime596489 : Nat.Prime 596489 := by
  apply SeventeenPratt.certify 596489 3 20 [2,2,2,74561] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,74561] : List ℕ), r=2 ∨ r=74561 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime74561
  · decide +kernel

private theorem prime1801601 : Nat.Prime 1801601 := by
  apply SeventeenPratt.certify 1801601 3 21 [2,2,2,2,2,2,2,5,5,563] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,5,5,563] : List ℕ), r=2 ∨ r=5 ∨ r=563 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime563
  · decide +kernel

private theorem prime4169729 : Nat.Prime 4169729 := by
  apply SeventeenPratt.certify 4169729 3 22 [2,2,2,2,2,2,2,2,2,2,2,2,2,509] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,509] : List ℕ), r=2 ∨ r=509 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime509
  · decide +kernel

private theorem prime6926567 : Nat.Prime 6926567 := by
  apply SeventeenPratt.certify 6926567 5 23 [2,353,9811] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,353,9811] : List ℕ), r=2 ∨ r=353 ∨ r=9811 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime353
    · exact prime9811
  · decide +kernel

private theorem prime22265857 : Nat.Prime 22265857 := by
  apply SeventeenPratt.certify 22265857 5 25 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,151] : List ℕ), r=2 ∨ r=3 ∨ r=151 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime151
  · decide +kernel

private theorem prime167772161 : Nat.Prime 167772161 := by
  apply SeventeenPratt.certify 167772161 3 28 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5] : List ℕ), r=2 ∨ r=5 := by decide +kernel
    rcases hs r hr with rfl|rfl
    · exact prime2
    · exact prime5
  · decide +kernel

private theorem prime330301441 : Nat.Prime 330301441 := by
  apply SeventeenPratt.certify 330301441 22 29 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=7 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime7
  · decide +kernel

private theorem prime411769103 : Nat.Prime 411769103 := by
  apply SeventeenPratt.certify 411769103 5 29 [2,19,1301,8329] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,19,1301,8329] : List ℕ), r=2 ∨ r=19 ∨ r=1301 ∨ r=8329 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime19
    · exact prime1301
    · exact prime8329
  · decide +kernel

private theorem prime6115414751 : Nat.Prime 6115414751 := by
  apply SeventeenPratt.certify 6115414751 19 33 [2,5,5,5,167,146477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,5,5,5,167,146477] : List ℕ), r=2 ∨ r=5 ∨ r=167 ∨ r=146477 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime5
    · exact prime167
    · exact prime146477
  · decide +kernel

private theorem prime52556480513 : Nat.Prime 52556480513 := by
  apply SeventeenPratt.certify 52556480513 3 36 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,1709,1877] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,1709,1877] : List ℕ), r=2 ∨ r=1709 ∨ r=1877 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime1709
    · exact prime1877
  · decide +kernel

private theorem prime506498285309 : Nat.Prime 506498285309 := by
  apply SeventeenPratt.certify 506498285309 2 39 [2,2,101,181,6926567] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,101,181,6926567] : List ℕ), r=2 ∨ r=101 ∨ r=181 ∨ r=6926567 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime101
    · exact prime181
    · exact prime6926567
  · decide +kernel

private theorem prime150292432920577 : Nat.Prime 150292432920577 := by
  apply SeventeenPratt.certify 150292432920577 5 48 [2,2,2,2,2,2,2,2,2,2,2,2,2,3,6115414751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,2,3,6115414751] : List ℕ), r=2 ∨ r=3 ∨ r=6115414751 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime6115414751
  · decide +kernel

private theorem prime55582108833239041 : Nat.Prime 55582108833239041 := by
  apply SeventeenPratt.certify 55582108833239041 46 56 [2,2,2,2,2,2,2,2,2,2,2,2,3,5,13,13,13,411769103] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,2,3,5,13,13,13,411769103] : List ℕ), r=2 ∨ r=3 ∨ r=5 ∨ r=13 ∨ r=411769103 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime13
    · exact prime411769103
  · decide +kernel

private theorem prime416420137483480695801857 : Nat.Prime 416420137483480695801857 := by
  apply SeventeenPratt.certify 416420137483480695801857 3 79 [2,2,2,2,2,2,2,2,2,2,2,53,1789,9091,395459,596489] (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀r∈([2,2,2,2,2,2,2,2,2,2,2,53,1789,9091,395459,596489] : List ℕ), r=2 ∨ r=53 ∨ r=1789 ∨ r=9091 ∨ r=395459 ∨ r=596489 := by decide +kernel
    rcases hs r hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime2
    · exact prime53
    · exact prime1789
    · exact prime9091
    · exact prime395459
    · exact prime596489
  · decide +kernel

private theorem cert1_5 : 5∣17^(2^1)+1 :=
  divides_phase (p:=5) (s:=1) (by decide) (by decide +kernel)

private theorem cert1_29 : 29∣17^(2^1)+1 :=
  divides_phase (p:=29) (s:=1) (by decide) (by decide +kernel)

private theorem cert2_41761 : 41761∣17^(2^2)+1 :=
  divides_phase (p:=41761) (s:=2) (by decide) (by decide +kernel)

private theorem cert3_18913 : 18913∣17^(2^3)+1 :=
  divides_phase (p:=18913) (s:=3) (by decide) (by decide +kernel)

private theorem cert3_184417 : 184417∣17^(2^3)+1 :=
  divides_phase (p:=184417) (s:=3) (by decide) (by decide +kernel)

private theorem cert4_257 : 257∣17^(2^4)+1 :=
  divides_phase (p:=257) (s:=4) (by decide) (by decide +kernel)

private theorem cert4_1801601 : 1801601∣17^(2^4)+1 :=
  divides_phase (p:=1801601) (s:=4) (by decide) (by decide +kernel)

private theorem cert5_1409 : 1409∣17^(2^5)+1 :=
  divides_phase (p:=1409) (s:=5) (by decide) (by decide +kernel)

private theorem cert5_165569 : 165569∣17^(2^5)+1 :=
  divides_phase (p:=165569) (s:=5) (by decide) (by decide +kernel)

private theorem cert6_769 : 769∣17^(2^6)+1 :=
  divides_phase (p:=769) (s:=6) (by decide) (by decide +kernel)

private theorem cert6_138497 : 138497∣17^(2^6)+1 :=
  divides_phase (p:=138497) (s:=6) (by decide) (by decide +kernel)

private theorem cert7_3329 : 3329∣17^(2^7)+1 :=
  divides_phase (p:=3329) (s:=7) (by decide) (by decide +kernel)

private theorem cert7_544513 : 544513∣17^(2^7)+1 :=
  divides_phase (p:=544513) (s:=7) (by decide) (by decide +kernel)

private theorem cert8_150292432920577 : 150292432920577∣17^(2^8)+1 :=
  divides_phase (p:=150292432920577) (s:=8) (by decide) (by decide +kernel)

private theorem cert8_416420137483480695801857 : 416420137483480695801857∣17^(2^8)+1 :=
  divides_phase (p:=416420137483480695801857) (s:=8) (by decide) (by decide +kernel)

private theorem cert11_52556480513 : 52556480513∣17^(2^11)+1 :=
  divides_phase (p:=52556480513) (s:=11) (by decide) (by decide +kernel)

private theorem cert11_55582108833239041 : 55582108833239041∣17^(2^11)+1 :=
  divides_phase (p:=55582108833239041) (s:=11) (by decide) (by decide +kernel)

private theorem cert12_4169729 : 4169729∣17^(2^12)+1 :=
  divides_phase (p:=4169729) (s:=12) (by decide) (by decide +kernel)

private theorem cert13_65537 : 65537∣17^(2^13)+1 :=
  divides_phase (p:=65537) (s:=13) (by decide) (by decide +kernel)

private theorem cert13_22265857 : 22265857∣17^(2^13)+1 :=
  divides_phase (p:=22265857) (s:=13) (by decide) (by decide +kernel)

private theorem cert17_330301441 : 330301441∣17^(2^17)+1 :=
  divides_phase (p:=330301441) (s:=17) (by decide) (by decide +kernel)

private theorem cert24_167772161 : 167772161∣17^(2^24)+1 :=
  divides_phase (p:=167772161) (s:=24) (by decide) (by decide +kernel)

theorem phase1 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=1) : z∈({29}:Finset ℕ) := by
  by_contra outside
  have d29 := root h phase prime29 (by decide) cert1_29
  have u29 := simple h pair prime29 (by decide) d29 (by decide) (fun t => outside (t ▸ (by decide : 29∈({29}:Finset ℕ))))
  have eq := exceptional h prime29 d29 (by decide) u29
  exact (by decide : 29%9≠5) (eq.symm ▸ h.qclass)

theorem phase2 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=2) : z∈({5,19,79,157,41761}:Finset ℕ) := by
  by_contra outside
  have d41761 := root h phase prime41761 (by decide) cert2_41761
  have u41761 := simple h pair prime41761 (by decide) d41761 (by decide) (fun t => outside (t ▸ (by decide : 41761∈({5,19,79,157,41761}:Finset ℕ))))
  have d157 := successor h.perfect prime41761 d41761 u41761 prime157 (by decide) (by decide)
  have u157 := simple h pair prime157 (by decide) d157 (by decide) (fun t => outside (t ▸ (by decide : 157∈({5,19,79,157,41761}:Finset ℕ))))
  have d79 := successor h.perfect prime157 d157 u157 prime79 (by decide) (by decide)
  have u79 := simple h pair prime79 (by decide) d79 (by decide) (fun t => outside (t ▸ (by decide : 79∈({5,19,79,157,41761}:Finset ℕ))))
  have d5 := successor h.perfect prime79 d79 u79 prime5 (by decide) (by decide)
  have d19 := successor h.perfect prime41761 d41761 u41761 prime19 (by decide) (by decide)
  have u19 := simple h pair prime19 (by decide) d19 (by decide) (fun t => outside (t ▸ (by decide : 19∈({5,19,79,157,41761}:Finset ℕ))))
  have u5 := simple h pair prime5 (by decide) d5 (by decide) (fun t => outside (t ▸ (by decide : 5∈({5,19,79,157,41761}:Finset ℕ))))
  exact square_at_one h.perfect prime5 u5 (repeat_from_pair h.perfect prime79 d79 prime19 d19 (by decide) u79 u19 (by decide) (by decide)) (by decide)

theorem phase3 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=3) : False := by
  by_cases off173 : z=173
  · subst z
    have d18913 := root h phase prime18913 (by decide) cert3_18913
    have u18913 := simple h pair prime18913 (by decide) d18913 (by decide) (by decide)
    have d7 := successor h.perfect prime18913 d18913 u18913 prime7 (by decide) (by decide)
    have u7 := simple h pair prime7 (by decide) d7 (by decide) (by decide)
    exact square_at_one h.perfect prime7 u7 (repeat_from_square h.perfect prime18913 d18913 u18913 (by decide)) (by decide)
  by_cases off184417 : z=184417
  · subst z
    have d18913 := root h phase prime18913 (by decide) cert3_18913
    have u18913 := simple h pair prime18913 (by decide) d18913 (by decide) (by decide)
    have d7 := successor h.perfect prime18913 d18913 u18913 prime7 (by decide) (by decide)
    have u7 := simple h pair prime7 (by decide) d7 (by decide) (by decide)
    exact square_at_one h.perfect prime7 u7 (repeat_from_square h.perfect prime18913 d18913 u18913 (by decide)) (by decide)
  have d184417 := root h phase prime184417 (by decide) cert3_184417
  have u184417 := simple h pair prime184417 (by decide) d184417 (by decide) (Ne.symm off184417)
  have d173 := successor h.perfect prime184417 d184417 u184417 prime173 (by decide) (by decide)
  have u173 := simple h pair prime173 (by decide) d173 (by decide) (Ne.symm off173)
  have eq := exceptional h prime173 d173 (by decide) u173
  exact (by decide : 173%9≠5) (eq.symm ▸ h.qclass)

theorem phase4 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=4) : False := by
  by_cases off1801601 : z=1801601
  · subst z
    have d257 := root h phase prime257 (by decide) cert4_257
    have u257 := simple h pair prime257 (by decide) d257 (by decide) (by decide)
    have d43 := successor h.perfect prime257 d257 u257 prime43 (by decide) (by decide)
    have u43 := simple h pair prime43 (by decide) d43 (by decide) (by decide)
    have d11 := successor h.perfect prime43 d43 u43 prime11 (by decide) (by decide)
    have u11 := simple h pair prime11 (by decide) d11 (by decide) (by decide)
    have eq := exceptional h prime11 d11 (by decide) u11
    exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)
  have d1801601 := root h phase prime1801601 (by decide) cert4_1801601
  have u1801601 := simple h pair prime1801601 (by decide) d1801601 (by decide) (Ne.symm off1801601)
  have eq := exceptional h prime1801601 d1801601 (by decide) u1801601
  exact (by decide : 1801601%9≠5) (eq.symm ▸ h.qclass)

theorem phase5 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=5) : False := by
  by_cases off1409 : z=1409
  · subst z
    have d165569 := root h phase prime165569 (by decide) cert5_165569
    have u165569 := simple h pair prime165569 (by decide) d165569 (by decide) (by decide)
    have d5519 := successor h.perfect prime165569 d165569 u165569 prime5519 (by decide) (by decide)
    have u5519 := simple h pair prime5519 (by decide) d5519 (by decide) (by decide)
    have eq := exceptional h prime5519 d5519 (by decide) u5519
    exact (by decide : 5519%9≠5) (eq.symm ▸ h.qclass)
  by_cases off165569 : z=165569
  · subst z
    have d1409 := root h phase prime1409 (by decide) cert5_1409
    have u1409 := simple h pair prime1409 (by decide) d1409 (by decide) (by decide)
    have d47 := successor h.perfect prime1409 d1409 u1409 prime47 (by decide) (by decide)
    have u47 := simple h pair prime47 (by decide) d47 (by decide) (by decide)
    have eq := exceptional h prime47 d47 (by decide) u47
    exact (by decide : 47%9≠5) (eq.symm ▸ h.qclass)
  have d1409 := root h phase prime1409 (by decide) cert5_1409
  have d165569 := root h phase prime165569 (by decide) cert5_165569
  have u1409 := simple h pair prime1409 (by decide) d1409 (by decide) (Ne.symm off1409)
  have u165569 := simple h pair prime165569 (by decide) d165569 (by decide) (Ne.symm off165569)
  exact (by decide : 1409≠165569) ((exceptional h prime1409 d1409 (by decide) u1409).trans (exceptional h prime165569 d165569 (by decide) u165569).symm)

theorem phase6 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=6) : False := by
  by_cases off11 : z=11
  · subst z
    have d138497 := root h phase prime138497 (by decide) cert6_138497
    have u138497 := simple h pair prime138497 (by decide) d138497 (by decide) (by decide)
    have d41 := successor h.perfect prime138497 d138497 u138497 prime41 (by decide) (by decide)
    have u41 := simple h pair prime41 (by decide) d41 (by decide) (by decide)
    exact (by decide : 41≠138497) ((exceptional h prime41 d41 (by decide) u41).trans (exceptional h prime138497 d138497 (by decide) u138497).symm)
  by_cases off769 : z=769
  · subst z
    have d138497 := root h phase prime138497 (by decide) cert6_138497
    have u138497 := simple h pair prime138497 (by decide) d138497 (by decide) (by decide)
    have d41 := successor h.perfect prime138497 d138497 u138497 prime41 (by decide) (by decide)
    have u41 := simple h pair prime41 (by decide) d41 (by decide) (by decide)
    exact (by decide : 41≠138497) ((exceptional h prime41 d41 (by decide) u41).trans (exceptional h prime138497 d138497 (by decide) u138497).symm)
  have d769 := root h phase prime769 (by decide) cert6_769
  have u769 := simple h pair prime769 (by decide) d769 (by decide) (Ne.symm off769)
  have d11 := successor h.perfect prime769 d769 u769 prime11 (by decide) (by decide)
  have u11 := simple h pair prime11 (by decide) d11 (by decide) (Ne.symm off11)
  have eq := exceptional h prime11 d11 (by decide) u11
  exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)

theorem phase7 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=7) : False := by
  by_cases off3329 : z=3329
  · subst z
    have d544513 := root h phase prime544513 (by decide) cert7_544513
    have u544513 := simple h pair prime544513 (by decide) d544513 (by decide) (by decide)
    have d272257 := successor h.perfect prime544513 d544513 u544513 prime272257 (by decide) (by decide)
    have u272257 := simple h pair prime272257 (by decide) d272257 (by decide) (by decide)
    have d19447 := successor h.perfect prime272257 d272257 u272257 prime19447 (by decide) (by decide)
    have u19447 := simple h pair prime19447 (by decide) d19447 (by decide) (by decide)
    have d11 := successor h.perfect prime19447 d19447 u19447 prime11 (by decide) (by decide)
    have u11 := simple h pair prime11 (by decide) d11 (by decide) (by decide)
    have eq := exceptional h prime11 d11 (by decide) u11
    exact (by decide : 11%9≠5) (eq.symm ▸ h.qclass)
  have d3329 := root h phase prime3329 (by decide) cert7_3329
  have u3329 := simple h pair prime3329 (by decide) d3329 (by decide) (Ne.symm off3329)
  have eq := exceptional h prime3329 d3329 (by decide) u3329
  exact (by decide : 3329%9≠5) (eq.symm ▸ h.qclass)

theorem phase13 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=13) : False := by
  by_cases off65537 : z=65537
  · subst z
    have d22265857 := root h phase prime22265857 (by decide) cert13_22265857
    have u22265857 := simple h pair prime22265857 (by decide) d22265857 (by decide) (by decide)
    have d647 := successor h.perfect prime22265857 d22265857 u22265857 prime647 (by decide) (by decide)
    have u647 := simple h pair prime647 (by decide) d647 (by decide) (by decide)
    have eq := exceptional h prime647 d647 (by decide) u647
    exact (by decide : 647%9≠5) (eq.symm ▸ h.qclass)
  have d65537 := root h phase prime65537 (by decide) cert13_65537
  have u65537 := simple h pair prime65537 (by decide) d65537 (by decide) (Ne.symm off65537)
  have eq := exceptional h prime65537 d65537 (by decide) u65537
  exact (by decide : 65537%9≠5) (eq.symm ▸ h.qclass)

theorem phase8 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=8) : False := by
  by_cases off5717 : z=5717
  · subst z
    have d150292432920577 := root h phase prime150292432920577 (by decide) cert8_150292432920577
    have u150292432920577 := simple h pair prime150292432920577 (by decide) d150292432920577 (by decide) (by decide)
    have d87443 := successor h.perfect prime150292432920577 d150292432920577 u150292432920577 prime87443 (by decide) (by decide)
    have u87443 := simple h pair prime87443 (by decide) d87443 (by decide) (by decide)
    have eq := exceptional h prime87443 d87443 (by decide) u87443
    exact (by decide : 87443%9≠5) (eq.symm ▸ h.qclass)
  by_cases off150292432920577 : z=150292432920577
  · subst z
    have d416420137483480695801857 := root h phase prime416420137483480695801857 (by decide) cert8_416420137483480695801857
    have u416420137483480695801857 := simple h pair prime416420137483480695801857 (by decide) d416420137483480695801857 (by decide) (by decide)
    have d49537 := successor h.perfect prime416420137483480695801857 d416420137483480695801857 u416420137483480695801857 prime49537 (by decide) (by decide)
    have u49537 := simple h pair prime49537 (by decide) d49537 (by decide) (by decide)
    have d47 := successor h.perfect prime49537 d49537 u49537 prime47 (by decide) (by decide)
    have u47 := simple h pair prime47 (by decide) d47 (by decide) (by decide)
    have eq := exceptional h prime47 d47 (by decide) u47
    exact (by decide : 47%9≠5) (eq.symm ▸ h.qclass)
  have d150292432920577 := root h phase prime150292432920577 (by decide) cert8_150292432920577
  have u150292432920577 := simple h pair prime150292432920577 (by decide) d150292432920577 (by decide) (Ne.symm off150292432920577)
  have d5717 := successor h.perfect prime150292432920577 d150292432920577 u150292432920577 prime5717 (by decide) (by decide)
  have u5717 := simple h pair prime5717 (by decide) d5717 (by decide) (Ne.symm off5717)
  have eq := exceptional h prime5717 d5717 (by decide) u5717
  exact (by decide : 5717%9≠5) (eq.symm ▸ h.qclass)

theorem phase11 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=11) : False := by
  by_cases off52556480513 : z=52556480513
  · subst z
    have d55582108833239041 := root h phase prime55582108833239041 (by decide) cert11_55582108833239041
    have u55582108833239041 := simple h pair prime55582108833239041 (by decide) d55582108833239041 (by decide) (by decide)
    have d506498285309 := successor h.perfect prime55582108833239041 d55582108833239041 u55582108833239041 prime506498285309 (by decide) (by decide)
    have u506498285309 := simple h pair prime506498285309 (by decide) d506498285309 (by decide) (by decide)
    have d13121 := successor h.perfect prime506498285309 d506498285309 u506498285309 prime13121 (by decide) (by decide)
    have u13121 := simple h pair prime13121 (by decide) d13121 (by decide) (by decide)
    have eq := exceptional h prime13121 d13121 (by decide) u13121
    exact (by decide : 13121%9≠5) (eq.symm ▸ h.qclass)
  have d52556480513 := root h phase prime52556480513 (by decide) cert11_52556480513
  have u52556480513 := simple h pair prime52556480513 (by decide) d52556480513 (by decide) (Ne.symm off52556480513)
  have eq := exceptional h prime52556480513 d52556480513 (by decide) u52556480513
  exact (by decide : 52556480513%9≠5) (eq.symm ▸ h.qclass)

theorem phase12 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=12) : z∈({4169729}:Finset ℕ) := by
  by_contra outside
  have d4169729 := root h phase prime4169729 (by decide) cert12_4169729
  have u4169729 := simple h pair prime4169729 (by decide) d4169729 (by decide) (fun t => outside (t ▸ (by decide : 4169729∈({4169729}:Finset ℕ))))
  have eq := exceptional h prime4169729 d4169729 (by decide) u4169729
  exact (by decide : 4169729%9≠5) (eq.symm ▸ h.qclass)

theorem phase17 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=17) : z∈({330301441}:Finset ℕ) := by
  by_cases off251 : z=251
  · subst z
    exfalso
    have d330301441 := root h phase prime330301441 (by decide) cert17_330301441
    have u330301441 := simple h pair prime330301441 (by decide) d330301441 (by decide) (by decide)
    have d17783 := successor h.perfect prime330301441 d330301441 u330301441 prime17783 (by decide) (by decide)
    have u17783 := simple h pair prime17783 (by decide) d17783 (by decide) (by decide)
    have eq := exceptional h prime17783 d17783 (by decide) u17783
    exact (by decide : 17783%9≠5) (eq.symm ▸ h.qclass)
  by_cases off330301441 : z=330301441
  · subst z
    decide
  exfalso
  have d330301441 := root h phase prime330301441 (by decide) cert17_330301441
  have u330301441 := simple h pair prime330301441 (by decide) d330301441 (by decide) (Ne.symm off330301441)
  have d251 := successor h.perfect prime330301441 d330301441 u330301441 prime251 (by decide) (by decide)
  have u251 := simple h pair prime251 (by decide) d251 (by decide) (Ne.symm off251)
  have eq := exceptional h prime251 d251 (by decide) u251
  exact (by decide : 251%9≠5) (eq.symm ▸ h.qclass)

theorem phase24 {n q z : ℕ} {S : Finset ℕ} (h : Data n S q) (pair : S={17,z})
    (phase : padicValNat 2 (n.factorization 17)=24) : z∈({167772161}:Finset ℕ) := by
  by_contra outside
  have d167772161 := root h phase prime167772161 (by decide) cert24_167772161
  have u167772161 := simple h pair prime167772161 (by decide) d167772161 (by decide) (fun t => outside (t ▸ (by decide : 167772161∈({167772161}:Finset ℕ))))
  have eq := exceptional h prime167772161 d167772161 (by decide) u167772161
  exact (by decide : 167772161%9≠5) (eq.symm ▸ h.qclass)

/-- The second member of the repeated odd support is constrained by the 2-adic
order of the exponent of 17. -/
theorem rank_two {n q : ℕ} {S : Finset ℕ} (h : Data n S q) (card : S.card=2) :
    let s := padicValNat 2 (n.factorization 17)
    ∃z : ℕ, z.Prime ∧ z≠17 ∧ S={17,z} ∧
      s∉({3,4,5,6,7,8,11,13}:Finset ℕ) ∧
      (s=1 → z=29 ∧ q=5) ∧
      (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) ∧
      (s=12 → z=4169729) ∧ (s=17 → z=330301441) ∧ (s=24 → z=167772161) := by
  dsimp only
  have pair : ∃z : ℕ, z≠17 ∧ S={17,z} := by
    obtain ⟨u,v,ne,e⟩ := card_eq_two.mp card
    have m := h.seventeen
    rw [e] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨v,ne.symm,e⟩
    · exact ⟨u,ne,e.trans (pair_comm _ _)⟩
  obtain ⟨z,ne,pair⟩ := pair
  have mz : z∈S := pair ▸ (mem_insert_of_mem (mem_singleton_self z))
  refine ⟨z,((h.kernel z).mp mz).1,ne,pair,?_,?_,phase2 h pair,?_,?_,?_⟩
  · intro banned
    simp only [mem_insert,mem_singleton] at banned
    rcases banned with v|v|v|v|v|v|v|v
    · exact phase3 h pair v
    · exact phase4 h pair v
    · exact phase5 h pair v
    · exact phase6 h pair v
    · exact phase7 h pair v
    · exact phase8 h pair v
    · exact phase11 h pair v
    · exact phase13 h pair v
  · intro v
    have z29 := mem_singleton.mp (phase1 h pair v)
    have d := root h v prime5 (by decide) cert1_5
    have e := simple h pair prime5 (by decide) d (by decide) (by omega)
    exact ⟨z29,(exceptional h prime5 d (by decide) e).symm⟩
  · exact fun v => mem_singleton.mp (phase12 h pair v)
  · exact fun v => mem_singleton.mp (phase17 h pair v)
  · exact fun v => mem_singleton.mp (phase24 h pair v)

/-- Specialization to the repeated-prime and exceptional-prime assumptions
of the registered 4 modulo 8 branch. -/
theorem physical_rank_two {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (card : S.card=2) (mem : 17∈S)
    {q : ℕ} (qclass : q%9=5)
    (uniq : ∀x∈n.primeFactors,x%3=2 → n.factorization x%2=1 → x=q) :
    let s := padicValNat 2 (n.factorization 17)
    ∃z : ℕ, z.Prime ∧ z≠17 ∧ S={17,z} ∧
      s∉({3,4,5,6,7,8,11,13}:Finset ℕ) ∧
      (s=1 → z=29 ∧ q=5) ∧
      (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) ∧
      (s=12 → z=4169729) ∧ (s=17 → z=330301441) ∧ (s=24 → z=167772161) :=
  rank_two ⟨h,hs,mem,qclass,uniq⟩ card


end OMA.SeventeenSource
#print axioms OMA.SeventeenSource.physical_rank_two
