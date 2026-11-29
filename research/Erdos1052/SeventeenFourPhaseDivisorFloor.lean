import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

/-! Dyadic exponent bounds in phases 2, 12, 17 and 24 of the registered repeated-prime-17 branch. The final theorem original_h3 uses the literal parent hypotheses. The modular Lucas verifier follows project PR 42675. The earlier 17/29 research supplied factor witnesses. -/

/- A dyadic exponent of four gives too little unitary abundance for two repeated odd primes including 17. -/
namespace OMA.SeventeenPhaseFloor
open Finset

theorem no_four {n z q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀r,r∈({17,z}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (z17 : z≠17) (e3 : n.factorization 3=1) (parity : n.primeFactors.card%2=1)
    (qm : q∈n.primeFactors) (q9 : q%9=5) (qe : n.factorization q=1) :
    padicValNat 2 n≠4 := by
  intro four
  have e2 : n.factorization 2=4 := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n).trans four
  have mem {r:ℕ} (pos : 0<n.factorization r) : r∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  obtain ⟨p17,_,s17⟩ := (kernel 17).mp (by simp)
  obtain ⟨pz,z2,sz⟩ := (kernel z).mp (by simp)
  have b := (p17.pow_dvd_iff_le_factorization perfect.2.ne').mp s17
  have d := (pz.pow_dvd_iff_le_factorization perfect.2.ne').mp sz
  have z3 : z≠3 := by intro eq;subst z;omega
  have qz : q≠z := by intro eq;subst q;omega
  have q17 : q≠17 := by omega
  have q5 : 5≤q := by omega
  have q2 : q≠2 := by omega
  have q3 : q≠3 := by omega
  have z5 : 5≤z := by
    have two := pz.two_le
    by_contra! low
    have eq : z=4 := by omega
    subst z
    exact (by decide : ¬ Nat.Prime 4) pz
  let F : Finset ℕ := {2,3,17,z,q}
  have sub : F⊆n.primeFactors := by
    intro r m
    change r∈({2,3,17,z,q}:Finset ℕ) at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact mem (by omega)
    · exact mem (by omega)
    · exact mem (by omega)
    · exact mem (by omega)
    · exact qm
  have count : F.card=5 := by
    simp [F,Ne.symm z2,Ne.symm z3,Ne.symm z17,Ne.symm q2,Ne.symm q3,Ne.symm q17,Ne.symm qz]
  have ceiling := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le perfect
  have support := eq_of_subset_of_card_le sub (by omega : n.primeFactors.card≤F.card)
  have lhs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul perfect
  have rhs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self perfect.2.ne'
  rw [←support] at lhs rhs
  simp [F,Ne.symm z2,Ne.symm z3,Ne.symm z17,Ne.symm q2,Ne.symm q3,Ne.symm q17,Ne.symm qz,e2,e3,qe] at lhs rhs
  let x := 17^n.factorization 17
  let y := z^n.factorization z
  have xlo : 17≤x := by
    exact (show 17≤(17:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ylo : 25≤y := calc
    25 ≤ z^2 := by nlinarith only [Nat.mul_le_mul z5 z5]
    _ ≤ y := Nat.pow_le_pow_right (by omega) d
  have eq : 17*4*(1+x)*(1+y)*(1+q)=2*16*3*x*y*q := by
    dsimp only [x,y]
    have combined := lhs.trans (congrArg (2*·) rhs.symm)
    simpa only [Nat.mul_assoc] using combined
  have ax : 17*(1+x)≤18*x := by omega
  have ay : 25*(1+y)≤26*y := by omega
  have aq : 5*(1+q)≤6*q := by omega
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul ax ay) aq
  have pos : 0<x*y*q := by positivity
  nlinarith only [eq,scaled,pos]

end OMA.SeventeenPhaseFloor

/- Finite partner tests shared by the four specified phases. -/
namespace OMA.SeventeenPhaseFloor
open Finset

def givenDivisors : List ℕ := [9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]
def partnerLists : List (ℕ×List ℕ) := [(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]
def knownPrimes : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,41,59,61,67,71,79,83,97,103,109,113,139,157,163,179,181,197,223,227,233,271,277,293}
def partners : Finset ℕ := {5,19,79,157,41761,4169729,330301441,167772161}
def phases : Finset ℕ := {2,12,17,24}

theorem phase_partner {s z : ℕ} (phase : s∈phases)
    (two : s=2 → z∈({5,19,79,157,41761}:Finset ℕ))
    (twelve : s=12 → z=4169729) (sv : s=17 → z=330301441)
    (last : s=24 → z=167772161) : z∈partners := by
  simp only [phases,mem_insert,mem_singleton] at phase
  rcases phase with rfl|rfl|rfl|rfl
  · exact (by decide +kernel : ({5,19,79,157,41761}:Finset ℕ)⊆partners) (two rfl)
  · rw [twelve rfl];decide
  · rw [sv rfl];decide
  · rw [last rfl];decide

theorem given_sieve {a z : ℕ} (zm : z∈partners)
    (excluded : ∀d∈givenDivisors,¬d∣a) (conditional : ∀u∈partnerLists,u.1∣a → z∈u.2) :
    ∀d∈knownPrimes,¬d∣a := by
  have cases : ∀d∈knownPrimes,d∈givenDivisors ∨
      ∃u∈partnerLists,u.1=d ∧ ∀w∈partners,w∉u.2 := by decide +kernel
  intro d dm hit
  rcases cases d dm with prior|⟨u,um,ud,dis⟩
  · exact excluded d prior hit
  · exact dis z zm (conditional u um (ud ▸ hit))

theorem index_floor {a B : ℕ} {E : Finset ℕ} (residue : a%8=4)
    (nontrivial : a≠4) (cuts : ∀d∈E,¬d∣a)
    (classify : ∀ i : Fin B, i.val.Prime → i.val=2 ∨ i.val∈E) :
    4*B≤a ∧ ∀r : ℕ,r.Prime → r∣a/4 → B≤r := by
  have form : a=4*(a/4) := by omega
  have odd : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have floor (r : ℕ) (rp : r.Prime) (div : r∣a/4) : B≤r := by
    by_contra! low
    rcases classify ⟨r,low⟩ rp with eq|mem
    · change r=2 at eq
      subst r
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
    · exact cuts r mem (form ▸ div.mul_left 4)
  refine ⟨?_,floor⟩
  obtain ⟨r,pr,dv⟩ := Nat.exists_prime_and_dvd (by omega : a/4≠1)
  have above := floor r pr dv
  have cap := Nat.le_of_dvd (by omega : 0<a/4) dv
  omega

end OMA.SeventeenPhaseFloor

/- Kernel-checked arithmetic certificates for the explicit successor paths. -/
namespace OMA.SeventeenPhaseFloor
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
end OMA.SeventeenPhaseFloor

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr2 : Nat.Prime 2 := by norm_num

theorem pr3 : Nat.Prime 3 := by norm_num

theorem pr5 : Nat.Prime 5 := by norm_num

theorem pr7 : Nat.Prime 7 := by norm_num

theorem pr11 : Nat.Prime 11 := by norm_num

theorem pr13 : Nat.Prime 13 := by norm_num

theorem pr17 : Nat.Prime 17 := by norm_num

theorem pr19 : Nat.Prime 19 := by norm_num

theorem pr23 : Nat.Prime 23 := by norm_num

theorem pr29 : Nat.Prime 29 := by norm_num

theorem pr31 : Nat.Prime 31 := by norm_num

theorem pr37 : Nat.Prime 37 := by norm_num

theorem pr41 : Nat.Prime 41 := by norm_num

theorem pr43 : Nat.Prime 43 := by norm_num

theorem pr47 : Nat.Prime 47 := by norm_num

theorem pr53 : Nat.Prime 53 := by norm_num

theorem pr59 : Nat.Prime 59 := by norm_num

theorem pr61 : Nat.Prime 61 := by norm_num

theorem pr67 : Nat.Prime 67 := by norm_num

theorem pr71 : Nat.Prime 71 := by norm_num

theorem pr73 : Nat.Prime 73 := by norm_num

theorem pr79 : Nat.Prime 79 := by norm_num

theorem pr83 : Nat.Prime 83 := by norm_num

theorem pr89 : Nat.Prime 89 := by norm_num

theorem pr97 : Nat.Prime 97 := by norm_num

theorem pr101 : Nat.Prime 101 := by norm_num

theorem pr103 : Nat.Prime 103 := by norm_num

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr107 : Nat.Prime 107 := by norm_num

theorem pr109 : Nat.Prime 109 := by norm_num

theorem pr113 : Nat.Prime 113 := by norm_num

theorem pr127 : Nat.Prime 127 := by norm_num

theorem pr131 : Nat.Prime 131 := by norm_num

theorem pr137 : Nat.Prime 137 := by norm_num

theorem pr139 : Nat.Prime 139 := by norm_num

theorem pr149 : Nat.Prime 149 := by norm_num

theorem pr151 : Nat.Prime 151 := by norm_num

theorem pr157 : Nat.Prime 157 := by norm_num

theorem pr163 : Nat.Prime 163 := by norm_num

theorem pr167 : Nat.Prime 167 := by norm_num

theorem pr173 : Nat.Prime 173 := by norm_num

theorem pr179 : Nat.Prime 179 := by norm_num

theorem pr181 : Nat.Prime 181 := by norm_num

theorem pr191 : Nat.Prime 191 := by norm_num

theorem pr193 : Nat.Prime 193 := by norm_num

theorem pr197 : Nat.Prime 197 := by norm_num

theorem pr199 : Nat.Prime 199 := by norm_num

theorem pr211 : Nat.Prime 211 := by norm_num

theorem pr223 : Nat.Prime 223 := by norm_num

theorem pr227 : Nat.Prime 227 := by norm_num

theorem pr229 : Nat.Prime 229 := by norm_num

theorem pr233 : Nat.Prime 233 := by norm_num

theorem pr239 : Nat.Prime 239 := by norm_num

theorem pr241 : Nat.Prime 241 := by norm_num

theorem pr251 : Nat.Prime 251 := by norm_num

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr257 : Nat.Prime 257 := by norm_num

theorem pr263 : Nat.Prime 263 := by norm_num

theorem pr269 : Nat.Prime 269 := by norm_num

theorem pr271 : Nat.Prime 271 := by norm_num

theorem pr277 : Nat.Prime 277 := by norm_num

theorem pr281 : Nat.Prime 281 := by norm_num

theorem pr283 : Nat.Prime 283 := by norm_num

theorem pr293 : Nat.Prime 293 := by norm_num

theorem pr307 : Nat.Prime 307 := by norm_num

theorem pr311 : Nat.Prime 311 := by norm_num

theorem pr317 : Nat.Prime 317 := by norm_num

theorem pr331 : Nat.Prime 331 := by norm_num

theorem pr337 : Nat.Prime 337 := by norm_num

theorem pr347 : Nat.Prime 347 := by norm_num

theorem pr349 : Nat.Prime 349 := by norm_num

theorem pr353 : Nat.Prime 353 := by norm_num

theorem pr359 : Nat.Prime 359 := by norm_num

theorem pr383 : Nat.Prime 383 := by norm_num

theorem pr389 : Nat.Prime 389 := by norm_num

theorem pr397 : Nat.Prime 397 := by norm_num

theorem pr401 : Nat.Prime 401 := by norm_num

theorem pr409 : Nat.Prime 409 := by norm_num

theorem pr419 : Nat.Prime 419 := by norm_num

theorem pr421 : Nat.Prime 421 := by norm_num

theorem pr431 : Nat.Prime 431 := by norm_num

theorem pr433 : Nat.Prime 433 := by norm_num

theorem pr443 : Nat.Prime 443 := by norm_num

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr457 : Nat.Prime 457 := by norm_num

theorem pr463 : Nat.Prime 463 := by norm_num

theorem pr491 : Nat.Prime 491 := by norm_num

theorem pr499 : Nat.Prime 499 := by norm_num

theorem pr503 : Nat.Prime 503 := by norm_num

theorem pr521 : Nat.Prime 521 := by norm_num

theorem pr557 : Nat.Prime 557 := by norm_num

theorem pr569 : Nat.Prime 569 := by norm_num

theorem pr571 : Nat.Prime 571 := by norm_num

theorem pr577 : Nat.Prime 577 := by norm_num

theorem pr593 : Nat.Prime 593 := by norm_num

theorem pr601 : Nat.Prime 601 := by norm_num

theorem pr613 : Nat.Prime 613 := by norm_num

theorem pr631 : Nat.Prime 631 := by norm_num

theorem pr641 : Nat.Prime 641 := by norm_num

theorem pr647 : Nat.Prime 647 := by norm_num

theorem pr661 : Nat.Prime 661 := by norm_num

theorem pr673 : Nat.Prime 673 := by norm_num

theorem pr683 : Nat.Prime 683 := by norm_num

theorem pr727 : Nat.Prime 727 := by norm_num

theorem pr787 : Nat.Prime 787 := by norm_num

theorem pr809 : Nat.Prime 809 := by norm_num

theorem pr821 : Nat.Prime 821 := by norm_num

theorem pr839 : Nat.Prime 839 := by norm_num

theorem pr853 : Nat.Prime 853 := by norm_num

theorem pr863 : Nat.Prime 863 := by norm_num

theorem pr887 : Nat.Prime 887 := by norm_num

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr907 : Nat.Prime 907 := by norm_num

theorem pr919 : Nat.Prime 919 := by norm_num

theorem pr947 : Nat.Prime 947 := by norm_num

theorem pr953 : Nat.Prime 953 := by norm_num

theorem pr977 : Nat.Prime 977 := by norm_num

theorem pr1009 : Nat.Prime 1009 := by norm_num

theorem pr1019 : Nat.Prime 1019 := by norm_num

theorem pr1039 : Nat.Prime 1039 := by norm_num

theorem pr1069 : Nat.Prime 1069 := by norm_num

theorem pr1091 : Nat.Prime 1091 := by norm_num

theorem pr1093 : Nat.Prime 1093 := by norm_num

theorem pr1109 : Nat.Prime 1109 := by norm_num

theorem pr1217 : Nat.Prime 1217 := by norm_num

theorem pr1259 : Nat.Prime 1259 := by norm_num

theorem pr1283 : Nat.Prime 1283 := by norm_num

theorem pr1303 : Nat.Prime 1303 := by norm_num

theorem pr1381 : Nat.Prime 1381 := by norm_num

theorem pr1429 : Nat.Prime 1429 := by norm_num

theorem pr1451 : Nat.Prime 1451 := by norm_num

theorem pr1453 : Nat.Prime 1453 := by norm_num

theorem pr1483 : Nat.Prime 1483 := by norm_num

theorem pr1489 : Nat.Prime 1489 := by norm_num

theorem pr1493 : Nat.Prime 1493 := by norm_num

theorem pr1511 : Nat.Prime 1511 := by norm_num

theorem pr1543 : Nat.Prime 1543 := by norm_num

theorem pr1777 : Nat.Prime 1777 := by norm_num

theorem pr1801 : Nat.Prime 1801 := by norm_num

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr1861 : Nat.Prime 1861 := by norm_num

theorem pr1913 : Nat.Prime 1913 := by norm_num

theorem pr2053 : Nat.Prime 2053 := by norm_num

theorem pr2113 : Nat.Prime 2113 := by norm_num

theorem pr2143 : Nat.Prime 2143 := by norm_num

theorem pr2267 : Nat.Prime 2267 := by norm_num

theorem pr2269 : Nat.Prime 2269 := by norm_num

theorem pr2339 : Nat.Prime 2339 := by norm_num

theorem pr2347 : Nat.Prime 2347 := by norm_num

theorem pr2357 : Nat.Prime 2357 := by norm_num

theorem pr2399 : Nat.Prime 2399 := by norm_num

theorem pr2417 : Nat.Prime 2417 := by norm_num

theorem pr2503 : Nat.Prime 2503 := by norm_num

theorem pr2549 : Nat.Prime 2549 := by norm_num

theorem pr2621 : Nat.Prime 2621 := by norm_num

theorem pr2687 : Nat.Prime 2687 := by norm_num

theorem pr2699 : Nat.Prime 2699 := by norm_num

theorem pr2713 : Nat.Prime 2713 := by norm_num

theorem pr2731 : Nat.Prime 2731 := by norm_num

theorem pr2789 : Nat.Prime 2789 := by norm_num

theorem pr2819 : Nat.Prime 2819 := by norm_num

theorem pr2857 : Nat.Prime 2857 := by norm_num

theorem pr2897 : Nat.Prime 2897 := by norm_num

theorem pr3061 : Nat.Prime 3061 := by
  apply SeventeenPratt.certify 3061 6 12 [2,2,3,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,5,17]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
  · decide +kernel

theorem pr3221 : Nat.Prime 3221 := by
  apply SeventeenPratt.certify 3221 10 12 [2,2,5,7,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,7,23]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=23 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr23
  · decide +kernel

theorem pr3229 : Nat.Prime 3229 := by
  apply SeventeenPratt.certify 3229 6 12 [2,2,3,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,269]:List ℕ),p=2 ∨ p=3 ∨ p=269 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr269
  · decide +kernel

theorem pr3511 : Nat.Prime 3511 := by
  apply SeventeenPratt.certify 3511 7 12 [2,3,3,3,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,5,13]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr13
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr3547 : Nat.Prime 3547 := by
  apply SeventeenPratt.certify 3547 2 12 [2,3,3,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,197]:List ℕ),p=2 ∨ p=3 ∨ p=197 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr197
  · decide +kernel

theorem pr3583 : Nat.Prime 3583 := by
  apply SeventeenPratt.certify 3583 3 12 [2,3,3,199] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,199]:List ℕ),p=2 ∨ p=3 ∨ p=199 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr199
  · decide +kernel

theorem pr3739 : Nat.Prime 3739 := by
  apply SeventeenPratt.certify 3739 7 12 [2,3,7,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,7,89]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=89 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr89
  · decide +kernel

theorem pr3761 : Nat.Prime 3761 := by
  apply SeventeenPratt.certify 3761 3 12 [2,2,2,2,5,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,5,47]:List ℕ),p=2 ∨ p=5 ∨ p=47 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr47
  · decide +kernel

theorem pr3769 : Nat.Prime 3769 := by
  apply SeventeenPratt.certify 3769 7 12 [2,2,2,3,157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,157]:List ℕ),p=2 ∨ p=3 ∨ p=157 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr157
  · decide +kernel

theorem pr3881 : Nat.Prime 3881 := by
  apply SeventeenPratt.certify 3881 13 12 [2,2,2,5,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,5,97]:List ℕ),p=2 ∨ p=5 ∨ p=97 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr97
  · decide +kernel

theorem pr3967 : Nat.Prime 3967 := by
  apply SeventeenPratt.certify 3967 6 12 [2,3,661] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,661]:List ℕ),p=2 ∨ p=3 ∨ p=661 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr661
  · decide +kernel

theorem pr4001 : Nat.Prime 4001 := by
  apply SeventeenPratt.certify 4001 3 12 [2,2,2,2,2,5,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,5,5,5]:List ℕ),p=2 ∨ p=5 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr5
  · decide +kernel

theorem pr4051 : Nat.Prime 4051 := by
  apply SeventeenPratt.certify 4051 10 12 [2,3,3,3,3,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,5,5]:List ℕ),p=2 ∨ p=3 ∨ p=5 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
  · decide +kernel

theorem pr4057 : Nat.Prime 4057 := by
  apply SeventeenPratt.certify 4057 5 12 [2,2,2,3,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,13,13]:List ℕ),p=2 ∨ p=3 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
  · decide +kernel

theorem pr4091 : Nat.Prime 4091 := by
  apply SeventeenPratt.certify 4091 2 12 [2,5,409] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,409]:List ℕ),p=2 ∨ p=5 ∨ p=409 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr409
  · decide +kernel

theorem pr4129 : Nat.Prime 4129 := by
  apply SeventeenPratt.certify 4129 13 13 [2,2,2,2,2,3,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,43]:List ℕ),p=2 ∨ p=3 ∨ p=43 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr43
  · decide +kernel

theorem pr4157 : Nat.Prime 4157 := by
  apply SeventeenPratt.certify 4157 2 13 [2,2,1039] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,1039]:List ℕ),p=2 ∨ p=1039 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr1039
  · decide +kernel

theorem pr4211 : Nat.Prime 4211 := by
  apply SeventeenPratt.certify 4211 6 13 [2,5,421] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,421]:List ℕ),p=2 ∨ p=5 ∨ p=421 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr421
  · decide +kernel

theorem pr4219 : Nat.Prime 4219 := by
  apply SeventeenPratt.certify 4219 2 13 [2,3,19,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,19,37]:List ℕ),p=2 ∨ p=3 ∨ p=19 ∨ p=37 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr19
    · exact pr37
  · decide +kernel

theorem pr4603 : Nat.Prime 4603 := by
  apply SeventeenPratt.certify 4603 2 13 [2,3,13,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,13,59]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=59 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr59
  · decide +kernel

theorem pr4951 : Nat.Prime 4951 := by
  apply SeventeenPratt.certify 4951 6 13 [2,3,3,5,5,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,5,11]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr11
  · decide +kernel

theorem pr5233 : Nat.Prime 5233 := by
  apply SeventeenPratt.certify 5233 10 13 [2,2,2,2,3,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,109]:List ℕ),p=2 ∨ p=3 ∨ p=109 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr109
  · decide +kernel

theorem pr5399 : Nat.Prime 5399 := by
  apply SeventeenPratt.certify 5399 7 13 [2,2699] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2699]:List ℕ),p=2 ∨ p=2699 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr2699
  · decide +kernel

theorem pr5419 : Nat.Prime 5419 := by
  apply SeventeenPratt.certify 5419 3 13 [2,3,3,7,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,7,43]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=43 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr43
  · decide +kernel

theorem pr5701 : Nat.Prime 5701 := by
  apply SeventeenPratt.certify 5701 2 13 [2,2,3,5,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,5,19]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=19 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr19
  · decide +kernel

theorem pr6529 : Nat.Prime 6529 := by
  apply SeventeenPratt.certify 6529 7 13 [2,2,2,2,2,2,2,3,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,3,17]:List ℕ),p=2 ∨ p=3 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
  · decide +kernel

theorem pr6679 : Nat.Prime 6679 := by
  apply SeventeenPratt.certify 6679 7 13 [2,3,3,7,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,7,53]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=53 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr53
  · decide +kernel

theorem pr6947 : Nat.Prime 6947 := by
  apply SeventeenPratt.certify 6947 2 13 [2,23,151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,23,151]:List ℕ),p=2 ∨ p=23 ∨ p=151 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr23
    · exact pr151
  · decide +kernel

theorem pr6961 : Nat.Prime 6961 := by
  apply SeventeenPratt.certify 6961 13 13 [2,2,2,2,3,5,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,29]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=29 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr29
  · decide +kernel

theorem pr7001 : Nat.Prime 7001 := by
  apply SeventeenPratt.certify 7001 3 13 [2,2,2,5,5,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,5,5,5,7]:List ℕ),p=2 ∨ p=5 ∨ p=7 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
  · decide +kernel

theorem pr7237 : Nat.Prime 7237 := by
  apply SeventeenPratt.certify 7237 2 13 [2,2,3,3,3,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3,67]:List ℕ),p=2 ∨ p=3 ∨ p=67 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr67
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr7393 : Nat.Prime 7393 := by
  apply SeventeenPratt.certify 7393 5 13 [2,2,2,2,2,3,7,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,7,11]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=11 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr11
  · decide +kernel

theorem pr7789 : Nat.Prime 7789 := by
  apply SeventeenPratt.certify 7789 2 13 [2,2,3,11,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,11,59]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=59 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr59
  · decide +kernel

theorem pr8101 : Nat.Prime 8101 := by
  apply SeventeenPratt.certify 8101 6 13 [2,2,3,3,3,3,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3,3,5,5]:List ℕ),p=2 ∨ p=3 ∨ p=5 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
  · decide +kernel

theorem pr8161 : Nat.Prime 8161 := by
  apply SeventeenPratt.certify 8161 7 13 [2,2,2,2,2,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,5,17]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
  · decide +kernel

theorem pr8191 : Nat.Prime 8191 := by
  apply SeventeenPratt.certify 8191 17 13 [2,3,3,5,7,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,7,13]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
  · decide +kernel

theorem pr8263 : Nat.Prime 8263 := by
  apply SeventeenPratt.certify 8263 3 14 [2,3,3,3,3,3,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,3,17]:List ℕ),p=2 ∨ p=3 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
  · decide +kernel

theorem pr8423 : Nat.Prime 8423 := by
  apply SeventeenPratt.certify 8423 5 14 [2,4211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,4211]:List ℕ),p=2 ∨ p=4211 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr4211
  · decide +kernel

theorem pr8663 : Nat.Prime 8663 := by
  apply SeventeenPratt.certify 8663 5 14 [2,61,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,61,71]:List ℕ),p=2 ∨ p=61 ∨ p=71 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr61
    · exact pr71
  · decide +kernel

theorem pr8707 : Nat.Prime 8707 := by
  apply SeventeenPratt.certify 8707 5 14 [2,3,1451] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,1451]:List ℕ),p=2 ∨ p=3 ∨ p=1451 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr1451
  · decide +kernel

theorem pr8719 : Nat.Prime 8719 := by
  apply SeventeenPratt.certify 8719 3 14 [2,3,1453] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,1453]:List ℕ),p=2 ∨ p=3 ∨ p=1453 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr1453
  · decide +kernel

theorem pr9109 : Nat.Prime 9109 := by
  apply SeventeenPratt.certify 9109 10 14 [2,2,3,3,11,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,11,23]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=23 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr23
  · decide +kernel

theorem pr9629 : Nat.Prime 9629 := by
  apply SeventeenPratt.certify 9629 2 14 [2,2,29,83] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,29,83]:List ℕ),p=2 ∨ p=29 ∨ p=83 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr29
    · exact pr83
  · decide +kernel

theorem pr9719 : Nat.Prime 9719 := by
  apply SeventeenPratt.certify 9719 17 14 [2,43,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,43,113]:List ℕ),p=2 ∨ p=43 ∨ p=113 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr43
    · exact pr113
  · decide +kernel

theorem pr9767 : Nat.Prime 9767 := by
  apply SeventeenPratt.certify 9767 5 14 [2,19,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,19,257]:List ℕ),p=2 ∨ p=19 ∨ p=257 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr19
    · exact pr257
  · decide +kernel

theorem pr9803 : Nat.Prime 9803 := by
  apply SeventeenPratt.certify 9803 2 14 [2,13,13,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,13,29]:List ℕ),p=2 ∨ p=13 ∨ p=29 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr29
  · decide +kernel

theorem pr9973 : Nat.Prime 9973 := by
  apply SeventeenPratt.certify 9973 11 14 [2,2,3,3,277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,277]:List ℕ),p=2 ∨ p=3 ∨ p=277 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr277
  · decide +kernel

theorem pr10093 : Nat.Prime 10093 := by
  apply SeventeenPratt.certify 10093 2 14 [2,2,3,29,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,29,29]:List ℕ),p=2 ∨ p=3 ∨ p=29 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr29
  · decide +kernel

theorem pr10223 : Nat.Prime 10223 := by
  apply SeventeenPratt.certify 10223 5 14 [2,19,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,19,269]:List ℕ),p=2 ∨ p=19 ∨ p=269 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr19
    · exact pr269
  · decide +kernel

theorem pr11119 : Nat.Prime 11119 := by
  apply SeventeenPratt.certify 11119 3 14 [2,3,17,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,17,109]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=109 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr109
  · decide +kernel

theorem pr11177 : Nat.Prime 11177 := by
  apply SeventeenPratt.certify 11177 3 14 [2,2,2,11,127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,11,127]:List ℕ),p=2 ∨ p=11 ∨ p=127 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr127
  · decide +kernel

theorem pr11197 : Nat.Prime 11197 := by
  apply SeventeenPratt.certify 11197 2 14 [2,2,3,3,311] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,311]:List ℕ),p=2 ∨ p=3 ∨ p=311 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr311
  · decide +kernel

theorem pr11597 : Nat.Prime 11597 := by
  apply SeventeenPratt.certify 11597 3 14 [2,2,13,223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,13,223]:List ℕ),p=2 ∨ p=13 ∨ p=223 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr223
  · decide +kernel

theorem pr11701 : Nat.Prime 11701 := by
  apply SeventeenPratt.certify 11701 6 14 [2,2,3,3,5,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,5,5,13]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr13
  · decide +kernel

theorem pr12503 : Nat.Prime 12503 := by
  apply SeventeenPratt.certify 12503 5 14 [2,7,19,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,7,19,47]:List ℕ),p=2 ∨ p=7 ∨ p=19 ∨ p=47 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr19
    · exact pr47
  · decide +kernel

theorem pr12829 : Nat.Prime 12829 := by
  apply SeventeenPratt.certify 12829 2 14 [2,2,3,1069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,1069]:List ℕ),p=2 ∨ p=3 ∨ p=1069 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr1069
  · decide +kernel

theorem pr12893 : Nat.Prime 12893 := by
  apply SeventeenPratt.certify 12893 3 14 [2,2,11,293] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,11,293]:List ℕ),p=2 ∨ p=11 ∨ p=293 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr293
  · decide +kernel

theorem pr12917 : Nat.Prime 12917 := by
  apply SeventeenPratt.certify 12917 2 14 [2,2,3229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3229]:List ℕ),p=2 ∨ p=3229 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr3229
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr13669 : Nat.Prime 13669 := by
  apply SeventeenPratt.certify 13669 6 14 [2,2,3,17,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,17,67]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=67 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr67
  · decide +kernel

theorem pr14153 : Nat.Prime 14153 := by
  apply SeventeenPratt.certify 14153 3 14 [2,2,2,29,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,29,61]:List ℕ),p=2 ∨ p=29 ∨ p=61 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr29
    · exact pr61
  · decide +kernel

theorem pr14983 : Nat.Prime 14983 := by
  apply SeventeenPratt.certify 14983 3 14 [2,3,11,227] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,11,227]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=227 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr227
  · decide +kernel

theorem pr15077 : Nat.Prime 15077 := by
  apply SeventeenPratt.certify 15077 2 14 [2,2,3769] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3769]:List ℕ),p=2 ∨ p=3769 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr3769
  · decide +kernel

theorem pr16823 : Nat.Prime 16823 := by
  apply SeventeenPratt.certify 16823 5 15 [2,13,647] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,647]:List ℕ),p=2 ∨ p=13 ∨ p=647 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr647
  · decide +kernel

theorem pr16981 : Nat.Prime 16981 := by
  apply SeventeenPratt.certify 16981 2 15 [2,2,3,5,283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,283]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=283 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr283
  · decide +kernel

theorem pr17183 : Nat.Prime 17183 := by
  apply SeventeenPratt.certify 17183 5 15 [2,11,11,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,11,11,71]:List ℕ),p=2 ∨ p=11 ∨ p=71 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr71
  · decide +kernel

theorem pr17443 : Nat.Prime 17443 := by
  apply SeventeenPratt.certify 17443 2 15 [2,3,3,3,17,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,17,19]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=19 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr19
  · decide +kernel

theorem pr17449 : Nat.Prime 17449 := by
  apply SeventeenPratt.certify 17449 14 15 [2,2,2,3,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,727]:List ℕ),p=2 ∨ p=3 ∨ p=727 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr727
  · decide +kernel

theorem pr21211 : Nat.Prime 21211 := by
  apply SeventeenPratt.certify 21211 2 15 [2,3,5,7,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,7,101]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=101 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr101
  · decide +kernel

theorem pr22133 : Nat.Prime 22133 := by
  apply SeventeenPratt.certify 22133 2 15 [2,2,11,503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,11,503]:List ℕ),p=2 ∨ p=11 ∨ p=503 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr503
  · decide +kernel

theorem pr23633 : Nat.Prime 23633 := by
  apply SeventeenPratt.certify 23633 5 15 [2,2,2,2,7,211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,7,211]:List ℕ),p=2 ∨ p=7 ∨ p=211 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr211
  · decide +kernel

theorem pr23827 : Nat.Prime 23827 := by
  apply SeventeenPratt.certify 23827 2 15 [2,3,11,19,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,11,19,19]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=19 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr19
  · decide +kernel

theorem pr23833 : Nat.Prime 23833 := by
  apply SeventeenPratt.certify 23833 5 15 [2,2,2,3,3,331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,331]:List ℕ),p=2 ∨ p=3 ∨ p=331 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr331
  · decide +kernel

theorem pr24943 : Nat.Prime 24943 := by
  apply SeventeenPratt.certify 24943 5 15 [2,3,4157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,4157]:List ℕ),p=2 ∨ p=3 ∨ p=4157 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr4157
  · decide +kernel

theorem pr25793 : Nat.Prime 25793 := by
  apply SeventeenPratt.certify 25793 3 15 [2,2,2,2,2,2,13,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,13,31]:List ℕ),p=2 ∨ p=13 ∨ p=31 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr31
  · decide +kernel

theorem pr26317 : Nat.Prime 26317 := by
  apply SeventeenPratt.certify 26317 6 15 [2,2,3,3,17,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,17,43]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=43 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr43
  · decide +kernel

theorem pr26717 : Nat.Prime 26717 := by
  apply SeventeenPratt.certify 26717 2 15 [2,2,6679] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,6679]:List ℕ),p=2 ∨ p=6679 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr6679
  · decide +kernel

theorem pr27031 : Nat.Prime 27031 := by
  apply SeventeenPratt.certify 27031 6 15 [2,3,5,17,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,17,53]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=53 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr53
  · decide +kernel

theorem pr28001 : Nat.Prime 28001 := by
  apply SeventeenPratt.certify 28001 3 15 [2,2,2,2,2,5,5,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,5,5,5,7]:List ℕ),p=2 ∨ p=5 ∨ p=7 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
  · decide +kernel

theorem pr28751 : Nat.Prime 28751 := by
  apply SeventeenPratt.certify 28751 14 15 [2,5,5,5,5,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,5,5,23]:List ℕ),p=2 ∨ p=5 ∨ p=23 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr23
  · decide +kernel

theorem pr31643 : Nat.Prime 31643 := by
  apply SeventeenPratt.certify 31643 2 15 [2,13,1217] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,1217]:List ℕ),p=2 ∨ p=13 ∨ p=1217 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr1217
  · decide +kernel

theorem pr33053 : Nat.Prime 33053 := by
  apply SeventeenPratt.certify 33053 2 16 [2,2,8263] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,8263]:List ℕ),p=2 ∨ p=8263 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr8263
  · decide +kernel

theorem pr34367 : Nat.Prime 34367 := by
  apply SeventeenPratt.certify 34367 5 16 [2,17183] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,17183]:List ℕ),p=2 ∨ p=17183 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr17183
  · decide +kernel

theorem pr36767 : Nat.Prime 36767 := by
  apply SeventeenPratt.certify 36767 5 16 [2,31,593] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,31,593]:List ℕ),p=2 ∨ p=31 ∨ p=593 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr31
    · exact pr593
  · decide +kernel

theorem pr38737 : Nat.Prime 38737 := by
  apply SeventeenPratt.certify 38737 5 16 [2,2,2,2,3,3,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,269]:List ℕ),p=2 ∨ p=3 ∨ p=269 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr269
  · decide +kernel

theorem pr40577 : Nat.Prime 40577 := by
  apply SeventeenPratt.certify 40577 3 16 [2,2,2,2,2,2,2,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,317]:List ℕ),p=2 ∨ p=317 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr317
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr42751 : Nat.Prime 42751 := by
  apply SeventeenPratt.certify 42751 6 16 [2,3,3,5,5,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,5,5,19]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=19 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr19
  · decide +kernel

theorem pr43441 : Nat.Prime 43441 := by
  apply SeventeenPratt.certify 43441 11 16 [2,2,2,2,3,5,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,181]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=181 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr181
  · decide +kernel

theorem pr43691 : Nat.Prime 43691 := by
  apply SeventeenPratt.certify 43691 6 16 [2,5,17,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,17,257]:List ℕ),p=2 ∨ p=5 ∨ p=17 ∨ p=257 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr17
    · exact pr257
  · decide +kernel

theorem pr44267 : Nat.Prime 44267 := by
  apply SeventeenPratt.certify 44267 2 16 [2,22133] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,22133]:List ℕ),p=2 ∨ p=22133 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr22133
  · decide +kernel

theorem pr44381 : Nat.Prime 44381 := by
  apply SeventeenPratt.certify 44381 2 16 [2,2,5,7,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,7,317]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=317 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr317
  · decide +kernel

theorem pr46307 : Nat.Prime 46307 := by
  apply SeventeenPratt.certify 46307 2 16 [2,13,13,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,13,137]:List ℕ),p=2 ∨ p=13 ∨ p=137 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr137
  · decide +kernel

theorem pr47777 : Nat.Prime 47777 := by
  apply SeventeenPratt.certify 47777 3 16 [2,2,2,2,2,1493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,1493]:List ℕ),p=2 ∨ p=1493 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr1493
  · decide +kernel

theorem pr48341 : Nat.Prime 48341 := by
  apply SeventeenPratt.certify 48341 3 16 [2,2,5,2417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,2417]:List ℕ),p=2 ∨ p=5 ∨ p=2417 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr2417
  · decide +kernel

theorem pr60889 : Nat.Prime 60889 := by
  apply SeventeenPratt.certify 60889 21 16 [2,2,2,3,43,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,43,59]:List ℕ),p=2 ∨ p=3 ∨ p=43 ∨ p=59 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr43
    · exact pr59
  · decide +kernel

theorem pr61681 : Nat.Prime 61681 := by
  apply SeventeenPratt.certify 61681 29 16 [2,2,2,2,3,5,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,257]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=257 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr257
  · decide +kernel

theorem pr63533 : Nat.Prime 63533 := by
  apply SeventeenPratt.certify 63533 3 16 [2,2,7,2269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,7,2269]:List ℕ),p=2 ∨ p=7 ∨ p=2269 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr2269
  · decide +kernel

theorem pr65537 : Nat.Prime 65537 := by
  apply SeventeenPratt.certify 65537 3 17 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]:List ℕ),p=2 := by decide +kernel
    rcases cases p m with rfl
    · exact pr2
  · decide +kernel

theorem pr71347 : Nat.Prime 71347 := by
  apply SeventeenPratt.certify 71347 2 17 [2,3,11,23,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,11,23,47]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=23 ∨ p=47 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr23
    · exact pr47
  · decide +kernel

theorem pr72251 : Nat.Prime 72251 := by
  apply SeventeenPratt.certify 72251 7 17 [2,5,5,5,17,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,5,17,17]:List ℕ),p=2 ∨ p=5 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr17
  · decide +kernel

theorem pr76511 : Nat.Prime 76511 := by
  apply SeventeenPratt.certify 76511 7 17 [2,5,7,1093] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,7,1093]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=1093 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr1093
  · decide +kernel

theorem pr77359 : Nat.Prime 77359 := by
  apply SeventeenPratt.certify 77359 3 17 [2,3,12893] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,12893]:List ℕ),p=2 ∨ p=3 ∨ p=12893 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr12893
  · decide +kernel

theorem pr80513 : Nat.Prime 80513 := by
  apply SeventeenPratt.certify 80513 3 17 [2,2,2,2,2,2,2,17,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,17,37]:List ℕ),p=2 ∨ p=17 ∨ p=37 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr37
  · decide +kernel

theorem pr87931 : Nat.Prime 87931 := by
  apply SeventeenPratt.certify 87931 10 17 [2,3,3,5,977] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,977]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=977 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr977
  · decide +kernel

theorem pr96001 : Nat.Prime 96001 := by
  apply SeventeenPratt.certify 96001 7 17 [2,2,2,2,2,2,2,2,3,5,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,3,5,5,5]:List ℕ),p=2 ∨ p=3 ∨ p=5 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
  · decide +kernel

theorem pr96497 : Nat.Prime 96497 := by
  apply SeventeenPratt.certify 96497 3 17 [2,2,2,2,37,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,37,163]:List ℕ),p=2 ∨ p=37 ∨ p=163 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr37
    · exact pr163
  · decide +kernel

theorem pr98213 : Nat.Prime 98213 := by
  apply SeventeenPratt.certify 98213 2 17 [2,2,43,571] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,43,571]:List ℕ),p=2 ∨ p=43 ∨ p=571 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr43
    · exact pr571
  · decide +kernel

theorem pr100799 : Nat.Prime 100799 := by
  apply SeventeenPratt.certify 100799 17 17 [2,101,499] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,101,499]:List ℕ),p=2 ∨ p=101 ∨ p=499 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr101
    · exact pr499
  · decide +kernel

theorem pr101653 : Nat.Prime 101653 := by
  apply SeventeenPratt.certify 101653 5 17 [2,2,3,43,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,43,197]:List ℕ),p=2 ∨ p=3 ∨ p=43 ∨ p=197 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr43
    · exact pr197
  · decide +kernel

theorem pr107773 : Nat.Prime 107773 := by
  apply SeventeenPratt.certify 107773 2 17 [2,2,3,7,1283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,7,1283]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=1283 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr1283
  · decide +kernel

theorem pr115903 : Nat.Prime 115903 := by
  apply SeventeenPratt.certify 115903 3 17 [2,3,3,47,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,47,137]:List ℕ),p=2 ∨ p=3 ∨ p=47 ∨ p=137 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr47
    · exact pr137
  · decide +kernel

theorem pr116131 : Nat.Prime 116131 := by
  apply SeventeenPratt.certify 116131 2 17 [2,3,5,7,7,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,7,7,79]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=79 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr79
  · decide +kernel

theorem pr117709 : Nat.Prime 117709 := by
  apply SeventeenPratt.certify 117709 2 17 [2,2,3,17,577] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,17,577]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=577 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr577
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr121283 : Nat.Prime 121283 := by
  apply SeventeenPratt.certify 121283 5 17 [2,7,8663] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,7,8663]:List ℕ),p=2 ∨ p=7 ∨ p=8663 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr8663
  · decide +kernel

theorem pr121369 : Nat.Prime 121369 := by
  apply SeventeenPratt.certify 121369 7 17 [2,2,2,3,13,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,13,389]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=389 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr389
  · decide +kernel

theorem pr123931 : Nat.Prime 123931 := by
  apply SeventeenPratt.certify 123931 3 17 [2,3,3,3,3,3,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,3,3,5,17]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
  · decide +kernel

theorem pr128291 : Nat.Prime 128291 := by
  apply SeventeenPratt.certify 128291 2 17 [2,5,12829] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,12829]:List ℕ),p=2 ∨ p=5 ∨ p=12829 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr12829
  · decide +kernel

theorem pr130267 : Nat.Prime 130267 := by
  apply SeventeenPratt.certify 130267 5 17 [2,3,3,7237] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,7237]:List ℕ),p=2 ∨ p=3 ∨ p=7237 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7237
  · decide +kernel

theorem pr131071 : Nat.Prime 131071 := by
  apply SeventeenPratt.certify 131071 3 17 [2,3,5,17,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,17,257]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=257 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr257
  · decide +kernel

theorem pr137737 : Nat.Prime 137737 := by
  apply SeventeenPratt.certify 137737 5 18 [2,2,2,3,3,1913] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,1913]:List ℕ),p=2 ∨ p=3 ∨ p=1913 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr1913
  · decide +kernel

theorem pr150769 : Nat.Prime 150769 := by
  apply SeventeenPratt.certify 150769 13 18 [2,2,2,2,3,3,3,349] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,3,349]:List ℕ),p=2 ∨ p=3 ∨ p=349 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr349
  · decide +kernel

theorem pr155569 : Nat.Prime 155569 := by
  apply SeventeenPratt.certify 155569 13 18 [2,2,2,2,3,7,463] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,7,463]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=463 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr463
  · decide +kernel

theorem pr170353 : Nat.Prime 170353 := by
  apply SeventeenPratt.certify 170353 5 18 [2,2,2,2,3,3,7,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,7,13,13]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr13
  · decide +kernel

theorem pr176417 : Nat.Prime 176417 := by
  apply SeventeenPratt.certify 176417 3 18 [2,2,2,2,2,37,149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,37,149]:List ℕ),p=2 ∨ p=37 ∨ p=149 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr37
    · exact pr149
  · decide +kernel

theorem pr180361 : Nat.Prime 180361 := by
  apply SeventeenPratt.certify 180361 21 18 [2,2,2,3,3,3,5,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,3,5,167]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=167 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr167
  · decide +kernel

theorem pr184711 : Nat.Prime 184711 := by
  apply SeventeenPratt.certify 184711 3 18 [2,3,5,47,131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,47,131]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=47 ∨ p=131 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr47
    · exact pr131
  · decide +kernel

theorem pr187507 : Nat.Prime 187507 := by
  apply SeventeenPratt.certify 187507 3 18 [2,3,3,11,947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,11,947]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=947 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr947
  · decide +kernel

theorem pr216173 : Nat.Prime 216173 := by
  apply SeventeenPratt.certify 216173 2 18 [2,2,11,17,17,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,11,17,17,17]:List ℕ),p=2 ∨ p=11 ∨ p=17 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr17
  · decide +kernel

theorem pr229153 : Nat.Prime 229153 := by
  apply SeventeenPratt.certify 229153 15 18 [2,2,2,2,2,3,7,11,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,7,11,31]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=11 ∨ p=31 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr11
    · exact pr31
  · decide +kernel

theorem pr243367 : Nat.Prime 243367 := by
  apply SeventeenPratt.certify 243367 3 18 [2,3,47,863] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,47,863]:List ℕ),p=2 ∨ p=3 ∨ p=47 ∨ p=863 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr47
    · exact pr863
  · decide +kernel

theorem pr266837 : Nat.Prime 266837 := by
  apply SeventeenPratt.certify 266837 2 19 [2,2,19,3511] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,19,3511]:List ℕ),p=2 ∨ p=19 ∨ p=3511 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr19
    · exact pr3511
  · decide +kernel

theorem pr268501 : Nat.Prime 268501 := by
  apply SeventeenPratt.certify 268501 6 19 [2,2,3,5,5,5,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,5,5,179]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=179 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr179
  · decide +kernel

theorem pr340801 : Nat.Prime 340801 := by
  apply SeventeenPratt.certify 340801 11 19 [2,2,2,2,2,2,3,5,5,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,5,5,71]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=71 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr71
  · decide +kernel

theorem pr348937 : Nat.Prime 348937 := by
  apply SeventeenPratt.certify 348937 5 19 [2,2,2,3,7,31,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,7,31,67]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=31 ∨ p=67 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr31
    · exact pr67
  · decide +kernel

theorem pr354689 : Nat.Prime 354689 := by
  apply SeventeenPratt.certify 354689 3 19 [2,2,2,2,2,2,2,17,163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,17,163]:List ℕ),p=2 ∨ p=17 ∨ p=163 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr163
  · decide +kernel

theorem pr406247 : Nat.Prime 406247 := by
  apply SeventeenPratt.certify 406247 5 19 [2,229,887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,229,887]:List ℕ),p=2 ∨ p=229 ∨ p=887 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr229
    · exact pr887
  · decide +kernel

theorem pr419527 : Nat.Prime 419527 := by
  apply SeventeenPratt.certify 419527 5 19 [2,3,3,3,17,457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,17,457]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=457 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr457
  · decide +kernel

theorem pr430139 : Nat.Prime 430139 := by
  apply SeventeenPratt.certify 430139 2 19 [2,431,499] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,431,499]:List ℕ),p=2 ∨ p=431 ∨ p=499 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr431
    · exact pr499
  · decide +kernel

theorem pr433507 : Nat.Prime 433507 := by
  apply SeventeenPratt.certify 433507 2 19 [2,3,72251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,72251]:List ℕ),p=2 ∨ p=3 ∨ p=72251 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr72251
  · decide +kernel

theorem pr470837 : Nat.Prime 470837 := by
  apply SeventeenPratt.certify 470837 2 19 [2,2,117709] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,117709]:List ℕ),p=2 ∨ p=117709 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr117709
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr500177 : Nat.Prime 500177 := by
  apply SeventeenPratt.certify 500177 3 19 [2,2,2,2,43,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,43,727]:List ℕ),p=2 ∨ p=43 ∨ p=727 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr43
    · exact pr727
  · decide +kernel

theorem pr504337 : Nat.Prime 504337 := by
  apply SeventeenPratt.certify 504337 5 19 [2,2,2,2,3,7,19,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,7,19,79]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=19 ∨ p=79 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr19
    · exact pr79
  · decide +kernel

theorem pr591181 : Nat.Prime 591181 := by
  apply SeventeenPratt.certify 591181 2 20 [2,2,3,5,59,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,59,167]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=59 ∨ p=167 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr59
    · exact pr167
  · decide +kernel

theorem pr622277 : Nat.Prime 622277 := by
  apply SeventeenPratt.certify 622277 2 20 [2,2,155569] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,155569]:List ℕ),p=2 ∨ p=155569 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr155569
  · decide +kernel

theorem pr644801 : Nat.Prime 644801 := by
  apply SeventeenPratt.certify 644801 3 20 [2,2,2,2,2,2,5,5,13,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,5,5,13,31]:List ℕ),p=2 ∨ p=5 ∨ p=13 ∨ p=31 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr13
    · exact pr31
  · decide +kernel

theorem pr842887 : Nat.Prime 842887 := by
  apply SeventeenPratt.certify 842887 3 20 [2,3,3,3,3,11,11,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,11,11,43]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=43 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr43
  · decide +kernel

theorem pr953431 : Nat.Prime 953431 := by
  apply SeventeenPratt.certify 953431 3 20 [2,3,5,61,521] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,61,521]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=61 ∨ p=521 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr61
    · exact pr521
  · decide +kernel

theorem pr971851 : Nat.Prime 971851 := by
  apply SeventeenPratt.certify 971851 3 20 [2,3,5,5,11,19,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,5,11,19,31]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=19 ∨ p=31 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr11
    · exact pr19
    · exact pr31
  · decide +kernel

theorem pr994769 : Nat.Prime 994769 := by
  apply SeventeenPratt.certify 994769 3 20 [2,2,2,2,79,787] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,79,787]:List ℕ),p=2 ∨ p=79 ∨ p=787 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr79
    · exact pr787
  · decide +kernel

theorem pr1028149 : Nat.Prime 1028149 := by
  apply SeventeenPratt.certify 1028149 2 20 [2,2,3,11,7789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,11,7789]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=7789 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr7789
  · decide +kernel

theorem pr1074001 : Nat.Prime 1074001 := by
  apply SeventeenPratt.certify 1074001 7 21 [2,2,2,2,3,5,5,5,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,5,5,179]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=179 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr179
  · decide +kernel

theorem pr1177637 : Nat.Prime 1177637 := by
  apply SeventeenPratt.certify 1177637 2 21 [2,2,37,73,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,37,73,109]:List ℕ),p=2 ∨ p=37 ∨ p=73 ∨ p=109 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr37
    · exact pr73
    · exact pr109
  · decide +kernel

theorem pr1205951 : Nat.Prime 1205951 := by
  apply SeventeenPratt.certify 1205951 13 21 [2,5,5,89,271] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,89,271]:List ℕ),p=2 ∨ p=5 ∨ p=89 ∨ p=271 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr89
    · exact pr271
  · decide +kernel

theorem pr1416167 : Nat.Prime 1416167 := by
  apply SeventeenPratt.certify 1416167 5 21 [2,71,9973] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,71,9973]:List ℕ),p=2 ∨ p=71 ∨ p=9973 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr71
    · exact pr9973
  · decide +kernel

theorem pr1460773 : Nat.Prime 1460773 := by
  apply SeventeenPratt.certify 1460773 7 21 [2,2,3,3,40577] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,40577]:List ℕ),p=2 ∨ p=3 ∨ p=40577 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr40577
  · decide +kernel

theorem pr1603673 : Nat.Prime 1603673 := by
  apply SeventeenPratt.certify 1603673 5 21 [2,2,2,7,7,4091] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,7,7,4091]:List ℕ),p=2 ∨ p=7 ∨ p=4091 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr4091
  · decide +kernel

theorem pr1790539 : Nat.Prime 1790539 := by
  apply SeventeenPratt.certify 1790539 7 21 [2,3,107,2789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,107,2789]:List ℕ),p=2 ∨ p=3 ∨ p=107 ∨ p=2789 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr107
    · exact pr2789
  · decide +kernel

theorem pr1864003 : Nat.Prime 1864003 := by
  apply SeventeenPratt.certify 1864003 2 21 [2,3,7,44381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,7,44381]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=44381 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr44381
  · decide +kernel

theorem pr1923169 : Nat.Prime 1923169 := by
  apply SeventeenPratt.certify 1923169 7 21 [2,2,2,2,2,3,13,23,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,13,23,67]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=23 ∨ p=67 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr23
    · exact pr67
  · decide +kernel

theorem pr1934483 : Nat.Prime 1934483 := by
  apply SeventeenPratt.certify 1934483 2 21 [2,11,87931] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,11,87931]:List ℕ),p=2 ∨ p=11 ∨ p=87931 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr87931
  · decide +kernel

theorem pr2020001 : Nat.Prime 2020001 := by
  apply SeventeenPratt.certify 2020001 3 21 [2,2,2,2,2,5,5,5,5,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,5,5,5,5,101]:List ℕ),p=2 ∨ p=5 ∨ p=101 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr101
  · decide +kernel

theorem pr2099863 : Nat.Prime 2099863 := by
  apply SeventeenPratt.certify 2099863 3 22 [2,3,3,43,2713] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,43,2713]:List ℕ),p=2 ∨ p=3 ∨ p=43 ∨ p=2713 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr43
    · exact pr2713
  · decide +kernel

theorem pr2234417 : Nat.Prime 2234417 := by
  apply SeventeenPratt.certify 2234417 3 22 [2,2,2,2,359,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,359,389]:List ℕ),p=2 ∨ p=359 ∨ p=389 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr359
    · exact pr389
  · decide +kernel

theorem pr2582029 : Nat.Prime 2582029 := by
  apply SeventeenPratt.certify 2582029 6 22 [2,2,3,3,17,4219] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,17,4219]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=4219 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr4219
  · decide +kernel

theorem pr2787601 : Nat.Prime 2787601 := by
  apply SeventeenPratt.certify 2787601 7 22 [2,2,2,2,3,5,5,23,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,5,23,101]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=23 ∨ p=101 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr23
    · exact pr101
  · decide +kernel

theorem pr2894911 : Nat.Prime 2894911 := by
  apply SeventeenPratt.certify 2894911 3 22 [2,3,5,96497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,96497]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=96497 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr96497
  · decide +kernel

theorem pr3411721 : Nat.Prime 3411721 := by
  apply SeventeenPratt.certify 3411721 21 22 [2,2,2,3,3,3,3,3,3,3,3,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,3,3,3,3,3,3,5,13]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=13 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr13
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr3775501 : Nat.Prime 3775501 := by
  apply SeventeenPratt.certify 3775501 10 22 [2,2,3,3,5,5,5,839] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,5,5,5,839]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=839 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr839
  · decide +kernel

theorem pr4260133 : Nat.Prime 4260133 := by
  apply SeventeenPratt.certify 4260133 5 23 [2,2,3,3,17,6961] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,17,6961]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=6961 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr6961
  · decide +kernel

theorem pr4988699 : Nat.Prime 4988699 := by
  apply SeventeenPratt.certify 4988699 2 23 [2,11,13,17443] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,11,13,17443]:List ℕ),p=2 ∨ p=11 ∨ p=13 ∨ p=17443 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr13
    · exact pr17443
  · decide +kernel

theorem pr5304641 : Nat.Prime 5304641 := by
  apply SeventeenPratt.certify 5304641 3 23 [2,2,2,2,2,2,5,11,11,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,5,11,11,137]:List ℕ),p=2 ∨ p=5 ∨ p=11 ∨ p=137 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr11
    · exact pr137
  · decide +kernel

theorem pr6035647 : Nat.Prime 6035647 := by
  apply SeventeenPratt.certify 6035647 3 23 [2,3,17,47,1259] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,17,47,1259]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=47 ∨ p=1259 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr47
    · exact pr1259
  · decide +kernel

theorem pr6700417 : Nat.Prime 6700417 := by
  apply SeventeenPratt.certify 6700417 5 23 [2,2,2,2,2,2,2,3,17449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,3,17449]:List ℕ),p=2 ∨ p=3 ∨ p=17449 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17449
  · decide +kernel

theorem pr7403717 : Nat.Prime 7403717 := by
  apply SeventeenPratt.certify 7403717 2 23 [2,2,109,16981] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,109,16981]:List ℕ),p=2 ∨ p=109 ∨ p=16981 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr109
    · exact pr16981
  · decide +kernel

theorem pr8475067 : Nat.Prime 8475067 := by
  apply SeventeenPratt.certify 8475067 2 24 [2,3,3,470837] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,470837]:List ℕ),p=2 ∨ p=3 ∨ p=470837 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr470837
  · decide +kernel

theorem pr8583937 : Nat.Prime 8583937 := by
  apply SeventeenPratt.certify 8583937 7 24 [2,2,2,2,2,2,2,2,3,11177] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,3,11177]:List ℕ),p=2 ∨ p=3 ∨ p=11177 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11177
  · decide +kernel

theorem pr11249177 : Nat.Prime 11249177 := by
  apply SeventeenPratt.certify 11249177 3 24 [2,2,2,59,23833] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,59,23833]:List ℕ),p=2 ∨ p=59 ∨ p=23833 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr59
    · exact pr23833
  · decide +kernel

theorem pr12729539 : Nat.Prime 12729539 := by
  apply SeventeenPratt.certify 12729539 2 24 [2,661,9629] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,661,9629]:List ℕ),p=2 ∨ p=661 ∨ p=9629 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr661
    · exact pr9629
  · decide +kernel

theorem pr12896021 : Nat.Prime 12896021 := by
  apply SeventeenPratt.certify 12896021 2 24 [2,2,5,644801] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,644801]:List ℕ),p=2 ∨ p=5 ∨ p=644801 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr644801
  · decide +kernel

theorem pr14267419 : Nat.Prime 14267419 := by
  apply SeventeenPratt.certify 14267419 2 24 [2,3,11,216173] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,11,216173]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=216173 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr216173
  · decide +kernel

theorem pr14928377 : Nat.Prime 14928377 := by
  apply SeventeenPratt.certify 14928377 3 24 [2,2,2,19,98213] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,19,98213]:List ℕ),p=2 ∨ p=19 ∨ p=98213 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr19
    · exact pr98213
  · decide +kernel

theorem pr17161759 : Nat.Prime 17161759 := by
  apply SeventeenPratt.certify 17161759 3 25 [2,3,3,953431] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,953431]:List ℕ),p=2 ∨ p=3 ∨ p=953431 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr953431
  · decide +kernel

theorem pr17875337 : Nat.Prime 17875337 := by
  apply SeventeenPratt.certify 17875337 3 25 [2,2,2,2234417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2234417]:List ℕ),p=2 ∨ p=2234417 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr2234417
  · decide +kernel

theorem pr19192897 : Nat.Prime 19192897 := by
  apply SeventeenPratt.certify 19192897 15 25 [2,2,2,2,2,2,3,3,3,29,383] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,3,3,29,383]:List ℕ),p=2 ∨ p=3 ∨ p=29 ∨ p=383 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr29
    · exact pr383
  · decide +kernel

theorem pr22253377 : Nat.Prime 22253377 := by
  apply SeventeenPratt.certify 22253377 5 25 [2,2,2,2,2,2,3,115903] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,115903]:List ℕ),p=2 ∨ p=3 ∨ p=115903 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr115903
  · decide +kernel

theorem pr22366891 : Nat.Prime 22366891 := by
  apply SeventeenPratt.certify 22366891 3 25 [2,3,3,5,7,13,2731] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,7,13,2731]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=2731 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr2731
  · decide +kernel

theorem pr22624001 : Nat.Prime 22624001 := by
  apply SeventeenPratt.certify 22624001 3 25 [2,2,2,2,2,2,2,2,5,5,5,7,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,5,5,5,7,101]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=101 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr101
  · decide +kernel

theorem pr22851329 : Nat.Prime 22851329 := by
  apply SeventeenPratt.certify 22851329 3 25 [2,2,2,2,2,2,2,2,23,3881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,23,3881]:List ℕ),p=2 ∨ p=23 ∨ p=3881 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr23
    · exact pr3881
  · decide +kernel

theorem pr24142589 : Nat.Prime 24142589 := by
  apply SeventeenPratt.certify 24142589 2 25 [2,2,6035647] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,6035647]:List ℕ),p=2 ∨ p=6035647 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr6035647
  · decide +kernel

theorem pr25781083 : Nat.Prime 25781083 := by
  apply SeventeenPratt.certify 25781083 5 25 [2,3,37,116131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,37,116131]:List ℕ),p=2 ∨ p=3 ∨ p=37 ∨ p=116131 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr37
    · exact pr116131
  · decide +kernel

theorem pr34156781 : Nat.Prime 34156781 := by
  apply SeventeenPratt.certify 34156781 3 26 [2,2,5,7,29,47,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,7,29,47,179]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=29 ∨ p=47 ∨ p=179 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr29
    · exact pr47
    · exact pr179
  · decide +kernel

theorem pr36558773 : Nat.Prime 36558773 := by
  apply SeventeenPratt.certify 36558773 2 26 [2,2,17,43,12503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,17,43,12503]:List ℕ),p=2 ∨ p=17 ∨ p=43 ∨ p=12503 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr43
    · exact pr12503
  · decide +kernel

theorem pr40932193 : Nat.Prime 40932193 := by
  apply SeventeenPratt.certify 40932193 5 26 [2,2,2,2,2,3,7,17,3583] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,7,17,3583]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=17 ∨ p=3583 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr17
    · exact pr3583
  · decide +kernel

theorem pr46239731 : Nat.Prime 46239731 := by
  apply SeventeenPratt.certify 46239731 6 26 [2,5,19,243367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,19,243367]:List ℕ),p=2 ∨ p=5 ∨ p=19 ∨ p=243367 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr19
    · exact pr243367
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr62770849 : Nat.Prime 62770849 := by
  apply SeventeenPratt.certify 62770849 13 26 [2,2,2,2,2,3,7,29,3221] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,7,29,3221]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=29 ∨ p=3221 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr29
    · exact pr3221
  · decide +kernel

theorem pr70247461 : Nat.Prime 70247461 := by
  apply SeventeenPratt.certify 70247461 2 27 [2,2,3,5,37,31643] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,37,31643]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=37 ∨ p=31643 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr37
    · exact pr31643
  · decide +kernel

theorem pr72778369 : Nat.Prime 72778369 := by
  apply SeventeenPratt.certify 72778369 7 27 [2,2,2,2,2,2,2,3,13,61,239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,3,13,61,239]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=61 ∨ p=239 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr61
    · exact pr239
  · decide +kernel

theorem pr117085139 : Nat.Prime 117085139 := by
  apply SeventeenPratt.certify 117085139 2 27 [2,73,787,1019] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,73,787,1019]:List ℕ),p=2 ∨ p=73 ∨ p=787 ∨ p=1019 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr73
    · exact pr787
    · exact pr1019
  · decide +kernel

theorem pr119782433 : Nat.Prime 119782433 := by
  apply SeventeenPratt.certify 119782433 3 27 [2,2,2,2,2,7,11,173,281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,7,11,173,281]:List ℕ),p=2 ∨ p=7 ∨ p=11 ∨ p=173 ∨ p=281 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr11
    · exact pr173
    · exact pr281
  · decide +kernel

theorem pr164892691 : Nat.Prime 164892691 := by
  apply SeventeenPratt.certify 164892691 10 28 [2,3,3,5,17,107773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,17,107773]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=107773 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr107773
  · decide +kernel

theorem pr180970973 : Nat.Prime 180970973 := by
  apply SeventeenPratt.certify 180970973 2 28 [2,2,7,13,19,137,191] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,7,13,19,137,191]:List ℕ),p=2 ∨ p=7 ∨ p=13 ∨ p=19 ∨ p=137 ∨ p=191 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr13
    · exact pr19
    · exact pr137
    · exact pr191
  · decide +kernel

theorem pr183619517 : Nat.Prime 183619517 := by
  apply SeventeenPratt.certify 183619517 2 28 [2,2,17,61,44267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,17,61,44267]:List ℕ),p=2 ∨ p=17 ∨ p=61 ∨ p=44267 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr61
    · exact pr44267
  · decide +kernel

theorem pr184481113 : Nat.Prime 184481113 := by
  apply SeventeenPratt.certify 184481113 15 28 [2,2,2,3,37,83,2503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,37,83,2503]:List ℕ),p=2 ∨ p=3 ∨ p=37 ∨ p=83 ∨ p=2503 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr37
    · exact pr83
    · exact pr2503
  · decide +kernel

theorem pr202029703 : Nat.Prime 202029703 := by
  apply SeventeenPratt.certify 202029703 3 28 [2,3,7,79,60889] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,7,79,60889]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=79 ∨ p=60889 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr79
    · exact pr60889
  · decide +kernel

theorem pr229668251 : Nat.Prime 229668251 := by
  apply SeventeenPratt.certify 229668251 7 28 [2,5,5,5,7,37,3547] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,5,7,37,3547]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=37 ∨ p=3547 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr37
    · exact pr3547
  · decide +kernel

theorem pr231769777 : Nat.Prime 231769777 := by
  apply SeventeenPratt.certify 231769777 5 28 [2,2,2,2,3,7,37,103,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,7,37,103,181]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=37 ∨ p=103 ∨ p=181 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr37
    · exact pr103
    · exact pr181
  · decide +kernel

theorem pr241425889 : Nat.Prime 241425889 := by
  apply SeventeenPratt.certify 241425889 7 28 [2,2,2,2,2,3,11,37,37,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,11,37,37,167]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=37 ∨ p=167 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr37
    · exact pr167
  · decide +kernel

theorem pr318194713 : Nat.Prime 318194713 := by
  apply SeventeenPratt.certify 318194713 10 29 [2,2,2,3,3,11,17,23633] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,11,17,23633]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=17 ∨ p=23633 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr17
    · exact pr23633
  · decide +kernel

theorem pr348975667 : Nat.Prime 348975667 := by
  apply SeventeenPratt.certify 348975667 14 29 [2,3,3,13,569,2621] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,13,569,2621]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=569 ∨ p=2621 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr569
    · exact pr2621
  · decide +kernel

theorem pr414570151 : Nat.Prime 414570151 := by
  apply SeventeenPratt.certify 414570151 3 29 [2,3,3,3,3,3,5,5,149,229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,3,5,5,149,229]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=149 ∨ p=229 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr149
    · exact pr229
  · decide +kernel

theorem pr423161329 : Nat.Prime 423161329 := by
  apply SeventeenPratt.certify 423161329 11 29 [2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,41,53,4057]:List ℕ),p=2 ∨ p=3 ∨ p=41 ∨ p=53 ∨ p=4057 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr41
    · exact pr53
    · exact pr4057
  · decide +kernel

theorem pr482851777 : Nat.Prime 482851777 := by
  apply SeventeenPratt.certify 482851777 13 29 [2,2,2,2,2,2,3,11,37,37,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,11,37,37,167]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=37 ∨ p=167 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr37
    · exact pr167
  · decide +kernel

theorem pr616318177 : Nat.Prime 616318177 := by
  apply SeventeenPratt.certify 616318177 5 30 [2,2,2,2,2,3,37,167,1039] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,37,167,1039]:List ℕ),p=2 ∨ p=3 ∨ p=37 ∨ p=167 ∨ p=1039 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr37
    · exact pr167
    · exact pr1039
  · decide +kernel

theorem pr643673683 : Nat.Prime 643673683 := by
  apply SeventeenPratt.certify 643673683 7 30 [2,3,3,3,37,37,8707] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,37,37,8707]:List ℕ),p=2 ∨ p=3 ∨ p=37 ∨ p=8707 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr37
    · exact pr8707
  · decide +kernel

theorem pr846322657 : Nat.Prime 846322657 := by
  apply SeventeenPratt.certify 846322657 5 30 [2,2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,41,53,4057]:List ℕ),p=2 ∨ p=3 ∨ p=41 ∨ p=53 ∨ p=4057 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr41
    · exact pr53
    · exact pr4057
  · decide +kernel

theorem pr916978591 : Nat.Prime 916978591 := by
  apply SeventeenPratt.certify 916978591 11 30 [2,3,3,3,5,11,59,5233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,5,11,59,5233]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=59 ∨ p=5233 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr11
    · exact pr59
    · exact pr5233
  · decide +kernel

theorem pr1303841543 : Nat.Prime 1303841543 := by
  apply SeventeenPratt.certify 1303841543 5 31 [2,337,1934483] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,337,1934483]:List ℕ),p=2 ∨ p=337 ∨ p=1934483 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr337
    · exact pr1934483
  · decide +kernel

theorem pr1326700741 : Nat.Prime 1326700741 := by
  apply SeventeenPratt.certify 1326700741 13 31 [2,2,3,5,17,17,76511] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,17,17,76511]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=76511 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr76511
  · decide +kernel

theorem pr1406926747 : Nat.Prime 1406926747 := by
  apply SeventeenPratt.certify 1406926747 2 31 [2,3,3,3,3,3,2894911] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,3,2894911]:List ℕ),p=2 ∨ p=3 ∨ p=2894911 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr2894911
  · decide +kernel

theorem pr1562147729 : Nat.Prime 1562147729 := by
  apply SeventeenPratt.certify 1562147729 3 31 [2,2,2,2,4603,21211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,4603,21211]:List ℕ),p=2 ∨ p=4603 ∨ p=21211 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr4603
    · exact pr21211
  · decide +kernel

theorem pr1658432609 : Nat.Prime 1658432609 := by
  apply SeventeenPratt.certify 1658432609 15 31 [2,2,2,2,2,7,7403717] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,7,7403717]:List ℕ),p=2 ∨ p=7 ∨ p=7403717 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr7403717
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr1692645313 : Nat.Prime 1692645313 := by
  apply SeventeenPratt.certify 1692645313 11 31 [2,2,2,2,2,2,3,41,53,4057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,41,53,4057]:List ℕ),p=2 ∨ p=3 ∨ p=41 ∨ p=53 ∨ p=4057 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr41
    · exact pr53
    · exact pr4057
  · decide +kernel

theorem pr2491255997 : Nat.Prime 2491255997 := by
  apply SeventeenPratt.certify 2491255997 2 32 [2,2,9803,63533] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,9803,63533]:List ℕ),p=2 ∨ p=9803 ∨ p=63533 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr9803
    · exact pr63533
  · decide +kernel

theorem pr2931542417 : Nat.Prime 2931542417 := by
  apply SeventeenPratt.certify 2931542417 3 32 [2,2,2,2,11,1913,8707] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,11,1913,8707]:List ℕ),p=2 ∨ p=11 ∨ p=1913 ∨ p=8707 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr1913
    · exact pr8707
  · decide +kernel

theorem pr3173389601 : Nat.Prime 3173389601 := by
  apply SeventeenPratt.certify 3173389601 6 32 [2,2,2,2,2,5,5,571,6947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,5,5,571,6947]:List ℕ),p=2 ∨ p=5 ∨ p=571 ∨ p=6947 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr571
    · exact pr6947
  · decide +kernel

theorem pr3249797293 : Nat.Prime 3249797293 := by
  apply SeventeenPratt.certify 3249797293 2 32 [2,2,3,3,7,12896021] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,7,12896021]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=12896021 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr12896021
  · decide +kernel

theorem pr3855260977 : Nat.Prime 3855260977 := by
  apply SeventeenPratt.certify 3855260977 5 32 [2,2,2,2,3,7,43,266837] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,7,43,266837]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=43 ∨ p=266837 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr43
    · exact pr266837
  · decide +kernel

theorem pr4204230617 : Nat.Prime 4204230617 := by
  apply SeventeenPratt.certify 4204230617 3 32 [2,2,2,421,809,1543] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,421,809,1543]:List ℕ),p=2 ∨ p=421 ∨ p=809 ∨ p=1543 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr421
    · exact pr809
    · exact pr1543
  · decide +kernel

theorem pr4852463129 : Nat.Prime 4852463129 := by
  apply SeventeenPratt.certify 4852463129 3 33 [2,2,2,193,271,11597] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,193,271,11597]:List ℕ),p=2 ∨ p=193 ∨ p=271 ∨ p=11597 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr193
    · exact pr271
    · exact pr11597
  · decide +kernel

theorem pr12752487613 : Nat.Prime 12752487613 := by
  apply SeventeenPratt.certify 12752487613 2 34 [2,2,3,3,3,67,947,1861] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3,67,947,1861]:List ℕ),p=2 ∨ p=3 ∨ p=67 ∨ p=947 ∨ p=1861 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr67
    · exact pr947
    · exact pr1861
  · decide +kernel

theorem pr26159806891 : Nat.Prime 26159806891 := by
  apply SeventeenPratt.certify 26159806891 3 35 [2,3,3,5,7,7,17,348937] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,7,7,17,348937]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=17 ∨ p=348937 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr17
    · exact pr348937
  · decide +kernel

theorem pr35303273521 : Nat.Prime 35303273521 := by
  apply SeventeenPratt.certify 35303273521 19 36 [2,2,2,2,3,5,79,1303,1429] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,79,1303,1429]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=79 ∨ p=1303 ∨ p=1429 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr79
    · exact pr1303
    · exact pr1429
  · decide +kernel

theorem pr43872038849 : Nat.Prime 43872038849 := by
  apply SeventeenPratt.certify 43872038849 3 36 [2,2,2,2,2,2,11,41,307,4951] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,11,41,307,4951]:List ℕ),p=2 ∨ p=11 ∨ p=41 ∨ p=307 ∨ p=4951 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr41
    · exact pr307
    · exact pr4951
  · decide +kernel

theorem pr48980415881 : Nat.Prime 48980415881 := by
  apply SeventeenPratt.certify 48980415881 7 36 [2,2,2,5,11,631,176417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,5,11,631,176417]:List ℕ),p=2 ∨ p=5 ∨ p=11 ∨ p=631 ∨ p=176417 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr11
    · exact pr631
    · exact pr176417
  · decide +kernel

theorem pr75676151107 : Nat.Prime 75676151107 := by
  apply SeventeenPratt.certify 75676151107 3 37 [2,3,3,4204230617] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,4204230617]:List ℕ),p=2 ∨ p=3 ∨ p=4204230617 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr4204230617
  · decide +kernel

theorem pr106358882131 : Nat.Prime 106358882131 := by
  apply SeventeenPratt.certify 106358882131 3 37 [2,3,3,5,809,1460773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,5,809,1460773]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=809 ∨ p=1460773 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr809
    · exact pr1460773
  · decide +kernel

theorem pr125180975503 : Nat.Prime 125180975503 := by
  apply SeventeenPratt.certify 125180975503 3 37 [2,3,3,3,3,11,70247461] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,11,70247461]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=70247461 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr70247461
  · decide +kernel

theorem pr172186773197 : Nat.Prime 172186773197 := by
  apply SeventeenPratt.certify 172186773197 2 38 [2,2,139,8423,36767] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,139,8423,36767]:List ℕ),p=2 ∨ p=139 ∨ p=8423 ∨ p=36767 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr139
    · exact pr8423
    · exact pr36767
  · decide +kernel

theorem pr224561296787 : Nat.Prime 224561296787 := by
  apply SeventeenPratt.certify 224561296787 2 38 [2,71,317,4988699] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,71,317,4988699]:List ℕ),p=2 ∨ p=71 ∨ p=317 ∨ p=4988699 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr71
    · exact pr317
    · exact pr4988699
  · decide +kernel

theorem pr269089806001 : Nat.Prime 269089806001 := by
  apply SeventeenPratt.certify 269089806001 37 38 [2,2,2,2,3,5,5,5,41,107,10223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,5,5,41,107,10223]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=41 ∨ p=107 ∨ p=10223 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr41
    · exact pr107
    · exact pr10223
  · decide +kernel

theorem pr275192035619 : Nat.Prime 275192035619 := by
  apply SeventeenPratt.certify 275192035619 2 39 [2,47,191,331,46307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,47,191,331,46307]:List ℕ),p=2 ∨ p=47 ∨ p=191 ∨ p=331 ∨ p=46307 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr47
    · exact pr191
    · exact pr331
    · exact pr46307
  · decide +kernel

theorem pr286297736737 : Nat.Prime 286297736737 := by
  apply SeventeenPratt.certify 286297736737 7 39 [2,2,2,2,2,3,11,79,79,43441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,11,79,79,43441]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=79 ∨ p=43441 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr79
    · exact pr43441
  · decide +kernel

theorem pr487824887233 : Nat.Prime 487824887233 := by
  apply SeventeenPratt.certify 487824887233 5 39 [2,2,2,2,2,2,3,3,3,3,3,1091,28751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,3,3,3,3,1091,28751]:List ℕ),p=2 ∨ p=3 ∨ p=1091 ∨ p=28751 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr1091
    · exact pr28751
  · decide +kernel

theorem pr500723902013 : Nat.Prime 500723902013 := by
  apply SeventeenPratt.certify 500723902013 2 39 [2,2,125180975503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,125180975503]:List ℕ),p=2 ∨ p=125180975503 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr125180975503
  · decide +kernel

theorem pr626010495527 : Nat.Prime 626010495527 := by
  apply SeventeenPratt.certify 626010495527 7 40 [2,13,12917,1864003] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,12917,1864003]:List ℕ),p=2 ∨ p=13 ∨ p=12917 ∨ p=1864003 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr12917
    · exact pr1864003
  · decide +kernel

theorem pr1113491139767 : Nat.Prime 1113491139767 := by
  apply SeventeenPratt.certify 1113491139767 5 41 [2,79,821,8583937] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,79,821,8583937]:List ℕ),p=2 ∨ p=79 ∨ p=821 ∨ p=8583937 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr79
    · exact pr821
    · exact pr8583937
  · decide +kernel

theorem pr1150846739177 : Nat.Prime 1150846739177 := by
  apply SeventeenPratt.certify 1150846739177 3 41 [2,2,2,347,414570151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,347,414570151]:List ℕ),p=2 ∨ p=347 ∨ p=414570151 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr347
    · exact pr414570151
  · decide +kernel

theorem pr1181818467481 : Nat.Prime 1181818467481 := by
  apply SeventeenPratt.certify 1181818467481 13 41 [2,2,2,3,5,7,1406926747] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,5,7,1406926747]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=1406926747 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr1406926747
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr1467129352609 : Nat.Prime 1467129352609 := by
  apply SeventeenPratt.certify 1467129352609 11 41 [2,2,2,2,2,3,3,17,67,491,9109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,3,17,67,491,9109]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=67 ∨ p=491 ∨ p=9109 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr67
    · exact pr491
    · exact pr9109
  · decide +kernel

theorem pr1481124532001 : Nat.Prime 1481124532001 := by
  apply SeventeenPratt.certify 1481124532001 3 41 [2,2,2,2,2,5,5,5,2053,180361] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,5,5,5,2053,180361]:List ℕ),p=2 ∨ p=5 ∨ p=2053 ∨ p=180361 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr2053
    · exact pr180361
  · decide +kernel

theorem pr1759217765581 : Nat.Prime 1759217765581 := by
  apply SeventeenPratt.certify 1759217765581 6 41 [2,2,3,3,3,5,11,31,41,43,5419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3,5,11,31,41,43,5419]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=31 ∨ p=41 ∨ p=43 ∨ p=5419 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr11
    · exact pr31
    · exact pr41
    · exact pr43
    · exact pr5419
  · decide +kernel

theorem pr1864388056649 : Nat.Prime 1864388056649 := by
  apply SeventeenPratt.certify 1864388056649 3 41 [2,2,2,13,13,19,173,419527] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,13,13,19,173,419527]:List ℕ),p=2 ∨ p=13 ∨ p=19 ∨ p=173 ∨ p=419527 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr19
    · exact pr173
    · exact pr419527
  · decide +kernel

theorem pr1920034729213 : Nat.Prime 1920034729213 := by
  apply SeventeenPratt.certify 1920034729213 2 41 [2,2,3,2549,62770849] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,2549,62770849]:List ℕ),p=2 ∨ p=3 ∨ p=2549 ∨ p=62770849 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr2549
    · exact pr62770849
  · decide +kernel

theorem pr1983342450029 : Nat.Prime 1983342450029 := by
  apply SeventeenPratt.certify 1983342450029 2 41 [2,2,23,1511,14267419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,23,1511,14267419]:List ℕ),p=2 ∨ p=23 ∨ p=1511 ∨ p=14267419 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr23
    · exact pr1511
    · exact pr14267419
  · decide +kernel

theorem pr2543176502813 : Nat.Prime 2543176502813 := by
  apply SeventeenPratt.certify 2543176502813 2 42 [2,2,11,37,1562147729] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,11,37,1562147729]:List ℕ),p=2 ∨ p=11 ∨ p=37 ∨ p=1562147729 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr37
    · exact pr1562147729
  · decide +kernel

theorem pr2879347902817 : Nat.Prime 2879347902817 := by
  apply SeventeenPratt.certify 2879347902817 15 42 [2,2,2,2,2,3,7,11,17,19,1205951] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,7,11,17,19,1205951]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=11 ∨ p=17 ∨ p=19 ∨ p=1205951 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr11
    · exact pr17
    · exact pr19
    · exact pr1205951
  · decide +kernel

theorem pr2932031007403 : Nat.Prime 2932031007403 := by
  apply SeventeenPratt.certify 2932031007403 3 42 [2,3,7,7,43,127,337,5419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,7,7,43,127,337,5419]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=43 ∨ p=127 ∨ p=337 ∨ p=5419 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr43
    · exact pr127
    · exact pr337
    · exact pr5419
  · decide +kernel

theorem pr10802801697427 : Nat.Prime 10802801697427 := by
  apply SeventeenPratt.certify 10802801697427 2 44 [2,3,3,17,35303273521] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,17,35303273521]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=35303273521 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr35303273521
  · decide +kernel

theorem pr14233598036243 : Nat.Prime 14233598036243 := by
  apply SeventeenPratt.certify 14233598036243 2 44 [2,13,53,23827,433507] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,13,53,23827,433507]:List ℕ),p=2 ∨ p=13 ∨ p=53 ∨ p=23827 ∨ p=433507 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr13
    · exact pr53
    · exact pr23827
    · exact pr433507
  · decide +kernel

theorem pr18632456228623 : Nat.Prime 18632456228623 := by
  apply SeventeenPratt.certify 18632456228623 3 45 [2,3,59,1109,1381,34367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,59,1109,1381,34367]:List ℕ),p=2 ∨ p=3 ∨ p=59 ∨ p=1109 ∨ p=1381 ∨ p=34367 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr59
    · exact pr1109
    · exact pr1381
    · exact pr34367
  · decide +kernel

theorem pr27439122228481 : Nat.Prime 27439122228481 := by
  apply SeventeenPratt.certify 27439122228481 7 45 [2,2,2,2,2,2,2,2,3,3,3,5,17,79,591181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,3,3,3,5,17,79,591181]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=79 ∨ p=591181 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr79
    · exact pr591181
  · decide +kernel

theorem pr46571330499581 : Nat.Prime 46571330499581 := by
  apply SeventeenPratt.certify 46571330499581 2 46 [2,2,5,130267,17875337] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,130267,17875337]:List ℕ),p=2 ∨ p=5 ∨ p=130267 ∨ p=17875337 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr130267
    · exact pr17875337
  · decide +kernel

theorem pr51942142483141 : Nat.Prime 51942142483141 := by
  apply SeventeenPratt.certify 51942142483141 2 46 [2,2,3,5,7,13,83,2399,47777] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,7,13,83,2399,47777]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=83 ∨ p=2399 ∨ p=47777 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr83
    · exact pr2399
    · exact pr47777
  · decide +kernel

theorem pr90955997072327 : Nat.Prime 90955997072327 := by
  apply SeventeenPratt.certify 90955997072327 5 47 [2,23,1028149,1923169] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,23,1028149,1923169]:List ℕ),p=2 ∨ p=23 ∨ p=1028149 ∨ p=1923169 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr23
    · exact pr1028149
    · exact pr1923169
  · decide +kernel

theorem pr119992081455319 : Nat.Prime 119992081455319 := by
  apply SeventeenPratt.certify 119992081455319 3 47 [2,3,121283,164892691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,121283,164892691]:List ℕ),p=2 ∨ p=3 ∨ p=121283 ∨ p=164892691 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr121283
    · exact pr164892691
  · decide +kernel

theorem pr212480658612043 : Nat.Prime 212480658612043 := by
  apply SeventeenPratt.certify 212480658612043 5 48 [2,3,167,443,11197,42751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,167,443,11197,42751]:List ℕ),p=2 ∨ p=3 ∨ p=167 ∨ p=443 ∨ p=11197 ∨ p=42751 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr167
    · exact pr443
    · exact pr11197
    · exact pr42751
  · decide +kernel

theorem pr661225890731381 : Nat.Prime 661225890731381 := by
  apply SeventeenPratt.certify 661225890731381 2 50 [2,2,5,13,2543176502813] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,13,2543176502813]:List ℕ),p=2 ∨ p=5 ∨ p=13 ∨ p=2543176502813 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr13
    · exact pr2543176502813
  · decide +kernel

theorem pr737539985835313 : Nat.Prime 737539985835313 := by
  apply SeventeenPratt.certify 737539985835313 5 50 [2,2,2,2,3,11,17,1777,46239731] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,11,17,1777,46239731]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=17 ∨ p=1777 ∨ p=46239731 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr17
    · exact pr1777
    · exact pr46239731
  · decide +kernel

theorem pr800502326409847 : Nat.Prime 800502326409847 := by
  apply SeventeenPratt.certify 800502326409847 3 50 [2,3,41,43,75676151107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,41,43,75676151107]:List ℕ),p=2 ∨ p=3 ∨ p=41 ∨ p=43 ∨ p=75676151107 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr41
    · exact pr43
    · exact pr75676151107
  · decide +kernel

theorem pr1286423268572711 : Nat.Prime 1286423268572711 := by
  apply SeventeenPratt.certify 1286423268572711 11 51 [2,5,67,1920034729213] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,67,1920034729213]:List ℕ),p=2 ∨ p=5 ∨ p=67 ∨ p=1920034729213 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr67
    · exact pr1920034729213
  · decide +kernel

theorem pr1515091275310643 : Nat.Prime 1515091275310643 := by
  apply SeventeenPratt.certify 1515091275310643 2 51 [2,641,1181818467481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,641,1181818467481]:List ℕ),p=2 ∨ p=641 ∨ p=1181818467481 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr641
    · exact pr1181818467481
  · decide +kernel

theorem pr8111309451846641 : Nat.Prime 8111309451846641 := by
  apply SeventeenPratt.certify 8111309451846641 3 53 [2,2,2,2,5,13,2357,25793,128291] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,5,13,2357,25793,128291]:List ℕ),p=2 ∨ p=5 ∨ p=13 ∨ p=2357 ∨ p=25793 ∨ p=128291 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr13
    · exact pr2357
    · exact pr25793
    · exact pr128291
  · decide +kernel

theorem pr8447100712364371 : Nat.Prime 8447100712364371 := by
  apply SeventeenPratt.certify 8447100712364371 2 53 [2,3,5,7,1177637,34156781] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,7,1177637,34156781]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=1177637 ∨ p=34156781 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr1177637
    · exact pr34156781
  · decide +kernel

theorem pr12375752136761179 : Nat.Prime 12375752136761179 := by
  apply SeventeenPratt.certify 12375752136761179 3 54 [2,3,3,3,11,11,11,172186773197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,11,11,11,172186773197]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=172186773197 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr172186773197
  · decide +kernel

theorem pr12458723489217613 : Nat.Prime 12458723489217613 := by
  apply SeventeenPratt.certify 12458723489217613 5 54 [2,2,3,3,3,3,17,2897,10093,77359] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3,3,17,2897,10093,77359]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=2897 ∨ p=10093 ∨ p=77359 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr2897
    · exact pr10093
    · exact pr77359
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr22625271329336833 : Nat.Prime 22625271329336833 := by
  apply SeventeenPratt.certify 22625271329336833 5 55 [2,2,2,2,2,2,2,2,2,3,13,31,263,1009,137737] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,2,3,13,31,263,1009,137737]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=31 ∨ p=263 ∨ p=1009 ∨ p=137737 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr31
    · exact pr263
    · exact pr1009
    · exact pr137737
  · decide +kernel

theorem pr41113485425223749 : Nat.Prime 41113485425223749 := by
  apply SeventeenPratt.certify 41113485425223749 2 56 [2,2,37,149,1864388056649] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,37,149,1864388056649]:List ℕ),p=2 ∨ p=37 ∨ p=149 ∨ p=1864388056649 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr37
    · exact pr149
    · exact pr1864388056649
  · decide +kernel

theorem pr64082150767423457 : Nat.Prime 64082150767423457 := by
  apply SeventeenPratt.certify 64082150767423457 3 56 [2,2,2,2,2,43,46571330499581] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,43,46571330499581]:List ℕ),p=2 ∨ p=43 ∨ p=46571330499581 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr43
    · exact pr46571330499581
  · decide +kernel

theorem pr84471007123643711 : Nat.Prime 84471007123643711 := by
  apply SeventeenPratt.certify 84471007123643711 14 57 [2,5,8447100712364371] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,8447100712364371]:List ℕ),p=2 ∨ p=5 ∨ p=8447100712364371 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr8447100712364371
  · decide +kernel

theorem pr99183883609707151 : Nat.Prime 99183883609707151 := by
  apply SeventeenPratt.certify 99183883609707151 15 57 [2,3,5,5,661225890731381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,5,661225890731381]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=661225890731381 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr661225890731381
  · decide +kernel

theorem pr148509025641134149 : Nat.Prime 148509025641134149 := by
  apply SeventeenPratt.certify 148509025641134149 2 58 [2,2,3,12375752136761179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,12375752136761179]:List ℕ),p=2 ∨ p=3 ∨ p=12375752136761179 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr12375752136761179
  · decide +kernel

theorem pr168942014247287423 : Nat.Prime 168942014247287423 := by
  apply SeventeenPratt.certify 168942014247287423 5 58 [2,84471007123643711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,84471007123643711]:List ℕ),p=2 ∨ p=84471007123643711 := by decide +kernel
    rcases cases p m with rfl|rfl
    · exact pr2
    · exact pr84471007123643711
  · decide +kernel

theorem pr219974503780354777 : Nat.Prime 219974503780354777 := by
  apply SeventeenPratt.certify 219974503780354777 5 58 [2,2,2,3,53,79,263,419,2687,7393] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,53,79,263,419,2687,7393]:List ℕ),p=2 ∨ p=3 ∨ p=53 ∨ p=79 ∨ p=263 ∨ p=419 ∨ p=2687 ∨ p=7393 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr53
    · exact pr79
    · exact pr263
    · exact pr419
    · exact pr2687
    · exact pr7393
  · decide +kernel

theorem pr238495197879143209 : Nat.Prime 238495197879143209 := by
  apply SeventeenPratt.certify 238495197879143209 19 58 [2,2,2,3,3,3,3,3,3,17,33053,72778369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,3,3,3,3,17,33053,72778369]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=33053 ∨ p=72778369 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr33053
    · exact pr72778369
  · decide +kernel

theorem pr432120791096026381 : Nat.Prime 432120791096026381 := by
  apply SeventeenPratt.certify 432120791096026381 2 59 [2,2,3,3,5,17,127,419,14153,187507] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,5,17,127,419,14153,187507]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=127 ∨ p=419 ∨ p=14153 ∨ p=187507 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr127
    · exact pr419
    · exact pr14153
    · exact pr187507
  · decide +kernel

theorem pr1869533805437661607 : Nat.Prime 1869533805437661607 := by
  apply SeventeenPratt.certify 1869533805437661607 3 61 [2,3,622277,500723902013] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,622277,500723902013]:List ℕ),p=2 ∨ p=3 ∨ p=622277 ∨ p=500723902013 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr622277
    · exact pr500723902013
  · decide +kernel

theorem pr4710883168879506001 : Nat.Prime 4710883168879506001 := by
  apply SeventeenPratt.certify 4710883168879506001 19 63 [2,2,2,2,3,3,5,5,5,41,41,184711,842887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,5,5,5,41,41,184711,842887]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=41 ∨ p=184711 ∨ p=842887 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr41
    · exact pr184711
    · exact pr842887
  · decide +kernel

theorem pr18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply SeventeenPratt.certify 18446744069414584321 7 64 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,17,257,65537] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,17,257,65537]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=17 ∨ p=257 ∨ p=65537 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr17
    · exact pr257
    · exact pr65537
  · decide +kernel

theorem pr19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply SeventeenPratt.certify 19602880710043505617 11 65 [2,2,2,2,3,3,3,7,73,2347,26717,1416167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,3,7,73,2347,26717,1416167]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=73 ∨ p=2347 ∨ p=26717 ∨ p=1416167 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr73
    · exact pr2347
    · exact pr26717
    · exact pr1416167
  · decide +kernel

theorem pr47970133603445383501 : Nat.Prime 47970133603445383501 := by
  apply SeventeenPratt.certify 47970133603445383501 6 66 [2,2,3,5,5,5,19,89,1483,12752487613] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,5,5,5,19,89,1483,12752487613]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=19 ∨ p=89 ∨ p=1483 ∨ p=12752487613 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr19
    · exact pr89
    · exact pr1483
    · exact pr12752487613
  · decide +kernel

theorem pr59105668059197932127 : Nat.Prime 59105668059197932127 := by
  apply SeventeenPratt.certify 59105668059197932127 5 66 [2,29,37,8475067,3249797293] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,29,37,8475067,3249797293]:List ℕ),p=2 ∨ p=29 ∨ p=37 ∨ p=8475067 ∨ p=3249797293 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr29
    · exact pr37
    · exact pr8475067
    · exact pr3249797293
  · decide +kernel

theorem pr64174511176018260947 : Nat.Prime 64174511176018260947 := by
  apply SeventeenPratt.certify 64174511176018260947 2 66 [2,24943,1286423268572711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,24943,1286423268572711]:List ℕ),p=2 ∨ p=24943 ∨ p=1286423268572711 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr24943
    · exact pr1286423268572711
  · decide +kernel

theorem pr75233667462026213617 : Nat.Prime 75233667462026213617 := by
  apply SeventeenPratt.certify 75233667462026213617 5 67 [2,2,2,2,3,7,83,9803,275192035619] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,7,83,9803,275192035619]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=83 ∨ p=9803 ∨ p=275192035619 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr83
    · exact pr9803
    · exact pr275192035619
  · decide +kernel

theorem pr94291866932171243501 : Nat.Prime 94291866932171243501 := by
  apply SeventeenPratt.certify 94291866932171243501 3 67 [2,2,5,5,5,11,557,1603673,19192897] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,5,5,11,557,1603673,19192897]:List ℕ),p=2 ∨ p=5 ∨ p=11 ∨ p=557 ∨ p=1603673 ∨ p=19192897 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr11
    · exact pr557
    · exact pr1603673
    · exact pr19192897
  · decide +kernel

theorem pr243039394706896008911 : Nat.Prime 243039394706896008911 := by
  apply SeventeenPratt.certify 243039394706896008911 7 68 [2,5,13,1869533805437661607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,13,1869533805437661607]:List ℕ),p=2 ∨ p=5 ∨ p=13 ∨ p=1869533805437661607 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr13
    · exact pr1869533805437661607
  · decide +kernel

theorem pr381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply SeventeenPratt.certify 381364611866507317969 11 69 [2,2,2,2,3,3,79,36558773,916978591] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,79,36558773,916978591]:List ℕ),p=2 ∨ p=3 ∨ p=79 ∨ p=36558773 ∨ p=916978591 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr79
    · exact pr36558773
    · exact pr916978591
  · decide +kernel

theorem pr2567116593690176996441 : Nat.Prime 2567116593690176996441 := by
  apply SeventeenPratt.certify 2567116593690176996441 6 72 [2,2,2,5,7,100799,90955997072327] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,5,7,100799,90955997072327]:List ℕ),p=2 ∨ p=5 ∨ p=7 ∨ p=100799 ∨ p=90955997072327 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr7
    · exact pr100799
    · exact pr90955997072327
  · decide +kernel

theorem pr5519485418336288303251 : Nat.Prime 5519485418336288303251 := by
  apply SeventeenPratt.certify 5519485418336288303251 3 73 [2,3,5,5,5,179,41113485425223749] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,5,5,5,179,41113485425223749]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=179 ∨ p=41113485425223749 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr179
    · exact pr41113485425223749
  · decide +kernel

theorem pr6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply SeventeenPratt.certify 6963303732703100243107 5 73 [2,3,11701,99183883609707151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,11701,99183883609707151]:List ℕ),p=2 ∨ p=3 ∨ p=11701 ∨ p=99183883609707151 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11701
    · exact pr99183883609707151
  · decide +kernel

theorem pr9069145208822883441487 : Nat.Prime 9069145208822883441487 := by
  apply SeventeenPratt.certify 9069145208822883441487 5 73 [2,3,23,389,168942014247287423] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,23,389,168942014247287423]:List ℕ),p=2 ∨ p=3 ∨ p=23 ∨ p=389 ∨ p=168942014247287423 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr23
    · exact pr389
    · exact pr168942014247287423
  · decide +kernel

theorem pr13076104954312123998277 : Nat.Prime 13076104954312123998277 := by
  apply SeventeenPratt.certify 13076104954312123998277 2 74 [2,2,3,4852463129,224561296787] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,4852463129,224561296787]:List ℕ),p=2 ∨ p=3 ∨ p=4852463129 ∨ p=224561296787 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr4852463129
    · exact pr224561296787
  · decide +kernel

theorem pr161570233917996756046751 : Nat.Prime 161570233917996756046751 := by
  apply SeventeenPratt.certify 161570233917996756046751 7 78 [2,5,5,5,113,137,2503,971851,17161759] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,5,113,137,2503,971851,17161759]:List ℕ),p=2 ∨ p=5 ∨ p=113 ∨ p=137 ∨ p=2503 ∨ p=971851 ∨ p=17161759 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr113
    · exact pr137
    · exact pr2503
    · exact pr971851
    · exact pr17161759
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply SeventeenPratt.certify 201487636602438195784363 3 78 [2,3,7,79,2731,8191,121369,22366891] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,7,79,2731,8191,121369,22366891]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=79 ∨ p=2731 ∨ p=8191 ∨ p=121369 ∨ p=22366891 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr79
    · exact pr2731
    · exact pr8191
    · exact pr121369
    · exact pr22366891
  · decide +kernel

theorem pr252859540275487731718277 : Nat.Prime 252859540275487731718277 := by
  apply SeventeenPratt.certify 252859540275487731718277 2 78 [2,2,97,430139,1515091275310643] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,97,430139,1515091275310643]:List ℕ),p=2 ∨ p=97 ∨ p=430139 ∨ p=1515091275310643 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr97
    · exact pr430139
    · exact pr1515091275310643
  · decide +kernel

theorem pr604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply SeventeenPratt.certify 604462909806215075725313 3 79 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,79,8191,121369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,79,8191,121369]:List ℕ),p=2 ∨ p=7 ∨ p=79 ∨ p=8191 ∨ p=121369 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr7
    · exact pr79
    · exact pr8191
    · exact pr121369
  · decide +kernel

theorem pr1425343275103126327372769 : Nat.Prime 1425343275103126327372769 := by
  apply SeventeenPratt.certify 1425343275103126327372769 3 81 [2,2,2,2,2,17,43,277,219974503780354777] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,17,43,277,219974503780354777]:List ℕ),p=2 ∨ p=17 ∨ p=43 ∨ p=277 ∨ p=219974503780354777 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr43
    · exact pr277
    · exact pr219974503780354777
  · decide +kernel

theorem pr33202453557274884104344751 : Nat.Prime 33202453557274884104344751 := by
  apply SeventeenPratt.certify 33202453557274884104344751 17 85 [2,5,5,5,14983,180970973,48980415881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,5,14983,180970973,48980415881]:List ℕ),p=2 ∨ p=5 ∨ p=14983 ∨ p=180970973 ∨ p=48980415881 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr14983
    · exact pr180970973
    · exact pr48980415881
  · decide +kernel

theorem pr75582488424179347083438319 : Nat.Prime 75582488424179347083438319 := by
  apply SeventeenPratt.certify 75582488424179347083438319 6 86 [2,3,3,17,67,853,5399,800502326409847] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,17,67,853,5399,800502326409847]:List ℕ),p=2 ∨ p=3 ∨ p=17 ∨ p=67 ∨ p=853 ∨ p=5399 ∨ p=800502326409847 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr17
    · exact pr67
    · exact pr853
    · exact pr5399
    · exact pr800502326409847
  · decide +kernel

theorem pr21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 := by
  apply SeventeenPratt.certify 21034716362691221244732364781 3 95 [2,2,5,23,907,8719,406247,14233598036243] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,5,23,907,8719,406247,14233598036243]:List ℕ),p=2 ∨ p=5 ∨ p=23 ∨ p=907 ∨ p=8719 ∨ p=406247 ∨ p=14233598036243 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr23
    · exact pr907
    · exact pr8719
    · exact pr406247
    · exact pr14233598036243
  · decide +kernel

theorem pr406716369713635222935883841065321 : Nat.Prime 406716369713635222935883841065321 := by
  apply SeventeenPratt.certify 406716369713635222935883841065321 14 109 [2,2,2,3,5,29,37,41,151,3739,16823,8111309451846641] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,5,29,37,41,151,3739,16823,8111309451846641]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=29 ∨ p=37 ∨ p=41 ∨ p=151 ∨ p=3739 ∨ p=16823 ∨ p=8111309451846641 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr29
    · exact pr37
    · exact pr41
    · exact pr151
    · exact pr3739
    · exact pr16823
    · exact pr8111309451846641
  · decide +kernel

theorem pr2973952464167943375245794685394763 : Nat.Prime 2973952464167943375245794685394763 := by
  apply SeventeenPratt.certify 2973952464167943375245794685394763 2 112 [2,3,14928377,33202453557274884104344751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,14928377,33202453557274884104344751]:List ℕ),p=2 ∨ p=3 ∨ p=14928377 ∨ p=33202453557274884104344751 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr14928377
    · exact pr33202453557274884104344751
  · decide +kernel

theorem pr4015437153292634231779389251064917 : Nat.Prime 4015437153292634231779389251064917 := by
  apply SeventeenPratt.certify 4015437153292634231779389251064917 2 112 [2,2,11,23,3061,10802801697427,119992081455319] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,11,23,3061,10802801697427,119992081455319]:List ℕ),p=2 ∨ p=11 ∨ p=23 ∨ p=3061 ∨ p=10802801697427 ∨ p=119992081455319 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr11
    · exact pr23
    · exact pr3061
    · exact pr10802801697427
    · exact pr119992081455319
  · decide +kernel

theorem pr22267324975555118037241283257146989 : Nat.Prime 22267324975555118037241283257146989 := by
  apply SeventeenPratt.certify 22267324975555118037241283257146989 2 115 [2,2,170353,12729539,2567116593690176996441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,170353,12729539,2567116593690176996441]:List ℕ),p=2 ∨ p=170353 ∨ p=12729539 ∨ p=2567116593690176996441 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr170353
    · exact pr12729539
    · exact pr2567116593690176996441
  · decide +kernel

theorem pr130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 := by
  apply SeventeenPratt.certify 130106157326452186912370564274107987 2 117 [2,31,67,1489,21034716362691221244732364781] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,31,67,1489,21034716362691221244732364781]:List ℕ),p=2 ∨ p=31 ∨ p=67 ∨ p=1489 ∨ p=21034716362691221244732364781 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr31
    · exact pr67
    · exact pr1489
    · exact pr21034716362691221244732364781
  · decide +kernel

theorem pr267207899706661416446895399085763869 : Nat.Prime 267207899706661416446895399085763869 := by
  apply SeventeenPratt.certify 267207899706661416446895399085763869 2 118 [2,2,3,22267324975555118037241283257146989] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,22267324975555118037241283257146989]:List ℕ),p=2 ∨ p=3 ∨ p=22267324975555118037241283257146989 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr22267324975555118037241283257146989
  · decide +kernel

theorem pr163603443575307332430047071855052284747907 : Nat.Prime 163603443575307332430047071855052284747907 := by
  apply SeventeenPratt.certify 163603443575307332430047071855052284747907 2 137 [2,2819,71347,406716369713635222935883841065321] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2819,71347,406716369713635222935883841065321]:List ℕ),p=2 ∨ p=2819 ∨ p=71347 ∨ p=406716369713635222935883841065321 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr2819
    · exact pr71347
    · exact pr406716369713635222935883841065321
  · decide +kernel

theorem pr275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply SeventeenPratt.certify 275509565477848842604777623828011666349761 3 138 [2,2,2,2,2,2,5,11,9767,1150846739177,6963303732703100243107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,5,11,9767,1150846739177,6963303732703100243107]:List ℕ),p=2 ∨ p=5 ∨ p=11 ∨ p=9767 ∨ p=1150846739177 ∨ p=6963303732703100243107 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr11
    · exact pr9767
    · exact pr1150846739177
    · exact pr6963303732703100243107
  · decide +kernel

theorem pr20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply SeventeenPratt.certify 20988936657440586486151264256610222593863921 17 144 [2,2,2,2,3,3,3,5,7,13,19,37,73,97,109,241,257,433,577,673,38737,487824887233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,3,5,7,13,19,37,73,97,109,241,257,433,577,673,38737,487824887233]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=19 ∨ p=37 ∨ p=73 ∨ p=97 ∨ p=109 ∨ p=241 ∨ p=257 ∨ p=433 ∨ p=577 ∨ p=673 ∨ p=38737 ∨ p=487824887233 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr19
    · exact pr37
    · exact pr73
    · exact pr97
    · exact pr109
    · exact pr241
    · exact pr257
    · exact pr433
    · exact pr577
    · exact pr673
    · exact pr38737
    · exact pr487824887233
  · decide +kernel

theorem pr3457985087701649672129542329150878771058091627 : Nat.Prime 3457985087701649672129542329150878771058091627 := by
  apply SeventeenPratt.certify 3457985087701649672129542329150878771058091627 2 152 [2,3,3,3,3,3,13,59,149,233,267207899706661416446895399085763869] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,3,3,3,3,3,13,59,149,233,267207899706661416446895399085763869]:List ℕ),p=2 ∨ p=3 ∨ p=13 ∨ p=59 ∨ p=149 ∨ p=233 ∨ p=267207899706661416446895399085763869 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr13
    · exact pr59
    · exact pr149
    · exact pr233
    · exact pr267207899706661416446895399085763869
  · decide +kernel

theorem pr66189877376416536910469571972801055096366238040551 : Nat.Prime 66189877376416536910469571972801055096366238040551 := by
  apply SeventeenPratt.certify 66189877376416536910469571972801055096366238040551 7 166 [2,5,5,31,3967,22851329,51942142483141,9069145208822883441487] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,5,5,31,3967,22851329,51942142483141,9069145208822883441487]:List ℕ),p=2 ∨ p=5 ∨ p=31 ∨ p=3967 ∨ p=22851329 ∨ p=51942142483141 ∨ p=9069145208822883441487 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr5
    · exact pr31
    · exact pr3967
    · exact pr22851329
    · exact pr51942142483141
    · exact pr9069145208822883441487
  · decide +kernel

theorem pr463840287723948480420768289862982274834648178479273 : Nat.Prime 463840287723948480420768289862982274834648178479273 := by
  apply SeventeenPratt.certify 463840287723948480420768289862982274834648178479273 7 169 [2,2,2,3,3,3,3,3,3,23,3457985087701649672129542329150878771058091627] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,3,3,3,3,3,3,23,3457985087701649672129542329150878771058091627]:List ℕ),p=2 ∨ p=3 ∨ p=23 ∨ p=3457985087701649672129542329150878771058091627 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr23
    · exact pr3457985087701649672129542329150878771058091627
  · decide +kernel

theorem pr302231429220543108236732017630881391885393600268795969 : Nat.Prime 302231429220543108236732017630881391885393600268795969 := by
  apply SeventeenPratt.certify 302231429220543108236732017630881391885393600268795969 3 178 [2,2,2,2,2,2,79,2491255997,148509025641134149,161570233917996756046751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,79,2491255997,148509025641134149,161570233917996756046751]:List ℕ),p=2 ∨ p=79 ∨ p=2491255997 ∨ p=148509025641134149 ∨ p=161570233917996756046751 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr79
    · exact pr2491255997
    · exact pr148509025641134149
    · exact pr161570233917996756046751
  · decide +kernel

theorem pr59172164645028610815834244303800378546656478925516031549 : Nat.Prime 59172164645028610815834244303800378546656478925516031549 := by
  apply SeventeenPratt.certify 59172164645028610815834244303800378546656478925516031549 2 186 [2,2,163,27031,183619517,75233667462026213617,243039394706896008911] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,163,27031,183619517,75233667462026213617,243039394706896008911]:List ℕ),p=2 ∨ p=163 ∨ p=27031 ∨ p=183619517 ∨ p=75233667462026213617 ∨ p=243039394706896008911 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr163
    · exact pr27031
    · exact pr183619517
    · exact pr75233667462026213617
    · exact pr243039394706896008911
  · decide +kernel

theorem pr471211668918301561515489208246219513333426679953187468148445645729 : Nat.Prime 471211668918301561515489208246219513333426679953187468148445645729 := by
  apply SeventeenPratt.certify 471211668918301561515489208246219513333426679953187468148445645729 21 219 [2,2,2,2,2,3,3,11,79,2267,1790539,463840287723948480420768289862982274834648178479273] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,3,11,79,2267,1790539,463840287723948480420768289862982274834648178479273]:List ℕ),p=2 ∨ p=3 ∨ p=11 ∨ p=79 ∨ p=2267 ∨ p=1790539 ∨ p=463840287723948480420768289862982274834648178479273 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr11
    · exact pr79
    · exact pr2267
    · exact pr1790539
    · exact pr463840287723948480420768289862982274834648178479273
  · decide +kernel

theorem pr6152896135288560374679945371974689688835168151742564408104565373600581564260451457 : Nat.Prime 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by
  apply SeventeenPratt.certify 6152896135288560374679945371974689688835168151742564408104565373600581564260451457 3 272 [2,2,2,2,2,2,2,17,37,252859540275487731718277,302231429220543108236732017630881391885393600268795969] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,17,37,252859540275487731718277,302231429220543108236732017630881391885393600268795969]:List ℕ),p=2 ∨ p=17 ∨ p=37 ∨ p=252859540275487731718277 ∨ p=302231429220543108236732017630881391885393600268795969 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr17
    · exact pr37
    · exact pr252859540275487731718277
    · exact pr302231429220543108236732017630881391885393600268795969
  · decide +kernel

theorem pr15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 := by
  apply SeventeenPratt.certify 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 3 274 [2,2,2,2,71,79,48341,432120791096026381,64174511176018260947,130106157326452186912370564274107987] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,71,79,48341,432120791096026381,64174511176018260947,130106157326452186912370564274107987]:List ℕ),p=2 ∨ p=71 ∨ p=79 ∨ p=48341 ∨ p=432120791096026381 ∨ p=64174511176018260947 ∨ p=130106157326452186912370564274107987 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr71
    · exact pr79
    · exact pr48341
    · exact pr432120791096026381
    · exact pr64174511176018260947
    · exact pr130106157326452186912370564274107987
  · decide +kernel

theorem pr8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 : Nat.Prime 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by
  apply SeventeenPratt.certify 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 7 283 [2,2,2,2,3,3,5,5,5,23,5701,3411721,18632456228623,59172164645028610815834244303800378546656478925516031549] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,5,5,5,23,5701,3411721,18632456228623,59172164645028610815834244303800378546656478925516031549]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=23 ∨ p=5701 ∨ p=3411721 ∨ p=18632456228623 ∨ p=59172164645028610815834244303800378546656478925516031549 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr23
    · exact pr5701
    · exact pr3411721
    · exact pr18632456228623
    · exact pr59172164645028610815834244303800378546656478925516031549
  · decide +kernel

theorem pr285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 : Nat.Prime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by
  apply SeventeenPratt.certify 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 2 318 [2,2,3,3,3583,11249177,2973952464167943375245794685394763,66189877376416536910469571972801055096366238040551] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,3,3,3583,11249177,2973952464167943375245794685394763,66189877376416536910469571972801055096366238040551]:List ℕ),p=2 ∨ p=3 ∨ p=3583 ∨ p=11249177 ∨ p=2973952464167943375245794685394763 ∨ p=66189877376416536910469571972801055096366238040551 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr3583
    · exact pr11249177
    · exact pr2973952464167943375245794685394763
    · exact pr66189877376416536910469571972801055096366238040551
  · decide +kernel

theorem pr33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 : Nat.Prime 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by
  apply SeventeenPratt.certify 33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 7 324 [2,2,2,2,2,3,43,117085139,106358882131,4015437153292634231779389251064917,163603443575307332430047071855052284747907] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,3,43,117085139,106358882131,4015437153292634231779389251064917,163603443575307332430047071855052284747907]:List ℕ),p=2 ∨ p=3 ∨ p=43 ∨ p=117085139 ∨ p=106358882131 ∨ p=4015437153292634231779389251064917 ∨ p=163603443575307332430047071855052284747907 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr43
    · exact pr117085139
    · exact pr106358882131
    · exact pr4015437153292634231779389251064917
    · exact pr163603443575307332430047071855052284747907
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

namespace OMA.SeventeenPhaseFloor.Witness

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem pr8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply SeventeenPratt.certify 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 29 352 [2,2,2,2,3,5,23,89,257,353,397,683,2113,65537,229153,5304641,119782433,2931542417,43872038849,275509565477848842604777623828011666349761] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,23,89,257,353,397,683,2113,65537,229153,5304641,119782433,2931542417,43872038849,275509565477848842604777623828011666349761]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=23 ∨ p=89 ∨ p=257 ∨ p=353 ∨ p=397 ∨ p=683 ∨ p=2113 ∨ p=65537 ∨ p=229153 ∨ p=5304641 ∨ p=119782433 ∨ p=2931542417 ∨ p=43872038849 ∨ p=275509565477848842604777623828011666349761 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr23
    · exact pr89
    · exact pr257
    · exact pr353
    · exact pr397
    · exact pr683
    · exact pr2113
    · exact pr65537
    · exact pr229153
    · exact pr5304641
    · exact pr119782433
    · exact pr2931542417
    · exact pr43872038849
    · exact pr275509565477848842604777623828011666349761
  · decide +kernel

theorem pr514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 : Nat.Prime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by
  apply SeventeenPratt.certify 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 10 368 [2,2,2,2,2,2,3,7,13,79,1303841543,285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,3,7,13,79,1303841543,285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789]:List ℕ),p=2 ∨ p=3 ∨ p=7 ∨ p=13 ∨ p=79 ∨ p=1303841543 ∨ p=285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr7
    · exact pr13
    · exact pr79
    · exact pr1303841543
    · exact pr285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789
  · decide +kernel

theorem pr39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  apply SeventeenPratt.certify 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 59 385 [2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,257,641,673,65537,6700417,22253377,1983342450029,18446744069414584321,59105668059197932127,13076104954312123998277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,257,641,673,65537,6700417,22253377,1983342450029,18446744069414584321,59105668059197932127,13076104954312123998277]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=97 ∨ p=193 ∨ p=241 ∨ p=257 ∨ p=641 ∨ p=673 ∨ p=65537 ∨ p=6700417 ∨ p=22253377 ∨ p=1983342450029 ∨ p=18446744069414584321 ∨ p=59105668059197932127 ∨ p=13076104954312123998277 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr17
    · exact pr97
    · exact pr193
    · exact pr241
    · exact pr257
    · exact pr641
    · exact pr673
    · exact pr65537
    · exact pr6700417
    · exact pr22253377
    · exact pr1983342450029
    · exact pr18446744069414584321
    · exact pr59105668059197932127
    · exact pr13076104954312123998277
  · decide +kernel

theorem pr15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 : Nat.Prime 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 := by
  apply SeventeenPratt.certify 15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 37 592 [2,2,2,2,3,5,149,223,257,593,1777,80513,25781083,184481113,231769777,616318177,20988936657440586486151264256610222593863921,6152896135288560374679945371974689688835168151742564408104565373600581564260451457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,149,223,257,593,1777,80513,25781083,184481113,231769777,616318177,20988936657440586486151264256610222593863921,6152896135288560374679945371974689688835168151742564408104565373600581564260451457]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=149 ∨ p=223 ∨ p=257 ∨ p=593 ∨ p=1777 ∨ p=80513 ∨ p=25781083 ∨ p=184481113 ∨ p=231769777 ∨ p=616318177 ∨ p=20988936657440586486151264256610222593863921 ∨ p=6152896135288560374679945371974689688835168151742564408104565373600581564260451457 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr149
    · exact pr223
    · exact pr257
    · exact pr593
    · exact pr1777
    · exact pr80513
    · exact pr25781083
    · exact pr184481113
    · exact pr231769777
    · exact pr616318177
    · exact pr20988936657440586486151264256610222593863921
    · exact pr6152896135288560374679945371974689688835168151742564408104565373600581564260451457
  · decide +kernel

theorem pr1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 : Nat.Prime 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 := by
  apply SeventeenPratt.certify 1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 31 688 [2,2,2,2,3,5,173,257,431,4129,9719,101653,500177,2099863,3855260977,1759217765581,2932031007403,64082150767423457,1425343275103126327372769,33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,173,257,431,4129,9719,101653,500177,2099863,3855260977,1759217765581,2932031007403,64082150767423457,1425343275103126327372769,33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=173 ∨ p=257 ∨ p=431 ∨ p=4129 ∨ p=9719 ∨ p=101653 ∨ p=500177 ∨ p=2099863 ∨ p=3855260977 ∨ p=1759217765581 ∨ p=2932031007403 ∨ p=64082150767423457 ∨ p=1425343275103126327372769 ∨ p=33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr173
    · exact pr257
    · exact pr431
    · exact pr4129
    · exact pr9719
    · exact pr101653
    · exact pr500177
    · exact pr2099863
    · exact pr3855260977
    · exact pr1759217765581
    · exact pr2932031007403
    · exact pr64082150767423457
    · exact pr1425343275103126327372769
    · exact pr33770734168253651800370989375796994825389296318018601048482005531172856260013942500368975908606689
  · decide +kernel

theorem pr10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 : Nat.Prime 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := by
  apply SeventeenPratt.certify 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 59 1000 [2,2,2,2,3,5,5,5,5,11,31,41,101,251,401,601,1801,4001,4051,7001,8101,28001,61681,96001,268501,340801,1074001,2020001,2787601,3775501,22624001,229668251,3173389601,269089806001,1481124532001,4710883168879506001,47970133603445383501,94291866932171243501,5519485418336288303251,8877945148742945001146041439025147034098690503591013177336356694416517527310181938001] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,5,5,5,11,31,41,101,251,401,601,1801,4001,4051,7001,8101,28001,61681,96001,268501,340801,1074001,2020001,2787601,3775501,22624001,229668251,3173389601,269089806001,1481124532001,4710883168879506001,47970133603445383501,94291866932171243501,5519485418336288303251,8877945148742945001146041439025147034098690503591013177336356694416517527310181938001]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=31 ∨ p=41 ∨ p=101 ∨ p=251 ∨ p=401 ∨ p=601 ∨ p=1801 ∨ p=4001 ∨ p=4051 ∨ p=7001 ∨ p=8101 ∨ p=28001 ∨ p=61681 ∨ p=96001 ∨ p=268501 ∨ p=340801 ∨ p=1074001 ∨ p=2020001 ∨ p=2787601 ∨ p=3775501 ∨ p=22624001 ∨ p=229668251 ∨ p=3173389601 ∨ p=269089806001 ∨ p=1481124532001 ∨ p=4710883168879506001 ∨ p=47970133603445383501 ∨ p=94291866932171243501 ∨ p=5519485418336288303251 ∨ p=8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr11
    · exact pr31
    · exact pr41
    · exact pr101
    · exact pr251
    · exact pr401
    · exact pr601
    · exact pr1801
    · exact pr4001
    · exact pr4051
    · exact pr7001
    · exact pr8101
    · exact pr28001
    · exact pr61681
    · exact pr96001
    · exact pr268501
    · exact pr340801
    · exact pr1074001
    · exact pr2020001
    · exact pr2787601
    · exact pr3775501
    · exact pr22624001
    · exact pr229668251
    · exact pr3173389601
    · exact pr269089806001
    · exact pr1481124532001
    · exact pr4710883168879506001
    · exact pr47970133603445383501
    · exact pr94291866932171243501
    · exact pr5519485418336288303251
    · exact pr8877945148742945001146041439025147034098690503591013177336356694416517527310181938001
  · decide +kernel

theorem pr271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 : Nat.Prime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 := by
  apply SeventeenPratt.certify 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 11 1224 [2,2,2,2,3,3,3,5,7,13,17,19,37,73,103,109,137,241,307,409,433,613,919,953,2143,2857,3061,6529,8161,11119,13669,26317,38737,43691,123931,131071,354689,2582029,4260133,40932193,318194713,1326700741,26159806891,1467129352609,2879347902817,27439122228481,737539985835313,12458723489217613,238495197879143209,75582488424179347083438319,39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,3,3,5,7,13,17,19,37,73,103,109,137,241,307,409,433,613,919,953,2143,2857,3061,6529,8161,11119,13669,26317,38737,43691,123931,131071,354689,2582029,4260133,40932193,318194713,1326700741,26159806891,1467129352609,2879347902817,27439122228481,737539985835313,12458723489217613,238495197879143209,75582488424179347083438319,39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=37 ∨ p=73 ∨ p=103 ∨ p=109 ∨ p=137 ∨ p=241 ∨ p=307 ∨ p=409 ∨ p=433 ∨ p=613 ∨ p=919 ∨ p=953 ∨ p=2143 ∨ p=2857 ∨ p=3061 ∨ p=6529 ∨ p=8161 ∨ p=11119 ∨ p=13669 ∨ p=26317 ∨ p=38737 ∨ p=43691 ∨ p=123931 ∨ p=131071 ∨ p=354689 ∨ p=2582029 ∨ p=4260133 ∨ p=40932193 ∨ p=318194713 ∨ p=1326700741 ∨ p=26159806891 ∨ p=1467129352609 ∨ p=2879347902817 ∨ p=27439122228481 ∨ p=737539985835313 ∨ p=12458723489217613 ∨ p=238495197879143209 ∨ p=75582488424179347083438319 ∨ p=39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr7
    · exact pr13
    · exact pr17
    · exact pr19
    · exact pr37
    · exact pr73
    · exact pr103
    · exact pr109
    · exact pr137
    · exact pr241
    · exact pr307
    · exact pr409
    · exact pr433
    · exact pr613
    · exact pr919
    · exact pr953
    · exact pr2143
    · exact pr2857
    · exact pr3061
    · exact pr6529
    · exact pr8161
    · exact pr11119
    · exact pr13669
    · exact pr26317
    · exact pr38737
    · exact pr43691
    · exact pr123931
    · exact pr131071
    · exact pr354689
    · exact pr2582029
    · exact pr4260133
    · exact pr40932193
    · exact pr318194713
    · exact pr1326700741
    · exact pr26159806891
    · exact pr1467129352609
    · exact pr2879347902817
    · exact pr27439122228481
    · exact pr737539985835313
    · exact pr12458723489217613
    · exact pr238495197879143209
    · exact pr75582488424179347083438319
    · exact pr39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  · decide +kernel

theorem pr298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 : Nat.Prime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 := by
  apply SeventeenPratt.certify 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 11 1264 [2,2,2,2,3,5,257,317,2687,504337,994769,202029703,286297736737,1113491139767,381364611866507317969,201487636602438195784363,604462909806215075725313,471211668918301561515489208246219513333426679953187468148445645729,15652605325219818652993083172107461429783643502979960839389487552451781198261880337,514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977] (by decide) (by decide +kernel) (by decide +kernel)
  · intro p m
    have cases : ∀p∈([2,2,2,2,3,5,257,317,2687,504337,994769,202029703,286297736737,1113491139767,381364611866507317969,201487636602438195784363,604462909806215075725313,471211668918301561515489208246219513333426679953187468148445645729,15652605325219818652993083172107461429783643502979960839389487552451781198261880337,514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977]:List ℕ),p=2 ∨ p=3 ∨ p=5 ∨ p=257 ∨ p=317 ∨ p=2687 ∨ p=504337 ∨ p=994769 ∨ p=202029703 ∨ p=286297736737 ∨ p=1113491139767 ∨ p=381364611866507317969 ∨ p=201487636602438195784363 ∨ p=604462909806215075725313 ∨ p=471211668918301561515489208246219513333426679953187468148445645729 ∨ p=15652605325219818652993083172107461429783643502979960839389487552451781198261880337 ∨ p=514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by decide +kernel
    rcases cases p m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pr2
    · exact pr3
    · exact pr5
    · exact pr257
    · exact pr317
    · exact pr2687
    · exact pr504337
    · exact pr994769
    · exact pr202029703
    · exact pr286297736737
    · exact pr1113491139767
    · exact pr381364611866507317969
    · exact pr201487636602438195784363
    · exact pr604462909806215075725313
    · exact pr471211668918301561515489208246219513333426679953187468148445645729
    · exact pr15652605325219818652993083172107461429783643502979960839389487552451781198261880337
    · exact pr514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977
  · decide +kernel

end OMA.SeventeenPhaseFloor.Witness

/- Two coprime binary factors and ordinary-prime propagation in the four phases. -/
namespace OMA.SeventeenPhaseFloor
open Finset
theorem bin_lift {a d : ℕ} (ha : a % 8 = 4) (hd : d ∣ a) (ho : Odd d) :
    2^(4*d)+1 ∣ 2^a+1 := by
  have ea : a=4*(a/4) := by omega
  have ot : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime d 4 := (Nat.coprime_two_left.mpr ho).symm.pow_right 2
  obtain ⟨k,hk⟩ := cp.dvd_of_dvd_mul_left (show d∣4*(a/4) by rwa [← ea])
  have ok : Odd k := (Nat.odd_mul.mp (hk ▸ ot)).2
  have ex : a=(4*d)*k := by rw [mul_assoc, ←hk, ←ea]
  rw [ex, pow_mul 2 (4*d) k]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^(4*d)) 1


structure Sources (n a z q : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  exp : a=padicValNat 2 n
  mod8 : a%8=4
  kernel : ∀r,r∈({17,z}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n
  row : z∈partners
  qclass : q%9=5
  unique : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q
  cover : ∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈({17,z}:Finset ℕ)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)

variable {n a z q : ℕ}

private abbrev allowed (r : ℕ) : Prop := r≠2 ∧ r≠17 ∧ r∉partners
private theorem simple (X : Sources n a z q) {r : ℕ} (rm : r∈n.primeFactors) (off : allowed r) :
    n.factorization r=1 := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp rm
  have pos := pr.factorization_pos_of_dvd X.perfect.2.ne' dv
  by_contra bad
  have square := (pr.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr (by omega : 2≤n.factorization r)
  have inSet := (X.kernel r).mpr ⟨pr,off.1,square⟩
  rcases mem_insert.mp inSet with e|e
  · exact off.2.1 e
  · exact off.2.2 ((mem_singleton.mp e) ▸ X.row)

private theorem actual {s c : ℕ} (X : Sources n a z q) (sm : s∈n.primeFactors)
    (cp : c.Prime) (c2 : c≠2) (dvd : c∣1+s^n.factorization s) : c∈n.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨cp,(cop2 cp c2).dvd_of_dvd_mul_left
    (dvd_two_mul_of_src X.perfect sm dvd),X.perfect.2.ne'⟩

private theorem from_seed (X : Sources n a z q) {d c : ℕ} (hd : d∣a) (odd : Odd d)
    (cp : c.Prime) (c2 : c≠2) (dv : c∣2^(4*d)+1) : c∈n.primeFactors := by
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩
  exact actual X tm cp c2 (by rw [fact2_eq,←X.exp,add_comm 1]; exact dv.trans (bin_lift X.mod8 hd odd))

private theorem next_prime (X : Sources n a z q) {r c : ℕ} (rm : r∈n.primeFactors)
    (off : allowed r) (cp : c.Prime) (c2 : c≠2) (dv : c∣r+1) : c∈n.primeFactors := by
  exact actual X rm cp c2 (by simpa only [simple X rm off,pow_one,add_comm 1] using dv)

private theorem wrong_class (X : Sources n a z q) {c : ℕ} (m : c∈n.primeFactors) (off : allowed c)
    (h3 : c%3=2) (h9 : c%9≠5) : False := by
  have eq := X.unique c m h3 (by rw [simple X m off])
  exact h9 (eq ▸ X.qclass)

private def splitTest (d k : ℕ) : Bool :=
  let y := ((2^(4*d)+1)/17)/k
  decide (k∣2^(4*d)+1 ∧ y∣2^(4*d)+1 ∧ k%3=2 ∧ y%3=2 ∧ k.Coprime y ∧
    ¬17∣k ∧ ¬17∣y ∧ ∀ z∈partners,¬z∣k ∧ ¬z∣y)

private theorem split_cut (X : Sources n a z q) {d k : ℕ} (hd : d∣a) (od : Odd d)
    (test : splitTest d k=true) : False := by
  let y := ((2^(4*d)+1)/17)/k
  obtain ⟨kd,yd,k3,y3,cop,k17,y17,noz⟩ := of_decide_eq_true test
  have get {w : ℕ} (dw : w∣2^(4*d)+1) (rem : w%3=2) (n17 : ¬17∣w) (nz : ¬z∣w) :
      q.Prime ∧ q∣w := by
    obtain ⟨r,pr,dv,res⟩ := exists_prime_mod3 w rem
    rcases X.cover r pr res (dv.trans (dw.trans (bin_lift X.mod8 hd od))) with same|ins
    · exact same ▸ ⟨pr,dv⟩
    · rcases mem_insert.mp ins with rfl|mem
      · exact (n17 dv).elim
      · exact (nz ((mem_singleton.mp mem) ▸ dv)).elim
  have one := get kd k3 k17 (noz z X.row).1
  have two := get yd y3 y17 (noz z X.row).2
  exact one.1.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd one.2 two.2)

def splitRows : List (ℕ×ℕ) := [(43,64082150767423457),(47,23592342593),(101,4126631533969610752526181761),(107,4209809),(127,17664039857),(131,1271332666556177),(137,15164972751718165538717288739219937057169),(151,2417),(191,264476244523458034906978299417485309897059948654792106081),(193,61138085212831760012082560001130966245067663049594184076112874904437731971413080237731822785297556226950049),(199,8214796852906477415899530941807101361),(211,91185761),(229,9176027840820822557769652003161198049458738352529),(239,765459043457),(241,1602657713),(257,2685107860437307121),(269,4037153),(281,205107521),(283,275814838289),(311,8778793553),(313,5009),(331,1085681),(337,5114319759089),(347,38938258001),(359,8785395480624879362557878359873),(367,340577),(373,102516249275294547005951333267300657)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem split_rows (X : Sources n a z q) : ∀u∈splitRows,¬u.1∣a := by
  have checked : ∀u∈splitRows,Odd u.1 ∧ splitTest u.1 u.2=true := by decide +kernel
  intro u um hit
  exact split_cut X hit (checked u um).1 (checked u um).2

private theorem cut37 (X : Sources n a z q) (dv : 37∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr20988936657440586486151264256610222593863921 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr212480658612043 (by decide) (by decide +kernel)
  have e2 := next_prime X e1 (by decide +kernel) Witness.pr47 (by decide) (by decide +kernel)
  exact wrong_class X e2 (by decide +kernel) (by decide) (by decide)

private theorem cut53 (X : Sources n a z q) (dv : 53∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr1692645313 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr846322657 (by decide) (by decide +kernel)
  have e2 := next_prime X e1 (by decide +kernel) Witness.pr423161329 (by decide) (by decide +kernel)
  have e3 := next_prime X e2 (by decide +kernel) Witness.pr29 (by decide) (by decide +kernel)
  exact wrong_class X e3 (by decide +kernel) (by decide) (by decide)

private theorem cut73 (X : Sources n a z q) (dv : 73∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr19602880710043505617 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr29 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut89 (X : Sources n a z q) (dv : 89∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr2339 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut149 (X : Sources n a z q) (dv : 149∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr15255571944415415288648558322393974819898699383244253308807563712097988277253338773528334738776116890765433406659194077876452761306660938631937039831301337084783756630152608542961 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr83 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut167 (X : Sources n a z q) (dv : 167∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr482851777 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr241425889 (by decide) (by decide +kernel)
  have e2 := next_prime X e1 (by decide +kernel) Witness.pr24142589 (by decide) (by decide +kernel)
  exact wrong_class X e2 (by decide +kernel) (by decide) (by decide)

private theorem cut173 (X : Sources n a z q) (dv : 173∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr1208670933260196118391771572352970741165059697339883699333244692800719704571939527140088818078489993388553071887908597820087185719251793167079001555756406445302211321490910983040363914955037389078881721446641 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr11 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut251 (X : Sources n a z q) (dv : 251∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr348975667 (by decide) (by decide +kernel)
  have e2 := next_prime X e1 (by decide +kernel) Witness.pr3761 (by decide) (by decide +kernel)
  exact wrong_class X e2 (by decide +kernel) (by decide) (by decide)

private theorem cut263 (X : Sources n a z q) (dv : 263∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr22625271329336833 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr626010495527 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut307 (X : Sources n a z q) (dv : 307∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr643673683 (by decide) (by decide +kernel)
  have e2 := next_prime X e1 (by decide +kernel) Witness.pr233 (by decide) (by decide +kernel)
  exact wrong_class X e2 (by decide +kernel) (by decide) (by decide)

private theorem cut317 (X : Sources n a z q) (dv : 317∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr1658432609 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

private theorem cut349 (X : Sources n a z q) (dv : 349∣a) : False := by
  have e0 := from_seed X dv (by decide) Witness.pr150769 (by decide) (by decide +kernel)
  have e1 := next_prime X e0 (by decide +kernel) Witness.pr15077 (by decide) (by decide +kernel)
  exact wrong_class X e1 (by decide +kernel) (by decide) (by decide)

def chainPrimes : Finset ℕ := {37,53,73,89,149,167,173,251,263,307,317,349}
theorem chain_rows (X : Sources n a z q) : ∀d∈chainPrimes,¬d∣a := by
  intro d m
  simp only [chainPrimes,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cut37 X
  · exact cut53 X
  · exact cut73 X
  · exact cut89 X
  · exact cut149 X
  · exact cut167 X
  · exact cut173 X
  · exact cut251 X
  · exact cut263 X
  · exact cut307 X
  · exact cut317 X
  · exact cut349 X

end OMA.SeventeenPhaseFloor

/- Literal H3 hypotheses in the four specified phases force a dyadic exponent at least 1412. -/
namespace OMA.SeventeenPhaseFloor
open Finset

def excludedOdd : Finset ℕ := knownPrimes ∪ splitRows.toFinset.image Prod.fst ∪ chainPrimes

private theorem prime_or_large {a : ℕ} (residue : a%8=4) (lo : 1412≤a)
    (floor : ∀r : ℕ,r.Prime → r∣a/4 → 353≤r) :
    (∃r : ℕ,r.Prime ∧ 353≤r ∧ a=4*r) ∨ 498436≤a := by
  let m := a/4
  have form : a=4*m := by dsimp [m];omega
  by_cases prime : m.Prime
  · exact Or.inl ⟨m,prime,floor m prime dvd_rfl,form⟩
  · have m1 : m≠1 := by omega
    obtain ⟨r,rp,rdiv⟩ := Nat.exists_prime_and_dvd m1
    have high := floor r rp rdiv
    obtain ⟨k,ek⟩ := rdiv
    have one : k≠1 := by rintro rfl;rw [mul_one] at ek;exact prime (ek ▸ rp)
    obtain ⟨u,up,ud⟩ := Nat.exists_prime_and_dvd one
    have dst : u∣m := ek ▸ (ud.mul_left r)
    have kn : k≠0 := by
      intro zero
      have meq : m=0 := by simpa only [zero,mul_zero] using ek
      omega
    have ku := Nat.le_of_dvd (Nat.pos_of_ne_zero kn) ud
    have uhi := floor u up dst
    have prod := Nat.mul_le_mul high (uhi.trans ku)
    right
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem first_gap {a : ℕ}
    (shape : (∃r : ℕ,r.Prime ∧ 353≤r ∧ a=4*r) ∨ 498436≤a)
    (cuts : ∀d∈excludedOdd,¬d∣a) : a=1412 ∨ 1516≤a := by
  rcases shape with ⟨r,pr,lo,eq⟩|hi
  · by_cases high : 379≤r
    · right;omega
    · have test : ∀ i : Fin 379, 353 ≤ i.val → i.val.Prime →
          i.val=353 ∨ i.val∈excludedOdd := by decide +kernel
      rcases test ⟨r,by omega⟩ lo pr with same|bad
      · change r=353 at same
        left;omega
      · exact (cuts r bad (eq ▸ dvd_mul_left r 4)).elim
  · right;omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem original_h3 : ∀n z q : ℕ,
    let S : Finset ℕ:={17,z}
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z.Prime → z≠17 → n.factorization 3=1 →
    a%8=4 → Even (n.factorization 17) → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) → s≠1 → s∉({3,4,5,6,7,8,11,13}:Finset ℕ) →
    (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) → (s=12 → z=4169729) → (s=17 → z=330301441) → (s=24 → z=167772161) →
    (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (∀u∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),u.1∣a → z∈u.2) → s∈({2,12,17,24}:Finset ℕ) →
      a≠4 ∧ 1412≤a ∧ (a=1412 ∨ 1516≤a) ∧ (∀r : ℕ,r.Prime → r∣a/4 → 353≤r) ∧ ((∃r : ℕ,r.Prime ∧ 353≤r ∧ a=4*r) ∨ 498436≤a) ∧ ∀d∈excludedOdd,¬d∣a := by
  intro n z q
  dsimp only
  intro hn ker _zp z17 e3 ha _even parity mq q9 one unique cover _once _s1 _restricted
    two twelve seventeen last forbid pairs phase
  let a := padicValNat 2 n
  have zm := phase_partner phase two twelve seventeen last
  have X : Sources n a z q := ⟨hn,rfl,ha,ker,zm,q9,unique,cover⟩
  have four := no_four hn ker z17 e3 parity mq q9 one
  have excluded : ∀d∈excludedOdd,¬d∣a := by
    intro d dm
    rcases mem_union.mp dm with lower|chain
    · rcases mem_union.mp lower with old|split
      · exact given_sieve zm forbid pairs d old
      · obtain ⟨u,um,rfl⟩ := mem_image.mp split
        exact split_rows X u (List.mem_toFinset.mp um)
    · exact chain_rows X d chain
  have floor := index_floor (B:=353) ha four excluded
    (by decide +kernel : ∀ i : Fin 353, i.val.Prime → i.val=2 ∨ i.val∈excludedOdd)
  have shape := prime_or_large ha floor.1 floor.2
  exact ⟨four,floor.1,first_gap shape excluded,floor.2,shape,excluded⟩

end OMA.SeventeenPhaseFloor
#print axioms OMA.SeventeenPhaseFloor.no_four
#print axioms OMA.SeventeenPhaseFloor.original_h3
