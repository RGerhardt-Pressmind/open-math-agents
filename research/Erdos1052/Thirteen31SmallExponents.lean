import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Excluding all admissible exponents through 256 in the 31 branch of #48327

The original sieve and the absence of 11 in the binary seed leave 36 of
the 241 exponents from 16 through 256. For each remaining exponent, a prime
dividing the seed forces a descending path of successors ending in a
forbidden prime. There are 31 distinct index obstructions. Each also
excludes all odd multiples of its index, without restricting the size of
the ordinary prime support. The last finite check covers every integer in
the original interval.

The factor candidates were obtained independently from the Cunningham
Project, https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt .
The Lucas certificates, divisibilities and finite enumeration are checked
in Lean. The binary Lucas verifier follows the project's ElevenPratt method.
-/

/- Successor closure for finite tests of the branch where 31 was removed. -/
namespace OMA.Thirteen31Check
open Finset

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^22*(∏p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏p∈U,p)

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ)

private theorem support {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*11*31))
    (dv : c∣(2^a+1)*2^22*(∏p∈U,(p+1))) : c∈U := by
  rw [bal] at dv
  have off {q : ℕ} (factor : q∣2*3*11*31) : ¬c∣q :=
    fun h => ((Nat.Prime.coprime_iff_not_dvd pc).mp cop) (h.trans factor)
  have inProd : c∣∏p∈U,p := by
    rcases pc.dvd_mul.mp dv with h|h
    · rcases pc.dvd_mul.mp h with h|h
      · exact (off (q:=2) (by decide) (pc.dvd_of_dvd_pow h)).elim
      · rcases pc.dvd_mul.mp h with h|h
        · rcases pc.dvd_mul.mp h with h|h
          · exact (off (q:=3) (by decide) (pc.dvd_of_dvd_pow h)).elim
          · exact (off (q:=11) (by decide) h).elim
        · exact (off (q:=31) (by decide) h).elim
    · exact h
  obtain ⟨p,mem,div⟩ := pc.prime.exists_mem_finset_dvd inProd
  exact ((Nat.prime_dvd_prime_iff_eq pc (pr p mem).1).mp div) ▸ mem

theorem seed_mem {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*11*31))
    (div : c∣2^a+1) : c∈U :=
  support pr bal pc cop ((div.mul_right _).mul_right _)

theorem child_mem {a c p : ℕ} {U : Finset ℕ} (pr : ∀r∈U,Allowed r)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*11*31))
    (mem : p∈U) (edge : c∣p+1) : c∈U :=
  support pr bal pc cop ((edge.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)).mul_left _)



theorem odd_seed {a d q : ℕ} (residue : a%(2*d)=d) (part : q∣2^d+1) : q∣2^a+1 := by
  have h : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [residue]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),by omega⟩
  rw [h,pow_mul]
  exact part.trans (by simpa using odd.nat_add_dvd_pow_add_pow (2^d) 1)


namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt
end OMA.Thirteen31Check

/- Binary Lucas certificates for the finite single-source check. -/
namespace OMA.Thirteen31Check.Certs

theorem cert5 : Nat.Prime 5 := by norm_num

theorem cert7 : Nat.Prime 7 := by norm_num

theorem cert13 : Nat.Prime 13 := by norm_num

theorem cert17 : Nat.Prime 17 := by norm_num

theorem cert19 : Nat.Prime 19 := by norm_num

theorem cert29 : Nat.Prime 29 := by norm_num

theorem cert43 : Nat.Prime 43 := by norm_num

theorem cert59 : Nat.Prime 59 := by norm_num

theorem cert67 : Nat.Prime 67 := by norm_num

theorem cert83 : Nat.Prime 83 := by norm_num

theorem cert251 : Nat.Prime 251 := by norm_num

theorem cert257 : Nat.Prime 257 := by norm_num

theorem cert347 : Nat.Prime 347 := by norm_num

theorem cert359 : Nat.Prime 359 := by norm_num

theorem cert419 : Nat.Prime 419 := by norm_num

theorem cert2243 : Nat.Prime 2243 := by norm_num

theorem cert2351 : Nat.Prime 2351 := by norm_num

theorem cert2833 : Nat.Prime 2833 := by norm_num

theorem cert4643 : Nat.Prime 4643 := by norm_num

theorem cert8971 : Nat.Prime 8971 := by norm_num

theorem cert11621 : Nat.Prime 11621 := by norm_num

theorem cert2 : Nat.Prime 2 := by norm_num

theorem cert41 : Nat.Prime 41 := by norm_num

theorem cert463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 32768 in
theorem cert37967 : Nat.Prime 37967 := by
  let fs : List ℕ := [2,41,463]
  refine Pratt.certify (p:=37967) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=37967) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=41 ∨ q=463 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=37966) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert41,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=14992) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert463,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=9084) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert3 : Nat.Prime 3 := by norm_num

theorem cert6679 : Nat.Prime 6679 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1562887 : Nat.Prime 1562887 := by
  let fs : List ℕ := [2,3,3,13,6679]
  refine Pratt.certify (p:=1562887) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1562887) (g:=3) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 ∨ q=6679 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1562887) (g:=3) (r:=1562886) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1562887) (g:=3) (r:=1468593) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=1562887) (g:=3) (r:=1140650) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert6679,?_⟩
      rw [Pratt.binary_pow (p:=1562887) (g:=3) (r:=491729) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert23 : Nat.Prime 23 := by norm_num

theorem cert89 : Nat.Prime 89 := by norm_num

theorem cert683 : Nat.Prime 683 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2796203 : Nat.Prime 2796203 := by
  let fs : List ℕ := [2,23,89,683]
  refine Pratt.certify (p:=2796203) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2796203) (g:=5) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=23 ∨ q=89 ∨ q=683 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2796203) (g:=5) (r:=2796202) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=2796203) (g:=5) (r:=2796195) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert89,?_⟩
      rw [Pratt.binary_pow (p:=2796203) (g:=5) (r:=1573709) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert683,?_⟩
      rw [Pratt.binary_pow (p:=2796203) (g:=5) (r:=534988) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert139 : Nat.Prime 139 := by norm_num

theorem cert193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
theorem cert4506937 : Nat.Prime 4506937 := by
  let fs : List ℕ := [2,2,2,3,7,139,193]
  refine Pratt.certify (p:=4506937) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4506937) (g:=11) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=139 ∨ q=193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=4506937) (g:=11) (r:=4506936) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=4506937) (g:=11) (r:=506639) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=4506937) (g:=11) (r:=4121586) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert139,?_⟩
      rw [Pratt.binary_pow (p:=4506937) (g:=11) (r:=4179283) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert193,?_⟩
      rw [Pratt.binary_pow (p:=4506937) (g:=11) (r:=3898653) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert6947 : Nat.Prime 6947 := by norm_num

set_option maxRecDepth 32768 in
theorem cert14102411 : Nat.Prime 14102411 := by
  let fs : List ℕ := [2,5,7,29,6947]
  refine Pratt.certify (p:=14102411) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=14102411) (g:=2) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=7 ∨ q=29 ∨ q=6947 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=14102411) (g:=2) (r:=14102410) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=14102411) (g:=2) (r:=2429995) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=14102411) (g:=2) (r:=5985490) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=14102411) (g:=2) (r:=9675073) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert6947,?_⟩
      rw [Pratt.binary_pow (p:=14102411) (g:=2) (r:=6288457) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert229 : Nat.Prime 229 := by norm_num

theorem cert353 : Nat.Prime 353 := by norm_num

set_option maxRecDepth 32768 in
theorem cert40949 : Nat.Prime 40949 := by
  let fs : List ℕ := [2,2,29,353]
  refine Pratt.certify (p:=40949) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=40949) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=29 ∨ q=353 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=40949) (g:=2) (r:=40948) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=40949) (g:=2) (r:=11038) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert353,?_⟩
      rw [Pratt.binary_pow (p:=40949) (g:=2) (r:=29331) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert18754643 : Nat.Prime 18754643 := by
  let fs : List ℕ := [2,229,40949]
  refine Pratt.certify (p:=18754643) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18754643) (g:=5) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=229 ∨ q=40949 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=18754643) (g:=5) (r:=18754642) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert229,?_⟩
      rw [Pratt.binary_pow (p:=18754643) (g:=5) (r:=13247480) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert40949,?_⟩
      rw [Pratt.binary_pow (p:=18754643) (g:=5) (r:=15979851) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert11 : Nat.Prime 11 := by norm_num

theorem cert2801 : Nat.Prime 2801 := by norm_num

set_option maxRecDepth 32768 in
theorem cert35679139 : Nat.Prime 35679139 := by
  let fs : List ℕ := [2,3,11,193,2801]
  refine Pratt.certify (p:=35679139) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=35679139) (g:=10) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=193 ∨ q=2801 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=35679139) (g:=10) (r:=35679138) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=35679139) (g:=10) (r:=11012528) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=35679139) (g:=10) (r:=12963108) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert193,?_⟩
      rw [Pratt.binary_pow (p:=35679139) (g:=10) (r:=17162620) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2801,?_⟩
      rw [Pratt.binary_pow (p:=35679139) (g:=10) (r:=13705901) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert71 : Nat.Prime 71 := by norm_num

theorem cert14713 : Nat.Prime 14713 := by norm_num

set_option maxRecDepth 32768 in
theorem cert56409643 : Nat.Prime 56409643 := by
  let fs : List ℕ := [2,3,3,3,71,14713]
  refine Pratt.certify (p:=56409643) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=56409643) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=71 ∨ q=14713 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=56409643) (g:=3) (r:=56409642) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=56409643) (g:=3) (r:=39676424) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71,?_⟩
      rw [Pratt.binary_pow (p:=56409643) (g:=3) (r:=53765441) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert14713,?_⟩
      rw [Pratt.binary_pow (p:=56409643) (g:=3) (r:=53217898) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert53 : Nat.Prime 53 := by norm_num

theorem cert109 : Nat.Prime 109 := by norm_num

theorem cert751 : Nat.Prime 751 := by norm_num

set_option maxRecDepth 32768 in
theorem cert104124649 : Nat.Prime 104124649 := by
  let fs : List ℕ := [2,2,2,3,53,109,751]
  refine Pratt.certify (p:=104124649) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=104124649) (g:=7) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=53 ∨ q=109 ∨ q=751 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=104124649) (g:=7) (r:=104124648) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=104124649) (g:=7) (r:=94708873) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=104124649) (g:=7) (r:=85293978) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert109,?_⟩
      rw [Pratt.binary_pow (p:=104124649) (g:=7) (r:=1024) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert751,?_⟩
      rw [Pratt.binary_pow (p:=104124649) (g:=7) (r:=57914564) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert31 : Nat.Prime 31 := by norm_num

theorem cert647 : Nat.Prime 647 := by norm_num

set_option maxRecDepth 32768 in
theorem cert129401 : Nat.Prime 129401 := by
  let fs : List ℕ := [2,2,2,5,5,647]
  refine Pratt.certify (p:=129401) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=129401) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=647 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=129401) (g:=3) (r:=129400) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=129401) (g:=3) (r:=110863) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert647,?_⟩
      rw [Pratt.binary_pow (p:=129401) (g:=3) (r:=97604) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert258803 : Nat.Prime 258803 := by
  let fs : List ℕ := [2,129401]
  refine Pratt.certify (p:=258803) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=258803) (g:=2) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=129401 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=258803) (g:=2) (r:=258802) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert129401,?_⟩
      rw [Pratt.binary_pow (p:=258803) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert529510939 : Nat.Prime 529510939 := by
  let fs : List ℕ := [2,3,11,31,258803]
  refine Pratt.certify (p:=529510939) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=529510939) (g:=3) (r:=1) 29 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=31 ∨ q=258803 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=529510939) (g:=3) (r:=529510938) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=529510939) (g:=3) (r:=500071047) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=529510939) (g:=3) (r:=231667365) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=529510939) (g:=3) (r:=41274901) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert258803,?_⟩
      rw [Pratt.binary_pow (p:=529510939) (g:=3) (r:=113130690) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert151 : Nat.Prime 151 := by norm_num

theorem cert331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 32768 in
theorem cert715827883 : Nat.Prime 715827883 := by
  let fs : List ℕ := [2,3,7,11,31,151,331]
  refine Pratt.certify (p:=715827883) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=715827883) (g:=5) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=11 ∨ q=31 ∨ q=151 ∨ q=331 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=715827882) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=151888732) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=131416656) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=423957234) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=4096) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert151,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=451339760) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert331,?_⟩
      rw [Pratt.binary_pow (p:=715827883) (g:=5) (r:=446444286) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 32768 in
theorem cert73961 : Nat.Prime 73961 := by
  let fs : List ℕ := [2,2,2,5,43,43]
  refine Pratt.certify (p:=73961) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=73961) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=43 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=73961) (g:=3) (r:=73960) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=73961) (g:=3) (r:=25753) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=73961) (g:=3) (r:=55987) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1331299 : Nat.Prime 1331299 := by
  let fs : List ℕ := [2,3,3,73961]
  refine Pratt.certify (p:=1331299) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1331299) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=73961 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1331299) (g:=2) (r:=1331298) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1331299) (g:=2) (r:=577563) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73961,?_⟩
      rw [Pratt.binary_pow (p:=1331299) (g:=2) (r:=262144) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert974510869 : Nat.Prime 974510869 := by
  let fs : List ℕ := [2,2,3,61,1331299]
  refine Pratt.certify (p:=974510869) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=974510869) (g:=2) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=61 ∨ q=1331299 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=974510869) (g:=2) (r:=974510868) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=974510869) (g:=2) (r:=912373128) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=974510869) (g:=2) (r:=363317613) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1331299,?_⟩
      rw [Pratt.binary_pow (p:=974510869) (g:=2) (r:=617617794) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert349 : Nat.Prime 349 := by norm_num

theorem cert491 : Nat.Prime 491 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1591582393 : Nat.Prime 1591582393 := by
  let fs : List ℕ := [2,2,2,3,3,3,43,349,491]
  refine Pratt.certify (p:=1591582393) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1591582393) (g:=5) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=43 ∨ q=349 ∨ q=491 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1591582393) (g:=5) (r:=1591582392) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1591582393) (g:=5) (r:=1008718489) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=1591582393) (g:=5) (r:=16777216) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert349,?_⟩
      rw [Pratt.binary_pow (p:=1591582393) (g:=5) (r:=518666921) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert491,?_⟩
      rw [Pratt.binary_pow (p:=1591582393) (g:=5) (r:=927143389) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert97 : Nat.Prime 97 := by norm_num

theorem cert20399 : Nat.Prime 20399 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2030149279 : Nat.Prime 2030149279 := by
  let fs : List ℕ := [2,3,3,3,19,97,20399]
  refine Pratt.certify (p:=2030149279) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2030149279) (g:=3) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=19 ∨ q=97 ∨ q=20399 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=2030149278) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=589861502) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=618116451) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert97,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=90941401) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert20399,?_⟩
      rw [Pratt.binary_pow (p:=2030149279) (g:=3) (r:=1780601521) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert163 : Nat.Prime 163 := by norm_num

theorem cert1733 : Nat.Prime 1733 := by norm_num

set_option maxRecDepth 32768 in
theorem cert55457 : Nat.Prime 55457 := by
  let fs : List ℕ := [2,2,2,2,2,1733]
  refine Pratt.certify (p:=55457) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=55457) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1733 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=55457) (g:=3) (r:=55456) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1733,?_⟩
      rw [Pratt.binary_pow (p:=55457) (g:=3) (r:=14726) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1441883 : Nat.Prime 1441883 := by
  let fs : List ℕ := [2,13,55457]
  refine Pratt.certify (p:=1441883) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1441883) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=55457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1441883) (g:=2) (r:=1441882) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=1441883) (g:=2) (r:=547731) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert55457,?_⟩
      rw [Pratt.binary_pow (p:=1441883) (g:=2) (r:=782246) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert11281292593 : Nat.Prime 11281292593 := by
  let fs : List ℕ := [2,2,2,2,3,163,1441883]
  refine Pratt.certify (p:=11281292593) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=11281292593) (g:=5) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=163 ∨ q=1441883 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=11281292593) (g:=5) (r:=11281292592) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=11281292593) (g:=5) (r:=5012914318) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert163,?_⟩
      rw [Pratt.binary_pow (p:=11281292593) (g:=5) (r:=10744421681) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1441883,?_⟩
      rw [Pratt.binary_pow (p:=11281292593) (g:=5) (r:=6708663093) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert179 : Nat.Prime 179 := by norm_num

theorem cert773 : Nat.Prime 773 := by norm_num

set_option maxRecDepth 32768 in
theorem cert58745093521 : Nat.Prime 58745093521 := by
  let fs : List ℕ := [2,2,2,2,3,5,29,61,179,773]
  refine Pratt.certify (p:=58745093521) (g:=19) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=58745093521) (g:=19) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=61 ∨ q=179 ∨ q=773 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=58745093520) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=49792440108) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=24503522696) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=40443354632) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=57618891522) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert179,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=58208222609) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert773,?_⟩
      rw [Pratt.binary_pow (p:=58745093521) (g:=19) (r:=56833696861) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert47 : Nat.Prime 47 := by norm_num

theorem cert2887 : Nat.Prime 2887 := by norm_num

theorem cert15271 : Nat.Prime 15271 := by norm_num

set_option maxRecDepth 32768 in
theorem cert165768537521 : Nat.Prime 165768537521 := by
  let fs : List ℕ := [2,2,2,2,5,47,2887,15271]
  refine Pratt.certify (p:=165768537521) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=165768537521) (g:=3) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=47 ∨ q=2887 ∨ q=15271 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=165768537520) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=68616265392) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=165734983089) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2887,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=6910349427) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert15271,?_⟩
      rw [Pratt.binary_pow (p:=165768537521) (g:=3) (r:=78255376458) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 32768 in
theorem cert197002597249 : Nat.Prime 197002597249 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,59,197,14713]
  refine Pratt.certify (p:=197002597249) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=197002597249) (g:=7) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=59 ∨ q=197 ∨ q=14713 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=197002597249) (g:=7) (r:=197002597248) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=197002597249) (g:=7) (r:=181261311599) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59,?_⟩
      rw [Pratt.binary_pow (p:=197002597249) (g:=7) (r:=102617846236) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert197,?_⟩
      rw [Pratt.binary_pow (p:=197002597249) (g:=7) (r:=154407757021) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert14713,?_⟩
      rw [Pratt.binary_pow (p:=197002597249) (g:=7) (r:=84679904707) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert223 : Nat.Prime 223 := by norm_num

theorem cert293 : Nat.Prime 293 := by norm_num

theorem cert2179 : Nat.Prime 2179 := by norm_num

set_option maxRecDepth 32768 in
theorem cert335567 : Nat.Prime 335567 := by
  let fs : List ℕ := [2,7,11,2179]
  refine Pratt.certify (p:=335567) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=335567) (g:=5) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=11 ∨ q=2179 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=335567) (g:=5) (r:=335566) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=335567) (g:=5) (r:=40583) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=335567) (g:=5) (r:=95846) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2179,?_⟩
      rw [Pratt.binary_pow (p:=335567) (g:=5) (r:=220448) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert219256122131 : Nat.Prime 219256122131 := by
  let fs : List ℕ := [2,5,223,293,335567]
  refine Pratt.certify (p:=219256122131) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=219256122131) (g:=6) (r:=1) 38 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=223 ∨ q=293 ∨ q=335567 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=219256122130) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=83775092159) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert223,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=208026254868) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert293,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=198591088661) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert335567,?_⟩
      rw [Pratt.binary_pow (p:=219256122131) (g:=6) (r:=208399723861) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert103 : Nat.Prime 103 := by norm_num

theorem cert14051 : Nat.Prime 14051 := by norm_num

set_option maxRecDepth 32768 in
theorem cert251906329 : Nat.Prime 251906329 := by
  let fs : List ℕ := [2,2,2,3,3,3,83,14051]
  refine Pratt.certify (p:=251906329) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=251906329) (g:=7) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=83 ∨ q=14051 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=251906329) (g:=7) (r:=251906328) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=251906329) (g:=7) (r:=115205509) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=251906329) (g:=7) (r:=172816262) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert14051,?_⟩
      rw [Pratt.binary_pow (p:=251906329) (g:=7) (r:=209470014) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert415141630193 : Nat.Prime 415141630193 := by
  let fs : List ℕ := [2,2,2,2,103,251906329]
  refine Pratt.certify (p:=415141630193) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=415141630193) (g:=3) (r:=1) 39 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=103 ∨ q=251906329 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=415141630193) (g:=3) (r:=415141630192) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert103,?_⟩
      rw [Pratt.binary_pow (p:=415141630193) (g:=3) (r:=64) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert251906329,?_⟩
      rw [Pratt.binary_pow (p:=415141630193) (g:=3) (r:=371407806377) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert227 : Nat.Prime 227 := by norm_num

theorem cert12239 : Nat.Prime 12239 := by norm_num

theorem cert17657 : Nat.Prime 17657 := by norm_num

set_option maxRecDepth 32768 in
theorem cert1275445943747 : Nat.Prime 1275445943747 := by
  let fs : List ℕ := [2,13,227,12239,17657]
  refine Pratt.certify (p:=1275445943747) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=1) 41 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=227 ∨ q=12239 ∨ q=17657 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=1275445943746) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=315239952175) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert227,?_⟩
      rw [Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=537351048113) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert12239,?_⟩
      rw [Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=804237427832) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17657,?_⟩
      rw [Pratt.binary_pow (p:=1275445943747) (g:=2) (r:=1261028853167) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert127 : Nat.Prime 127 := by norm_num

theorem cert337 : Nat.Prime 337 := by norm_num

theorem cert5419 : Nat.Prime 5419 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2932031007403 : Nat.Prime 2932031007403 := by
  let fs : List ℕ := [2,3,7,7,43,127,337,5419]
  refine Pratt.certify (p:=2932031007403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=43 ∨ q=127 ∨ q=337 ∨ q=5419 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=2932031007402) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=1616581872411) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=622869028911) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=2931494136491) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert127,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=1610672779439) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert337,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=1777987394008) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5419,?_⟩
      rw [Pratt.binary_pow (p:=2932031007403) (g:=3) (r:=2145654789947) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert503 : Nat.Prime 503 := by norm_num

theorem cert15643 : Nat.Prime 15643 := by norm_num

set_option maxRecDepth 32768 in
theorem cert57457 : Nat.Prime 57457 := by
  let fs : List ℕ := [2,2,2,2,3,3,3,7,19]
  refine Pratt.certify (p:=57457) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57457) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=57456) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=15995) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=39640) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=13776) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert13562889751591 : Nat.Prime 13562889751591 := by
  let fs : List ℕ := [2,3,5,503,15643,57457]
  refine Pratt.certify (p:=13562889751591) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=503 ∨ q=15643 ∨ q=57457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=13562889751590) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=4765861943083) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=601171651600) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert503,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1996861145169) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert15643,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1205480546483) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert57457,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=2259943784594) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert131 : Nat.Prime 131 := by norm_num

theorem cert1367 : Nat.Prime 1367 := by norm_num

set_option maxRecDepth 32768 in
theorem cert18717738334417 : Nat.Prime 18717738334417 := by
  let fs : List ℕ := [2,2,2,2,3,3,11,19,23,131,151,1367]
  refine Pratt.certify (p:=18717738334417) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=19 ∨ q=23 ∨ q=131 ∨ q=151 ∨ q=1367 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=18717738334416) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=1819224690458) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=6892191680092) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=12835695315599) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=17914967141951) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert131,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=12753705593516) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert151,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=18493820077975) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1367,?_⟩
      rw [Pratt.binary_pow (p:=18717738334417) (g:=5) (r:=11082255859751) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1097 : Nat.Prime 1097 := by norm_num

set_option maxRecDepth 32768 in
theorem cert67254877 : Nat.Prime 67254877 := by
  let fs : List ℕ := [2,2,3,3,13,131,1097]
  refine Pratt.certify (p:=67254877) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=67254877) (g:=2) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 ∨ q=131 ∨ q=1097 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=67254876) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=32183595) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=19873645) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert131,?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=18959693) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1097,?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=36918246) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert28059810762433 : Nat.Prime 28059810762433 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,41,53,67254877]
  refine Pratt.certify (p:=28059810762433) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=41 ∨ q=53 ∨ q=67254877 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=28059810762432) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=25962592041197) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert41,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=2428815610770) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=28059810762305) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67254877,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=27349741008203) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert18773 : Nat.Prime 18773 := by norm_num

theorem cert1013 : Nat.Prime 1013 := by norm_num

set_option maxRecDepth 32768 in
theorem cert75403 : Nat.Prime 75403 := by
  let fs : List ℕ := [2,3,3,59,71]
  refine Pratt.certify (p:=75403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=75403) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=59 ∨ q=71 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=75402) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=45096) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=31449) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=6569) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert611065913 : Nat.Prime 611065913 := by
  let fs : List ℕ := [2,2,2,1013,75403]
  refine Pratt.certify (p:=611065913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=611065913) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1013 ∨ q=75403 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=611065912) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1013,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=340408484) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert75403,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=306963438) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert206487726925483 : Nat.Prime 206487726925483 := by
  let fs : List ℕ := [2,3,3,18773,611065913]
  refine Pratt.certify (p:=206487726925483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18773 ∨ q=611065913 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=206487726925482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=2152959480421) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert18773,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=204828111120102) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert611065913,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=51630314293860) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert157 : Nat.Prime 157 := by norm_num

theorem cert719 : Nat.Prime 719 := by norm_num

theorem cert16747 : Nat.Prime 16747 := by norm_num

set_option maxRecDepth 32768 in
theorem cert3853149761 : Nat.Prime 3853149761 := by
  let fs : List ℕ := [2,2,2,2,2,2,5,719,16747]
  refine Pratt.certify (p:=3853149761) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3853149761) (g:=6) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=719 ∨ q=16747 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3853149760) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=2694843562) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert719,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=803003822) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert16747,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3140195378) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1238926361552897 : Nat.Prime 1238926361552897 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  refine Pratt.certify (p:=1238926361552897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1) 51 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=3853149761 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1238926361552896) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert157,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=196133765836405) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3853149761,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=437771075092802) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert449 : Nat.Prime 449 := by norm_num

theorem cert181 : Nat.Prime 181 := by norm_num

theorem cert823 : Nat.Prime 823 := by norm_num

set_option maxRecDepth 32768 in
theorem cert52673 : Nat.Prime 52673 := by
  let fs : List ℕ := [2,2,2,2,2,2,823]
  refine Pratt.certify (p:=52673) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=52673) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=823 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=52672) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert823,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=26011) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1896229 : Nat.Prime 1896229 := by
  let fs : List ℕ := [2,2,3,3,52673]
  refine Pratt.certify (p:=1896229) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1896229) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=52673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1896228) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1634291) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert52673,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=137776) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert18533742247 : Nat.Prime 18533742247 := by
  let fs : List ℕ := [2,3,3,3,181,1896229]
  refine Pratt.certify (p:=18533742247) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18533742247) (g:=6) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=1896229 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=18533742246) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=17436423204) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert181,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=4318986892) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1896229,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=16378712013) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert116503103764643 : Nat.Prime 116503103764643 := by
  let fs : List ℕ := [2,7,449,18533742247]
  refine Pratt.certify (p:=116503103764643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=449 ∨ q=18533742247 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=116503103764642) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=10593569056013) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert449,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=12829831376547) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert18533742247,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=65489195555553) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert59649589127497217 : Nat.Prime 59649589127497217 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,116503103764643]
  refine Pratt.certify (p:=59649589127497217) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=116503103764643 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=59649589127497216) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert116503103764643,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=20416608684428934) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1321 : Nat.Prime 1321 := by norm_num

set_option maxRecDepth 32768 in
theorem cert768614336404564651 : Nat.Prime 768614336404564651 := by
  let fs : List ℕ := [2,3,5,5,7,11,13,31,41,61,151,331,1321]
  refine Pratt.certify (p:=768614336404564651) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=1) 60 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=31 ∨ q=41 ∨ q=61 ∨ q=151 ∨ q=331 ∨ q=1321 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=768614336404564650) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=243065045915817725) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=754529885435533861) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=3782361620868430) 57 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=258177292182522579) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=89030510150922805) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=478446363355159889) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert41,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=16212047901619696) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert61,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=759607137149823659) 54 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert151,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=273041510166617890) 53 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert331,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=106391769181428972) 52 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1321,?_⟩
      rw [Pratt.binary_pow (p:=768614336404564651) (g:=3) (r:=348054768387184126) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert79 : Nat.Prime 79 := by norm_num

theorem cert2731 : Nat.Prime 2731 := by norm_num

theorem cert8191 : Nat.Prime 8191 := by norm_num

theorem cert389 : Nat.Prime 389 := by norm_num

set_option maxRecDepth 32768 in
theorem cert121369 : Nat.Prime 121369 := by
  let fs : List ℕ := [2,2,2,3,13,389]
  refine Pratt.certify (p:=121369) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=121369) (g:=7) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 ∨ q=389 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=121369) (g:=7) (r:=121368) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=121369) (g:=7) (r:=113176) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=121369) (g:=7) (r:=32768) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert389,?_⟩
      rw [Pratt.binary_pow (p:=121369) (g:=7) (r:=85830) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert22366891 : Nat.Prime 22366891 := by
  let fs : List ℕ := [2,3,3,5,7,13,2731]
  refine Pratt.certify (p:=22366891) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=22366891) (g:=3) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=13 ∨ q=2731 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=22366890) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=8191) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=22157401) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=13852865) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=20269739) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2731,?_⟩
      rw [Pratt.binary_pow (p:=22366891) (g:=3) (r:=10132425) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  let fs : List ℕ := [2,3,7,79,2731,8191,121369,22366891]
  refine Pratt.certify (p:=201487636602438195784363) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=1) 78 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=79 ∨ q=2731 ∨ q=8191 ∨ q=121369 ∨ q=22366891 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=201487636602438195784362) 77 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=174764665359156168207072) 76 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=29273057550190743161093) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert79,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=201487636602438195783851) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2731,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=201259714364220629927590) 66 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8191,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=14751952106037037567816) 65 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert121369,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=34935602779351748259168) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert22366891,?_⟩
      rw [Pratt.binary_pow (p:=201487636602438195784363) (g:=3) (r:=59199625598676820678420) 54 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert101 : Nat.Prime 101 := by norm_num

theorem cert601 : Nat.Prime 601 := by norm_num

theorem cert1801 : Nat.Prime 1801 := by norm_num

theorem cert4051 : Nat.Prime 4051 := by norm_num

theorem cert8101 : Nat.Prime 8101 := by norm_num

set_option maxRecDepth 32768 in
theorem cert268501 : Nat.Prime 268501 := by
  let fs : List ℕ := [2,2,3,5,5,5,179]
  refine Pratt.certify (p:=268501) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=268501) (g:=6) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=179 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=268501) (g:=6) (r:=268500) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=268501) (g:=6) (r:=56651) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=268501) (g:=6) (r:=243073) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert179,?_⟩
      rw [Pratt.binary_pow (p:=268501) (g:=6) (r:=153973) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 := by
  let fs : List ℕ := [2,5,5,5,11,31,41,101,251,601,1801,4051,8101,268501]
  refine Pratt.certify (p:=845100400152152934331135470251) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=1) 100 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=31 ∨ q=41 ∨ q=101 ∨ q=251 ∨ q=601 ∨ q=1801 ∨ q=4051 ∨ q=8101 ∨ q=268501 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=845100400152152934331135470250) 99 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=262235513280179507202218746463) 98 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=643575463884633856536890059931) 96 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=397238571030998904916109490708) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert41,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=378774382257504293065163714098) 95 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=845100400152152934331101915819) 93 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert251,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=486017372309480382572060270590) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert601,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=329185655697627947999692254908) 91 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1801,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=146795240610035330108268443054) 89 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4051,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=301830993492707295756446867204) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8101,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=645687928776479073429150328768) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert268501,?_⟩
      rw [Pratt.binary_pow (p:=845100400152152934331135470251) (g:=6) (r:=592269414167863919831068676721) 82 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 32768 in
theorem cert92737 : Nat.Prime 92737 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,3,7,23]
  refine Pratt.certify (p:=92737) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=92737) (g:=5) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=23 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=92737) (g:=5) (r:=92736) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=92737) (g:=5) (r:=35798) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=92737) (g:=5) (r:=8173) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=92737) (g:=5) (r:=1674) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1289 : Nat.Prime 1289 := by norm_num

set_option maxRecDepth 32768 in
theorem cert649657 : Nat.Prime 649657 := by
  let fs : List ℕ := [2,2,2,3,3,7,1289]
  refine Pratt.certify (p:=649657) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=649657) (g:=5) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=1289 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=649657) (g:=5) (r:=649656) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=649657) (g:=5) (r:=501475) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=649657) (g:=5) (r:=113858) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1289,?_⟩
      rw [Pratt.binary_pow (p:=649657) (g:=5) (r:=618205) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert174763 : Nat.Prime 174763 := by
  let fs : List ℕ := [2,3,3,7,19,73]
  refine Pratt.certify (p:=174763) (g:=17) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=174763) (g:=17) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=73 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=174763) (g:=17) (r:=174762) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=174763) (g:=17) (r:=91079) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=174763) (g:=17) (r:=101386) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=174763) (g:=17) (r:=174755) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=174763) (g:=17) (r:=119245) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert699053 : Nat.Prime 699053 := by
  let fs : List ℕ := [2,2,174763]
  refine Pratt.certify (p:=699053) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=699053) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=174763 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=699053) (g:=2) (r:=699052) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert174763,?_⟩
      rw [Pratt.binary_pow (p:=699053) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert77158673929 : Nat.Prime 77158673929 := by
  let fs : List ℕ := [2,2,2,3,3,3,7,73,699053]
  refine Pratt.certify (p:=77158673929) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=77158673929) (g:=11) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=73 ∨ q=699053 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=77158673928) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=2097151) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=8589930496) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=73884964140) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert699053,?_⟩
      rw [Pratt.binary_pow (p:=77158673929) (g:=11) (r:=43682531219) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  let fs : List ℕ := [2,3,3,7,7,19,43,73,127,337,5419,92737,649657,77158673929]
  refine Pratt.certify (p:=56713727820156410577229101238628035243) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=1) 126 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=43 ∨ q=73 ∨ q=127 ∨ q=337 ∨ q=5419 ∨ q=92737 ∨ q=649657 ∨ q=77158673929 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=56713727820156410577229101238628035242) 125 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=13898838222708156118891936879880683890) 124 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=22413134788282663057132454040641006030) 123 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=21686871186406268342679139743340261140) 122 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert43,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=48481389567981860097400250027525513468) 120 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=54360113558161921598803107142848346327) 120 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert127,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=1024) 119 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert337,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=16262741045374821133307621766389701814) 118 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5419,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=47545762000174170391976693409797500763) 114 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert92737,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=25499935037649012188329682365827475352) 109 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert649657,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=31216958263131545345602498431503910922) 107 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert77158673929,?_⟩
      rw [Pratt.binary_pow (p:=56713727820156410577229101238628035243) (g:=3) (r:=4890363098866336102523420127418625199) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert167 : Nat.Prime 167 := by norm_num

theorem cert499 : Nat.Prime 499 := by norm_num

theorem cert1163 : Nat.Prime 1163 := by norm_num

theorem cert2657 : Nat.Prime 2657 := by norm_num

set_option maxRecDepth 32768 in
theorem cert155377 : Nat.Prime 155377 := by
  let fs : List ℕ := [2,2,2,2,3,3,13,83]
  refine Pratt.certify (p:=155377) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=155377) (g:=5) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 ∨ q=83 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=155377) (g:=5) (r:=155376) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=155377) (g:=5) (r:=65237) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=155377) (g:=5) (r:=144302) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=155377) (g:=5) (r:=256) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2711 : Nat.Prime 2711 := by norm_num

set_option maxRecDepth 32768 in
theorem cert623531 : Nat.Prime 623531 := by
  let fs : List ℕ := [2,5,23,2711]
  refine Pratt.certify (p:=623531) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=623531) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=23 ∨ q=2711 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=623531) (g:=2) (r:=623530) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=623531) (g:=2) (r:=213979) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=623531) (g:=2) (r:=342640) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2711,?_⟩
      rw [Pratt.binary_pow (p:=623531) (g:=2) (r:=194322) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1247063 : Nat.Prime 1247063 := by
  let fs : List ℕ := [2,623531]
  refine Pratt.certify (p:=1247063) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1247063) (g:=5) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=623531 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1247063) (g:=5) (r:=1247062) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert623531,?_⟩
      rw [Pratt.binary_pow (p:=1247063) (g:=5) (r:=25) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert13455809771 : Nat.Prime 13455809771 := by
  let fs : List ℕ := [2,5,13,83,1247063]
  refine Pratt.certify (p:=13455809771) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=13 ∨ q=83 ∨ q=1247063 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=13455809770) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1965912534) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=3658939577) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=1932386723) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1247063,?_⟩
      rw [Pratt.binary_pow (p:=13455809771) (g:=6) (r:=2765812487) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert383 : Nat.Prime 383 := by norm_num

theorem cert4049 : Nat.Prime 4049 := by norm_num

theorem cert379 : Nat.Prime 379 := by norm_num

theorem cert8963 : Nat.Prime 8963 := by norm_num

set_option maxRecDepth 32768 in
theorem cert19628971 : Nat.Prime 19628971 := by
  let fs : List ℕ := [2,3,5,73,8963]
  refine Pratt.certify (p:=19628971) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=19628971) (g:=2) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=73 ∨ q=8963 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=19628970) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=18267651) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=2329197) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=7078272) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert8963,?_⟩
      rw [Pratt.binary_pow (p:=19628971) (g:=2) (r:=1598816) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert2812085643403 : Nat.Prime 2812085643403 := by
  let fs : List ℕ := [2,3,3,3,7,379,19628971]
  refine Pratt.certify (p:=2812085643403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=379 ∨ q=19628971 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2812085643402) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1861256251728) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2411702389629) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert379,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=1756790367693) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19628971,?_⟩
      rw [Pratt.binary_pow (p:=2812085643403) (g:=3) (r:=2629013928282) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert11248342573613 : Nat.Prime 11248342573613 := by
  let fs : List ℕ := [2,2,2812085643403]
  refine Pratt.certify (p:=11248342573613) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2812085643403 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=11248342573612) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2812085643403,?_⟩
      rw [Pratt.binary_pow (p:=11248342573613) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  let fs : List ℕ := [2,2,2,5,83,383,4049,11248342573613]
  refine Pratt.certify (p:=57912614113275649087721) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=1) 76 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=83 ∨ q=383 ∨ q=4049 ∨ q=11248342573613 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=57912614113275649087720) 75 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=2789656255697642251826) 74 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert83,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=2048) 70 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert383,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=13840262541632795827357) 68 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4049,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=49137993049991644527724) 64 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11248342573613,?_⟩
      rw [Pratt.binary_pow (p:=57912614113275649087721) (g:=6) (r:=12190088266157509011350) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 := by
  let fs : List ℕ := [2,167,499,1163,2657,155377,13455809771,57912614113275649087721]
  refine Pratt.certify (p:=62357403192785191176690552862561408838653121833643) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=1) 166 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=167 ∨ q=499 ∨ q=1163 ∨ q=2657 ∨ q=155377 ∨ q=13455809771 ∨ q=57912614113275649087721 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=62357403192785191176690552862561408838653121833642) 165 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert167,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=4722366482869645213696) 159 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert499,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=5654690063819526687114185670138774069384207763612) 157 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1163,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=52975413414649427173654278002932500914073322812877) 156 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2657,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=19479191169619287166628604435995117003532175761136) 155 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert155377,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=25099234347126700213636254703795719764041584271199) 149 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13455809771,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=19230407800519824566556629448312403520362982478802) 132 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert57912614113275649087721,?_⟩
      rw [Pratt.binary_pow (p:=62357403192785191176690552862561408838653121833643) (g:=5) (r:=13225062437438194656646142161181233982784987732573) 90 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert191 : Nat.Prime 191 := by norm_num

theorem cert2281 : Nat.Prime 2281 := by norm_num

set_option maxRecDepth 32768 in
theorem cert524287 : Nat.Prime 524287 := by
  let fs : List ℕ := [2,3,3,3,7,19,73]
  refine Pratt.certify (p:=524287) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=524287) (g:=3) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=73 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=524287) (g:=3) (r:=524286) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=524287) (g:=3) (r:=69492) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=524287) (g:=3) (r:=255704) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=524287) (g:=3) (r:=256) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=524287) (g:=3) (r:=117005) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2531 : Nat.Prime 2531 := by norm_num

set_option maxRecDepth 32768 in
theorem cert420778751 : Nat.Prime 420778751 := by
  let fs : List ℕ := [2,5,5,5,5,7,19,2531]
  refine Pratt.certify (p:=420778751) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=420778751) (g:=7) (r:=1) 29 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=2531 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=420778751) (g:=7) (r:=420778750) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=420778751) (g:=7) (r:=524288) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=420778751) (g:=7) (r:=201341668) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=420778751) (g:=7) (r:=33554432) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2531,?_⟩
      rw [Pratt.binary_pow (p:=420778751) (g:=7) (r:=152440542) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert2216897 : Nat.Prime 2216897 := by
  let fs : List ℕ := [2,2,2,2,2,2,11,47,67]
  refine Pratt.certify (p:=2216897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2216897) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=47 ∨ q=67 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2216897) (g:=3) (r:=2216896) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=2216897) (g:=3) (r:=647866) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=2216897) (g:=3) (r:=1008828) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=2216897) (g:=3) (r:=952742) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert17735177 : Nat.Prime 17735177 := by
  let fs : List ℕ := [2,2,2,2216897]
  refine Pratt.certify (p:=17735177) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=17735177) (g:=3) (r:=1) 25 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2216897 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=17735177) (g:=3) (r:=17735176) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2216897,?_⟩
      rw [Pratt.binary_pow (p:=17735177) (g:=3) (r:=6561) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert30327152671 : Nat.Prime 30327152671 := by
  let fs : List ℕ := [2,3,3,5,19,17735177]
  refine Pratt.certify (p:=30327152671) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=30327152671) (g:=3) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=19 ∨ q=17735177 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=30327152671) (g:=3) (r:=30327152670) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=30327152671) (g:=3) (r:=29604117504) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=30327152671) (g:=3) (r:=12694515794) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=30327152671) (g:=3) (r:=1666875589) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17735177,?_⟩
      rw [Pratt.binary_pow (p:=30327152671) (g:=3) (r:=28134759737) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert1153 : Nat.Prime 1153 := by norm_num

set_option maxRecDepth 32768 in
theorem cert59957 : Nat.Prime 59957 := by
  let fs : List ℕ := [2,2,13,1153]
  refine Pratt.certify (p:=59957) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59957) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=1153 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=59957) (g:=2) (r:=59956) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=59957) (g:=2) (r:=19243) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1153,?_⟩
      rw [Pratt.binary_pow (p:=59957) (g:=2) (r:=21148) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert983 : Nat.Prime 983 := by norm_num

set_option maxRecDepth 32768 in
theorem cert414991 : Nat.Prime 414991 := by
  let fs : List ℕ := [2,3,3,3,5,29,53]
  refine Pratt.certify (p:=414991) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=414991) (g:=6) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=53 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=414991) (g:=6) (r:=414990) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=414991) (g:=6) (r:=335071) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=414991) (g:=6) (r:=195962) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29,?_⟩
      rw [Pratt.binary_pow (p:=414991) (g:=6) (r:=237243) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=414991) (g:=6) (r:=346465) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert2489947 : Nat.Prime 2489947 := by
  let fs : List ℕ := [2,3,414991]
  refine Pratt.certify (p:=2489947) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2489947) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=414991 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2489947) (g:=3) (r:=2489946) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2489947) (g:=3) (r:=119331) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert414991,?_⟩
      rw [Pratt.binary_pow (p:=2489947) (g:=3) (r:=729) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert88114244437 : Nat.Prime 88114244437 := by
  let fs : List ℕ := [2,2,3,3,983,2489947]
  refine Pratt.certify (p:=88114244437) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=88114244437) (g:=2) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=983 ∨ q=2489947 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=88114244437) (g:=2) (r:=88114244436) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=88114244437) (g:=2) (r:=21612683043) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert983,?_⟩
      rw [Pratt.binary_pow (p:=88114244437) (g:=2) (r:=17822603986) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2489947,?_⟩
      rw [Pratt.binary_pow (p:=88114244437) (g:=2) (r:=82355390884) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert3011347479614249131 : Nat.Prime 3011347479614249131 := by
  let fs : List ℕ := [2,3,5,19,59957,88114244437]
  refine Pratt.certify (p:=3011347479614249131) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=1) 62 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=19 ∨ q=59957 ∨ q=88114244437 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=3011347479614249130) 61 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=2895214250005825179) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=2867232291538393259) 60 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=1433616283207887958) 58 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert59957,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=2607332680629660854) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert88114244437,?_⟩
      rw [Pratt.binary_pow (p:=3011347479614249131) (g:=11) (r:=1746373792546638637) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 := by
  let fs : List ℕ := [2,11,31,191,2281,174763,524287,420778751,30327152671,3011347479614249131]
  refine Pratt.certify (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=1) 190 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=31 ∨ q=191 ∨ q=2281 ∨ q=174763 ∨ q=524287 ∨ q=420778751 ∨ q=30327152671 ∨ q=3011347479614249131 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=1046183622564446793972631570534611069350392574077339085482) 189 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=392627861128721398270385662931499492095119081969670164202) 186 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=668720009492427274422763613743367331285779503336716402562) 185 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert191,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=1046183622564446793972631570534611069350383566878084344491) 182 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2281,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=499429585860639984181308667942268674119909093647835184918) 179 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert174763,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=248040500576282970343340937908980153625899322235683007836) 172 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert524287,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=294798488655519398464719949555363020029762437035584062431) 171 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert420778751,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=878592421611204831865755714371582403555501104121970642104) 161 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert30327152671,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=789307095480842102922449012624163433968993390143946051487) 155 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3011347479614249131,?_⟩
      rw [Pratt.binary_pow (p:=1046183622564446793972631570534611069350392574077339085483) (g:=5) (r:=736362618765011735680597310066553278420759964667086924968) 129 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert199 : Nat.Prime 199 := by norm_num

theorem cert5347 : Nat.Prime 5347 := by norm_num

theorem cert20857 : Nat.Prime 20857 := by norm_num

set_option maxRecDepth 32768 in
theorem cert153649 : Nat.Prime 153649 := by
  let fs : List ℕ := [2,2,2,2,3,3,11,97]
  refine Pratt.certify (p:=153649) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=153649) (g:=7) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=97 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=153649) (g:=7) (r:=153648) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=153649) (g:=7) (r:=120050) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=153649) (g:=7) (r:=130243) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert97,?_⟩
      rw [Pratt.binary_pow (p:=153649) (g:=7) (r:=24971) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert599479 : Nat.Prime 599479 := by
  let fs : List ℕ := [2,3,11,31,293]
  refine Pratt.certify (p:=599479) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=599479) (g:=6) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=31 ∨ q=293 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=599479) (g:=6) (r:=599478) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=599479) (g:=6) (r:=2048) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=599479) (g:=6) (r:=32768) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=599479) (g:=6) (r:=51635) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert293,?_⟩
      rw [Pratt.binary_pow (p:=599479) (g:=6) (r:=555050) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert757 : Nat.Prime 757 := by norm_num

theorem cert1451 : Nat.Prime 1451 := by norm_num

set_option maxRecDepth 32768 in
theorem cert220553 : Nat.Prime 220553 := by
  let fs : List ℕ := [2,2,2,19,1451]
  refine Pratt.certify (p:=220553) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=220553) (g:=3) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=19 ∨ q=1451 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=220553) (g:=3) (r:=220552) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=220553) (g:=3) (r:=125273) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1451,?_⟩
      rw [Pratt.binary_pow (p:=220553) (g:=3) (r:=110101) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert33057806959 : Nat.Prime 33057806959 := by
  let fs : List ℕ := [2,3,3,11,757,220553]
  refine Pratt.certify (p:=33057806959) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=33057806959) (g:=3) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=757 ∨ q=220553 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=33057806959) (g:=3) (r:=33057806958) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=33057806959) (g:=3) (r:=24467872366) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=33057806959) (g:=3) (r:=27851839265) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert757,?_⟩
      rw [Pratt.binary_pow (p:=33057806959) (g:=3) (r:=26031839672) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert220553,?_⟩
      rw [Pratt.binary_pow (p:=33057806959) (g:=3) (r:=25789327052) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert29527 : Nat.Prime 29527 := by norm_num

set_option maxRecDepth 32768 in
theorem cert81197 : Nat.Prime 81197 := by
  let fs : List ℕ := [2,2,53,383]
  refine Pratt.certify (p:=81197) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=81197) (g:=2) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=53 ∨ q=383 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=81197) (g:=2) (r:=81196) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert53,?_⟩
      rw [Pratt.binary_pow (p:=81197) (g:=2) (r:=55423) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert383,?_⟩
      rw [Pratt.binary_pow (p:=81197) (g:=2) (r:=64180) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert71925114571 : Nat.Prime 71925114571 := by
  let fs : List ℕ := [2,3,5,29527,81197]
  refine Pratt.certify (p:=71925114571) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=71925114571) (g:=2) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29527 ∨ q=81197 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=71925114571) (g:=2) (r:=71925114570) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=71925114571) (g:=2) (r:=27391352207) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=71925114571) (g:=2) (r:=62063425361) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert29527,?_⟩
      rw [Pratt.binary_pow (p:=71925114571) (g:=2) (r:=36912035711) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert81197,?_⟩
      rw [Pratt.binary_pow (p:=71925114571) (g:=2) (r:=49506324629) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert242099935645987 : Nat.Prime 242099935645987 := by
  let fs : List ℕ := [2,3,3,11,17,71925114571]
  refine Pratt.certify (p:=242099935645987) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=11 ∨ q=17 ∨ q=71925114571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=242099935645986) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=8589934591) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=206915563557155) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=22459685976768) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71925114571,?_⟩
      rw [Pratt.binary_pow (p:=242099935645987) (g:=3) (r:=186518681366362) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 := by
  let fs : List ℕ := [2,3,3,7,19,23,67,73,89,199,683,5347,20857,153649,599479,33057806959,242099935645987]
  refine Pratt.certify (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=1) 198 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=23 ∨ q=67 ∨ q=73 ∨ q=89 ∨ q=199 ∨ q=683 ∨ q=5347 ∨ q=20857 ∨ q=153649 ∨ q=599479 ∨ q=33057806959 ∨ q=242099935645987 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=267823007376498379256993682056860433753700498963798805883562) 197 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=36815630904361092209737552665730480048115022627703598762214) 196 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=35841102619207590198090187545676964691858178623229566806001) 195 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=162098122350280735903543769103673941662665441846796661083647) 194 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=195532894955455271964375805556984722262820899210836174133337) 193 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert67,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=260787608071257689816131188533459492786583181793112352135733) 192 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=150544755313019000406909592466338531119743569782765107761804) 192 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert89,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=5680635253290054345291260478285785844830877650939100096637) 191 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert199,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=267823007376498379256993682056857957873621928203249007635115) 190 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert683,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=185153421977849516207155827680995619890575121291734573585466) 188 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5347,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=199159830018987509148482917892068975782819560271144571588453) 186 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert20857,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=103660928210981162444432134853328150874384371914374611179862) 184 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert153649,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=177853284999206938881933068304342199059216080115207607613387) 181 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert599479,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=137372747932667430846820751479819210735751035080487091239719) 179 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert33057806959,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=183884872936239850816029887793344150731632215969868119171573) 163 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert242099935645987,?_⟩
      rw [Pratt.binary_pow (p:=267823007376498379256993682056860433753700498963798805883563) (g:=3) (r:=57029675977955819176377809079584485433380302731697421519818) 150 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2029 : Nat.Prime 2029 := by norm_num

theorem cert23327 : Nat.Prime 23327 := by norm_num

set_option maxRecDepth 32768 in
theorem cert606503 : Nat.Prime 606503 := by
  let fs : List ℕ := [2,13,23327]
  refine Pratt.certify (p:=606503) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=606503) (g:=5) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=23327 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=606503) (g:=5) (r:=606502) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert13,?_⟩
      rw [Pratt.binary_pow (p:=606503) (g:=5) (r:=49715) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23327,?_⟩
      rw [Pratt.binary_pow (p:=606503) (g:=5) (r:=205660) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert149 : Nat.Prime 149 := by norm_num

theorem cert1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
theorem cert4835539 : Nat.Prime 4835539 := by
  let fs : List ℕ := [2,3,3,3,3,19,1571]
  refine Pratt.certify (p:=4835539) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4835539) (g:=2) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=19 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=4835539) (g:=2) (r:=4835538) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=4835539) (g:=2) (r:=1537163) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=4835539) (g:=2) (r:=1019673) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1571,?_⟩
      rw [Pratt.binary_pow (p:=4835539) (g:=2) (r:=156161) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1440990623 : Nat.Prime 1440990623 := by
  let fs : List ℕ := [2,149,4835539]
  refine Pratt.certify (p:=1440990623) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1440990623) (g:=5) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=149 ∨ q=4835539 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1440990623) (g:=5) (r:=1440990622) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert149,?_⟩
      rw [Pratt.binary_pow (p:=1440990623) (g:=5) (r:=767293013) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert4835539,?_⟩
      rw [Pratt.binary_pow (p:=1440990623) (g:=5) (r:=1250260208) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert2003 : Nat.Prime 2003 := by norm_num

theorem cert271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 32768 in
theorem cert6349531 : Nat.Prime 6349531 := by
  let fs : List ℕ := [2,3,5,11,71,271]
  refine Pratt.certify (p:=6349531) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=6349531) (g:=3) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=71 ∨ q=271 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=6349530) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=1430647) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=339496) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert11,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=5060046) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert71,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=1409289) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert271,?_⟩
      rw [Pratt.binary_pow (p:=6349531) (g:=3) (r:=3936966) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert101592497 : Nat.Prime 101592497 := by
  let fs : List ℕ := [2,2,2,2,6349531]
  refine Pratt.certify (p:=101592497) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=101592497) (g:=3) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=6349531 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=101592497) (g:=3) (r:=101592496) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert6349531,?_⟩
      rw [Pratt.binary_pow (p:=101592497) (g:=3) (r:=43046721) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert56688613327 : Nat.Prime 56688613327 := by
  let fs : List ℕ := [2,3,3,31,101592497]
  refine Pratt.certify (p:=56688613327) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=56688613327) (g:=3) (r:=1) 36 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=31 ∨ q=101592497 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=56688613327) (g:=3) (r:=56688613326) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=56688613327) (g:=3) (r:=56681514300) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert31,?_⟩
      rw [Pratt.binary_pow (p:=56688613327) (g:=3) (r:=42773606571) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert101592497,?_⟩
      rw [Pratt.binary_pow (p:=56688613327) (g:=3) (r:=48392896552) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert37 : Nat.Prime 37 := by norm_num

theorem cert14867 : Nat.Prime 14867 := by norm_num

set_option maxRecDepth 32768 in
theorem cert247446349 : Nat.Prime 247446349 := by
  let fs : List ℕ := [2,2,3,19,73,14867]
  refine Pratt.certify (p:=247446349) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=247446349) (g:=2) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=19 ∨ q=73 ∨ q=14867 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=247446349) (g:=2) (r:=247446348) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=247446349) (g:=2) (r:=49335819) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=247446349) (g:=2) (r:=32217834) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert73,?_⟩
      rw [Pratt.binary_pow (p:=247446349) (g:=2) (r:=143027188) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert14867,?_⟩
      rw [Pratt.binary_pow (p:=247446349) (g:=2) (r:=200623531) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem cert21821 : Nat.Prime 21821 := by norm_num

set_option maxRecDepth 32768 in
theorem cert2749447 : Nat.Prime 2749447 := by
  let fs : List ℕ := [2,3,3,7,21821]
  refine Pratt.certify (p:=2749447) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2749447) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=21821 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=2749447) (g:=3) (r:=2749446) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=2749447) (g:=3) (r:=1166824) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=2749447) (g:=3) (r:=363273) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert21821,?_⟩
      rw [Pratt.binary_pow (p:=2749447) (g:=3) (r:=1789736) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert609216967367 : Nat.Prime 609216967367 := by
  let fs : List ℕ := [2,7,7,7,17,19,2749447]
  refine Pratt.certify (p:=609216967367) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=609216967367) (g:=5) (r:=1) 40 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=17 ∨ q=19 ∨ q=2749447 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=609216967367) (g:=5) (r:=609216967366) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=609216967367) (g:=5) (r:=221589095278) 37 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert17,?_⟩
      rw [Pratt.binary_pow (p:=609216967367) (g:=5) (r:=580100085845) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert19,?_⟩
      rw [Pratt.binary_pow (p:=609216967367) (g:=5) (r:=211257592941) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2749447,?_⟩
      rw [Pratt.binary_pow (p:=609216967367) (g:=5) (r:=229700245133) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert436199348634773 : Nat.Prime 436199348634773 := by
  let fs : List ℕ := [2,2,179,609216967367]
  refine Pratt.certify (p:=436199348634773) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=436199348634773) (g:=2) (r:=1) 49 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=179 ∨ q=609216967367 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=436199348634773) (g:=2) (r:=436199348634772) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert179,?_⟩
      rw [Pratt.binary_pow (p:=436199348634773) (g:=2) (r:=2401681859394) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert609216967367,?_⟩
      rw [Pratt.binary_pow (p:=436199348634773) (g:=2) (r:=298200398616423) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert1511103107581937986112879 : Nat.Prime 1511103107581937986112879 := by
  let fs : List ℕ := [2,7,247446349,436199348634773]
  refine Pratt.certify (p:=1511103107581937986112879) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1511103107581937986112879) (g:=11) (r:=1) 81 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=247446349 ∨ q=436199348634773 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=1511103107581937986112879) (g:=11) (r:=1511103107581937986112878) 80 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert7,?_⟩
      rw [Pratt.binary_pow (p:=1511103107581937986112879) (g:=11) (r:=460950680804557974361795) 78 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert247446349,?_⟩
      rw [Pratt.binary_pow (p:=1511103107581937986112879) (g:=11) (r:=610167397158692118316141) 53 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert436199348634773,?_⟩
      rw [Pratt.binary_pow (p:=1511103107581937986112879) (g:=11) (r:=120463558342953739013230) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert5143794978208916904728240117 : Nat.Prime 5143794978208916904728240117 := by
  let fs : List ℕ := [2,2,23,37,1511103107581937986112879]
  refine Pratt.certify (p:=5143794978208916904728240117) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5143794978208916904728240117) (g:=3) (r:=1) 93 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=23 ∨ q=37 ∨ q=1511103107581937986112879 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5143794978208916904728240117) (g:=3) (r:=5143794978208916904728240116) 92 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=5143794978208916904728240117) (g:=3) (r:=2226169550635159783310716884) 88 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert37,?_⟩
      rw [Pratt.binary_pow (p:=5143794978208916904728240117) (g:=3) (r:=1601215914027140419260221347) 87 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1511103107581937986112879,?_⟩
      rw [Pratt.binary_pow (p:=5143794978208916904728240117) (g:=3) (r:=4496422430717169094377880610) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert146015998229939627978883160681418486308944251 : Nat.Prime 146015998229939627978883160681418486308944251 := by
  let fs : List ℕ := [2,5,5,5,2003,56688613327,5143794978208916904728240117]
  refine Pratt.certify (p:=146015998229939627978883160681418486308944251) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=1) 147 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=2003 ∨ q=56688613327 ∨ q=5143794978208916904728240117 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=146015998229939627978883160681418486308944250) 146 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5,?_⟩
      rw [Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=128541415315834180276980018284152919629514606) 145 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2003,?_⟩
      rw [Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=72035792006293026805288594002771223064317851) 136 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert56688613327,?_⟩
      rw [Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=4737532898736143591993391610866191804215572) 111 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert5143794978208916904728240117,?_⟩
      rw [Pratt.binary_pow (p:=146015998229939627978883160681418486308944251) (g:=2) (r:=138564684047536938808248648511734732808035096) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
theorem cert5058345723951854688505665428846313806490903121677364358901199128608233 : Nat.Prime 5058345723951854688505665428846313806490903121677364358901199128608233 := by
  let fs : List ℕ := [2,2,2,3,3,23,47,251,2029,606503,1440990623,146015998229939627978883160681418486308944251]
  refine Pratt.certify (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=1) 232 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=23 ∨ q=47 ∨ q=251 ∨ q=2029 ∨ q=606503 ∨ q=1440990623 ∨ q=146015998229939627978883160681418486308944251 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨cert2,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=5058345723951854688505665428846313806490903121677364358901199128608232) 231 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert3,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=2329080120938506167288501604742407101342072204630401437739427642974814) 230 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert23,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=3908249051212443399618385247990534420549278356392046218277079199602891) 228 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert47,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=4032869842563142173016407082213180924584926502205912793057856133535013) 226 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert251,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=64) 224 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert2029,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=2973730002865523190255823240433498082752530988260811817314931826400629) 221 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert606503,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=230010574883149818292046955125773970990722244586814435691538092859337) 213 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert1440990623,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=2852693102078470318167553810254039084640113561126390942166604992683365) 202 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨cert146015998229939627978883160681418486308944251,?_⟩
      rw [Pratt.binary_pow (p:=5058345723951854688505665428846313806490903121677364358901199128608233) (g:=15) (r:=685603760622481544593386575310099995518085269614772858651669395986709) 85 (by decide +kernel) (by decide +kernel)]
      decide +kernel

end OMA.Thirteen31Check.Certs

/- Exact successor obstructions for odd multiples of each displayed index. -/
namespace OMA.Thirteen31Check
open Finset Certs

private theorem no7 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*7)≠7 := by
  intro residue
  have h0 := seed_mem pr bal cert43 (by decide) (odd_seed residue (by decide +kernel : 43∣2^7+1))
  exact (pr _ h0).2.2.2.2.1 rfl

private theorem no8 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*8)≠8 := by
  intro residue
  have h0 := seed_mem pr bal cert257 (by decide) (odd_seed residue (by decide +kernel : 257∣2^8+1))
  have h1 := child_mem pr bal cert43 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.1 rfl

private theorem no23 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*23)≠23 := by
  intro residue
  have h0 := seed_mem pr bal cert2796203 (by decide) (odd_seed residue (by decide +kernel : 2796203∣2^23+1))
  have h1 := child_mem pr bal cert43 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.1 rfl

private theorem no31 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*31)≠31 := by
  intro residue
  have h0 := seed_mem pr bal cert715827883 (by decide) (odd_seed residue (by decide +kernel : 715827883∣2^31+1))
  have h1 := child_mem pr bal cert59 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no43 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*43)≠43 := by
  intro residue
  have h0 := seed_mem pr bal cert2932031007403 (by decide) (odd_seed residue (by decide +kernel : 2932031007403∣2^43+1))
  have h1 := child_mem pr bal cert83 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert7 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no47 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*47)≠47 := by
  intro residue
  have h0 := seed_mem pr bal cert165768537521 (by decide) (odd_seed residue (by decide +kernel : 165768537521∣2^47+1))
  have h1 := child_mem pr bal cert7 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no53 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*53)≠53 := by
  intro residue
  have h0 := seed_mem pr bal cert28059810762433 (by decide) (odd_seed residue (by decide +kernel : 28059810762433∣2^53+1))
  have h1 := child_mem pr bal cert1275445943747 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert29 (by decide) h1 (by decide)
  have h3 := child_mem pr bal cert5 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2.2 (by decide)

private theorem no61 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*61)≠61 := by
  intro residue
  have h0 := seed_mem pr bal cert768614336404564651 (by decide) (odd_seed residue (by decide +kernel : 768614336404564651∣2^61+1))
  have h1 := child_mem pr bal cert2833 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert13 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no71 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*71)≠71 := by
  intro residue
  have h0 := seed_mem pr bal cert56409643 (by decide) (odd_seed residue (by decide +kernel : 56409643∣2^71+1))
  have h1 := child_mem pr bal cert14102411 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert8971 (by decide) h1 (by decide)
  have h3 := child_mem pr bal cert2243 (by decide) h2 (by decide)
  have h4 := child_mem pr bal cert17 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.2.2.2 (by decide)

private theorem no79 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*79)≠79 := by
  intro residue
  have h0 := seed_mem pr bal cert201487636602438195784363 (by decide) (odd_seed residue (by decide +kernel : 201487636602438195784363∣2^79+1))
  have h1 := child_mem pr bal cert43 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.1 rfl

private theorem no93 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*93)≠93 := by
  intro residue
  have h0 := seed_mem pr bal cert529510939 (by decide) (odd_seed residue (by decide +kernel : 529510939∣2^93+1))
  have h1 := child_mem pr bal cert5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no101 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*101)≠101 := by
  intro residue
  have h0 := seed_mem pr bal cert845100400152152934331135470251 (by decide) (odd_seed residue (by decide +kernel : 845100400152152934331135470251∣2^101+1))
  have h1 := child_mem pr bal cert19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no103 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*103)≠103 := by
  intro residue
  have h0 := seed_mem pr bal cert415141630193 (by decide) (odd_seed residue (by decide +kernel : 415141630193∣2^103+1))
  have h1 := child_mem pr bal cert974510869 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no109 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*109)≠109 := by
  intro residue
  have h0 := seed_mem pr bal cert104124649 (by decide) (odd_seed residue (by decide +kernel : 104124649∣2^109+1))
  have h1 := child_mem pr bal cert5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no127 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*127)≠127 := by
  intro residue
  have h0 := seed_mem pr bal cert56713727820156410577229101238628035243 (by decide) (odd_seed residue (by decide +kernel : 56713727820156410577229101238628035243∣2^127+1))
  have h1 := child_mem pr bal cert251 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert7 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no128 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*128)≠128 := by
  intro residue
  have h0 := seed_mem pr bal cert59649589127497217 (by decide) (odd_seed residue (by decide +kernel : 59649589127497217∣2^128+1))
  have h1 := child_mem pr bal cert13562889751591 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert37967 (by decide) h1 (by decide)
  have h3 := child_mem pr bal cert7 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2.2 (by decide)

private theorem no129 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*129)≠129 := by
  intro residue
  have h0 := seed_mem pr bal cert1591582393 (by decide) (odd_seed residue (by decide +kernel : 1591582393∣2^129+1))
  have h1 := child_mem pr bal cert419 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no139 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*139)≠139 := by
  intro residue
  have h0 := seed_mem pr bal cert4506937 (by decide) (odd_seed residue (by decide +kernel : 4506937∣2^139+1))
  have h1 := child_mem pr bal cert17 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no151 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*151)≠151 := by
  intro residue
  have h0 := seed_mem pr bal cert18717738334417 (by decide) (odd_seed residue (by decide +kernel : 18717738334417∣2^151+1))
  have h1 := child_mem pr bal cert2351 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert7 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no163 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*163)≠163 := by
  intro residue
  have h0 := seed_mem pr bal cert11281292593 (by decide) (odd_seed residue (by decide +kernel : 11281292593∣2^163+1))
  have h1 := child_mem pr bal cert13 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no167 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*167)≠167 := by
  intro residue
  have h0 := seed_mem pr bal cert62357403192785191176690552862561408838653121833643 (by decide) (odd_seed residue (by decide +kernel : 62357403192785191176690552862561408838653121833643∣2^167+1))
  have h1 := child_mem pr bal cert67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no179 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*179)≠179 := by
  intro residue
  have h0 := seed_mem pr bal cert58745093521 (by decide) (odd_seed residue (by decide +kernel : 58745093521∣2^179+1))
  have h1 := child_mem pr bal cert359 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no191 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*191)≠191 := by
  intro residue
  have h0 := seed_mem pr bal cert1046183622564446793972631570534611069350392574077339085483 (by decide) (odd_seed residue (by decide +kernel : 1046183622564446793972631570534611069350392574077339085483∣2^191+1))
  have h1 := child_mem pr bal cert19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no193 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*193)≠193 := by
  intro residue
  have h0 := seed_mem pr bal cert35679139 (by decide) (odd_seed residue (by decide +kernel : 35679139∣2^193+1))
  have h1 := child_mem pr bal cert5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no197 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*197)≠197 := by
  intro residue
  have h0 := seed_mem pr bal cert197002597249 (by decide) (odd_seed residue (by decide +kernel : 197002597249∣2^197+1))
  have h1 := child_mem pr bal cert5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no199 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*199)≠199 := by
  intro residue
  have h0 := seed_mem pr bal cert267823007376498379256993682056860433753700498963798805883563 (by decide) (odd_seed residue (by decide +kernel : 267823007376498379256993682056860433753700498963798805883563∣2^199+1))
  have h1 := child_mem pr bal cert197002597249 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no211 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*211)≠211 := by
  intro residue
  have h0 := seed_mem pr bal cert4643 (by decide) (odd_seed residue (by decide +kernel : 4643∣2^211+1))
  have h1 := child_mem pr bal cert43 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.1 rfl

private theorem no223 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*223)≠223 := by
  intro residue
  have h0 := seed_mem pr bal cert219256122131 (by decide) (odd_seed residue (by decide +kernel : 219256122131∣2^223+1))
  have h1 := child_mem pr bal cert2030149279 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2.2 (by decide)

private theorem no229 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*229)≠229 := by
  intro residue
  have h0 := seed_mem pr bal cert18754643 (by decide) (odd_seed residue (by decide +kernel : 18754643∣2^229+1))
  have h1 := child_mem pr bal cert1562887 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert347 (by decide) h1 (by decide)
  have h3 := child_mem pr bal cert29 (by decide) h2 (by decide)
  have h4 := child_mem pr bal cert5 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.2.2.2 (by decide)

private theorem no251 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*251)≠251 := by
  intro residue
  have h0 := seed_mem pr bal cert5058345723951854688505665428846313806490903121677364358901199128608233 (by decide) (odd_seed residue (by decide +kernel : 5058345723951854688505665428846313806490903121677364358901199128608233∣2^251+1))
  have h1 := child_mem pr bal cert7 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2.2 (by decide)

private theorem no256 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a%(2*256)≠256 := by
  intro residue
  have h0 := seed_mem pr bal cert1238926361552897 (by decide) (odd_seed residue (by decide +kernel : 1238926361552897∣2^256+1))
  have h1 := child_mem pr bal cert206487726925483 (by decide) h0 (by decide)
  have h2 := child_mem pr bal cert11621 (by decide) h1 (by decide)
  have h3 := child_mem pr bal cert13 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2.2 (by decide)

theorem extra_sieve {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    ∀d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d := by
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no7 pr bal
  · exact no8 pr bal
  · exact no23 pr bal
  · exact no31 pr bal
  · exact no43 pr bal
  · exact no47 pr bal
  · exact no53 pr bal
  · exact no61 pr bal
  · exact no71 pr bal
  · exact no79 pr bal
  · exact no93 pr bal
  · exact no101 pr bal
  · exact no103 pr bal
  · exact no109 pr bal
  · exact no127 pr bal
  · exact no128 pr bal
  · exact no129 pr bal
  · exact no139 pr bal
  · exact no151 pr bal
  · exact no163 pr bal
  · exact no167 pr bal
  · exact no179 pr bal
  · exact no191 pr bal
  · exact no193 pr bal
  · exact no197 pr bal
  · exact no199 pr bal
  · exact no211 pr bal
  · exact no223 pr bal
  · exact no229 pr bal
  · exact no251 pr bal
  · exact no256 pr bal

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
/-- The original equation has no possible finite prime support at exponents 16 through 256. -/
theorem above_256 {a : ℕ} {U : Finset ℕ} (floor : 16≤a)
    (original : (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d)) (pr : ∀p∈U,Allowed p) (eleven : ¬11∣2^a+1) (bal : Balance a U) : 256<a := by
  by_contra! small
  have scan : ∀ t : Fin 257, 16 ≤ t.val → (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), t.val%(2*d)≠d) →
      (¬11∣2^t.val+1) → ∃ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), t.val%(2*d)=d := by decide +kernel
  obtain ⟨d,md,bad⟩ := scan ⟨a,by omega⟩ floor original eleven
  exact extra_sieve pr bal d md bad
end OMA.Thirteen31Check

#print axioms OMA.Thirteen31Check.extra_sieve
#print axioms OMA.Thirteen31Check.above_256
