import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Dyadic exponent alternatives for the repeated-3 branch with supplier 43

From the normalized product with coefficient 3^8·43, only the exponent phases
odd, eight modulo sixteen, and zero modulo 2^20 survive. The proof uses
explicit divisors of Fermat numbers F7 through F19. Each prime certificate,
modular-power computation, and successor path is checked in the kernel.
The Fermat factors are listed by the FermatSearch project at
https://www.fermatsearch.org/factors/faclist.php . The binary Lucas verifier
is adapted from the project's ElevenPratt certificate method.

The same product excludes odd multiples of 49. When 43 occurs in the
dyadic seed, its exponent is seven times an odd integer u≥14 coprime to 7.
The exact split at 2^u+1 forces a surviving forest above 129/128, while
its single remaining factor of three gives a strict upper bound below that
value. Thus 43 always has a unique ordinary supplier; below 2063 the only
possibilities are 257, 773, and 1031.
-/

/- Prime support of the normalized single source with coefficient 3^8·43.
The Lucas verifier below uses the binary certificate method of ElevenPratt. -/
namespace OMA.Thirteen43
open Finset

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)

private theorem support {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣(2^a+1)*2^19*(∏p∈U,(p+1))) : c∈U := by
  rw [bal] at dv
  have off {q : ℕ} (factor : q∣2*3*43) : ¬c∣q :=
    fun h => ((Nat.Prime.coprime_iff_not_dvd pc).mp cop) (h.trans factor)
  have inProd : c∣∏p∈U,p := by
    rcases pc.dvd_mul.mp dv with h|h
    · rcases pc.dvd_mul.mp h with h|h
      · exact (off (q:=2) (by decide) (pc.dvd_of_dvd_pow h)).elim
      · rcases pc.dvd_mul.mp h with h|h
        · exact (off (q:=3) (by decide) (pc.dvd_of_dvd_pow h)).elim
        · exact (off (q:=43) (by decide) h).elim
    · exact h
  obtain ⟨p,mem,div⟩ := pc.prime.exists_mem_finset_dvd inProd
  exact ((Nat.prime_dvd_prime_iff_eq pc (pr p mem).1).mp div) ▸ mem

theorem seed_mem {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣2^a+1) : c∈U :=
  support pr bal pc cop ((dv.mul_right _).mul_right _)

theorem child_mem {a c p : ℕ} {U : Finset ℕ} (pr : ∀q∈U, Allowed q)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (mem : p∈U) (dv : c∣p+1) : c∈U :=
  support pr bal pc cop ((dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)).mul_left _)

theorem odd_seed {a d q : ℕ} (residue : a%(2*d)=d) (part : q∣2^d+1) : q∣2^a+1 := by
  have h : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [residue]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),by omega⟩
  rw [h,pow_mul]
  exact part.trans (by simpa using odd.nat_add_dvd_pow_add_pow (2^d) 1)

private def repeatedSquare (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | k+1 => let r := repeatedSquare q k; (r*r)%q

private theorem repeatedSquare_spec (q k : ℕ) : 2^(2^k)%q=repeatedSquare q k := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]; rfl

theorem fermat_witness {q k : ℕ} (check : (repeatedSquare q k + 1)%q=0) :
    q∣2^(2^k)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,repeatedSquare_spec]
  exact check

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
end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem indexPrime19 : Nat.Prime 19 := by norm_num

private theorem indexPrime2 : Nat.Prime 2 := by norm_num

private theorem indexPrime3 : Nat.Prime 3 := by norm_num

private theorem indexPrime7 : Nat.Prime 7 := by norm_num

private theorem indexPrime127 : Nat.Prime 127 := by norm_num

private theorem indexPrime337 : Nat.Prime 337 := by norm_num

private theorem indexPrime5419 : Nat.Prime 5419 := by norm_num

set_option maxRecDepth 32768 in
private theorem indexPrime4363953127297 : Nat.Prime 4363953127297 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,7,7,127,337,5419]
  refine Pratt.certify (p:=4363953127297) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨indexPrime2,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4363953127296) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime3,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=3735730723197) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime7,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4329593388929) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime127,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=741582913463) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime337,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=551396850060) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime5419,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=603965658536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- An odd multiple of 49 would force the forbidden successor 19. -/
theorem odd_no_49 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (odd : Odd a) : ¬49∣a := by
  intro div
  obtain ⟨n,hn⟩ := odd
  have residue : a%(2*49)=49 := by omega
  have h0 := seed_mem pr bal indexPrime4363953127297 (by decide) (odd_seed residue (by decide +kernel : 4363953127297∣2^49+1))
  have h1 := child_mem pr bal indexPrime19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)
theorem seed_43_index {a : ℕ} (seed : 43∣2^a+1) : a%14=7 := by
  have cycle : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] := ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have div := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr seed))
  have lookup : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide +kernel
  exact lookup ⟨a%14,by omega⟩ div

/-- Physical inputs for splitting the source at its first factor 2^u+1. -/
theorem large_quotient {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ),a%(2*d)≠d) (seed : 43∣2^a+1) :
    ∃u : ℕ, a=7*u ∧ Odd u ∧ ¬7∣u ∧ 14≤u := by
  have index := seed_43_index seed
  let u := 2*(a/14)+1
  have hu : a=7*u := by dsimp [u]; omega
  have ou : Odd u := ⟨a/14,rfl⟩
  have oa : Odd a := ⟨7*(a/14)+3,by omega⟩
  have off := odd_no_49 pr bal oa
  have cop : ¬7∣u := by rintro ⟨t,ht⟩; exact off ⟨t,by omega⟩
  refine ⟨u,hu,ou,cop,?_⟩
  by_contra! small
  obtain ⟨t,ht⟩ := ou
  have cases : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 := by omega
  rcases cases with h|h|h|h|h|h|h
  · omega
  · exact sieve 21 (by decide) (by omega)
  · exact sieve 35 (by decide) (by omega)
  · exact cop (by omega)
  · exact sieve 63 (by decide) (by omega)
  · exact sieve 77 (by decide) (by omega)
  · exact sieve 91 (by decide) (by omega)

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem firstPrime5 : Nat.Prime 5 := by norm_num

private theorem firstPrime7 : Nat.Prime 7 := by norm_num

private theorem firstPrime13 : Nat.Prime 13 := by norm_num

private theorem firstPrime17 : Nat.Prime 17 := by norm_num

private theorem firstPrime19 : Nat.Prime 19 := by norm_num

private theorem firstPrime59 : Nat.Prime 59 := by norm_num

private theorem firstPrime67 : Nat.Prime 67 := by norm_num

private theorem firstPrime113 : Nat.Prime 113 := by norm_num

private theorem firstPrime1259 : Nat.Prime 1259 := by norm_num

private theorem firstPrime11621 : Nat.Prime 11621 := by norm_num

private theorem firstPrime2 : Nat.Prime 2 := by norm_num

private theorem firstPrime3 : Nat.Prime 3 := by norm_num

private theorem firstPrime23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime36709 : Nat.Prime 36709 := by
  let fs : List ℕ := [2,2,3,7,19,23]
  refine Pratt.certify (p:=36709) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=36709) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=23 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=36708) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=31437) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=2697) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=6879) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime23,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=34566) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime41 : Nat.Prime 41 := by norm_num

private theorem firstPrime463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime37967 : Nat.Prime 37967 := by
  let fs : List ℕ := [2,41,463]
  refine Pratt.certify (p:=37967) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=37967) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=41 ∨ q=463 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=37966) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime41,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=14992) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime463,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=9084) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime114689 : Nat.Prime 114689 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]
  refine Pratt.certify (p:=114689) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=114689) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=114688) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=72185) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime319489 : Nat.Prime 319489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,3,13]
  refine Pratt.certify (p:=319489) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=319489) (g:=23) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=319488) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=288206) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=26620) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2424833 : Nat.Prime 2424833 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]
  refine Pratt.certify (p:=2424833) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2424833) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=37 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2424832) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime37,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2139377) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime13631489 : Nat.Prime 13631489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]
  refine Pratt.certify (p:=13631489) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13631489) (g:=15) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=13631488) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=5216385) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11131 : Nat.Prime 11131 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime45592577 : Nat.Prime 45592577 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,11131]
  refine Pratt.certify (p:=45592577) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=45592577) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11131 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=45592576) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11131,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=6181419) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime825753601 : Nat.Prime 825753601 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,7]
  refine Pratt.certify (p:=825753601) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=825753601) (g:=23) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=825753600) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=769286199) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=50952529) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=709772069) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime1214251009 : Nat.Prime 1214251009 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193]
  refine Pratt.certify (p:=1214251009) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1214251008) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1178454085) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime193,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=566651089) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime1201 : Nat.Prime 1201 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime33629 : Nat.Prime 33629 := by
  let fs : List ℕ := [2,2,7,1201]
  refine Pratt.certify (p:=33629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=33629) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=1201 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=33628) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=22631) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1201,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=8778) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime70525124609 : Nat.Prime 70525124609 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629]
  refine Pratt.certify (p:=70525124609) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=70525124609) (g:=3) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=33629 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=70525124608) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime33629,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=41758406289) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11 : Nat.Prime 11 := by norm_num

private theorem firstPrime103 : Nat.Prime 103 := by norm_num

private theorem firstPrime1217 : Nat.Prime 1217 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime752107 : Nat.Prime 752107 := by
  let fs : List ℕ := [2,3,103,1217]
  refine Pratt.certify (p:=752107) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=752107) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=103 ∨ q=1217 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=752106) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=602144) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime103,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=10481) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1217,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=746396) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime2710954639361 : Nat.Prime 2710954639361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]
  refine Pratt.certify (p:=2710954639361) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=752107 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=2710954639360) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=578004030706) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1306675758872) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime752107,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=213065350207) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime503 : Nat.Prime 503 := by norm_num

private theorem firstPrime15643 : Nat.Prime 15643 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime57457 : Nat.Prime 57457 := by
  let fs : List ℕ := [2,2,2,2,3,3,3,7,19]
  refine Pratt.certify (p:=57457) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57457) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=57456) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=15995) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=39640) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=13776) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime13562889751591 : Nat.Prime 13562889751591 := by
  let fs : List ℕ := [2,3,5,503,15643,57457]
  refine Pratt.certify (p:=13562889751591) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=503 ∨ q=15643 ∨ q=57457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=13562889751590) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=4765861943083) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=601171651600) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime503,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1996861145169) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime15643,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1205480546483) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime57457,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=2259943784594) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime449 : Nat.Prime 449 := by norm_num

private theorem firstPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2821517 : Nat.Prime 2821517 := by
  let fs : List ℕ := [2,2,449,1571]
  refine Pratt.certify (p:=2821517) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2821517) (g:=2) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=449 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2821516) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2204251) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2248667) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime31065037602817 : Nat.Prime 31065037602817 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,2821517]
  refine Pratt.certify (p:=31065037602817) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=2821517 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=31065037602816) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8563864821674) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8857347445025) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime2821517,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=23804604093954) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime18773 : Nat.Prime 18773 := by norm_num

private theorem firstPrime1013 : Nat.Prime 1013 := by norm_num

private theorem firstPrime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime75403 : Nat.Prime 75403 := by
  let fs : List ℕ := [2,3,3,59,71]
  refine Pratt.certify (p:=75403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=75403) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=59 ∨ q=71 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=75402) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=45096) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime59,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=31449) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime71,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=6569) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime611065913 : Nat.Prime 611065913 := by
  let fs : List ℕ := [2,2,2,1013,75403]
  refine Pratt.certify (p:=611065913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=611065913) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1013 ∨ q=75403 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=611065912) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1013,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=340408484) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime75403,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=306963438) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime206487726925483 : Nat.Prime 206487726925483 := by
  let fs : List ℕ := [2,3,3,18773,611065913]
  refine Pratt.certify (p:=206487726925483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18773 ∨ q=611065913 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=206487726925482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=2152959480421) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18773,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=204828111120102) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime611065913,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=51630314293860) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime157 : Nat.Prime 157 := by norm_num

private theorem firstPrime719 : Nat.Prime 719 := by norm_num

private theorem firstPrime16747 : Nat.Prime 16747 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime3853149761 : Nat.Prime 3853149761 := by
  let fs : List ℕ := [2,2,2,2,2,2,5,719,16747]
  refine Pratt.certify (p:=3853149761) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3853149761) (g:=6) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=719 ∨ q=16747 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3853149760) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=2694843562) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime719,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=803003822) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime16747,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3140195378) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1238926361552897 : Nat.Prime 1238926361552897 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  refine Pratt.certify (p:=1238926361552897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1) 51 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=3853149761 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1238926361552896) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime157,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=196133765836405) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3853149761,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=437771075092802) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime181 : Nat.Prime 181 := by norm_num

private theorem firstPrime823 : Nat.Prime 823 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime52673 : Nat.Prime 52673 := by
  let fs : List ℕ := [2,2,2,2,2,2,823]
  refine Pratt.certify (p:=52673) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=52673) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=823 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=52672) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime823,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=26011) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1896229 : Nat.Prime 1896229 := by
  let fs : List ℕ := [2,2,3,3,52673]
  refine Pratt.certify (p:=1896229) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1896229) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=52673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1896228) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1634291) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime52673,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=137776) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime18533742247 : Nat.Prime 18533742247 := by
  let fs : List ℕ := [2,3,3,3,181,1896229]
  refine Pratt.certify (p:=18533742247) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18533742247) (g:=6) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=1896229 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=18533742246) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=17436423204) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime181,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=4318986892) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1896229,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=16378712013) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime116503103764643 : Nat.Prime 116503103764643 := by
  let fs : List ℕ := [2,7,449,18533742247]
  refine Pratt.certify (p:=116503103764643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=449 ∨ q=18533742247 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=116503103764642) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=10593569056013) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=12829831376547) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18533742247,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=65489195555553) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime59649589127497217 : Nat.Prime 59649589127497217 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,116503103764643]
  refine Pratt.certify (p:=59649589127497217) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=116503103764643 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=59649589127497216) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime116503103764643,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=20416608684428934) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem no7 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^7)≠2^7 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime59649589127497217 (by decide) (odd_seed residue (fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime13562889751591 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime37967 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime7 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no8 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^8)≠2^8 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1238926361552897 (by decide) (odd_seed residue (fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime206487726925483 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime11621 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime13 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no9 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^9)≠2^9 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2424833 (by decide) (odd_seed residue (fermat_witness (q:=2424833) (k:=9) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime1259 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no10 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^10)≠2^10 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime45592577 (by decide) (odd_seed residue (fermat_witness (q:=45592577) (k:=10) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime36709 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no11 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^11)≠2^11 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime319489 (by decide) (odd_seed residue (fermat_witness (q:=319489) (k:=11) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no12 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^12)≠2^12 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime114689 (by decide) (odd_seed residue (fermat_witness (q:=114689) (k:=12) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no13 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^13)≠2^13 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2710954639361 (by decide) (odd_seed residue (fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime59 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no15 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^15)≠2^15 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1214251009 (by decide) (odd_seed residue (fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no16 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^16)≠2^16 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime825753601 (by decide) (odd_seed residue (fermat_witness (q:=825753601) (k:=16) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime113 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime19 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no17 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^17)≠2^17 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime31065037602817 (by decide) (odd_seed residue (fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no18 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^18)≠2^18 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime13631489 (by decide) (odd_seed residue (fermat_witness (q:=13631489) (k:=18) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no19 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^19)≠2^19 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime70525124609 (by decide) (odd_seed residue (fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

theorem excluded_fermat_indices {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) :
    ∀k∈({7,8,9,10,11,12,13,15,16,17,18,19} : Finset ℕ), a%(2*2^k)≠2^k := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no7 pr bal
  · exact no8 pr bal
  · exact no9 pr bal
  · exact no10 pr bal
  · exact no11 pr bal
  · exact no12 pr bal
  · exact no13 pr bal
  · exact no15 pr bal
  · exact no16 pr bal
  · exact no17 pr bal
  · exact no18 pr bal
  · exact no19 pr bal

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem fourteenPrime11 : Nat.Prime 11 := by norm_num

private theorem fourteenPrime2551 : Nat.Prime 2551 := by norm_num

private theorem fourteenPrime2 : Nat.Prime 2 := by norm_num

private theorem fourteenPrime3 : Nat.Prime 3 := by norm_num

private theorem fourteenPrime7 : Nat.Prime 7 := by norm_num

private theorem fourteenPrime13 : Nat.Prime 13 := by norm_num

private theorem fourteenPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime1715533 : Nat.Prime 1715533 := by
  let fs : List ℕ := [2,2,3,7,13,1571]
  refine Pratt.certify (p:=1715533) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1715533) (g:=11) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1715532) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1062699) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=506062) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1443714) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=497554) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime603867617 : Nat.Prime 603867617 := by
  let fs : List ℕ := [2,2,2,2,2,11,1715533]
  refine Pratt.certify (p:=603867617) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=603867617) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=1715533 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=603867616) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime11,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=218029995) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1715533,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=321754386) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime5 : Nat.Prime 5 := by norm_num

private theorem fourteenPrime127 : Nat.Prime 127 := by norm_num

private theorem fourteenPrime17 : Nat.Prime 17 := by norm_num

private theorem fourteenPrime31 : Nat.Prime 31 := by norm_num

private theorem fourteenPrime401 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime845309 : Nat.Prime 845309 := by
  let fs : List ℕ := [2,2,17,31,401]
  refine Pratt.certify (p:=845309) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=845309) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=17 ∨ q=31 ∨ q=401 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=845308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime17,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=439700) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime31,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=408541) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime401,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=843811) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9661881871 : Nat.Prime 9661881871 := by
  let fs : List ℕ := [2,3,3,5,127,845309]
  refine Pratt.certify (p:=9661881871) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9661881871) (g:=11) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=845309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=9661881870) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3357650980) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=4559789779) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3475361764) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime845309,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=41311167) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime941 : Nat.Prime 941 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime553309 : Nat.Prime 553309 := by
  let fs : List ℕ := [2,2,3,7,7,941]
  refine Pratt.certify (p:=553309) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=553309) (g:=6) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=941 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=553308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=521952) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=178345) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime941,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=162011) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9959563 : Nat.Prime 9959563 := by
  let fs : List ℕ := [2,3,3,553309]
  refine Pratt.certify (p:=9959563) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9959563) (g:=2) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=553309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9959562) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9143068) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime553309,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=262144) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime1439 : Nat.Prime 1439 := by norm_num

private theorem fourteenPrime3463 : Nat.Prime 3463 := by norm_num

private theorem fourteenPrime2833 : Nat.Prime 2833 := by norm_num

private theorem fourteenPrime47 : Nat.Prime 47 := by norm_num

private theorem fourteenPrime1103 : Nat.Prime 1103 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime518411 : Nat.Prime 518411 := by
  let fs : List ℕ := [2,5,47,1103]
  refine Pratt.certify (p:=518411) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=518411) (g:=2) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=47 ∨ q=1103 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=518410) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=19049) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime47,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=124301) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1103,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=282182) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime2937316727 : Nat.Prime 2937316727 := by
  let fs : List ℕ := [2,2833,518411]
  refine Pratt.certify (p:=2937316727) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2833 ∨ q=518411 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=2937316726) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2833,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=559649464) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime518411,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1096917264) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime761145015334071629 : Nat.Prime 761145015334071629 := by
  let fs : List ℕ := [2,2,13,1439,3463,2937316727]
  refine Pratt.certify (p:=761145015334071629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=1) 60 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=1439 ∨ q=3463 ∨ q=2937316727 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=761145015334071628) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=338322455532595746) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1439,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=329189789386551514) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3463,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=294223303145502828) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2937316727,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=48063209786497848) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime107 : Nat.Prime 107 := by norm_num

private theorem fourteenPrime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime188107 : Nat.Prime 188107 := by
  let fs : List ℕ := [2,3,107,293]
  refine Pratt.certify (p:=188107) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=188107) (g:=3) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=107 ∨ q=293 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=188106) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=85322) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime107,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=279) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime293,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=51751) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime6269 : Nat.Prime 6269 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime50153 : Nat.Prime 50153 := by
  let fs : List ℕ := [2,2,2,6269]
  refine Pratt.certify (p:=50153) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=50153) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=6269 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=50152) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime6269,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=6561) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime179 : Nat.Prime 179 := by norm_num

private theorem fourteenPrime5227 : Nat.Prime 5227 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime5613799 : Nat.Prime 5613799 := by
  let fs : List ℕ := [2,3,179,5227]
  refine Pratt.certify (p:=5613799) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5613799) (g:=15) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=179 ∨ q=5227 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=5613798) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3315339) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime179,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=34794) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5227,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3424730) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime643620696810643 : Nat.Prime 643620696810643 := by
  let fs : List ℕ := [2,3,3,127,50153,5613799]
  refine Pratt.certify (p:=643620696810643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=127 ∨ q=50153 ∨ q=5613799 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=643620696810642) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=11262356464105) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=371599021910739) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime50153,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=250277297141578) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5613799,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=497809978569278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  let fs : List ℕ := [2,2,2,3,3,188107,643620696810643]
  refine Pratt.certify (p:=8717008205877092841673) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=1) 73 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=188107 ∨ q=643620696810643 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=8717008205877092841672) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7343390186032111538464) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime188107,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=2202464808706072287353) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime643620696810643,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7313602266967842624858) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,9959563,761145015334071629,8717008205877092841673]
  refine Pratt.certify (p:=116928085873074369829035993834596371340386703423373313) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=1) 177 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=9959563 ∨ q=761145015334071629 ∨ q=8717008205877092841673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=116928085873074369829035993834596371340386703423373312) 176 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=49067573676489472842253551286141007228252506114172807) 175 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime9959563,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=42667818912291893027423909550891575419819132189033998) 154 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime761145015334071629,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=113675781698961535315298001192578299458232658608361774) 117 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime8717008205877092841673,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=88896328563985109771361010271091762988159944350705466) 104 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- The known prime factor of the fourteenth Fermat number forces 11. -/
theorem no_fermat_14 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) : a%(2*2^14)≠2^14 := by
  intro residue
  have h0 := seed_mem pr bal fourteenPrime116928085873074369829035993834596371340386703423373313 (by decide) (odd_seed residue (fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)))
  have h1 := child_mem pr bal fourteenPrime9661881871 (by decide) h0 (by decide)
  have h2 := child_mem pr bal fourteenPrime603867617 (by decide) h1 (by decide)
  have h3 := child_mem pr bal fourteenPrime2551 (by decide) h2 (by decide)
  have h4 := child_mem pr bal fourteenPrime11 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.1 rfl
end OMA.Thirteen43

/- Uniqueness of the ordinary prime supplying 43 and the two initial remainders. -/
namespace OMA.Thirteen43
open Finset

private theorem rhs_free {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) :
    ¬43∣2^(a+1)*3^8*(∏p∈U,p) := by
  have hp : Nat.Prime 43 := by decide
  intro h
  rcases hp.dvd_mul.mp h with scal|den
  · rcases hp.dvd_mul.mp scal with two|three
    · exact (by decide : ¬43∣2) (hp.dvd_of_dvd_pow two)
    · exact (by decide : ¬43∣3) (hp.dvd_of_dvd_pow three)
  · obtain ⟨p,mem,hit⟩ := hp.prime.exists_mem_finset_dvd den
    exact (pr p mem).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (pr p mem).1).mp hit).symm

theorem single_supplier {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (seed : ¬43∣2^a+1) : ∃!q : ℕ,q∈U ∧ 43∣q+1 := by
  have hp : Nat.Prime 43 := by decide
  have scaled : (2^a+1)*2^19*(∏p∈U,(p+1))=43*(2^(a+1)*3^8*(∏p∈U,p)) := by rw [bal]; ring
  have one : 43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := scaled ▸ dvd_mul_right _ _
  have two : ¬43*43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := by
    rw [scaled]
    exact fun h => rhs_free pr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<43) h)
  have right := (hp.dvd_mul.mp one).resolve_left (fun h => (hp.dvd_mul.mp h).elim seed (by decide : ¬43∣2^19))
  obtain ⟨q,mq,qd⟩ := hp.prime.exists_mem_finset_dvd right
  refine ⟨q,⟨mq,qd⟩,?_⟩
  rintro p ⟨mp,pd⟩
  by_contra neq
  have sub : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨mp,Finset.singleton_subset_iff.mpr mq⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair neq] at both
  exact two (((mul_dvd_mul pd qd).trans both).mul_left _)

private theorem no_child {a q c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (off : c∈({5,7,11,13,17,19}:Finset ℕ)) : ¬c∣q+1 := by
  intro edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at off
  rcases off with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have m := child_mem pr bal (by decide) (by decide) mem edge
  all_goals first | exact (pr _ m).2.2.2.2 (by decide) | exact (pr _ m).2.2.1 rfl

theorem small_suppliers {a q : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (edge : 43∣q+1) :
    q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q := by
  by_cases big : 2063≤q
  · exact Or.inr (Or.inr (Or.inr big))
  have check : ∀ t : Fin 2063, 43∣t.val+1 → t.val.Prime →
      (∀c∈({5,7,11,13,17,19}:Finset ℕ),¬c∣t.val+1) → t.val=257 ∨ t.val=773 ∨ t.val=1031 := by decide +kernel
  rcases check ⟨q,by omega⟩ edge (pr q mem).1 (fun c h => no_child pr bal mem h) with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem erase257 {a : ℕ} {U : Finset ℕ} (mem : 257∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 257,(p+1))=2^(a+1)*(3^7*257)*(∏p∈U.erase 257,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem erase773 {a : ℕ} {U : Finset ℕ} (mem : 773∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 773,(p+1))=2^(a+1)*(3^6*773)*(∏p∈U.erase 773,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem forced257 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (idx : a%16=8) : 257∈U :=
  seed_mem pr bal (by norm_num) (by decide) (odd_seed (d:=8) idx (by decide))

end OMA.Thirteen43

/- Two-adic alternatives for the exponent of the normalized 3^8·43 source. -/
namespace OMA.Thirteen43
open Finset

private theorem next {a d : ℕ} (hd : 0<d) (div : d∣a) (bad : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨n,hn⟩ := div
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨t,by rw [hn,ht]; ring⟩
  · have h : a=d+(2*d)*t := by rw [hn,ht]; ring
    have lt : d<2*d := by omega
    exact (bad (by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])).elim

/-- Every even exponent allowed by the original reduction is eight modulo
sixteen or a multiple of 2^20. Each intermediate Fermat factor has a
successor path ending at a prime prohibited by the original equation. -/
theorem exponent_phases {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (base : ∀d∈({2,4,16,32,64}:Finset ℕ), a%(2*d)≠d) :
    Odd a ∨ a%16=8 ∨ 1048576∣a := by
  rcases Nat.even_or_odd a with even|odd
  swap
  · exact Or.inl odd
  by_cases eight : a%16=8
  · exact Or.inr (Or.inl eight)
  apply Or.inr
  apply Or.inr
  have d2 : 2∣a := even.two_dvd
  have d4 : 4∣a := by
    have off : a%4≠2 := base 2 (by decide)
    exact next (d:=2) (by decide) d2 off
  have d8 : 8∣a := by
    have off : a%8≠4 := base 4 (by decide)
    exact next (d:=4) (by decide) d4 off
  have d16 : 16∣a := by
    have off : a%16≠8 := eight
    exact next (d:=8) (by decide) d8 off
  have d32 : 32∣a := by
    have off : a%32≠16 := base 16 (by decide)
    exact next (d:=16) (by decide) d16 off
  have d64 : 64∣a := by
    have off : a%64≠32 := base 32 (by decide)
    exact next (d:=32) (by decide) d32 off
  have d128 : 128∣a := by
    have off : a%128≠64 := base 64 (by decide)
    exact next (d:=64) (by decide) d64 off
  have d256 : 256∣a := by
    have off : a%256≠128 := excluded_fermat_indices pr bal 7 (by decide)
    exact next (d:=128) (by decide) d128 off
  have d512 : 512∣a := by
    have off : a%512≠256 := excluded_fermat_indices pr bal 8 (by decide)
    exact next (d:=256) (by decide) d256 off
  have d1024 : 1024∣a := by
    have off : a%1024≠512 := excluded_fermat_indices pr bal 9 (by decide)
    exact next (d:=512) (by decide) d512 off
  have d2048 : 2048∣a := by
    have off : a%2048≠1024 := excluded_fermat_indices pr bal 10 (by decide)
    exact next (d:=1024) (by decide) d1024 off
  have d4096 : 4096∣a := by
    have off : a%4096≠2048 := excluded_fermat_indices pr bal 11 (by decide)
    exact next (d:=2048) (by decide) d2048 off
  have d8192 : 8192∣a := by
    have off : a%8192≠4096 := excluded_fermat_indices pr bal 12 (by decide)
    exact next (d:=4096) (by decide) d4096 off
  have d16384 : 16384∣a := by
    have off : a%16384≠8192 := excluded_fermat_indices pr bal 13 (by decide)
    exact next (d:=8192) (by decide) d8192 off
  have d32768 : 32768∣a := by
    have off : a%32768≠16384 := no_fermat_14 pr bal
    exact next (d:=16384) (by decide) d16384 off
  have d65536 : 65536∣a := by
    have off : a%65536≠32768 := excluded_fermat_indices pr bal 15 (by decide)
    exact next (d:=32768) (by decide) d32768 off
  have d131072 : 131072∣a := by
    have off : a%131072≠65536 := excluded_fermat_indices pr bal 16 (by decide)
    exact next (d:=65536) (by decide) d65536 off
  have d262144 : 262144∣a := by
    have off : a%262144≠131072 := excluded_fermat_indices pr bal 17 (by decide)
    exact next (d:=131072) (by decide) d131072 off
  have d524288 : 524288∣a := by
    have off : a%524288≠262144 := excluded_fermat_indices pr bal 18 (by decide)
    exact next (d:=262144) (by decide) d262144 off
  have d1048576 : 1048576∣a := by
    have off : a%1048576≠524288 := excluded_fermat_indices pr bal 19 (by decide)
    exact next (d:=524288) (by decide) d524288 off
  exact d1048576

end OMA.Thirteen43

/- Exact rational caps for the two small supports. -/
namespace Forest43Gap
open Finset

def v0 : Finset ℕ := {191,8191,16381}
theorem cert0 : (∏p∈v0,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v0.card+1)*(100002/99998)<129/128 := by
  norm_num [v0, Finset.prod_insert, Finset.card_insert_of_notMem]

def v1 : Finset ℕ := {383,1531,2297,3061,6121,6143,8191,9187,12241,13781,16381,18371,24481,24571,36767,36857,48991,55127,73483,97927,98047}
theorem cert1 : (∏p∈v1,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v1.card+1)*(100002/99998)<129/128 := by
  norm_num [v1, Finset.prod_insert, Finset.card_insert_of_notMem]

end Forest43Gap

/- A one-charge Graham forest cannot have mass between 129/128 and 128/127. -/
namespace Forest43Gap
open Finset
set_option maxRecDepth 8192


private theorem cons_covered {S V : Finset ℕ} {p : ℕ} {L : List ℕ}
    (head : p∈S → p∈V) (tail : ∀q∈L,q∈S → q∈V) :
    ∀q∈p::L,q∈S → q∈V := by
  intro q h
  rcases List.mem_cons.mp h with rfl|keep
  · exact head
  · exact tail q keep

private theorem mass_mono {S T : Finset ℕ} (h : S⊆T) :
    (∏p∈S,(1+1/(p:ℚ)))≤∏p∈T,(1+1/(p:ℚ)) := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have hh : 0≤1/(p:ℚ) := by positivity
    linarith

private theorem finish {S V : Finset ℕ} (sub : S.filter (·≤100000)⊆V)
    (hf : let T:=S.filter (·≤100000)
      (∏p∈S,(1+1/(p:ℚ)))≤(∏p∈T,(1+1/(p:ℚ)))*
        ((100002:ℚ)/100000)^(T.card+1)*(100002/99998))
    (check : (∏p∈V,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(V.card+1)*(100002/99998)<129/128) :
    (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have h1 := mass_mono sub
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤100002/100000)
    (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  apply lt_of_le_of_lt hf
  apply lt_of_le_of_lt _ check
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
    (Finset.prod_nonneg (fun p _ => by positivity))) (by norm_num)

private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime191 : Nat.Prime 191 := by norm_num
private theorem prime281 : Nat.Prime 281 := by norm_num
private theorem prime383 : Nat.Prime 383 := by norm_num
private theorem prime563 : Nat.Prime 563 := by norm_num
private theorem prime751 : Nat.Prime 751 := by norm_num
private theorem prime761 : Nat.Prime 761 := by norm_num
private theorem prime1123 : Nat.Prime 1123 := by norm_num
private theorem prime1523 : Nat.Prime 1523 := by norm_num
private theorem prime1531 : Nat.Prime 1531 := by norm_num
private theorem prime2251 : Nat.Prime 2251 := by norm_num
private theorem prime2297 : Nat.Prime 2297 := by norm_num
private theorem prime3061 : Nat.Prime 3061 := by norm_num
private theorem prime4583 : Nat.Prime 4583 := by norm_num
private theorem prime6091 : Nat.Prime 6091 := by norm_num
private theorem prime6121 : Nat.Prime 6121 := by norm_num
private theorem prime6143 : Nat.Prime 6143 := by norm_num
private theorem prime6737 : Nat.Prime 6737 := by norm_num
private theorem prime9007 : Nat.Prime 9007 := by norm_num
private theorem prime12241 : Nat.Prime 12241 := by norm_num
private theorem prime18371 : Nat.Prime 18371 := by norm_num

/-- The gap uses the checked list of small primes and Graham's tail estimate. -/
theorem mass_gap {S : Finset ℕ} (prime : ∀ p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S)
    (unique : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) : (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have coarse : (∏p∈S,(1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) :=
    upper.le.trans (by norm_num)
  obtain ⟨large,three,tail⟩ := PhiTenLaw.metric prime child unique budget coarse
  have pool := PhiTenLaw.finite prime child square budget large
  have m47 : 47∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have m127 : 127∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have down {p c : ℕ} (no : c∉S) (pr : c.Prime) (odd : c≠2) (nt : c≠3) (dvd : c∣p+1) : p∉S :=
    fun hp => no (child c pr odd nt p hp dvd)
  by_cases m191 : 191∈S
  · have off {p : ℕ} (ne : p≠191) (div : 3∣p+1) : p∉S :=
      fun h => ne (three p h 191 m191 div (by decide))
    have m281 : 281∉S := off (by decide) (by decide)
    have m383 : 383∉S := off (by decide) (by decide)
    have m563 : 563∉S := off (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := off (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := off (by decide) (by decide)
    have m1531 : 1531∉S := down m383 prime383 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m2297 : 2297∉S := off (by decide) (by decide)
    have m3061 : 3061∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := off (by decide) (by decide)
    have m4583 : 4583∉S := off (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6121 : 6121∉S := down m3061 prime3061 (by decide) (by decide) (by decide)
    have m6143 : 6143∉S := off (by decide) (by decide)
    have m6737 : 6737∉S := off (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := off (by decide) (by decide)
    have m9137 : 9137∉S := off (by decide) (by decide)
    have m9187 : 9187∉S := down m2297 prime2297 (by decide) (by decide) (by decide)
    have m12241 : 12241∉S := down m6121 prime6121 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := off (by decide) (by decide)
    have m13781 : 13781∉S := off (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := off (by decide) (by decide)
    have m18371 : 18371∉S := off (by decide) (by decide)
    have m24481 : 24481∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m24571 : 24571∉S := down m6143 prime6143 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := off (by decide) (by decide)
    have m27011 : 27011∉S := off (by decide) (by decide)
    have m36527 : 36527∉S := off (by decide) (by decide)
    have m36551 : 36551∉S := off (by decide) (by decide)
    have m36671 : 36671∉S := off (by decide) (by decide)
    have m36767 : 36767∉S := off (by decide) (by decide)
    have m36857 : 36857∉S := off (by decide) (by decide)
    have m48767 : 48767∉S := off (by decide) (by decide)
    have m48991 : 48991∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := off (by decide) (by decide)
    have m53951 : 53951∉S := off (by decide) (by decide)
    have m55127 : 55127∉S := off (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := off (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m73483 : 73483∉S := down m18371 prime18371 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := off (by decide) (by decide)
    have m97927 : 97927∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m98047 : 98047∉S := down m383 prime383 (by decide) (by decide) (by decide)
    apply finish (V:=v0) ?_ tail cert0
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v0 := by simp
    have cover1 := cons_covered (p:=98047) (fun h => (m98047 h).elim) cover0
    have cover2 := cons_covered (p:=97927) (fun h => (m97927 h).elim) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun h => (m73483 h).elim) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun h => (m55127 h).elim) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun h => (m48991 h).elim) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun h => (m36857 h).elim) cover12
    have cover14 := cons_covered (p:=36767) (fun h => (m36767 h).elim) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun h => (m24571 h).elim) cover20
    have cover22 := cons_covered (p:=24481) (fun h => (m24481 h).elim) cover21
    have cover23 := cons_covered (p:=18371) (fun h => (m18371 h).elim) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v0]) cover25
    have cover27 := cons_covered (p:=13781) (fun h => (m13781 h).elim) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun h => (m12241 h).elim) cover28
    have cover30 := cons_covered (p:=9187) (fun h => (m9187 h).elim) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v0]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun h => (m6143 h).elim) cover35
    have cover37 := cons_covered (p:=6121) (fun h => (m6121 h).elim) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun h => (m3061 h).elim) cover41
    have cover43 := cons_covered (p:=2297) (fun h => (m2297 h).elim) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun h => (m1531 h).elim) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun h => (m383 h).elim) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun _ => by norm_num [v0]) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
  · have no191 : 191∉S := m191
    have m281 : 281∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m563 : 563∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m4583 : 4583∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6737 : 6737∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m9137 : 9137∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m27011 : 27011∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m36527 : 36527∉S := down m761 prime761 (by decide) (by decide) (by decide)
    have m36551 : 36551∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m36671 : 36671∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m48767 : 48767∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m53951 : 53951∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := down m6091 prime6091 (by decide) (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := down m281 prime281 (by decide) (by decide) (by decide)
    apply finish (V:=v1) ?_ tail cert1
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v1 := by simp
    have cover1 := cons_covered (p:=98047) (fun _ => by norm_num [v1]) cover0
    have cover2 := cons_covered (p:=97927) (fun _ => by norm_num [v1]) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun _ => by norm_num [v1]) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun _ => by norm_num [v1]) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun _ => by norm_num [v1]) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun _ => by norm_num [v1]) cover12
    have cover14 := cons_covered (p:=36767) (fun _ => by norm_num [v1]) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun _ => by norm_num [v1]) cover20
    have cover22 := cons_covered (p:=24481) (fun _ => by norm_num [v1]) cover21
    have cover23 := cons_covered (p:=18371) (fun _ => by norm_num [v1]) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v1]) cover25
    have cover27 := cons_covered (p:=13781) (fun _ => by norm_num [v1]) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun _ => by norm_num [v1]) cover28
    have cover30 := cons_covered (p:=9187) (fun _ => by norm_num [v1]) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v1]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun _ => by norm_num [v1]) cover35
    have cover37 := cons_covered (p:=6121) (fun _ => by norm_num [v1]) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun _ => by norm_num [v1]) cover41
    have cover43 := cons_covered (p:=2297) (fun _ => by norm_num [v1]) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun _ => by norm_num [v1]) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun _ => by norm_num [v1]) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun h => (no191 h).elim) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
end Forest43Gap

/- The seventh-cyclotomic split identifies the one-charge 43 component. -/
namespace Forest43Gap

/-- Once the 43 component contains 11 as well, its stripped mass is in the forbidden gap. -/
theorem phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (129:ℚ)/128<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0<H := by dsimp [H]; positivity
  have ltKH : K<H := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) more
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posXY : 0<X*Y := mul_pos (by linarith) (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<11/10 := by
    have t := mul_le_mul_of_nonneg_left minY (by linarith : 0≤X)
    linarith
  have lo : (2:ℚ)^u < 2^i*3^j := by
    change K<_
    rw [←first]
    nlinarith only [oneX,mul_nonneg (show 0≤K by linarith) (sub_nonneg.mpr oneX)]
  have hi : 8*((2:ℚ)^i*3^j)<9*2^u := by
    change _<9*K
    rw [←first]
    have t := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨seven,exponent⟩ := ThirteenPhase.dyadic_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  have pk : K=2^i*2048 := by
    dsimp only [K]
    rw [←exponent,pow_add]
    norm_num
  rw [seven] at first
  norm_num at first
  have one : 2048*(K+1)*X=2187*K := by linarith
  have same : 8*K*(H+1)*Y=9*H*(K+1) := by
    have t := congrArg (fun r : ℚ => r*(K+1)) total
    have s := congrArg (fun r : ℚ => 8*(H+1)*Y*r) one
    nlinarith only [t,s]
  have yl : 9/8<Y := by
    by_contra! small
    have t := mul_le_mul_of_nonneg_left small (show 0≤8*K*(H+1) by positivity)
    nlinarith only [t,same,ltKH]
  have yu : 8*K*Y<9*(K+1) := by
    by_contra! high
    have t := mul_le_mul_of_nonneg_right high (show 0≤H+1 by linarith)
    nlinarith only [t,same,kmin]
  have limit := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤8*Y-9 by linarith)
  exact ⟨seven,by linarith,by nlinarith only [limit,yu]⟩

end Forest43Gap

/- The allocation of 43 and its successor 11 in the two factors of 2^(7u)+1.
Restoring the two stripped primes gives the allocation at total ternary budget
nine from ThirteenEleven. Removing both nodes preserves closure in the second
source, including closure at 11 and 43. -/
namespace Thirteen43Allocation
open Finset

abbrev weight (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

structure Branch (a u : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  S : Finset ℕ
  i : ℕ
  j : ℕ
  jle : j≤9
  first : ((2:ℚ)^u+1)*weight X = 2^i*3^j
  total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a
  oneX : 1≤weight X
  minY : 48/43≤weight Y
  removed : weight Y*(43/48)=weight S
  prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3
  child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S
  unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q
  square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1
  budget : j=7 → (∑p∈S,(p+1).factorization 3)≤1
  k : ℕ
  l : ℕ
  powers : i+k=a-14 ∧ j+l=9
  exactRemaining : ((2^(7*u)+1)/(2^u+1)/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p)
  oneRemaining : j=7 → ((2^(7*u)+1)/(2^u+1)/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)

theorem seed_product (u : ℕ) :
    (2^u+1)*((2^(7*u)+1)/(2^u+1)) = 2^(7*u)+1 := by
  apply Nat.mul_div_cancel'
  rw [Nat.mul_comm 7 u,pow_mul]
  simpa only [one_pow] using (by decide : Odd 7).nat_add_dvd_pow_add_pow (2^u) 1

theorem residue_43 {a : ℕ} (h : 43∣2^a+1) : a%14=7 := by
  have small : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add]; congr 1; omega
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] :=
           ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have hd := Nat.modEq_zero_iff_dvd.mp ((small.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide
  exact table ⟨a%14,by omega⟩ hd

theorem in_second {u : ℕ} (odd : Odd u) (no7 : ¬7∣u) :
    43∣(2^(7*u)+1)/(2^u+1) := by
  have both : 43∣2^(7*u)+1 := by
    rw [pow_mul]
    exact (by decide : 43∣2^7+1).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^7) 1)
  have first : ¬43∣2^u+1 := fun h => no7 ⟨2*(u/14)+1,by have := residue_43 h; omega⟩
  rw [← seed_product] at both
  exact ((by decide : Nat.Prime 43).dvd_mul.mp both).resolve_left first

theorem two_sources {R : Finset ℕ} {a u : ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃ X⊆R, ∃ i j k l : ℕ, 43∈R\X ∧ 11∈R\X ∧
      (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p) ∧
      ((2^(7*u)+1)/(2^u+1))*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p) ∧
      i+k=a-14 ∧ j+l=9 := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*((2^(7*u)+1)/(2^u+1))*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [seed_product,←au]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,s2,s3⟩ := ThirteenEleven.allocation pr eq
  have yp : ∀p∈R\X,p.Prime := fun p m => (pr p (Finset.mem_sdiff.mp m).1).1
  have y43 := ThirteenEleven.source_divisor yp cy (by decide : Nat.Prime 43)
    (by decide) (by decide) (in_second odd no7)
  have y11 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11)
    (by decide) (by decide)).1 43 y43 (by decide)
  exact ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩

theorem trimmed {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1) ∧
    (l=2 → (∑p∈S,(p+1).factorization 3)≤1) := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have yp : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have no43 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 43) (by decide) (by decide)).2.2.2 div
  have only := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11) (by decide) (by decide)).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc c2 c3 p mp edge
    have mem := (ThirteenEleven.forest_facts yp cy hc c2 c3).1 p (sub mp) edge
    have c43 : c≠43 := fun h => no43 p (sub mp) (h ▸ edge)
    have c11 : c≠11 := by
      rintro rfl
      have eq := only p (sub mp) 43 y43 edge (by decide)
      exact (mem_erase.mp mp).1 eq
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,mem⟩⟩
  · intro c hc c2 c3 p mp q mq
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.1 p (sub mp) q (sub mq)
  · intro c hc c2 c3 p mp
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.2.1 p (sub mp)
  · intro hl
    have val := ThirteenEleven.pool_valuation yp cy 3
    have no : 3∉Y := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,zero_add,add_zero] at val
    have split := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    have one : (12:ℕ).factorization 3=1 := by decide +kernel
    change _ + (12:ℕ).factorization 3 = _ at split
    rw [one] at split
    have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    omega

/-- Removing 43 and 11 cancels both denominator primes. The numerator at
43 supplies 11, so only a division by 43 is required in the source. -/
theorem trimmed_balance {Y : Finset ℕ} {D k l : ℕ} (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) ∧
      (l=2 → (D/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)) := by
  let S := (Y.erase 11).erase 43
  have in43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have numerator : (∏p∈Y,(p+1)) = (12*44)*(∏p∈S,(p+1)) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p+1) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p+1) in43]
    change 12*(44*_)=(12*44)*_
    ring
  have denominator : (∏p∈Y,p) = (11*43)*(∏p∈S,p) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p) in43]
    ring
  rw [numerator,denominator] at cy
  have canc : 43*(D/43)=D := Nat.mul_div_cancel' div
  rw [←canc] at cy
  have eq : (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11*43)
    linear_combination cy
  refine ⟨eq,?_⟩
  rintro rfl
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  linear_combination eq

theorem trimmed_subset {U X : Finset ℕ} :
    (((insert 11 (insert 43 U) \ X).erase 11).erase 43)⊆U := by
  intro p m
  obtain ⟨n43,m⟩ := mem_erase.mp m
  obtain ⟨n11,m⟩ := mem_erase.mp m
  rcases mem_insert.mp (mem_sdiff.mp m).1 with h|m
  · exact (n11 h).elim
  · exact (mem_insert.mp m).resolve_left n43

theorem branch {a u : ℕ} {U : Finset ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    Nonempty (Branch a u) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  obtain ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩ := two_sources floor au odd no7 rp glob
  let Y := R\X
  let S := (Y.erase 11).erase 43
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => rp p (mem_sdiff.mp m).1
  have sp : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => yp p (mem_of_mem_erase (mem_of_mem_erase m))
  obtain ⟨child,unique,square,budget⟩ := trimmed yp y43 y11 (in_second odd no7) cy
  obtain ⟨remain,oneRemain⟩ := trimmed_balance y43 y11 (in_second odd no7) cy
  have first := ThirteenPhase.scalar (fun p m => (rp p (sub m)).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have firstErase := ThirteenPhase.eleven_weight y11
  have second : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have secondErase := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p : ℕ => 1+1/(p:ℚ)) second
  change weight S*(1+1/(43:ℚ))=weight (Y.erase 11) at secondErase
  have removed : weight Y*(43/48)=weight S := by
    change weight Y=weight (Y.erase 11)*(12/11) at firstErase
    rw [firstErase,←secondErase]
    ring
  have minY : 48/43≤weight Y := by
    have one : 1≤weight S := ThirteenPhase.weight_one_le S
    linarith
  exact ⟨⟨X,Y,S,i,j,by omega,first,total,ThirteenPhase.weight_one_le X,minY,removed,
    sp,child,unique,square,fun seven => budget (by omega),k,l,⟨s2,s3⟩,remain,
    fun seven => oneRemain (by omega)⟩⟩

end Thirteen43Allocation

/- The repeated-prime exponent thirteen admits no input with 43 in the dyadic seed. -/
namespace OMA.Thirteen43
open Finset

theorem no_seed_43 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ), a%(2*d)≠d) : ¬43∣2^a+1 := by
  intro seed
  obtain ⟨u,au,odd,no7,hu⟩ := large_quotient pr bal floor sieve seed
  obtain ⟨b⟩ := Thirteen43Allocation.branch floor au odd no7 pr bal
  obtain ⟨seven,low,high⟩ := Forest43Gap.phases hu (by omega : u<a) b.jle b.first b.total b.oneX b.minY
  rw [b.removed] at low high
  exact (not_lt_of_ge low.le) (Forest43Gap.mass_gap b.prime b.child b.unique b.square (b.budget seven) high)

end OMA.Thirteen43

#print axioms OMA.Thirteen43.no_seed_43
#print axioms OMA.Thirteen43.exponent_phases
#print axioms OMA.Thirteen43.large_quotient
#print axioms OMA.Thirteen43.single_supplier
#print axioms OMA.Thirteen43.small_suppliers
#print axioms OMA.Thirteen43.forced257
