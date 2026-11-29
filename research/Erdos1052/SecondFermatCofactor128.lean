import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-! The second Fermat cofactor in the 128 modulo 256 branch of #44122.H3.
The prime Q=5704689200685129054721 divides the dyadic source and belongs to
the repeated odd prime support. Write s for the two-adic valuation of its
exponent. Either s=3, s=4, s=8, or s≥10. Each of the three low alternatives
forces further kernel primes, with explicit divisibility of their exponents.
The seven base inputs and the literal full H3 implication are both provided. -/

/- Binary Lucas certificates for primes forced by the second factor of F7. -/

namespace OMA.Large128Pow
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

end OMA.Large128Pow

namespace OMA.Large128Lucas
open OMA.Large128Pow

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


end OMA.Large128Lucas



namespace OMA.Large128Certs

open OMA.Large128Lucas

theorem c2 : Nat.Prime 2 := by norm_num

theorem c3 : Nat.Prime 3 := by norm_num

theorem c5 : Nat.Prime 5 := by norm_num

theorem c7 : Nat.Prime 7 := by norm_num

theorem c11 : Nat.Prime 11 := by norm_num

theorem c13 : Nat.Prime 13 := by norm_num

theorem c17 : Nat.Prime 17 := by norm_num

theorem c31 : Nat.Prime 31 := by norm_num

theorem c37 : Nat.Prime 37 := by norm_num

theorem c47 : Nat.Prime 47 := by norm_num

theorem c59 : Nat.Prime 59 := by norm_num

theorem c139 : Nat.Prime 139 := by norm_num

theorem c167 : Nat.Prime 167 := by norm_num

theorem c283 : Nat.Prime 283 := by norm_num

theorem c389 : Nat.Prime 389 := by norm_num

theorem c1783 : Nat.Prime 1783 := by norm_num

theorem c2203 : Nat.Prime 2203 := by norm_num

theorem c2711 : Nat.Prime 2711 := by norm_num

theorem c12497 : Nat.Prime 12497 := by norm_num

theorem c92849 : Nat.Prime 92849 := by norm_num

set_option maxRecDepth 32768 in
theorem c225601 : Nat.Prime 225601 := by
  apply certify 225601 7 18 [2,2,2,2,2,2,3,5,5,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,3,5,5,47]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=47 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c47
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c994501 : Nat.Prime 994501 := by
  apply certify 994501 2 20 [2,2,3,3,5,5,5,13,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,3,3,5,5,5,13,17]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=17 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c13
    · exact c17
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c2429057 : Nat.Prime 2429057 := by
  apply certify 2429057 3 22 [2,2,2,2,2,2,2,7,2711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,7,2711]:List ℕ), q=2 ∨ q=7 ∨ q=2711 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c2711
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c6939437 : Nat.Prime 6939437 := by
  apply certify 6939437 2 23 [2,2,7,139,1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,7,139,1783]:List ℕ), q=2 ∨ q=7 ∨ q=139 ∨ q=1783 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c139
    · exact c1783
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c31382963 : Nat.Prime 31382963 := by
  apply certify 31382963 2 25 [2,13,13,92849] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,13,13,92849]:List ℕ), q=2 ∨ q=13 ∨ q=92849 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c13
    · exact c92849
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c55515497 : Nat.Prime 55515497 := by
  apply certify 55515497 3 26 [2,2,2,6939437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,6939437]:List ℕ), q=2 ∨ q=6939437 := by decide +kernel
    rcases h q hq with rfl|rfl
    · exact c2
    · exact c6939437
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c59932673 : Nat.Prime 59932673 := by
  apply certify 59932673 3 26 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,59]:List ℕ), q=2 ∨ q=31 ∨ q=59 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c31
    · exact c59
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c84546817 : Nat.Prime 84546817 := by
  apply certify 84546817 7 27 [2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c169093633 : Nat.Prime 169093633 := by
  apply certify 169093633 5 28 [2,2,2,2,2,2,2,2,2,3,283,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,283,389]:List ℕ), q=2 ∨ q=3 ∨ q=283 ∨ q=389 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c283
    · exact c389
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c902404001 : Nat.Prime 902404001 := by
  apply certify 902404001 3 30 [2,2,2,2,2,5,5,5,225601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,5,5,5,225601]:List ℕ), q=2 ∨ q=5 ∨ q=225601 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c225601
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c1471861481 : Nat.Prime 1471861481 := by
  apply certify 1471861481 3 31 [2,2,2,5,37,994501] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,5,37,994501]:List ℕ), q=2 ∨ q=5 ∨ q=37 ∨ q=994501 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c37
    · exact c994501
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c733803839347 : Nat.Prime 733803839347 := by
  apply certify 733803839347 2 40 [2,3,2203,55515497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,3,2203,55515497]:List ℕ), q=2 ∨ q=3 ∨ q=2203 ∨ q=55515497 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2203
    · exact c55515497
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c4072970629036927147729 : Nat.Prime 4072970629036927147729 := by
  apply certify 4072970629036927147729 7 72 [2,2,2,2,3,11,167,31382963,1471861481] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,3,11,167,31382963,1471861481]:List ℕ), q=2 ∨ q=3 ∨ q=11 ∨ q=167 ∨ q=31382963 ∨ q=1471861481 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c11
    · exact c167
    · exact c31382963
    · exact c1471861481
  · decide +kernel

set_option maxRecDepth 32768 in
theorem c5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply certify 5704689200685129054721 21 73 [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q hq
    have h : ∀q∈([2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,12497,733803839347]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=12497 ∨ q=733803839347 := by decide +kernel
    rcases h q hq with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c12497
    · exact c733803839347
  · decide +kernel

end OMA.Large128Certs

/- Consequences of the actual unitary divisor product in the 128 modulo 256 branch. -/
namespace OMA.Large128
open Finset OMA.Large128Certs

abbrev Q : ℕ := 5704689200685129054721
abbrev Kernel (n : ℕ) (S : Finset ℕ) := ∀ p : ℕ, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n
abbrev Floor (S : Finset ℕ) := ∀ p∈S, 25000≤p
abbrev Listed (p : ℕ) := p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967
abbrev Small (n : ℕ) := ∀p:ℕ, p.Prime → p∣n → p<5057 → Listed p
abbrev valuation (n p : ℕ) := padicValNat 2 (n.factorization p)

theorem divides_component {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (cd : c∣b^n.factorization b+1) : c∣n := by
  have bm := Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
  have dv : c∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^n.factorization p) bm)
    simpa only [Nat.add_comm] using cd
  exact (cp.dvd_mul.mp dv).resolve_left fun d => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp d)

private theorem nonsquare {n p : ℕ} {S : Finset ℕ} (hs : Kernel n S) (floor : Floor S)
    (pp : p.Prime) (p2 : p≠2) (low : p<25000) : ¬p^2∣n :=
  fun d => (not_le_of_gt low) (floor p ((hs p).mpr ⟨pp,p2,d⟩))

theorem small_exponent {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (low : p<25000) :
    n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  have ns := nonsquare hs floor pp p2 low
  have nb : ¬2≤n.factorization p := fun e => ns ((pp.pow_dvd_iff_le_factorization h.2.ne').mpr e)
  omega

theorem even_member {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (pp : p.Prime) (p2 : p≠2) (dp : p∣n) (ev : Even (n.factorization p)) : p∈S := by
  have pos := pp.factorization_pos_of_dvd h.2.ne' dp
  obtain ⟨k,hk⟩ := ev
  exact (hs p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

private theorem dyadic_index {e : ℕ} (ep : 0<e) :
    ∃u : ℕ, Odd u ∧ e=2^(padicValNat 2 e)*u := by
  let u := e/2^(e.factorization 2)
  have nu : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two ep.ne'
  have eq : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  exact ⟨u,Nat.odd_iff.mpr (by omega),by simpa only [Nat.factorization_def _ Nat.prime_two] using eq.symm⟩

theorem dyadic_divisor {b e : ℕ} (ep : 0<e) : b^(2^(padicValNat 2 e))+1∣b^e+1 := by
  obtain ⟨u,odd,eq⟩ := dyadic_index ep
  have d := odd.nat_add_dvd_pow_add_pow (b^(2^(padicValNat 2 e))) 1
  rwa [one_pow,←pow_mul,←eq] at d

theorem phase_divisor {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (phase : valuation n b=s)
    (fd : c∣b^(2^s)+1) : c∣n := by
  have d := dyadic_divisor (b:=b) (bp.factorization_pos_of_dvd h.2.ne' bn)
  change b^(2^(valuation n b))+1∣b^(n.factorization b)+1 at d
  rw [phase] at d
  exact divides_component h bp bn cp c2 (fd.trans d)

theorem low_obstruction {n b c s : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bp : b.Prime) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (fd : c∣b^(2^s)+1) : valuation n b≠s :=
  fun phase => off (small c cp (phase_divisor h bp bn cp c2 phase fd) low)

theorem shifted_simple_impossible {n b c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (bp : b.Prime) (b2 : b≠2)
    (below : b<25000) (cp : c.Prime) (c2 : c≠2) (low : c<5057) (off : ¬Listed c)
    (step : c∣b+1) : ¬b∣n := by
  intro bn
  have e := small_exponent h hs floor bp b2 bn below
  exact off (small c cp (divides_component h bp bn cp c2 (by simpa only [e,pow_one] using step)) low)

private theorem odd_shift {b e c : ℕ} (odd : Odd e) (d : c∣b+1) : c∣b^e+1 :=
  d.trans (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow b 1)

theorem even_forbidden {n b c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (off : ¬c∣n) (step : c∣b+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  · exact (off (divides_component h bp bn cp c2 (odd_shift odd step))).elim

theorem even_paid {n b f c : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (bp : b.Prime) (bn : b∣n)
    (fp : f.Prime) (f2 : f≠2) (fn' : f∣n) (flow : f<25000) (bf : b≠f)
    (cp : c.Prime) (c2 : c≠2) (clow : c<25000) (cb : c∣b+1) (cf : c∣f+1) :
    Even (n.factorization b) := by
  rcases Nat.even_or_odd (n.factorization b) with ev|odd
  · exact ev
  exfalso
  have one := small_exponent h hs floor fp f2 fn' flow
  have left : c∣1+b^n.factorization b := by simpa only [Nat.add_comm] using odd_shift odd cb
  have right : c∣1+f^n.factorization f := by simpa only [one,pow_one,Nat.add_comm] using cf
  have sub : ({b,f}:Finset ℕ)⊆n.primeFactors := by
    intro p mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨bp,bn,h.2.ne'⟩
    · have e := Finset.mem_singleton.mp mem
      exact e ▸ Nat.mem_primeFactors.mpr ⟨fp,fn',h.2.ne'⟩
  have dv : (∏p∈({b,f}:Finset ℕ), (1+p^n.factorization p))∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_pair bf] at dv
  have twice : c^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul left right).trans dv
  have cop : (c^2).Coprime 2 := (Nat.coprime_pow_left_iff (by decide : 0<2) c 2).mpr
    (cp.coprime_iff_not_dvd.mpr fun dc => c2 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp dc))
  exact nonsquare hs floor cp c2 clow (cop.dvd_of_dvd_mul_left twice)

end OMA.Large128

/- Dyadic valuation restrictions for Q and its forced prime successors. -/
namespace OMA.Large128
open OMA.Large128Certs

private theorem val_pos {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime) (bn : b∣n)
    (ev : Even (n.factorization b)) : 1≤valuation n b := by
  have ep := bp.factorization_pos_of_dvd h.2.ne' bn
  have positive : 0<valuation n b := by
    simpa only [valuation,Nat.factorization_def _ Nat.prime_two] using
      Nat.prime_two.factorization_pos_of_dvd ep.ne' ev.two_dvd
  omega

private theorem pow_dvd_of_val {n b k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (bp : b.Prime)
    (bn : b∣n) (lb : k≤valuation n b) : 2^k∣n.factorization b := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (bp.factorization_pos_of_dvd h.2.ne' bn).ne').mpr
  simpa only [Nat.factorization_def _ Nat.prime_two] using lb

theorem base_valuation {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (qn : Q∣n) (ev : Even (n.factorization Q)) :
    8∣n.factorization Q ∧
    (valuation n Q=3 ∨ valuation n Q=4 ∨ valuation n Q=8 ∨ 10≤valuation n Q) := by
  have lo := val_pos h c5704689200685129054721 qn ev
  have h1 := low_obstruction (s:=1) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 277) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 := low_obstruction (s:=6) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 := low_obstruction (s:=7) h small c5704689200685129054721 qn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  have n11329 := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 11329) (by decide) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide)
  have h5 : valuation n Q≠5 := fun e => n11329 (phase_divisor h c5704689200685129054721 qn (by norm_num) (by decide) e (by decide +kernel))
  have n13313 := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 13313) (by decide) (by decide) (by norm_num : Nat.Prime 317) (by decide) (by decide) (by decide) (by decide)
  have h9 : valuation n Q≠9 := fun e => n13313 (phase_divisor h c5704689200685129054721 qn (by norm_num) (by decide) e (by decide +kernel))
  dsimp only [Q] at *
  exact ⟨pow_dvd_of_val h c5704689200685129054721 qn (by omega : 3≤valuation n 5704689200685129054721),by omega⟩

private theorem base4072970629036927147729 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 4072970629036927147729∣n) (ev : Even (n.factorization 4072970629036927147729)) : 4∣n.factorization 4072970629036927147729 := by
  have lo := val_pos h c4072970629036927147729 bn ev
  have h1 := low_obstruction (s:=1) h small c4072970629036927147729 bn (by norm_num : Nat.Prime 733) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c4072970629036927147729 bn (by omega)

private theorem base2429057 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 2429057∣n) (ev : Even (n.factorization 2429057)) : 256∣n.factorization 2429057 := by
  have lo := val_pos h c2429057 bn ev
  have h1 := low_obstruction (s:=1) h small c2429057 bn (by norm_num : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c2429057 bn (by norm_num : Nat.Prime 4993) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c2429057 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := low_obstruction (s:=4) h small c2429057 bn (by norm_num : Nat.Prime 2273) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5 := low_obstruction (s:=5) h small c2429057 bn (by norm_num : Nat.Prime 641) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 := low_obstruction (s:=6) h small c2429057 bn (by norm_num : Nat.Prime 1409) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 := low_obstruction (s:=7) h small c2429057 bn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=8) h c2429057 bn (by omega)

private theorem base902404001 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 902404001∣n) (ev : Even (n.factorization 902404001)) : 4∣n.factorization 902404001 := by
  have lo := val_pos h c902404001 bn ev
  have h1 := low_obstruction (s:=1) h small c902404001 bn (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c902404001 bn (by omega)

private theorem base59932673 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 59932673∣n) (ev : Even (n.factorization 59932673)) : 4∣n.factorization 59932673 := by
  have lo := val_pos h c59932673 bn ev
  have h1 := low_obstruction (s:=1) h small c59932673 bn (by norm_num : Nat.Prime 13) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=2) h c59932673 bn (by omega)

private theorem base169093633 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 169093633∣n) (ev : Even (n.factorization 169093633)) : 16∣n.factorization 169093633 := by
  have lo := val_pos h c169093633 bn ev
  have h1 := low_obstruction (s:=1) h small c169093633 bn (by norm_num : Nat.Prime 613) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c169093633 bn (by norm_num : Nat.Prime 73) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c169093633 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=4) h c169093633 bn (by omega)

private theorem base84546817 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : Small n)
    (bn : 84546817∣n) (ev : Even (n.factorization 84546817)) : 32∣n.factorization 84546817 := by
  have lo := val_pos h c84546817 bn ev
  have h1 := low_obstruction (s:=1) h small c84546817 bn (by norm_num : Nat.Prime 2161) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := low_obstruction (s:=2) h small c84546817 bn (by norm_num : Nat.Prime 1481) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := low_obstruction (s:=3) h small c84546817 bn (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := low_obstruction (s:=4) h small c84546817 bn (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide) (by decide +kernel)
  exact pow_dvd_of_val (k:=5) h c84546817 bn (by omega)

private theorem phase_four_169093633 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (bn : 169093633∣n) :
    valuation n 169093633≠4 := by
  intro phase
  have step {b c : ℕ} (bp : b.Prime) (b2 : b≠2) (low : b<25000) (dv : b∣n)
      (cp : c.Prime) (c2 : c≠2) (cd : c∣b+1) : c∣n := by
    have one := small_exponent h hs floor bp b2 dv low
    exact divides_component h bp dv cp c2 (by simpa only [one,pow_one] using cd)
  have d1 := phase_divisor h c169093633 bn (by norm_num : Nat.Prime 24481) (by decide) phase (by decide +kernel)
  have d2 := step (by norm_num) (by decide) (by decide) d1 (by norm_num : Nat.Prime 12241) (by decide) (by decide)
  have d3 := step (by norm_num) (by decide) (by decide) d2 (by norm_num : Nat.Prime 6121) (by decide) (by decide)
  have d4 := step (by norm_num) (by decide) (by decide) d3 (by norm_num : Nat.Prime 3061) (by decide) (by decide)
  exact (by decide : ¬Listed 3061) (small 3061 (by norm_num) d4 (by decide))

theorem third_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (small : Small n) (qn : Q∣n) (e : valuation n Q=3) :
    4072970629036927147729∈S ∧ 4∣n.factorization 4072970629036927147729 := by
  have bn := phase_divisor h c5704689200685129054721 qn c4072970629036927147729
    (by decide) e (by decide +kernel)
  have bad : ¬37∣n := fun d => (by decide : ¬Listed 37) (small 37 (by norm_num) d (by decide))
  have ev := even_forbidden h c4072970629036927147729 bn (by norm_num : Nat.Prime 37) (by decide) bad (by decide)
  exact ⟨even_member h hs c4072970629036927147729 (by decide) bn ev,base4072970629036927147729 h small bn ev⟩

theorem fourth_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (fiv : 5∣n) (qn : Q∣n) (e : valuation n Q=4) :
    2429057∈S ∧ 256∣n.factorization 2429057 ∧ 902404001∈S ∧ 4∣n.factorization 902404001 := by
  have an := phase_divisor h c5704689200685129054721 qn c2429057 (by decide) e (by decide +kernel)
  have bn := phase_divisor h c5704689200685129054721 qn c902404001 (by decide) e (by decide +kernel)
  have ae := even_paid h hs floor c2429057 an (by norm_num : Nat.Prime 5) (by decide) fiv (by decide)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide)
  have be := even_paid h hs floor c902404001 bn (by norm_num : Nat.Prime 5) (by decide) fiv (by decide)
    (by decide) Nat.prime_three (by decide) (by decide) (by decide) (by decide)
  exact ⟨even_member h hs c2429057 (by decide) an ae,base2429057 h small an ae,
    even_member h hs c902404001 (by decide) bn be,base902404001 h small bn be⟩

theorem eighth_phase {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (small : Small n) (qn : Q∣n) (e : valuation n Q=8) :
    59932673∈S ∧ 4∣n.factorization 59932673 ∧ 169093633∣n ∧
    ((169093633∈S ∧ 32∣n.factorization 169093633) ∨ (84546817∈S ∧ 32∣n.factorization 84546817)) := by
  have an := phase_divisor h c5704689200685129054721 qn c59932673 (by decide) e (by decide +kernel)
  have bn := phase_divisor h c5704689200685129054721 qn c169093633 (by decide) e (by decide +kernel)
  have bad : ¬37∣n := fun d => (by decide : ¬Listed 37) (small 37 (by norm_num) d (by decide))
  have ae := even_forbidden h c59932673 an (by norm_num : Nat.Prime 37) (by decide) bad (by decide)
  refine ⟨even_member h hs c59932673 (by decide) an ae,base59932673 h small an ae,bn,?_⟩
  rcases Nat.even_or_odd (n.factorization 169093633) with be|bo
  · have div16 : 2^4∣n.factorization 169093633 := base169093633 h small bn be
    have lb : 4≤valuation n 169093633 := by
      simpa only [valuation,Nat.factorization_def _ Nat.prime_two] using
        (Nat.prime_two.pow_dvd_iff_le_factorization (c169093633.factorization_pos_of_dvd h.2.ne' bn).ne').mp div16
    have off := phase_four_169093633 h hs floor small bn
    exact Or.inl ⟨even_member h hs c169093633 (by decide) bn be,pow_dvd_of_val (k:=5) h c169093633 bn (by omega)⟩
  · have induced : 84546817∣169093633^n.factorization 169093633+1 :=
      (show 84546817∣169093633+1 by decide).trans
        (by simpa only [one_pow] using bo.nat_add_dvd_pow_add_pow (169093633:ℕ) 1)
    have cn := divides_component h c169093633 bn c84546817 (by decide) induced
    have nb := shifted_simple_impossible h hs floor small (by norm_num : Nat.Prime 6301)
      (by decide) (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide)
    have ce := even_forbidden h c84546817 cn (by norm_num : Nat.Prime 6301) (by decide) nb (by decide)
    exact Or.inr ⟨even_member h hs c84546817 (by decide) cn ce,base84546817 h small cn ce⟩

end OMA.Large128

/- A third distinct repeated prime in the eighth dyadic phase. -/
namespace OMA.Large128
open OMA.Large128Certs

private theorem prime_two_mod_three (n : ℕ) (rem : n%3=2) :
    ∃r:ℕ, r.Prime ∧ r∣n ∧ r%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    by_cases good : p%3=2
    · exact ⟨p,pp,pd,good⟩
    obtain ⟨k,hk⟩ := pd
    have kp : 0<k := by
      by_contra! zero
      have e : k=0 := by omega
      simp [e] at hk
      omega
    have lt : k<n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kp
    have kr : k%3=2 := by
      rw [hk,Nat.mul_mod] at rem
      rcases (show p%3=0 ∨ p%3=1 by omega) with m|m
      · simp [m] at rem
      · simp only [m,one_mul,Nat.mod_mod] at rem
        exact rem
    obtain ⟨r,rp,rk,mod⟩ := ih k lt kr
    exact ⟨r,rp,rk.trans ⟨p,by rw [hk,mul_comm]⟩,mod⟩

private def eighthRemainder : ℕ := (Q^256+1)/(2*59932673*169093633)
private def eighthKnown : ℕ := 2*5*59649589127497217*Q*59932673*169093633*84546817

set_option maxRecDepth 65536 in
private theorem remainder_certificate :
    eighthRemainder∣Q^256+1 ∧ eighthRemainder%3=2 ∧ eighthRemainder.Coprime eighthKnown := by
  decide +kernel

private theorem eighth_order {r : ℕ} (rp : r.Prime) (large : 2<r) (rd : r∣Q^256+1) :
    512∣r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  have neg : (Q : ZMod r)^(2^8:ℕ) = -1 := by
    have z : ((Q^256+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr rd
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have ne : (-1:ZMod r)≠1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by
      have : (2:ZMod r)=0 := by linear_combination -eq
      exact_mod_cast this
    exact (by omega : ¬r≤2) (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 r).mp two))
  have ord : orderOf (Q:ZMod r) = 2^(8+1) :=
    orderOf_eq_prime_pow (p:=2) (n:=8) (by rw [neg]; exact ne) (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nz : (Q:ZMod r)≠0 := fun eq => by
    rw [eq,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have dvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dvd
  exact dvd

/-- After both named phase-eight factors have been extracted, an additional
repeated prime lies in the residue class 1025 modulo 1536. -/
theorem additional_eighth_prime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : Kernel n S) (floor : Floor S) (five : 5∣n) (qn : Q∣n) (phase : valuation n Q=8) :
    ∃r∈S, r.Prime ∧ 25601≤r ∧ r%1536=1025 ∧
      r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) ∧
      Even (n.factorization r) := by
  obtain ⟨divisor,rem,coprime⟩ := remainder_certificate
  obtain ⟨r,rp,rd,mod⟩ := prime_two_mod_three eighthRemainder rem
  have excluded : ¬r∣eighthKnown := rp.coprime_iff_not_dvd.mp (coprime.coprime_dvd_left rd)
  have r2 : r≠2 := by rintro rfl; exact excluded (by decide +kernel)
  have r5 : r≠5 := by rintro rfl; exact excluded (by decide +kernel)
  have fd := rd.trans divisor
  have rn := phase_divisor h c5704689200685129054721 qn rp r2 phase fd
  have ev := even_paid h hs floor rp rn (by norm_num : Nat.Prime 5) (by decide) five (by decide) r5
    Nat.prime_three (by decide) (by decide) (by omega) (by decide)
  have member := even_member h hs rp r2 rn ev
  have outside : r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl|rfl|rfl) <;> exact excluded (by decide +kernel)
  have lb := floor r member
  have order := eighth_order rp (by omega) fd
  rcases order with ⟨k,hk⟩
  have residue : r%1536=1025 := by omega
  exact ⟨r,member,rp,by omega,residue,outside,ev⟩

end OMA.Large128

/- The second prime factor of F7 in the literal #44122.H3 equations. -/
namespace OMA.Large128
open Finset OMA.Large128Certs

structure Profile (n : ℕ) (S : Finset ℕ) : Prop where
  source : Q∣2^(padicValNat 2 n)+1
  divides : Q∣n
  member : Q∈S
  positive : 0<n.factorization Q
  even : Even (n.factorization Q)
  eight : 8∣n.factorization Q
  dyadicDivisor : Q^(2^(valuation n Q))+1∣Q^n.factorization Q+1
  cases : valuation n Q=3 ∨ valuation n Q=4 ∨ valuation n Q=8 ∨ 10≤valuation n Q
  third : valuation n Q=3 → 4072970629036927147729∈S ∧ 4∣n.factorization 4072970629036927147729
  fourth : valuation n Q=4 → 2429057∈S ∧ 256∣n.factorization 2429057 ∧
    902404001∈S ∧ 4∣n.factorization 902404001
  eighth : valuation n Q=8 → 59932673∈S ∧ 4∣n.factorization 59932673 ∧ 169093633∣n ∧
    ((169093633∈S ∧ 32∣n.factorization 169093633) ∨ (84546817∈S ∧ 32∣n.factorization 84546817))

  extraEighth : valuation n Q=8 → ∃r∈S, r.Prime ∧ 25601≤r ∧ r%1536=1025 ∧
    r∉({59649589127497217,Q,59932673,169093633,84546817}:Finset ℕ) ∧ Even (n.factorization r)

/-- Only seven of the literal H3 hypotheses are needed for these restrictions. -/
theorem actual {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hs : Kernel n S)
    (floor : Floor S) (small : Small n) (five : 5∣n) (p223 : 223∣n)
    (phase : padicValNat 2 n%256=128) : Profile n S := by
  let a := padicValNat 2 n
  have eq : a=128*(2*(a/256)+1) := by change a%256=128 at phase; omega
  have odd : Odd (2*(a/256)+1) := ⟨a/256,rfl⟩
  have seed128 : 2^128+1∣2^a+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^128) 1
  have source : Q∣2^a+1 := (show Q∣2^128+1 from ⟨59649589127497217,by decide⟩).trans seed128
  have evn : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  have qn := divides_component h Nat.prime_two evn c5704689200685129054721 (by decide)
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using source)
  have qe := even_paid h hs floor c5704689200685129054721 qn (by norm_num : Nat.Prime 223)
    (by decide) p223 (by decide) (by decide) (by norm_num : Nat.Prime 7)
    (by decide) (by decide) (by decide) (by decide)
  have qm := even_member h hs c5704689200685129054721 (by decide) qn qe
  have qp := c5704689200685129054721.factorization_pos_of_dvd h.2.ne' qn
  have ⟨eight,cases⟩ := base_valuation h hs floor small qn qe
  exact ⟨source,qn,qm,qp,qe,eight,dyadic_divisor qp,cases,third_phase h hs small qn,
    fourth_phase h hs floor small five qn,eighth_phase h hs floor small qn,
    additional_eighth_prime h hs floor five qn⟩

/-- The full H3 antecedent of the registered reduction entails the cofactor profile. -/
theorem h3_profile : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 128 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n → padicValNat 2 n % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    Profile n S := by
  rintro n h _ S hs _ _ _ _ five _ _ _ _ _ _ small m223 _ _ _ _ floor _ _ phase _ _ _ _
  exact actual h hs floor small five m223 phase

end OMA.Large128

#print axioms OMA.Large128.actual
#print axioms OMA.Large128.h3_profile
