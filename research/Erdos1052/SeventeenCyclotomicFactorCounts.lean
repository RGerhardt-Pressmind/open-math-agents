import SeventeenCyclotomicWeights

/-! Every distinct prime in every selected cyclotomic component has its own
source and divisor index. Their actual prime-factor counts can be summed. -/
namespace OMA.Fresh0510.CyclotomicWeights

open Finset Polynomial
open OMA.Fresh0510.FixedCutoff

theorem component_prime_order {C b k r : ℕ} (odd : ¬2∣C) (cop : C.Coprime k)
    (mem : r∈(component C b k).primeFactors) :
    r∈C.primeFactors ∧ orderOf ((b:ℕ):ZMod r)=2*k := by
  obtain ⟨rp,div,_⟩ := Nat.mem_primeFactors.mp mem
  let z:=((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs
  have rc := div.trans (Nat.gcd_dvd_left C z)
  have rv := div.trans (Nat.gcd_dvd_right C z)
  have : Fact r.Prime := ⟨rp⟩
  have exclude : ¬r∣2*k := by
    intro hit
    rcases rp.dvd_mul.mp hit with two|factor
    · exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp two) ▸ rc)
    · exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rc factor)
  let : NeZero ((2*k:ℕ):ZMod r) := ⟨fun h0 => exclude ((ZMod.natCast_eq_zero_iff _ _).mp h0)⟩
  have root : IsRoot (cyclotomic (2*k) (ZMod r)) (b:ZMod r) := by
    have id : (Int.castRingHom (ZMod r)) (b:ℤ)=(b:ZMod r) := by simp
    rw [IsRoot.def,←map_cyclotomic_int (2*k) (ZMod r),eval_map,←id,eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast rv)
  exact ⟨Nat.mem_primeFactors.mpr ⟨rp,rc,by rintro rfl;exact odd (dvd_zero _)⟩,
    (isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

noncomputable def layer_sum (C b scale u : ℕ) : ℕ :=
  ∑d∈u.divisors,(component C b (scale*d)).primeFactors.card

/-- This bound also counts three or more distinct factors of a single component. -/
theorem layer_sum_le {C b scale u e : ℕ} (odd : ¬2∣C) (cop : C.Coprime e)
    (scalePos : 0<scale) (phase : e=scale*u) : layer_sum C b scale u≤C.primeFactors.card := by
  have term (d : ℕ) (hd : d∈u.divisors) :
      (component C b (scale*d)).primeFactors.card ≤
      (C.primeFactors.filter fun r => orderOf ((b:ℕ):ZMod r)=(2*scale)*d).card := by
    have kd : scale*d∣e := phase ▸ Nat.mul_dvd_mul_left scale (Nat.mem_divisors.mp hd).1
    apply Finset.card_le_card
    intro r rm
    obtain ⟨mem,order⟩ := component_prime_order odd (cop.of_dvd_right kd) rm
    exact Finset.mem_filter.mpr ⟨mem,by simpa only [Nat.mul_assoc] using order⟩
  exact (Finset.sum_le_sum term).trans (order_count_le C b (2*scale) (by positivity) u.divisors)

private theorem half_coprime {x t C : ℕ} (g : t.gcd (x^t+1)=2)
    (fac : x^t+1=2*C) (odd : ¬2∣C) : C.Coprime t := by
  apply Nat.coprime_of_dvd
  intro r rp rc rt
  have d : r∣x^t+1 := fac ▸ rc.trans (dvd_mul_left _ _)
  have small : r∣2 := g ▸ Nat.dvd_gcd rt d
  exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp small) ▸ rc)

theorem three_layer_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    layer_sum (2^a+1) 16 1 (a/4)+layer_sum ((17^b+1)/2) 17 2 (b/2)+
      layer_sum ((29^e+1)/2) 29 (2^s) (e/2^s)+4≤a := by
  dsimp only
  let a:=padicValNat 2 n
  let b:=n.factorization 17
  let e:=n.factorization 29
  let s:=padicValNat 2 e
  let u:=a/4
  let v:=b/2
  let w:=e/2^s
  let D:=2^a+1
  let E:=(17^b+1)/2
  let F:=(29^e+1)/2
  let N:=D*(E*F)
  change a%8=4 at ha
  have member17 : 17∈({17,29}:Finset ℕ) := by decide
  have b4 : b%4=2 := OMA.Fixed1729.phase17 hn hs member17 phase
  have a4 : a=4*u := by dsimp [u];omega
  have b2 : b=2*v := by dsimp [v];omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have ov : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
  have epos : 0<e := lt_of_lt_of_le (by decide : 0<2)
    (((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 29).mp (by decide)).2.2)
  have ow : Odd w := by
    have v := Nat.not_dvd_ordCompl Nat.prime_two epos.ne'
    change ¬2∣e/2^e.factorization 2 at v
    rw [Nat.factorization_def _ Nat.prime_two] at v
    exact Nat.odd_iff.mpr (by change e/2^(padicValNat 2 e)%2=1;omega)
  have es : e=2^s*w := by
    have t := Nat.ordProj_mul_ordCompl_eq_self e 2
    change 2^e.factorization 2*(e/2^e.factorization 2)=e at t
    rw [Nat.factorization_def _ Nat.prime_two] at t
    exact t.symm
  have mE : (17^b+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have mF : (29^e+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have sE : 17^b+1=2*E := by dsimp [E];omega
  have sF : 29^e+1=2*F := by dsimp [F];omega
  have oE : ¬2∣E := by dsimp [E];omega
  have oF : ¬2∣F := by dsimp [F];omega
  have oD : ¬2∣D := by
    have k := dvd_pow_self 2 (by omega : a≠0)
    change ¬2∣2^a+1;omega
  obtain ⟨gA,gB,gC⟩ := OMA.Fresh0510.fixed_from_original hn hs e3 ha phase div29 uniq no5
  have cu : D.Coprime u := by
    apply Nat.coprime_of_dvd
    intro r rp rd ru
    have ua : u∣a := ⟨4,a4.trans (Nat.mul_comm _ _)⟩
    exact rp.not_dvd_one (gA ▸ Nat.dvd_gcd (ru.trans ua) rd)
  have first := layer_sum_le (b:=16) oD cu (by decide : 0<1) (show u=1*u by simp)
  have second := layer_sum_le (b:=17) oE (half_coprime gB sE oE) (by decide : 0<2) b2
  have third := layer_sum_le (b:=29) oF (half_coprime gC sF oF) (by positivity) es
  have cap := three_source_capacity hn hs e3 ha phase div29 uniq no5
  change D.primeFactors.card+E.primeFactors.card+F.primeFactors.card+4≤a at cap
  change layer_sum D 16 1 u+layer_sum E 17 2 v+layer_sum F 29 (2^s) w+4≤a
  omega

#print axioms component_prime_order
#print axioms three_layer_sum

end OMA.Fresh0510.CyclotomicWeights
