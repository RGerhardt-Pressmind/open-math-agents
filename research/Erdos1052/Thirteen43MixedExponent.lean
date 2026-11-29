import Thirteen43OddIndices

-- Credit: @RGerhardt-Pressmind
/-! Restrictions on the odd prime power in the deep mixed 257 branch of Erdős 1052. Every proper layer gives two linked primes. Fermat residues constrain how long the layers can continue. -/

/- In the deep even phase, every proper power of the unique odd index prime forces a prime Mersenne number and a prime exponent. An exponent cannot repeat a multiplicative residue at an already forced prime. -/
namespace OMA.Thirteen43Mixed
open Finset Thirteen43Component

theorem prime_layers {K p e : ℕ} {U : Finset ℕ}
    (pr : ∀ r∈U,Allowed r) (bal : Balance (K*p^e) U)
    (large : 16≤K) (evenK : Even K) (pp : p.Prime) (p2 : p≠2) :
    ∀ j, j<e → (K*p^j+1).Prime ∧ (2^(K*p^j+1)-1).Prime := by
  intro j je
  let u := K*p^j
  let t := p^(e-j)
  have hK : 0<K := by omega
  have ularge : 16≤u := le_trans large (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
  have ue : Even u := evenK.mul_right _
  have to1 : 1<t := Nat.one_lt_pow (by omega) pp.one_lt
  have toOdd : Odd t := (pp.odd_of_ne_two p2).pow
  have sh : K*p^e=u*t := by
    rw [show e=j+(e-j) by omega,pow_add]
    simp only [u,t]; ring
  have room : u+2≤K*p^e := by
    rw [sh]
    have upper := Nat.mul_le_mul_left u (show 2≤t by omega)
    omega
  have dv : 2^u+1∣2^(K*p^e)+1 := by
    rw [sh,pow_mul 2 u t]
    simpa using toOdd.nat_add_dvd_pow_add_pow (2^u) 1
  have choice := tail_pair pr bal ularge room dv
  have mp := choice.resolve_right (Thirteen43SmallSource.no_even_mersenne
    (ue.add (by decide : Even 2)) (by omega))
  exact ⟨(Nat.prime_of_pow_sub_one_prime (by omega : u+1≠1) mp).2,mp⟩

theorem no_period {K p e : ℕ} (Kpos : 0<K) (pp : p.Prime)
    (layers : ∀j,j<e → (K*p^j+1).Prime) {j d : ℕ} (dp : 0<d) (inside : j+d<e) :
    ¬p^d ≡ 1 [MOD K*p^j+1] := by
  intro h
  have eqmod : K*p^(j+d)+1 ≡ K*p^j+1 [MOD K*p^j+1] := by
    simpa only [pow_add,←mul_assoc,mul_one] using (h.mul_left (K*p^j)).add_right 1
  have div : K*p^j+1 ∣ K*p^(j+d)+1 :=
    Nat.modEq_zero_iff_dvd.mp (eqmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have eq := (Nat.prime_dvd_prime_iff_eq (layers j (by omega)) (layers _ inside)).mp div
  have grow := (Nat.pow_lt_pow_iff_right pp.one_lt).mpr (show j<j+d by omega)
  have strict := Nat.mul_lt_mul_of_pos_left grow Kpos
  omega

theorem bounded_multiplicity {K p e : ℕ} (large : 16≤K) (Kmod : K%3=1)
    (pp : p.Prime) (ep : 0<e) (layers : ∀j,j<e → (K*p^j+1).Prime) :
    (2≤e → p%3≠2) ∧ e≤K := by
  have F : (K+1).Prime := by simpa using layers 0 ep
  have modp (two : 2≤e) : p%3≠2 := by
    intro bad
    have prime : (K*p+1).Prime := by simpa using layers 1 (by omega)
    have dvd : 3∣K*p+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.mul_mod,Kmod,bad]
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dvd
    have low := Nat.le_mul_of_pos_right K pp.pos
    omega
  refine ⟨modp,?_⟩
  by_contra! too
  have ne : p≠K+1 := by
    intro eq
    have m : p%3=2 := by rw [eq,Nat.add_mod,Kmod]
    exact modp (by omega) m
  have cop : p.Coprime (K+1) :=
    pp.coprime_iff_not_dvd.mpr fun hd => ne ((Nat.prime_dvd_prime_iff_eq pp F).mp hd)
  have turn : p^K ≡ 1 [MOD K+1] := by
    simpa using Nat.ModEq.pow_card_sub_one_eq_one F cop
  have denied := no_period (K:=K) (p:=p) (e:=e) (by omega) pp layers (j:=0) (d:=K)
    (by omega) (by omega)
  exact denied (by simpa using turn)

theorem mixed_signature {K p e : ℕ} {U : Finset ℕ}
    (pr : ∀r∈U,Allowed r) (bal : Balance (K*p^e) U) (large : 16≤K)
    (evenK : Even K) (Kmod : K%3=1) (pp : p.Prime) (p2 : p≠2) (ep : 0<e) :
    (∀j,j<e → (K*p^j+1).Prime ∧ (2^(K*p^j+1)-1).Prime) ∧
    (∀j d,0<d → j+d<e → ¬p^d ≡ 1 [MOD K*p^j+1]) ∧
    (2≤e → p%3≠2) ∧ e≤K := by
  have both := prime_layers pr bal large evenK pp p2
  have layers := fun j (h : j<e) => (both j h).1
  exact ⟨both,fun _ _ hd hm => no_period (by omega) pp layers hd hm,
    bounded_multiplicity large Kmod pp ep layers⟩

end OMA.Thirteen43Mixed

/- A Fermat prime rules out long sequences of mixed layers unless the odd prime index is zero or one modulo that Fermat prime. -/
namespace OMA.Thirteen43Mixed

private theorem peel_squares {F : Type*} [Field F] (x : F) (s : ℕ)
    (full : x^(2^s)=1) (avoid : ∀j,j<s → x^(2^j)≠ -1) : x=1 := by
  induction s with
  | zero => simpa using full
  | succ s ih =>
    have square : (x^(2^s))^2=1 := by simpa only [←pow_mul,←pow_succ] using full
    have short := (sq_eq_one_iff.mp square).resolve_right (avoid s (by omega))
    exact ih short (fun j hj => avoid j (by omega))

theorem dyadic_modulus {K p e l s t : ℕ} (lp : l.Prime) (form : l=t*2^s+1) (large : l≤K)
    (unitK : K ≡ 1 [MOD l]) (pos : 0<p) (long : t*2^(s-1)<e)
    (layers : ∀j,j<e → (K*p^j+1).Prime) : l∣p ∨ p^t ≡ 1 [MOD l] := by
  by_cases div : l∣p
  · exact Or.inl div
  right
  have : Fact l.Prime := ⟨lp⟩
  let x : ZMod l := (p:ZMod l)^t
  have cop := (lp.coprime_iff_not_dvd.mpr div).symm
  have period : p^(t*2^s) ≡ 1 [MOD l] := by
    have rem : l-1=t*2^s := by simp only [form,Nat.add_sub_cancel]
    simpa only [rem] using Nat.ModEq.pow_card_sub_one_eq_one lp cop
  have full : x^(2^s)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one,x,pow_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr period
  have castK : (K:ZMod l)=1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr unitK
  have avoid : ∀j,j<s → x^(2^j)≠ -1 := by
    intro j hj bad
    have idx : t*2^j<e := lt_of_le_of_lt (Nat.mul_le_mul_left t
      (Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ s - 1 by omega))) long
    have bigger := Nat.le_mul_of_pos_right K (pow_pos pos (t*2^j))
    have z : ((K*p^(t*2^j)+1 : ℕ) : ZMod l)=0 := by
      push_cast
      rw [pow_mul]
      change (K:ZMod l)*x^(2^j)+1=0
      rw [castK,bad];ring
    have d := (ZMod.natCast_eq_zero_iff _ _).mp z
    have eq := (Nat.prime_dvd_prime_iff_eq lp (layers _ idx)).mp d
    omega
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one,Nat.cast_pow,x] using peel_squares x s full avoid)

theorem fermat_sieve {K p e l s : ℕ} (lp : l.Prime) (form : l=2^s+1) (large : l≤K)
    (unitK : K ≡ 1 [MOD l]) (pos : 0<p) (long : 2^(s-1)<e)
    (layers : ∀j,j<e → (K*p^j+1).Prime) : l∣p ∨ p ≡ 1 [MOD l] := by
  simpa only [pow_one] using dyadic_modulus (t:=1) (s:=s) lp (by simpa only [one_mul] using form)
    large unitK pos (by simpa only [one_mul] using long) layers

end OMA.Thirteen43Mixed

/- Concrete simultaneous restrictions on the unique odd prime in the mixed deep 257 branch. -/
namespace OMA.Thirteen43Mixed

theorem high_parameters {h : ℕ} (floor : 6≤h) :
    65537≤2^(2^h) ∧ 2^(2^h) ≡ 1 [MOD 4294967295] ∧ 2^(2^h) ≡ 1 [MOD 641] := by
  have er : 64≤2^h := Nat.pow_le_pow_right (by decide : 0<2) floor
  have low : 65537 ≤ 2^(2^h) := (show 65537≤2^64 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0<2) er)
  have dv : 64∣2^h := pow_dvd_pow (2:ℕ) floor
  obtain ⟨u,su⟩ := dv
  have powerAt (m : ℕ) (one : 2^64 ≡ 1 [MOD m]) : 2^(2^h) ≡ 1 [MOD m] := by
    rw [su,pow_mul];simpa only [one_pow] using one.pow u
  exact ⟨low,powerAt 4294967295 (by decide +kernel),powerAt 641 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem deep_residues {h p e : ℕ} (floor : 6≤h) (pp : p.Prime)
    (layers : ∀j,j<e → (2^(2^h)*p^j+1).Prime) :
    (3≤e → p ≡ 1 [MOD 15]) ∧ (9≤e → p ≡ 1 [MOD 255]) ∧
    (129≤e → p ≡ 1 [MOD 65535]) ∧ (321≤e → p^5 ≡ 1 [MOD 641]) ∧
    (32769≤e → p ≡ 1 [MOD 4294967295]) := by
  obtain ⟨floorK,K1,K641⟩ := high_parameters floor
  have test (l s : ℕ) (lp : l.Prime) (form : l=2^s+1) (small : l≤65537)
      (part : l∣4294967295) (long : 2^(s-1)<e) : p=l ∨ p ≡ 1 [MOD l] := by
    rcases fermat_sieve lp form (small.trans floorK) (K1.of_dvd part) pp.pos long layers with hit|one
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq lp pp).mp hit).symm
    · exact Or.inr one
  have three (long : 2≤e) : p=3 ∨ p ≡ 1 [MOD 3] :=
    test 3 1 (by decide) (by decide) (by decide) (by decide) long
  have five (long : 3≤e) : p=5 ∨ p ≡ 1 [MOD 5] :=
    test 5 2 (by decide) (by decide) (by decide) (by decide) long
  have kill (l : ℕ) (bad : l%3=2) (long : 2≤e) : p≠l := by
    rintro rfl
    rcases three long with eq|eq
    · rw [eq] at bad;contradiction
    · change p%3=1 at eq;omega
  have fifteen (long : 3≤e) : p ≡ 1 [MOD 15] := by
    have five' := (five long).resolve_left (kill 5 (by decide) (by omega))
    have three' := (three (by omega)).resolve_left (fun eq => (by decide : ¬3 ≡ 1 [MOD 5]) (eq ▸ five'))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 5)).mp ⟨three',five'⟩
  have ff (long : 9≤e) : p ≡ 1 [MOD 255] := by
    have r := (test 17 4 (by decide) (by decide) (by decide) (by decide) long).resolve_left
      (kill 17 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 17)).mp ⟨fifteen (by omega),r⟩
  have ffff (long : 129≤e) : p ≡ 1 [MOD 65535] := by
    have r := (test 257 8 (by decide) (by decide) (by decide) (by decide) long).resolve_left
      (kill 257 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 255 257)).mp ⟨ff (by omega),r⟩
  refine ⟨fifteen,ff,ffff,?_,?_⟩
  · intro long
    have q : Nat.Prime 641 := by decide +kernel
    rcases dyadic_modulus (t:=5) (s:=7) q (by decide) ((by decide : 641≤65537).trans floorK)
        K641 pp.pos long layers with div|res
    · exact (kill 641 (by decide) (by omega) ((Nat.prime_dvd_prime_iff_eq q pp).mp div).symm).elim
    · exact res
  · intro long
    have r := (test 65537 16 (by norm_num) (by decide) (by decide) (by decide) long).resolve_left
      (kill 65537 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 65535 65537)).mp
      ⟨ffff (by omega),r⟩

end OMA.Thirteen43Mixed

#print axioms OMA.Thirteen43Mixed.mixed_signature

#print axioms OMA.Thirteen43Mixed.dyadic_modulus

#print axioms OMA.Thirteen43Mixed.deep_residues
