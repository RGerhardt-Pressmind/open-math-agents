import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1


/-! Prime-order layers in the case that the quadratic companion divides the odd exponent.
The first layer was identified by JacksonAHannan, in the note numbered 347746. -/
namespace OMA.QuadraticLayers
open Finset

private theorem quotient_valuation {x m R q : ℕ} (qp : q.Prime) (oq : Odd q) (om : Odd m)
    (xr : x^m+1=(x+1)*R) (qd : q∣x+1) : R.factorization q = m.factorization q := by
  let _ : Fact q.Prime := ⟨qp⟩
  have qx : ¬q∣x := fun d => qp.not_dvd_one ((Nat.dvd_add_iff_right d).mpr qd)
  have pos : R≠0 := by rintro rfl; simp at xr
  have lte : padicValNat q (x^m+1) = padicValNat q (x+1) + padicValNat q m := by
    simpa only [one_pow] using padicValNat.pow_add_pow (x:=x) (y:=1) oq qd qx om
  rw [xr,padicValNat.mul (p:=q) (Nat.succ_ne_zero x) pos] at lte
  rw [Nat.factorization_def R qp,Nat.factorization_def m qp]
  exact Nat.add_left_cancel lte

private theorem square_mod_four {v : ℕ} (ov : Odd v) : v^2 ≡ 1 [MOD 4] := by
  have odd := Nat.odd_iff.mp ov
  have rem : v%4=1 ∨ v%4=3 := by omega
  change v^2%4=1
  rw [Nat.pow_mod]
  rcases rem with h|h <;> rw [h]

private theorem odd_add_dvd {x k : ℕ} (odd : Odd k) : x+1∣x^k+1 := by
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1

/-- A new prime enters each odd prime-power layer of a quadratic companion. -/
private theorem new_factor {z P : ℕ} (oz : Odd z) (pp : P.Prime) (hp : 3≤P)
    (fixed : z^2+1=2*P) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q∣z^(2*P^(j+1))+1 ∧ ¬q∣z^(2*P^j)+1 := by
  have op : Odd P := pp.odd_of_ne_two (by omega)
  let x := z^(2*P^j)
  have px : P∣x+1 := by
    dsimp only [x]; rw [pow_mul]
    exact (fixed ▸ dvd_mul_left P 2).trans (odd_add_dvd op.pow)
  have xl : P≤x := by
    dsimp only [x]; rw [pow_mul]
    exact le_trans (by omega : P≤z^2) (Nat.le_self_pow (by positivity) _)
  have four : x≡1 [MOD 4] := by
    dsimp only [x]; rw [Nat.mul_comm 2 _,pow_mul]
    exact square_mod_four oz.pow
  obtain ⟨R,eq⟩ := odd_add_dvd (x:=x) op
  have rp : R≠0 := by rintro rfl; simp at eq
  have big : P<R := by
    have g : P*(x+1)<x^P+1 := calc
      _ ≤ x*(x+1) := Nat.mul_le_mul_right _ xl
      _ ≤ x*x^2 := Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left x (show 2≤x by omega)])
      _ = x^3 := by ring
      _ < _ := Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega) hp)
    rw [eq,mul_comm (x+1) R] at g
    exact Nat.lt_of_mul_lt_mul_right g
  have r2 : ¬2∣R := by
    intro d
    have xe : 2∣x+1 := by change x%4=1 at four; omega
    have nd := (Nat.mul_dvd_mul xe d).trans (dvd_of_eq eq.symm)
    have rem := four.pow P
    simp only [one_pow] at rem
    change 4∣x^P+1 at nd
    change x^P%4=1%4 at rem
    omega
  have val : R.factorization P=1 := (quotient_valuation pp op op eq px).trans pp.factorization_self
  have pd := (pp.dvd_iff_one_le_factorization rp).mpr (by omega : 1≤R.factorization P)
  obtain ⟨W,w⟩ := pd
  have wne : W≠1 := by rintro rfl; simp [w] at big
  obtain ⟨q,qp,qw⟩ := Nat.exists_prime_and_dvd wne
  have qr : q∣R := qw.trans (w ▸ dvd_mul_left _ _)
  have q2 : q≠2 := fun e => r2 (e ▸ qr)
  have diff : q≠P := by
    rintro rfl
    have sq : q^2∣R := by rw [w,pow_two]; exact Nat.mul_dvd_mul_left q qw
    have := (qp.pow_dvd_iff_le_factorization rp).mp sq
    omega
  have lower : ¬q∣x+1 := by
    intro d
    have v := quotient_valuation qp (qp.odd_of_ne_two q2) op eq d
    have positive := qp.factorization_pos_of_dvd rp qr
    have qpdiv := (qp.dvd_iff_one_le_factorization pp.ne_zero).mpr (by omega : 1≤P.factorization q)
    exact diff ((Nat.prime_dvd_prime_iff_eq qp pp).mp qpdiv)
  refine ⟨q,qp,q2,?_,lower⟩
  have d : q∣x^P+1 := qr.trans (eq ▸ dvd_mul_left R (x+1))
  dsimp only [x] at d
  rwa [←pow_mul,show (2*P^j)*P=2*P^(j+1) by rw [pow_succ];ring] at d

private theorem exact_order {z P q j : ℕ} (qp : q.Prime) (q2 : q≠2) (pp : P.Prime)
    (high : q∣z^(2*P^(j+1))+1) (low : ¬q∣z^(2*P^j)+1) :
    orderOf (z : ZMod q)=4*P^(j+1) := by
  let _ : Fact q.Prime := ⟨qp⟩
  have minus : (-1:ZMod q)≠1 := by
    intro e
    have hz : (2:ZMod q)=0 := by linear_combination -e
    have hz' : ((2:ℕ):ZMod q)=0 := by exact_mod_cast hz
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz'))
  have neg : (z:ZMod q)^(2*P^(j+1))=-1 := by
    have z0 := (ZMod.natCast_eq_zero_iff _ _).mpr high
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at z0
    exact eq_neg_of_add_eq_zero_left z0
  have nlow : (z:ZMod q)^(2*P^j)≠-1 := by
    intro e
    apply low
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,e,neg_add_cancel]
  have npos : (z:ZMod q)^(2*P^j)≠1 := by
    intro e
    rw [show 2*P^(j+1)=(2*P^j)*P by rw [pow_succ]; ring,pow_mul,e,one_pow] at neg
    exact minus neg.symm
  have nofour : (z:ZMod q)^(4*P^j)≠1 := by
    rw [show 4*P^j=(2*P^j)*2 by ring,pow_mul]
    intro h
    exact (sq_eq_one_iff.mp h).elim npos nlow
  have ppos := pp.pos
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [show 4*P^(j+1)=(2*P^(j+1))*2 by ring,pow_mul,neg]; norm_num
  · intro r rp rd
    rcases rp.dvd_mul.mp rd with two|big
    · have eq : r=2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
          (rp.dvd_of_dvd_pow (by exact two : r∣2^2))
      rw [eq,show (4*P^(j+1))/2=2*P^(j+1) by omega,neg]
      exact minus
    · have eq := (Nat.prime_dvd_prime_iff_eq rp pp).mp (rp.dvd_of_dvd_pow big)
      rw [eq,pow_succ,←Nat.mul_assoc,Nat.mul_div_cancel _ pp.pos]
      exact nofour

private theorem physical {n z q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime)
    (zn : z∣n) (qp : q.Prime) (q2 : q≠2) (dv : q∣z^(n.factorization z)+1) : q∣n := by
  have all := dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) (Nat.mem_primeFactors.mpr ⟨zp,zn,h.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,add_comm 1] at all
  exact (qp.dvd_mul.mp (dv.trans all)).resolve_left (fun e => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp e))

private theorem simple_mod_three {n z q : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ p∈S,z≤p) (zl : 5<z)
    (five : 5∣n) (qp : q.Prime) (qn : q∣n) (qlo : 5<q) (simple : n.factorization q=1) : q%3=1 := by
  have fp : Nat.Prime 5 := by decide
  have tp : Nat.Prime 3 := by decide
  have e5 : n.factorization 5=1 := by
    have pos := fp.factorization_pos_of_dvd good.2.ne' five
    have tw : ¬2≤n.factorization 5 := fun le => (not_le_of_gt zl) (floor 5 ((kernel 5).mpr
       ⟨fp,by decide,(fp.pow_dvd_iff_le_factorization good.2.ne').mpr le⟩))
    omega
  have no : ¬3∣q+1 := by
    intro div
    have sub : ({q,5}:Finset ℕ)⊆n.primeFactors := insert_subset_iff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,good.2.ne'⟩,singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨fp,five,good.2.ne'⟩)⟩
    have both := prod_dvd_prod_of_subset _ _ (fun r : ℕ => 1+r^n.factorization r) sub
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul good,prod_insert (notMem_singleton.mpr (by omega : q≠5)),
      prod_singleton,simple,e5,pow_one,pow_one,add_comm 1 q] at both
    have square : 3^2∣2*n := by simpa using (Nat.mul_dvd_mul div (by decide : 3∣1+5)).trans both
    have paid : 3^2∣n := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left square
    have := floor 3 ((kernel 3).mpr ⟨tp,by decide,paid⟩)
    omega
  have nd : ¬3∣q := fun e => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq tp qp).mp e)
  omega

/-- The entire `P`-power staircase is present among the actual prime divisors of `n`. -/
theorem layer {n z u P : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zS : z∈S) (floor : ∀ p∈S,z≤p)
    (zl : 5<z) (five : 5∣n) (ou : Odd u) (expo : n.factorization z=2*u)
    (companion : P=(z^2+1)/2) (pp : P.Prime) (j : ℕ) (ju : P^(j+1)∣u) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ q∣z^(2*P^(j+1))+1 ∧ ¬q∣z^(2*P^j)+1 ∧
      orderOf (z:ZMod q)=4*P^(j+1) ∧ 4*P^(j+1)∣q-1 ∧
      (n.factorization q=1 → 12*P^(j+1)∣q-1) := by
  obtain ⟨zp,z2,zsq⟩ := (kernel z).mp zS
  have oz := zp.odd_of_ne_two z2
  have even : 2∣z^2+1 := by have h:=Nat.odd_iff.mp (oz.pow (n:=2)); omega
  have fixed : z^2+1=2*P := by rw [companion,Nat.mul_div_cancel' even]
  have hp : 3<P := by nlinarith [Nat.mul_le_mul_left z (show 2≤z by omega)]
  obtain ⟨q,qp,q2,high,low⟩ := new_factor oz pp (by omega) fixed j
  have order := exact_order qp q2 pp high low
  have nz : (z:ZMod q) ≠ 0 := by
    intro e
    have : q∣z := (ZMod.natCast_eq_zero_iff _ _).mp e
    have := (Nat.prime_dvd_prime_iff_eq qp zp).mp this
    have zd : z∣z^(2*P^(j+1)) := dvd_pow_self _ (by positivity)
    have one := (Nat.dvd_add_iff_right zd).mpr (this ▸ high)
    exact zp.not_dvd_one one
  let _ : Fact q.Prime := ⟨qp⟩
  have div : 4*P^(j+1)∣q-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  have qlo : 5<q := by
    have l := Nat.le_of_dvd (by have:=qp.two_le; omega) div
    have sl : P≤P^(j+1) := Nat.le_self_pow (by positivity) _
    omega
  obtain ⟨k,ek⟩ := ju
  have ko := Nat.Odd.of_mul_right (ek ▸ ou)
  have hbig : z^(2*P^(j+1))+1∣z^(n.factorization z)+1 := by
    rw [expo,ek,←Nat.mul_assoc,pow_mul z (2*P^(j+1)) k]
    exact odd_add_dvd ko
  have qn := physical good zp ((dvd_pow_self z (by decide : 2≠0)).trans zsq) qp q2 (high.trans hbig)
  refine ⟨q,qp,qn,high,low,order,div,?_⟩
  intro simple
  have red := simple_mod_three good kernel floor zl five qp qn qlo simple
  have cop : Nat.Coprime 3 P := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
    (fun d => (by omega : 3≠P) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d))
  have cc : Nat.Coprime 3 (4*P^(j+1)) := (show Nat.Coprime 3 4 by decide).mul_right (cop.pow_right _)
  simpa only [←Nat.mul_assoc] using cc.mul_dvd_of_dvd_of_dvd (by omega : 3∣q-1) div

end OMA.QuadraticLayers

/- An injective family of actual prime divisors indexed by the valuation of the companion. -/
namespace OMA.QuadraticLayers
open Finset

/-- Each level has its own prime and at most eighteen of them can be repeated. -/
theorem staircase {n z u P : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zS : z∈S) (floor : ∀ p∈S,z≤p)
    (zl : 5<z) (five : 5∣n) (ou : Odd u) (expo : n.factorization z=2*u)
    (companion : P=(z^2+1)/2) (pp : P.Prime) (pS : P∈S) (card : S.card≤20) :
    ∃ Q : Fin (u.factorization P) ↪ ℕ,
      (∀ j, (Q j).Prime ∧ Q j∣n ∧ orderOf (z:ZMod (Q j))=4*P^(j.val+1) ∧
          4*P^(j.val+1)∣Q j-1 ∧ (n.factorization (Q j)=1 → 12*P^(j.val+1)∣Q j-1)) ∧
      (univ.filter fun j => Q j∈S).card≤18 := by
  classical
  let M := u.factorization P
  have pick (j : Fin M) := layer good kernel zS floor zl five ou expo companion pp j.val
    ((pp.pow_dvd_iff_le_factorization ou.pos.ne').mpr (show j.val+1≤M from j.isLt))
  let Q : Fin M → ℕ := fun j => (pick j).choose
  have spec (j : Fin M) := (pick j).choose_spec
  have ord (j : Fin M) : orderOf (z:ZMod (Q j))=4*P^(j.val+1) := (spec j).2.2.2.2.1
  have inj : Function.Injective Q := by
    intro i j e
    have oi := ord i
    rw [e,ord j] at oi
    have pw : P^(j.val+1)=P^(i.val+1) := by omega
    have ind := (Nat.pow_right_injective pp.two_le) pw
    apply Fin.ext
    omega
  refine ⟨⟨Q,inj⟩,fun j => ⟨(spec j).1,(spec j).2.1,ord j,(spec j).2.2.2.2.2⟩,?_⟩
  change (univ.filter fun j : Fin M => Q j∈S).card≤18
  have zP : z<P := by rw [companion]; have := Nat.mul_le_mul_left z (show 4≤z by omega); nlinarith [Nat.mod_lt (z^2+1) (by decide : 0<2),Nat.div_add_mod (z^2+1) 2]
  have higher (j : Fin M) : P<Q j := by
    have dl := (spec j).2.2.2.2.2.1
    change 4*P^(j.val+1)∣Q j-1 at dl
    have qpos : 2≤Q j := (spec j).1.two_le
    have above := Nat.le_of_dvd (by omega) dl
    have powge : P≤P^(j.val+1) := Nat.le_self_pow (by positivity) _
    omega
  have sub : (univ.filter (fun j : Fin M => Q j∈S)).image Q ⊆ S \ {z,P} := by
    intro r rm
    obtain ⟨j,jm,rfl⟩ := mem_image.mp rm
    refine mem_sdiff.mpr ⟨(mem_filter.mp jm).2,?_⟩
    simp only [mem_insert,mem_singleton]
    have hi := higher j
    omega
  have size := card_le_card sub
  have zp : ({z,P}:Finset ℕ)⊆S := insert_subset_iff.mpr ⟨zS,singleton_subset_iff.mpr pS⟩
  rw [card_image_of_injective _ inj,card_sdiff_of_subset zp,card_insert_of_notMem (notMem_singleton.mpr zP.ne),card_singleton] at size
  omega

end OMA.QuadraticLayers

/- The companion-layer statements on the unaltered assumptions of child H3 of #81219.
JacksonAHannan first proposed the case `P ∣ u` in note 347746. -/
namespace OMA.QuadraticLayers
open Finset

/-- The partner divisor in the first nontrivial layer. -/
theorem raw_first : ∀ (z n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → P∣u → ∃ q : ℕ, q.Prime ∧ q∣n ∧ q∣z^(2*P)+1 ∧ ¬q∣z^2+1 ∧
      orderOf (z:ZMod q)=4*P ∧ 4*P∣q-1 ∧ (n.factorization q=1 → 12*P∣q-1) := by
  intro z n S
  dsimp only
  intro zp lo hi good kernel zS floor card lower upper mass ha allN small seeds u hu expo prime pn pS three valuation supply noBinary
  have five := seeds 5 (by decide)
  intro pu
  simpa only [Nat.zero_add,pow_one,pow_zero,mul_one] using
    layer good kernel zS floor (by omega) five hu expo rfl prime 0 (by simpa only [Nat.zero_add,pow_one] using pu)

/-- The injective family on the original H3 data. -/
theorem raw_staircase : ∀ (z n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → ∃ Q : Fin (u.factorization P) ↪ ℕ,
      (∀ j, (Q j).Prime ∧ Q j∣n ∧ orderOf (z:ZMod (Q j))=4*P^(j.val+1) ∧
          4*P^(j.val+1)∣Q j-1 ∧ (n.factorization (Q j)=1 → 12*P^(j.val+1)∣Q j-1)) ∧
      (univ.filter fun j => Q j∈S).card≤18 := by
  intro z n S
  dsimp only
  intro zp lo hi good kernel zS floor card lower upper mass ha allN small seeds u hu expo prime pn pS three valuation supply noBinary
  have five := seeds 5 (by decide)
  exact staircase good kernel zS floor (by omega) five hu expo rfl prime pS card

end OMA.QuadraticLayers
#print axioms OMA.QuadraticLayers.raw_first
#print axioms OMA.QuadraticLayers.raw_staircase
