import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

/-! Dyadic sources for two repeated odd primes in the unitary-perfect equation. -/
namespace OMA.SeventeenPartners
open Finset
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

private theorem exceptional {n q p : ℕ} {S : Finset ℕ} (h : Data n S q) (pp : p.Prime)
    (pn : p∣n) (cl : p%3=2) (one : n.factorization p=1) : p=q :=
  h.uniq p (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩) cl (by simp [one])

private theorem square_at_one {n p : ℕ} (hp : Erdos1052.IsUnitaryPerfect n) (pr : p.Prime)
    (one : n.factorization p=1) (dv : p^2∣2*n) (odd : p≠2) : False := by
  have cop : Nat.Coprime (p^2) 2 := ((Nat.coprime_primes pr Nat.prime_two).mpr odd).pow_left 2
  have bad := (pr.pow_dvd_iff_le_factorization hp.2.ne').mp (cop.dvd_of_dvd_mul_left dv)
  omega


private theorem repeated_mem {n q b : ℕ} {S : Finset ℕ} (h : Data n S q) (hr : b∈S) :
    b.Prime ∧ b∣n := by
  have ⟨bp,_,sq⟩ := (h.kernel b).mp hr
  exact ⟨bp,(dvd_pow_self b (by decide : 2≠0)).trans sq⟩

private theorem first_edge {n q b s p : ℕ} {S : Finset ℕ} (h : Data n S q)
    (hr : b∈S) (phase : padicValNat 2 (n.factorization b)=s)
    (edge : p∣b^(2^s)+1) : p∣b^(n.factorization b)+1 := by
  obtain ⟨pr,d⟩ := repeated_mem h hr
  exact edge.trans (phase ▸ dyadic_divisor (pr.factorization_pos_of_dvd h.perfect.2.ne' d))

private theorem pair_supply {n r s y : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (rn : r∣n) (sp : s.Prime) (sn : s∣n) (rs : r≠s)
    (yr : y∣r^(n.factorization r)+1) (ys : y∣s^(n.factorization s)+1) : y^2∣2*n := by
  have sub : ({r,s}:Finset ℕ)⊆n.primeFactors := by
    intro u m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨rp,rn,h.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨sp,sn,h.2.ne'⟩
  rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h]
  apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^(n.factorization x)) sub)
  simpa only [prod_insert (notMem_singleton.mpr rs),prod_singleton,pow_two,Nat.add_comm 1] using Nat.mul_dvd_mul yr ys

private def residue (b m : ℕ) : ℕ → ℕ
  | 0 => b%m
  | s+1 => let r:=residue b m s; (r*r)%m

private theorem residue_eq (b m s : ℕ) : b^(2^s)%m=residue b m s := by
  induction s with
  | zero => simp [residue]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem phase_mod (b m s : ℕ) : (b^(2^s)+1)%m=(residue b m s+1)%m := by
  rw [Nat.add_mod, residue_eq, Nat.add_mod_mod]

private theorem divides_phase {p b s : ℕ} (cert : (residue b p s+1)%p=0) :
    p∣b^(2^s)+1 := Nat.dvd_of_mod_eq_zero ((phase_mod ..).trans cert)
private theorem binary_once {a : ℕ} (ha : a%8=4) (off : ¬17∣a) :
    17∣2^a+1 ∧ ¬17^2∣2^a+1 := by
  have rex : a=4*(a/4) := by omega
  have odd : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have ind : ¬17∣a/4 := fun d => off (rex ▸ dvd_mul_of_dvd_right d 4)
  have pow : 2^a=16^(a/4) := by
    conv_lhs => rw [rex,pow_mul]
    rfl
  have base : 17∣16^(a/4)+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 16 1
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have v := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1) (by decide : Odd (17:ℕ))
    (by decide) (by decide) odd
  rw [one_pow,show padicValNat 17 (16+1)=1 by decide +kernel,padicValNat.eq_zero_of_not_dvd ind,add_zero] at v
  rw [←pow] at v base
  refine ⟨base,fun d => ?_⟩
  have two := (Nat.pow_dvd_iff_le_padicValNat (by decide : (17:ℕ)≠1) (by positivity : 2^a+1≠0)).mp d
  omega


private theorem dyadic_order {a r : ℕ} (rp : r.Prime) (r2 : r≠2)
    (ha : a%8=4) (d : r∣2^a+1) :
    padicValNat 2 (orderOf (2:ZMod r))=3 ∧ 8∣r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  have n2 : (2:ZMod r)≠0 := by
    have nd : ¬r∣2 := fun dv => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
    simpa using (mt ((ZMod.natCast_eq_zero_iff 2 r).mp) nd)
  have neg : (2:ZMod r)^a=-1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  let x : ZMod r:=(2:ZMod r)^(a/4)
  have xneg : x^4 = -1 := by
    dsimp only [x]
    rw [←pow_mul,show a/4*4=a by omega]
    exact neg
  have dv : orderOf x∣2^3 := orderOf_dvd_iff_pow_eq_one.mpr (by
    change x^(4*2)=1
    rw [pow_mul,xneg]
    norm_num)
  have no4 : ¬orderOf x∣4 := by
    intro dv4
    have nn := (orderOf_dvd_iff_pow_eq_one.mp dv4).symm.trans xneg
    exact n2 (by linear_combination nn)
  obtain ⟨k,lo,ok⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  have k3 : k=3 := by
    by_contra! diff
    apply no4
    rw [ok]
    exact pow_dvd_pow 2 (show k≤2 by omega)
  have ord8 : orderOf x=8 := by rw [ok,k3]; rfl
  have eight : 8∣orderOf (2:ZMod r) := ord8 ▸ (orderOf_pow_dvd (x:=(2:ZMod r)) (a/4))
  have upper : orderOf (2:ZMod r)∣a*2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul,neg];norm_num)
  have g := ZMod.orderOf_dvd_card_sub_one n2
  have op := Nat.pos_of_dvd_of_pos g (by have := rp.one_lt;omega)
  have lo3 := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) op.ne').mp
    (show 2^3∣orderOf (2:ZMod r) from eight)
  have hi3 : ¬4≤padicValNat 2 (orderOf (2:ZMod r)) := by
    intro h
    have bad := ((Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) op.ne').mpr h).trans upper
    change 16∣a*2 at bad
    omega
  exact ⟨by omega,eight.trans g⟩

/-- If the exceptional simple prime occurs in the binary component, the
second repeated prime must occur there as well. The two primes have sharply
constrained congruence classes and dyadic orders of 2. -/
theorem binary_pair_if_exceptional {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ker : ∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (q9 : q%9=5)
    (one : n.factorization q=1) (mq : q∈n.primeFactors)
    (ha : padicValNat 2 n%8=4) (off : ¬17∣padicValNat 2 n)
    (cover : ∀p,p.Prime → p%3=2 → p∣2^(padicValNat 2 n)+1 → p=q ∨ p∈({17,z}:Finset ℕ))
    (qF : q∣2^(padicValNat 2 n)+1) :
    let F:=2^(padicValNat 2 n)+1
    z≠q ∧ z%24=17 ∧ q%72=41 ∧
    padicValNat 2 (orderOf (2:ZMod z))=3 ∧ padicValNat 2 (orderOf (2:ZMod q))=3 ∧
    17*z*q∣F := by
  let a:=padicValNat 2 n
  let F:=2^a+1
  have ⟨zp,z2,zsq⟩ := (ker z).mp (by simp)
  have qp := (Nat.mem_primeFactors.mp mq).1
  have vz := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
  have zq : z≠q := by rintro rfl;omega
  have q17 : q≠17 := by omega
  have q2 : q≠2 := by omega
  have qm : q%3=2 := by omega
  have ⟨d17,once17⟩ := binary_once ha off
  obtain ⟨B,hB⟩ := d17
  change F=17*B at hB
  have n17 : ¬q∣17 := fun dv => q17 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 17)).mp dv)
  obtain ⟨C,bc⟩ := (qp.dvd_mul.mp (show q∣17*B from hB ▸ qF)).resolve_left n17
  have mod3 : F%3=2 := by
    have eq : a=8*(a/8)+4 := by change a%8=4 at ha; omega
    dsimp only [F]
    conv_lhs => rw [eq,pow_add,pow_mul]
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have cm : C%3=2 := by
    rw [hB,bc,Nat.mul_mod 17 (q*C),Nat.mul_mod q C,qm] at mod3
    norm_num only [Nat.reduceMod] at mod3
    omega
  obtain ⟨p,pp,pc,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 C cm
  have pb : p∣B := bc ▸ dvd_mul_of_dvd_right pc q
  have pf : p∣F := hB ▸ dvd_mul_of_dvd_right pb 17
  have ez : p=z := by
    obtain eq|pair := cover p pp pm pf
    · subst p
      have sqB : q^2∣B := by rw [bc,pow_two]; exact Nat.mul_dvd_mul_left q pc
      have sqF : q^2∣F := hB ▸ dvd_mul_of_dvd_right sqB 17
      have ea : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
      have n2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
      exact False.elim (square_at_one hn qp one (sqF.trans
        (by simpa only [F,ea,Nat.add_comm] using component hn Nat.prime_two n2)) q2)
    · simp only [mem_insert,mem_singleton] at pair
      refine pair.resolve_left ?_
      rintro rfl
      exact once17 (by change 17^2∣F; rw [hB,pow_two]; exact Nat.mul_dvd_mul_left 17 pb)
  subst p
  have ⟨zord,zm⟩ := dyadic_order zp z2 ha pf
  have ⟨qord,qm'⟩ := dyadic_order qp q2 ha qF
  obtain ⟨v,hv⟩ := pc
  refine ⟨zq,by have := zp.pos;omega,by have := qp.pos;omega,zord,qord,v,?_⟩
  change F=_
  rw [hB,bc,hv]
  ring

end OMA.SeventeenPartners

#print axioms OMA.SeventeenPartners.binary_pair_if_exceptional
