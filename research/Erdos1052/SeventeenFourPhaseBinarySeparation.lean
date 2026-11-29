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

private theorem phase_conflict {z a v : ℕ} (zp : z.Prime) (z2 : z≠2)
    (ha : a%8=4) (evenV : Even v) (d : z∣2^(4*v)+1) : ¬z∣2^a+1 := by
  let : Fact z.Prime := ⟨zp⟩
  let u := a/8
  have au : a=4*(2*u+1) := by dsimp [u]; omega
  have neg {j : ℕ} (dv : z∣2^j+1) : (2:ZMod z)^j = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  intro da
  have eq : ((2:ZMod z)^(4*v))^(2*u+1)=((2:ZMod z)^(4*(2*u+1)))^v := by
    rw [←pow_mul,←pow_mul]
    congr 1
    ring
  have ou : Odd (2*u+1) := ⟨u,rfl⟩
  rw [neg d, ←au, neg da,ou.neg_one_pow,evenV.neg_one_pow] at eq
  have nd : ¬z∣2 := fun hit => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp hit)
  apply nd ((ZMod.natCast_eq_zero_iff 2 z).mp ?_)
  push_cast
  linear_combination -eq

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


private theorem phase_one {z a v : ℕ} (zp : z.Prime) (z2 : z≠2)
    (ha : a%8=4) (oddV : Odd v) (d : 2^(4*v)%z=1) : ¬z∣2^a+1 := by
  let : Fact z.Prime := ⟨zp⟩
  let u:=a/8
  have au : a=4*(2*u+1) := by dsimp [u]; omega
  have pos : (2:ZMod z)^(4*v)=1 := by
    have ne := (ZMod.natCast_eq_natCast_iff' (2^(4*v)) 1 z).mpr (by simpa only [Nat.mod_eq_of_lt zp.one_lt] using d)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using ne
  intro bad
  have neg : (2:ZMod z)^a = -1 := by
    have w := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    push_cast at w
    exact eq_neg_of_add_eq_zero_left w
  have eq : ((2:ZMod z)^(4*v))^(2*u+1)=((2:ZMod z)^(4*(2*u+1)))^v := by
    rw [←pow_mul,←pow_mul]
    congr 1
    ring
  rw [pos,←au,neg,one_pow,oddV.neg_one_pow] at eq
  have nd : ¬z∣2 := fun hit => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp hit)
  apply nd ((ZMod.natCast_eq_zero_iff 2 z).mp ?_)
  push_cast
  linear_combination eq

private theorem negative_certificate {z v m s : ℕ} (exp : 4*v=m*2^s)
    (mod : (residue (2^m) z s+1)%z=0) : z∣2^(4*v)+1 := by
  rw [exp,pow_mul]
  exact divides_phase mod

set_option maxRecDepth 4000 in
private theorem fixed_partner_away {a z : ℕ} (zp : z.Prime) (ha : a%8=4)
    (catalog : z∈({5,19,79,157,41761,4169729,330301441,167772161}:Finset ℕ)) : ¬z∣2^a+1 := by
  simp only [mem_insert,mem_singleton] at catalog
  rcases catalog with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact phase_one (v:=1) zp (by decide) ha (by decide) (by decide +kernel)
  · exact phase_one (v:=9) zp (by decide) ha (by decide) (by decide +kernel)
  · exact phase_one (v:=39) zp (by decide) ha (by decide) (by decide +kernel)
  · exact phase_one (v:=13) zp (by decide) ha (by decide) (by decide +kernel)
  · exact phase_one (v:=1305) zp (by decide) ha (by decide) (by decide +kernel)
  · apply phase_conflict (v:=130304) zp (by decide) ha (by decide)
    exact negative_certificate (m:=509) (s:=10) (by decide) (by decide +kernel)
  · apply phase_conflict (v:=20643840) zp (by decide) ha (by decide)
    exact negative_certificate (m:=315) (s:=18) (by decide) (by decide +kernel)
  · apply phase_conflict (v:=2097152) zp (by decide) ha (by decide)
    exact negative_certificate (m:=1) (s:=23) (by decide) (by decide +kernel)
/-- The binary source contains one copy of 17. Every other factor comes from a
simple prime congruent to one modulo three and occurs in no other component. -/
theorem binary_separation {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ker : ∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (q9 : q%9=5)
    (one : n.factorization q=1) (unique : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (mq : q∈n.primeFactors) (ha : padicValNat 2 n%8=4) (off : ¬17∣padicValNat 2 n)
    (cover : ∀p,p.Prime → p%3=2 → p∣2^(padicValNat 2 n)+1 → p=q ∨ p∈({17,z}:Finset ℕ))
    (partners : z∈({5,19,79,157,41761,4169729,330301441,167772161}:Finset ℕ)) :
    let F:=2^(padicValNat 2 n)+1
    ¬q∣F ∧ ¬z∣F ∧ Squarefree F ∧
    ∃B : ℕ, F=17*B ∧ ∀p,p.Prime → p∣B → p%3=1 ∧ n.factorization p=1 ∧
      ∀v∈n.primeFactors,v≠2 → ¬p∣v^(n.factorization v)+1 := by
  let a:=padicValNat 2 n
  let F:=2^a+1
  let h : Data n {17,z} q := ⟨hn,ker,by simp,q9,unique⟩
  have ea : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have n2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,n2,hn.2.ne'⟩
  have ⟨zp,_⟩ := repeated_mem h (b:=z) (by simp)
  have zoff : ¬z∣F := fixed_partner_away zp ha partners
  have ⟨d17,once17⟩ := binary_once ha off
  have neq2 : ¬2∣F := by
    have ap : a≠0 := by change a%8=4 at ha; omega
    have even := dvd_pow_self 2 ap
    change ¬2∣2^a+1
    omega
  have mod3 : F%3=2 := by
    have eq : a=8*(a/8)+4 := by change a%8=4 at ha; omega
    dsimp only [F]
    conv_lhs => rw [eq,pow_add,pow_mul]
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have pn {p : ℕ} (pr : p.Prime) (dp : p∣F) : p∣n :=
    from_component hn Nat.prime_two n2 pr (fun e => neq2 (e ▸ dp)) (by simpa only [ea] using dp)
  have normal {p : ℕ} (pr : p.Prime) (dp : p∣F) (diff : p≠17) : n.factorization p=1 :=
    simple h rfl pr (fun e => neq2 (e ▸ dp)) (pn pr dp) diff (fun e => zoff (e ▸ dp))
  obtain ⟨B,hB⟩ := d17
  change F=17*B at hB
  have primeOff {p : ℕ} (d : p∣B) : p≠17 := by
    rintro rfl
    exact once17 (by change 17^2∣F; rw [hB,pow_two]; exact Nat.mul_dvd_mul_left 17 d)
  have qoff : ¬q∣F := by
    intro qF
    have qp := (Nat.mem_primeFactors.mp mq).1
    have q17 : q≠17 := by omega
    have q2 : q≠2 := by omega
    have qm : q%3=2 := by omega
    have n17 : ¬q∣17 := fun dv => q17 ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 17)).mp dv)
    obtain ⟨C,bc⟩ := (qp.dvd_mul.mp (show q∣17*B from hB ▸ qF)).resolve_left n17
    have cm : C%3=2 := by
      have mm := mod3
      rw [hB,bc,Nat.mul_mod 17 (q*C),Nat.mul_mod q C,qm] at mm
      norm_num only [Nat.reduceMod] at mm
      omega
    obtain ⟨p,pp,pc,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 C cm
    have pb : p∣B := bc ▸ dvd_mul_of_dvd_right pc q
    have pf : p∣F := hB ▸ dvd_mul_of_dvd_right pb 17
    have eq : p=q := by
      obtain e|pair := cover p pp pm pf
      · exact e
      · simp only [mem_insert,mem_singleton] at pair
        exact False.elim (pair.elim (primeOff pb) (fun e => zoff (e ▸ pf)))
    subst p
    have sqB : q^2∣B := by rw [bc,pow_two]; exact Nat.mul_dvd_mul_left q pc
    have sqF : q^2∣F := hB ▸ dvd_mul_of_dvd_right sqB 17
    apply square_at_one hn qp one _ q2
    exact sqF.trans (by simpa only [F,ea,Nat.add_comm] using component hn Nat.prime_two n2)
  refine ⟨qoff,zoff,Nat.squarefree_iff_prime_squarefree.mpr ?_,B,hB,?_⟩
  · intro p pp dsquare
    have square : p^2∣F := by simpa only [pow_two] using dsquare
    have dv : p∣F := (dvd_pow_self p (by decide : 2≠0)).trans square
    by_cases eq : p=17
    · exact once17 (eq ▸ square)
    · apply square_at_one hn pp (normal pp dv eq) _ (fun e => neq2 (e ▸ dv))
      exact square.trans (by simpa only [ea,F,Nat.add_comm] using component hn Nat.prime_two n2)
  · intro p pp pb
    have pf : p∣F := hB ▸ dvd_mul_of_dvd_right pb 17
    have diff : p≠17 := by
      rintro rfl
      exact once17 (by change 17^2∣F; rw [hB,pow_two]; exact Nat.mul_dvd_mul_left 17 pb)
    have oneP := normal pp pf diff
    have cl : p%3=1 := by
      have n0 : p%3≠0 := by
        intro zz
        have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero zz)
        have three := Nat.mod_eq_zero_of_dvd (show 3∣F from ep.symm ▸ pf)
        omega
      have n2m : p%3≠2 := by
        intro tw
        obtain eq|pair := cover p pp tw pf
        · exact qoff (eq ▸ pf)
        · simp only [mem_insert,mem_singleton] at pair
          exact pair.elim diff (fun e => zoff (e ▸ pf))
      omega
    refine ⟨cl,oneP,?_⟩
    intro v hv nv hit
    have ⟨vp,vn,_⟩ := Nat.mem_primeFactors.mp hv
    apply square_at_one hn pp oneP _ (fun e => neq2 (e ▸ pf))
    exact pair_supply hn Nat.prime_two n2 vp vn nv.symm (by simpa only [ea] using pf) hit

/-- In the numerical partner phases, 17 is the only binary prime congruent to
two modulo three. -/
theorem binary_only_seventeen {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ker : ∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (q9 : q%9=5)
    (one : n.factorization q=1) (unique : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (mq : q∈n.primeFactors) (ha : padicValNat 2 n%8=4) (off : ¬17∣padicValNat 2 n)
    (cover : ∀p,p.Prime → p%3=2 → p∣2^(padicValNat 2 n)+1 → p=q ∨ p∈({17,z}:Finset ℕ))
    (partners : z∈({5,19,79,157,41761,4169729,330301441,167772161}:Finset ℕ)) :
    ∀p,p.Prime → p%3=2 → p∣2^(padicValNat 2 n)+1 → p=17 := by
  obtain ⟨qoff,zoff,_,_⟩ := binary_separation hn ker q9 one unique mq ha off cover partners
  intro p pp pm pf
  obtain eq|pair := cover p pp pm pf
  · exact False.elim (qoff (eq ▸ pf))
  · simp only [mem_insert,mem_singleton] at pair
    exact pair.resolve_right (fun eq => zoff (eq ▸ pf))

theorem catalog_of_phases {s z : ℕ} (phase : s∈({2,12,17,24}:Finset ℕ))
    (two : s=2 → z∈({5,19,79,157,41761}:Finset ℕ))
    (twelve : s=12 → z=4169729) (seventeen : s=17 → z=330301441) (last : s=24 → z=167772161) :
    z∈({5,19,79,157,41761,4169729,330301441,167772161}:Finset ℕ) := by
  simp only [mem_insert,mem_singleton] at phase ⊢
  rcases phase with e|e|e|e
  · have m:=two e
    simp only [mem_insert,mem_singleton] at m
    tauto
  · tauto
  · tauto
  · tauto


/-- The binary source in all four numerically localized phases under the
original two-prime hypotheses. -/
theorem binary_four_original :
  ∀n z q : ℕ,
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
    let F:=2^a+1
    ¬q∣F ∧ ¬z∣F ∧ Squarefree F ∧ ∃B : ℕ, F=17*B ∧
      ∀p,p.Prime → p∣B → p%3=1 ∧ n.factorization p=1 ∧
        ∀v∈n.primeFactors,v≠2 → ¬p∣v^(n.factorization v)+1 := by
  intro n z q S a s hn ker _ _ _ ha _ _ mq q9 one unique cover _ _ _ two twelve seventeen last forbid _ phase
  exact binary_separation hn ker q9 one unique mq ha (forbid 17 (by decide)) cover
    (catalog_of_phases phase two twelve seventeen last)

end OMA.SeventeenPartners

#print axioms OMA.SeventeenPartners.binary_separation
#print axioms OMA.SeventeenPartners.binary_only_seventeen
#print axioms OMA.SeventeenPartners.catalog_of_phases
#print axioms OMA.SeventeenPartners.binary_four_original
