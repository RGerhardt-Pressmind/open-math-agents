import Weight257IndexMultiplicity

/-! Distinct primitive seed primes in the registered #62857.H4 source. -/

/- Terminal primes for all dyadic prime-power layers. The doubled modulus uses
the supplementary quadratic reciprocity law for two, as in the earlier
`CompleteConstraints.seed_order_class` calculation on the 257 branch. -/

namespace OMA.Weight257PowerLayers
set_option maxRecDepth 12000

private theorem square_lift {G : Type*} [Monoid G] {x : G} {u : ℕ}
    (h : orderOf (x^2)=2*u) : orderOf x=4*u := by
  have even : 2∣orderOf x := (show 2∣orderOf (x^2) by rw [h]; exact dvd_mul_right _ _).trans
    (orderOf_pow_dvd _)
  have rel := orderOf_pow_of_dvd (x:=x) (by decide : 2≠0) even
  rw [h] at rel
  omega

/-- A prime of the normalized (p,k)-layer has exact binary order 16*p^(k+1)
and is 1 modulo twice that order. -/
theorem binary_order {p q k : ℕ} (pp : p.Prime) (np : p≠2)
    (qp : q.Prime) (dq : q∣reduced p k) :
    orderOf (2:ZMod q)=16*p^(k+1) ∧ 32*p^(k+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have uOdd := (pp.odd_of_ne_two np).pow (n:=k+1)
  have hq : q∣(256:ℕ)^(p^(k+1))+1 := dq.trans
    (reduced_dvd_layer.trans (layer_dvd (pp.odd_of_ne_two np) k))
  have nq : q≠2 := by
    rintro rfl
    have : 2∣(256:ℕ)^(p^(k+1)) :=
      (by decide : 2∣256).trans (dvd_pow_self _ (pow_ne_zero _ pp.ne_zero))
    omega
  have nd : ¬q∣2 := fun d => nq ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have negOrd : orderOf (-1:ZMod q)=2 := by
    rw [orderOf_neg_one,ringChar.eq (ZMod q) q,if_neg nq]
  have negBase := prime_order pp np k qp dq
  have h8 : orderOf ((2:ZMod q)^8)=2*p^(k+1) := by
    rw [show (2:ZMod q)^8=(-1)*(-256) by norm_num]
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all _ _),negOrd,negBase]
    rw [negOrd,negBase]
    exact uOdd.coprime_two_right.symm
  have h4 := square_lift (x:=(2:ZMod q)^4) (u:=p^(k+1)) (by simpa only [← pow_mul] using h8)
  have h2 := square_lift (x:=(2:ZMod q)^2) (u:=2*p^(k+1)) (by
    simpa only [←pow_mul, show ∀n:ℕ,4*n=2*(2*n) by intro n; omega] using h4)
  have ord : orderOf (2:ZMod q)=16*p^(k+1) := by
    have h := square_lift (x:=(2:ZMod q)) (u:=4*p^(k+1)) (by omega)
    omega
  have od := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at od
  have qpos := qp.pos
  have s16 : 16∣q-1 := (dvd_mul_right _ _).trans od
  have md : q%8=1 := by omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p:=q) nq).mpr (Or.inl md)
  have bnz : b≠0 := by rintro rfl; simp at hb; exact nz hb
  have half : 2*((q-1)/2)=q-1 := by omega
  have hd : orderOf (2:ZMod q)∣(q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb,←sq,←pow_mul,half]
    exact ZMod.pow_card_sub_one_eq_one bnz
  rw [ord] at hd
  obtain ⟨s,hs⟩ := hd
  exact ⟨ord,s,by calc q-1 = 2*((q-1)/2) := half.symm
                       _ = 32*p^(k+1)*s := by rw [hs]; ring⟩

/-- A canonical choice of one distinct prime for each normalized layer. -/
def terminal (i : ℕ×ℕ) : ℕ := (reduced i.1 i.2).minFac

theorem terminal_prime {m : ℕ} (om : Odd m) {x : ℕ×ℕ} (hx : x∈indices m) :
    (terminal x).Prime := by
  have v := indices_valid om x hx
  exact Nat.minFac_prime (Nat.ne_of_gt (reduced_large v.1 v.2.1 _))

theorem terminal_injective {m : ℕ} (om : Odd m) :
    (indices m : Set (ℕ×ℕ)).InjOn terminal := by
  intro x hx y hy eq
  by_contra ne
  have vx := indices_valid om x hx
  have vy := indices_valid om y hy
  have cp := coprime_layers vx.1 vx.2.1 vy.1 vy.2.1 ne
  apply (Nat.Prime.not_coprime_iff_dvd.mpr ?_) cp
  exact ⟨terminal x,terminal_prime om hx,Nat.minFac_dvd _,eq ▸ Nat.minFac_dvd _⟩

/-- The binary seed has at least Ω(m)+1 distinct primes, including the prime 257. -/
theorem seed_prime_count {m : ℕ} (om : Odd m) :
    ArithmeticFunction.cardFactors m+1≤(256^m+1).primeFactors.card := by
  have nz : (256:ℕ)^m+1≠0 := by positivity
  have hm : 257∣(256:ℕ)^m+1 := by simpa only [one_pow] using om.nat_add_dvd_pow_add_pow 256 1
  have base : (257:ℕ)∈(256^m+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,hm,nz⟩
  have image : Set.MapsTo terminal (indices m : Set (ℕ×ℕ))
      (((256^m+1).primeFactors.erase 257 : Finset ℕ) : Set ℕ) := by
    intro x hx
    have v := indices_valid om x hx
    have td : terminal x∣reduced x.1 x.2 := Nat.minFac_dvd _
    have n257 : terminal x≠257 := fun eq =>
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 257)).mp
        (reduced_coprime257 v.1 v.2.1 _).symm (eq ▸ td)
    exact Finset.mem_erase.mpr ⟨n257,
      Nat.mem_primeFactors.mpr ⟨terminal_prime om hx,td.trans (reduced_dvd_seed v.1 v.2.1 om v.2.2),nz⟩⟩
  have bnd := Finset.card_le_card_of_injOn terminal image (terminal_injective om)
  rw [card_indices,Finset.card_erase_of_mem base] at bnd
  have big : 0 < (256^m+1).primeFactors.card := Finset.card_pos.mpr ⟨257,base⟩
  omega
end OMA.Weight257PowerLayers

/- Each prime-power occurrence of a/8 supplies a different prime of the actual binary forest.
Its residue is one modulo 96 times that prime power. None is already paid by a successor. -/
namespace OMA.Weight257Large
open Finset OMA.Weight257PowerLayers
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- A prime shared by an exponent and a plus-one seed occurs at least twice in that seed. -/
theorem square_of_index {b m q : ℕ} (qp : q.Prime) (oq : Odd q)
    (hit : q∣b^m+1) (index : q∣m) : q^2∣b^m+1 := by
  have : Fact q.Prime := ⟨qp⟩
  obtain ⟨n,eqm⟩ := index
  let x:=b^n
  have eq : b^m=x^q := by rw [eqm,Nat.mul_comm q n,pow_mul]
  rw [eq] at hit ⊢
  have z := (ZMod.natCast_eq_zero_iff (x^q+1) q).mpr hit
  push_cast at z
  rw [ZMod.pow_card] at z
  have d : q∣x+1 := (ZMod.natCast_eq_zero_iff (x+1) q).mp (by push_cast;exact z)
  have nx : ¬q∣x := fun h=>qp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp d))
  have val := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) oq d nx oq
  simp only [one_pow,← Nat.factorization_def _ qp] at val
  have v := qp.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
  have self : q.factorization q=1 := by simp [qp.factorization]
  rw [self] at val
  change 0<(x+1).factorization q at v
  have twice : 2≤(x^q+1).factorization q := by rw [val];omega
  exact (qp.pow_dvd_iff_le_factorization (show x^q+1≠0 by omega)).mpr twice

theorem index_terminals {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (phase : a%16=8) (pr : ∀r∈U,607≤r ∧ r.Prime ∧ ¬3∣r+1)
    (wr : w∈records) (raw : Raw a e j U V w)
    (charge : j=1+∑r∈U,(r+1).factorization 257) :
    (indices (a/8) : Set (ℕ×ℕ)).InjOn terminal ∧
    ∀x∈indices (a/8),terminal x∈U ∧
      orderOf (2 : ZMod (terminal x))=16*x.1^(x.2+1) ∧
      96*x.1^(x.2+1)∣terminal x-1 ∧ (∀r∈U,¬terminal x∣r+1) ∧
      ¬terminal x∣a/8 ∧ ¬(terminal x)^2∣2^a+1 := by
  let m:=a/8
  have om : Odd m := ⟨a/16,by dsimp [m];omega⟩
  have co : 256^m=2^a := by rw [show (256:ℕ)=2^8 by decide,←pow_mul,show 8*m=a by dsimp [m];omega]
  have non3 := (index_units phase (fun r h=>⟨(pr _ h).1,(pr _ h).2.1⟩) wr raw charge).1
  refine ⟨terminal_injective om,?_⟩
  intro x hx
  let q:=terminal x
  obtain ⟨pp,p2,pm⟩ := indices_valid om x hx
  have qp : q.Prime := terminal_prime om hx
  have td : q∣reduced x.1 x.2 := Nat.minFac_dvd _
  obtain ⟨ord,d32⟩ := binary_order pp p2 qp td
  have d0 : 32∣q-1 := (dvd_mul_right _ _).trans d32
  have qbig : 33≤q := by have := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le;omega) d0;omega
  have fromZ := td.trans (reduced_dvd_seed pp p2 om pm)
  rw [co] at fromZ
  have q257 : ¬q∣257 := by
    intro h
    have same := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp h
    apply (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,qp,td,h⟩) (reduced_coprime257 pp p2 _)
  have q2 : ¬q∣2 := fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  have q19 : ¬q∣19 := fun d=>(Nat.le_of_dvd (by decide) d).not_gt (by omega)
  have q991 : ¬q∣991 := by
    intro h
    have same := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 991)).mp h
    exact (by decide : ¬32∣991-1) (same ▸ d0)
  have q1783 : ¬q∣1783 := by
    intro h
    have same := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 1783)).mp h
    exact (by decide : ¬32∣1783-1) (same ▸ d0)
  have vd : w.2∣33572107 := (show ∀w∈records,w.2∣33572107 by decide +kernel) _ wr
  have qw : ¬q∣w.2 := by
    intro h
    have hd : q∣19*991*1783 := h.trans vd
    exact (qp.dvd_mul.mp hd).elim (fun a=>(qp.dvd_mul.mp a).elim q19 q991) q1783
  have rhs : q∣2^(a-(257^j:ℕ).log2)*257^j*w.2*P U := raw.1 ▸ (fromZ.mul_right _).mul_right _
  have inP : q∣P U := (qp.dvd_mul.mp rhs).resolve_left (fun d =>
    (qp.dvd_mul.mp d).elim (fun b => (qp.dvd_mul.mp b).elim
      (fun z=>q2 (qp.dvd_of_dvd_pow z)) (fun z=>q257 (qp.dvd_of_dvd_pow z))) qw)
  obtain ⟨r,hr,qr⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp inP
  have mem : q∈U := ((Nat.prime_dvd_prime_iff_eq qp (pr _ hr).2.1).mp qr).symm ▸ hr
  have ordinary := pr _ mem
  have off : ¬3∣q := fun dv => (Nat.le_of_dvd (by decide : 0<3) (show q∣3 from
    ⟨1,by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv;omega⟩)).not_gt (by omega)
  have three (n : ℕ) (lo : 3≤n) (o : ¬3∣n) (nx : ¬3∣n+1) : 3∣n-1 := by omega
  have d3 : 3∣q-1 := three q (by omega) off ordinary.2.2
  have p3 : ¬3∣x.1 := fun z=>non3 ((z.trans (dvd_pow_self _ (Nat.succ_ne_zero _))).trans pm)
  have cop : Nat.Coprime 3 (32*x.1^(x.2+1)) :=
    Nat.Coprime.mul_right (by decide) ((Nat.prime_three.coprime_iff_not_dvd.mpr p3).pow_right _)
  have d96 : 96*x.1^(x.2+1)∣q-1 := by
    have h := cop.mul_dvd_of_dvd_of_dvd d3 d32
    simpa only [←Nat.mul_assoc,Nat.reduceMul] using h
  have noSquare : ¬q^2∣(2^a+1)*2^w.1*M U := by
    intro t
    have ppart : q^2∣P U := by
      rw [raw.1] at t
      have cp : (q^2).Coprime (2^(a-(257^j:ℕ).log2)*257^j*w.2) :=
        ((qp.coprime_iff_not_dvd.mpr q2).pow_right _ |>.mul_right
          ((qp.coprime_iff_not_dvd.mpr q257).pow_right _) |>.mul_right (qp.coprime_iff_not_dvd.mpr qw)).pow_left _
      exact cp.dvd_of_dvd_mul_left t
    have power : (P U).factorization q=1 := by
      rw [show P U=∏p∈U,p from rfl,Nat.factorization_prod (fun p hp=>(pr p hp).2.1.ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      have each (p : ℕ) (hp : p∈U) : p.factorization q=if p=q then 1 else 0 := by
        rw [(pr p hp).2.1.factorization]
        simp [Finsupp.single_apply]
      rw [sum_congr rfl each]
      simp [mem]
    have nonzero : P U≠0 := prod_ne_zero_iff.mpr (fun r h=>(pr r h).2.1.ne_zero)
    have := (qp.pow_dvd_iff_le_factorization nonzero).mp ppart
    omega
  have seedSimple : ¬q^2∣2^a+1 := fun d=>noSquare ((d.mul_right _).mul_right _)
  refine ⟨mem,ord,d96,?_,?_,seedSimple⟩
  · intro r hr both
    apply noSquare
    rw [pow_two]
    exact Nat.mul_dvd_mul (fromZ.mul_right _) (both.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hr))
  · intro bad
    rw [←co] at fromZ seedSimple
    exact seedSimple (square_of_index qp (qp.odd_of_ne_two (by omega)) fromZ bad)

end OMA.Weight257Large

/- Exact primitive binary seed vertices for a fixed registered H4 companion. -/
namespace OMA.Weight257Large
open Finset OMA.Weight257PowerLayers OMA.Weight257Raw991
set_option maxHeartbeats 2000000

theorem registered_terminals :
∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    ∀ (a : ℕ) (U : Finset ℕ),
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) → w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) → (7927∈V → (∃!r, r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,(p+1).factorization 257 →
    (indices (a/8) : Set (ℕ×ℕ)).InjOn terminal ∧
    (∀x∈indices (a/8),terminal x∈U ∧
      orderOf (2 : ZMod (terminal x))=16*x.1^(x.2+1) ∧
      96*x.1^(x.2+1)∣terminal x-1 ∧ (∀r∈U,¬terminal x∣r+1) ∧
      ¬terminal x∣a/8 ∧ ¬(terminal x)^2∣2^a+1) ∧
    ∀T : ℕ,97≤T → (∀x∈indices (a/8),terminal x≤T) →
      a≤8*((T-1)/96)^(allowance j w.2/444) := by
  intro V
  dsimp only
  intro a U big phase da _ _ _ je _ _ _ _ _ _ pr wr _ _ one two charge
  have pu (r : ℕ) (h : r∈U) : 607≤r ∧ r.Prime ∧ ¬3∣r+1 := by
    have hr := pr r (mem_union_left _ h)
    exact ⟨hr.1,hr.2.1,hr.2.2.1⟩
  obtain ⟨raw,mass⟩ := recover (by omega) da je rfl
    (fun r hr=> (pu _ hr).2.1.pos) (fun r hr=> (pr _ (mem_union_right _ hr)).2.1.pos) wr one two
  have cc (S : Finset ℕ) :
     (∑p∈S,(p+1).factorization 257)=indicator 4111 (F∩S)+∑p∈S\F,(p+1).factorization 257 := by
    have d : Disjoint (S\F) (S∩F) := disjoint_sdiff_inter _ _
    have table : ∀B∈F.powerset,(∑p∈B,(p+1).factorization 257)=indicator 4111 B := by decide +kernel
    calc _ = ∑p∈(S\F)∪(S∩F),(p+1).factorization 257 := by rw [sdiff_union_inter]
         _ = _ := by rw [sum_union d,inter_comm S F,table _ (mem_powerset.mpr inter_subset_left),Nat.add_comm]
  have paid := charge
  conv at paid =>
    rhs
    change 1+indicator 4111 (F∩U)+∑p∈U\F,(p+1).factorization 257
    rw [Nat.add_assoc,←cc U]
  obtain ⟨inj,heads⟩ := index_terminals phase pu wr raw paid
  refine ⟨inj,heads,?_⟩
  intro T large bounded
  have rootBound (p : ℕ) (hp : p∈(a/8).primeFactors) : p≤(T-1)/96 := by
    have x : (p,0)∈indices (a/8) := mem_indices.mpr ⟨hp,(Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2 (Nat.dvd_of_mem_primeFactors hp)⟩
    let q:=terminal (p,0)
    have div := (heads (p,0) x).2.2.1
    change 96*p^(0+1)∣q-1 at div
    rw [pow_one] at div
    have primeQ := (pu q (heads (p,0) x).1).2.1.two_le
    have low := Nat.le_of_dvd (show 0<q-1 by omega) div
    have high := bounded (p,0) x
    change q≤T at high
    omega
  have budget := index_layer_budget phase (by omega) (fun r hr=>⟨(pu _ hr).1,(pu _ hr).2.1⟩) wr raw mass paid
  have total := (multiplicity_price (a/8)).trans budget
  have lim := smooth_bound (by omega : 0<a/8) (show 1≤(T-1)/96 by omega) rootBound total
  exact (show a=8*(a/8) by omega) ▸ Nat.mul_le_mul_left 8 lim

end OMA.Weight257Large

#print axioms OMA.Weight257Large.registered_terminals
