import Q47All20Raw

/-! Immediate nonseed receivers in the three registered Q47 balances.
The support, ledger and frontier lemmas are taken from Q47CertifiedPaths,
Q47OddLedger and Q47RootCount. The finite Mersenne count at 34 is from
Q47GrowingSeed. The three statements on the literal equations appear at the end. -/

namespace OMA.Q47TerminalParity
open Finset

def seed (p : ℕ) := (2^(8*p)+1)/257

/-- Data shared by the three residual equations after removing 127. -/
structure Source (p z D v : ℕ) (S : Finset ℕ) : Prop where
  prime : p.Prime
  large : 53 ≤ p
  row : D ∈ ({8608629087,2152976517,8631514233}:Finset ℕ)
  order : ∀r : ℕ, r.Prime → r ∣ seed p → r=257 ∨ 32*p ∣ r-1
  ordinary : ∀r∈S, 127<r ∧ r.Prime
  balance : seed p*2^z*(∏r∈S,(r+1)) = 2^(8*p+1)*D*(∏r∈S,r)
  budget : ∑r∈S,(r+1).factorization 3 = v

private theorem scalar_small {r D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ))
    (rp : r.Prime) (dv : r∣D) : r≤127 := by
  have h : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),∀x∈d.primeFactors,x≤127 := by
    decide +kernel
  have pos : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),d≠0 := by decide
  exact h D row r ((Nat.mem_primeFactors_of_ne_zero (pos D row)).mpr ⟨rp,dv⟩)

theorem seed_dvd_support {p z D v S} (src : Source p z D v S) : seed p ∣ ∏r∈S,r := by
  have dv : seed p ∣ 2^(8*p+1)*D*(∏r∈S,r) := by
    rw [←src.balance]
    exact (dvd_mul_right (seed p) _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  apply Nat.coprime_of_dvd
  intro t tp td ds
  have small : t ≤ 127 := by
    rcases tp.dvd_mul.mp ds with a|b
    · exact (Nat.le_of_dvd (by decide) (tp.dvd_of_dvd_pow a)).trans (by decide)
    · exact scalar_small src.row tp b
  rcases src.order t tp td with eq|step
  · omega
  · have bound := Nat.le_of_dvd (show 0<t-1 by have := tp.two_le; omega) step
    have := src.large
    omega

theorem seed_squarefree {p z D v S} (src : Source p z D v S) : Squarefree (seed p) := by
  have h : Squarefree (∏r∈S,r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro r rm t tm ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (src.ordinary r rm).2 (src.ordinary t tm).2).mpr ne)
    · exact fun r rm => (src.ordinary r rm).2.prime.squarefree
  exact h.squarefree_of_dvd (seed_dvd_support src)

theorem prime_in_support {p z D v S t} (src : Source p z D v S)
    (tp : t.Prime) (dt : t∣seed p) : t∈S := by
  obtain ⟨r,rm,dr⟩ := (Prime.dvd_finsetProd_iff tp.prime _).mp (dt.trans (seed_dvd_support src))
  exact (Nat.prime_dvd_prime_iff_eq tp (src.ordinary r rm).2).mp dr ▸ rm

theorem seed_exact {p : ℕ} (odd : Odd p) : 257 * seed p = 2^(8*p)+1 := by
  unfold seed
  apply Nat.mul_div_cancel'
  obtain ⟨u,rfl⟩ := odd
  have a : 2^16 ≡ 1 [MOD 257] := by decide
  have b := (a.pow u).mul (Nat.ModEq.refl (2^8))
  rw [one_pow,one_mul,←pow_mul,←pow_add] at b
  change _ % 257 = _ at b
  norm_num only [Nat.reducePow,Nat.reduceMod] at b
  rw [show 8*(2*u+1)=16*u+8 by omega]
  omega

end OMA.Q47TerminalParity

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

def tokens (D : ℕ) := if D=2152976517 then 8 else 7

private theorem scalar_row {D : ℕ} (row : D∈({8608629087,2152976517,8631514233}:Finset ℕ)) :
    D≠0 ∧ (∀c∈D.primeFactors,c≠2 ∧ c≤127) ∧ (∑c∈D.primeFactors,D.factorization c)≤tokens D := by
  have all : ∀d∈({8608629087,2152976517,8631514233}:Finset ℕ),
      d≠0 ∧ (∀c∈d.primeFactors,c≠2 ∧ c≤127) ∧ (∑c∈d.primeFactors,d.factorization c)≤tokens d := by decide +kernel
  exact all D row

theorem ledger {p z D v S} (src : Source p z D v S) {c : ℕ} (c2 : c≠2) :
    (seed p).factorization c+(∑r∈S,(r+1).factorization c)=D.factorization c+(if c∈S then 1 else 0) := by
  have kn := (seed_squarefree src).ne_zero
  have dn := (scalar_row src.row).1
  have den : (∏r∈S,r)≠0 := (prod_pos (fun r m=>(src.ordinary r m).2.pos)).ne'
  have num : (∏r∈S,(r+1))≠0 := (prod_pos (fun r _=>Nat.succ_pos r)).ne'
  have f := congrArg Nat.factorization src.balance
  rw [Nat.factorization_mul (a:=seed p*2^z) (mul_ne_zero kn (by positivity)) num,
    Nat.factorization_mul (a:=seed p) kn (by positivity),
    Nat.factorization_mul (a:=2^(8*p+1)*D) (mul_ne_zero (by positivity) dn) den,
    Nat.factorization_mul (a:=2^(8*p+1)) (by positivity) dn,
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun r _=>Nat.succ_ne_zero r),
    Nat.factorization_prod (g:=fun r:ℕ=>r) (fun r m=>(src.ordinary r m).2.ne_zero)] at f
  have val := congrArg (fun F:ℕ→₀ℕ=>F c) f
  have thin : (∑r∈S,r.factorization c)=(if c∈S then 1 else 0) := by
    calc
      _ = ∑r∈S,(if r=c then 1 else 0) := by
        apply sum_congr rfl
        intro r m
        rw [(src.ordinary r m).2.factorization,Finsupp.single_apply]
      _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,Ne.symm c2,
    if_false,zero_add,add_zero,thin] using val

private theorem small_off {p z D v S c} (src : Source p z D v S) (cm : c∈S) :
    D.factorization c=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro div
  obtain ⟨above,cp⟩ := src.ordinary c cm
  obtain ⟨nz,small,_⟩ := scalar_row src.row
  have le := (small c (Nat.mem_primeFactors.mpr ⟨cp,div,nz⟩)).2
  omega

theorem supported {p z D v S c r} (src : Source p z D v S) (rm : r∈S)
    (cp : c.Prime) (c2 : c≠2) (cd : ¬c∣D) (dvd : c∣r+1) : c∈S := by
  by_contra off
  have law := ledger src c2
  rw [Nat.factorization_eq_zero_of_not_dvd cd,if_neg off] at law
  have pos : 0<(r+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) dvd
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _) rm
  omega

theorem unique {p z D v S c x y} (src : Source p z D v S) (cm : c∈S) (xm : x∈S) (ym : y∈S)
    (cx : c∣x+1) (cy : c∣y+1) : x=y := by
  by_contra ne
  obtain ⟨high,cp⟩ := src.ordinary c cm
  have l := ledger src (by omega : c≠2)
  rw [small_off src cm,if_pos cm] at l
  have ox : 0<(x+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero x) cx
  have oy : 0<(y+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero y) cy
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm ne,ym⟩ : y∈S.erase x)
  have total := sum_erase_add S (fun n:ℕ=>(n+1).factorization c) xm
  omega

theorem terminal {p z D v S c} (src : Source p z D v S) (m : c∈(seed p).primeFactors) :
    c∈S ∧ ∀r∈S,¬c∣r+1 := by
  obtain ⟨cp,div,nz⟩ := Nat.mem_primeFactors.mp m
  have cm := prime_in_support src cp div
  refine ⟨cm,?_⟩
  intro r rm dvd
  have high := (src.ordinary c cm).1
  have row := ledger src (by omega : c≠2)
  rw [small_off src cm,if_pos cm] at row
  have seedCost := cp.factorization_pos_of_dvd nz div
  have shiftCost : 0<(r+1).factorization c := cp.factorization_pos_of_dvd (Nat.succ_ne_zero r) dvd
  have inc := single_le_sum (f:=fun n:ℕ=>(n+1).factorization c) (fun _ _=>Nat.zero_le _) rm
  omega

def paid (D : ℕ) (S : Finset ℕ) := S.filter fun r=>∃c∈D.primeFactors,c∣r+1

theorem paid_count {p z D v S} (src : Source p z D v S) : (paid D S).card≤tokens D := by
  classical
  obtain ⟨_,small,bound⟩ := scalar_row src.row
  have one (c : ℕ) (mem : c∈D.primeFactors) : (∑r∈S,(r+1).factorization c)≤D.factorization c := by
    obtain ⟨c2,lim⟩ := small c mem
    have off : c∉S := fun cm=>(not_lt_of_ge lim) (src.ordinary c cm).1
    have row := ledger src c2
    rw [if_neg off,add_zero] at row
    omega
  calc
    _ = ∑r∈paid D S,1 := by simp
    _ ≤ ∑r∈paid D S,∑c∈D.primeFactors,(r+1).factorization c := by
      apply sum_le_sum
      intro r m
      obtain ⟨c,cm,dv⟩ := (mem_filter.mp m).2
      have cp := (Nat.mem_primeFactors.mp cm).1
      exact (cp.factorization_pos_of_dvd (n:=r+1) (Nat.succ_ne_zero r) dv).trans_le
        (single_le_sum (f:=fun c:ℕ=>(r+1).factorization c) (fun _ _=>Nat.zero_le _) cm)
    _ ≤ ∑r∈S,∑c∈D.primeFactors,(r+1).factorization c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
    _ = ∑c∈D.primeFactors,∑r∈S,(r+1).factorization c := sum_comm
    _ ≤ ∑c∈D.primeFactors,D.factorization c := sum_le_sum one
    _ ≤ _ := bound

end OMA.Q47SourceHeight

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

def exponents (L : ℕ) := (range (L+1)).filter fun h=>13≤h ∧ h.Prime ∧ (2^h-1).Prime
def actualExponents (S : Finset ℕ) (L : ℕ) := (exponents L).filter fun h=>2^h-1∈S

private theorem leaf_count {L : ℕ} {W : Finset ℕ} (lp : 0<L) (pr : ∀r∈W,127<r ∧ r.Prime)
    (bound : ∀r∈W,r≤2^L) (Y : Finset ℕ) (ydef : ∀r,r∈Y ↔ r∈W ∧ ∃h:ℕ,r+1=2^h) :
    Y.card≤(actualExponents W L).card := by
  classical
  let h (r : ℕ) := if m:r∈Y then ((ydef r).mp m).2.choose else 0
  have form (r : ℕ) (m : r∈Y) : r+1=2^(h r) := by
    simpa only [h,dif_pos m] using ((ydef r).mp m).2.choose_spec
  apply card_le_card_of_injOn h
  · intro r m
    have rm := ((ydef r).mp m).1
    obtain ⟨lower,rp⟩ := pr r rm
    have f := form r m
    have eight : 8≤h r := by
      by_contra! le
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show h r≤7 by omega)
      omega
    have top : h r≤L := by
      by_contra! small
      have x := Nat.pow_le_pow_right (by decide : 0<2) (show L+1≤h r by omega)
      rw [pow_succ] at x
      have lim := bound r rm
      have base := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤L by omega)
      omega
    have mer : (2^(h r)-1).Prime := by rw [←f,Nat.add_sub_cancel];exact rp
    have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h r≠1) mer).2
    have thirteen : 13≤h r := by
      by_contra! tiny
      have check : ∀ i : Fin 13, 8 ≤ i.val → i.val.Prime → ¬(2^i.val-1).Prime := by decide +kernel
      exact check ⟨h r,tiny⟩ eight hp mer
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),thirteen,hp,mer⟩,?_⟩
    rwa [←f,Nat.add_sub_cancel]
  · intro r rm s sm same
    have re := form r rm
    have se := form s sm
    rw [same] at re
    omega

/-- All crossings of a binary cutoff require disjoint ordinary children or
an actual paid or Mersenne vertex. -/
theorem frontier_count {p z D v S L} {A : Finset ℕ} (src : Source p z D v S) (lp : 0<L)
    (active : ∀r∈A,r∈S ∧ r≤2^L) (boundary : ∀r∈A,∀b∈S,b≤2^L → ¬r∣b+1) :
    A.card≤tokens D+(actualExponents S L).card := by
  classical
  let V := S.filter fun r=>r≤2^L
  let X := paid D V
  let Y := V.filter fun r=>∃h:ℕ,r+1=2^h
  let C := V\(X∪Y)
  have vsub : V⊆S := filter_subset ..
  have asub : A⊆V := fun _ m=>mem_filter.mpr (active _ m)
  have covered : X∪Y⊆V := union_subset (filter_subset ..) (filter_subset ..)
  have child (r : ℕ) (rm : r∈C) : ∃c∈V\A,c∣r+1 := by
    have vm := (mem_sdiff.mp rm).1
    have sm := vsub vm
    have sep := (mem_sdiff.mp rm).2
    have no (h : ∃c∈D.primeFactors,c∣r+1) : False := sep (mem_union_left Y (mem_filter.mpr ⟨vm,h⟩))
    obtain ⟨j,b,odd,fact⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^j*b at fact
    have bn : b≠1 := by
      rintro rfl
      exact sep (mem_union_right X (mem_filter.mpr ⟨vm,j,by simpa using fact⟩))
    obtain ⟨c,cp,cb⟩ := Nat.exists_prime_and_dvd bn
    have c2 : c≠2 := by rintro rfl;obtain ⟨i,iv⟩ := odd;omega
    have dv : c∣r+1 := cb.trans (fact ▸ dvd_mul_left b _)
    have dn : D≠0 := by have row := src.row;simp only [mem_insert,mem_singleton] at row;omega
    have cd : ¬c∣D := fun div=>no ⟨c,Nat.mem_primeFactors.mpr ⟨cp,div,dn⟩,dv⟩
    have cm := supported src sm cp c2 cd dv
    obtain ⟨rl,rp⟩ := src.ordinary r sm
    have small := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le cp c2 rp (by omega) dv
    have pos := cp.two_le
    have top : r≤2^L := (mem_filter.mp vm).2
    have cv : c∈V := mem_filter.mpr ⟨cm,by omega⟩
    have nc : c∉A := fun m=>boundary c m r sm top dv
    exact ⟨c,mem_sdiff.mpr ⟨cv,nc⟩,dv⟩
  let f (r : ℕ) := if m:r∈C then (child r m).choose else 0
  have pick (r : ℕ) (m : r∈C) : f r∈V\A ∧ f r∣r+1 := by
    simpa only [f,dif_pos m] using (child r m).choose_spec
  have inject : C.card≤(V\A).card := by
    apply card_le_card_of_injOn f (fun r m=>(pick r m).1)
    intro r rm s sm same
    have v := (pick s sm).2
    rw [←same] at v
    exact unique src (vsub (mem_sdiff.mp (pick r rm).1).1) (vsub (mem_sdiff.mp rm).1)
      (vsub (mem_sdiff.mp sm).1) (pick r rm).2 v
  change (V\(X∪Y)).card≤(V\A).card at inject
  rw [card_sdiff_of_subset covered,card_sdiff_of_subset asub] at inject
  have a := card_le_card asub
  have b := card_le_card covered
  have cost : X.card≤tokens D := (card_le_card (show X⊆paid D S from
    fun r m=>mem_filter.mpr ⟨vsub (mem_filter.mp m).1,(mem_filter.mp m).2⟩)).trans (paid_count src)
  have bound : ∀r∈V,r≤2^L := fun _ m=>(mem_filter.mp m).2
  have root := leaf_count lp (fun r m=>src.ordinary r (vsub m)) bound Y (fun _=>mem_filter)
  have includeRoots : actualExponents V L⊆actualExponents S L := fun h m=>
    mem_filter.mpr ⟨(mem_filter.mp m).1,vsub (mem_filter.mp m).2⟩
  have leaves := root.trans (card_le_card includeRoots)
  have sum := card_union_le X Y
  omega

theorem exponent_count (L : ℕ) : (exponents L).card≤L/2-5 := by
  classical
  calc
    _ ≤ (range (L/2-5)).card := by
      apply card_le_card_of_injOn (fun h:ℕ=>h/2-6)
      · intro h m
        obtain ⟨bound,lo,_⟩ := mem_filter.mp m
        have top := mem_range.mp bound
        exact mem_range.mpr (show h/2-6<L/2-5 by omega)
      · intro h hm t tm same
        obtain ⟨_,lh,hp,_⟩ := mem_filter.mp hm
        obtain ⟨_,lt,tp,_⟩ := mem_filter.mp tm
        obtain ⟨j,jv⟩ := hp.odd_of_ne_two (by omega)
        obtain ⟨i,iv⟩ := tp.odd_of_ne_two (by omega)
        change h/2-6=t/2-6 at same
        omega
    _ = _ := card_range _

theorem four_to_34 : (exponents 34).card≤4 := by
  have sub : exponents 34⊆({13,17,19,31}:Finset ℕ) := by
    intro h mem
    obtain ⟨top,lo,hp,mer⟩ := mem_filter.mp mem
    have full : ∀i:Fin 35, 13 ≤ i.val → i.val.Prime → i.val∈({13,17,19,31}:Finset ℕ) ∨
        (47∣2^i.val-1 ∧ 47<2^i.val-1) ∨ (233∣2^i.val-1 ∧ 233<2^i.val-1) := by decide +kernel
    rcases full ⟨h,mem_range.mp top⟩ lo hp with already|⟨dv,lt⟩|⟨dv,lt⟩
    · exact already
    · change 47<2^h-1 at lt
      rcases (Nat.dvd_prime mer).mp dv with bad|bad <;> omega
    · change 233<2^h-1 at lt
      rcases (Nat.dvd_prime mer).mp dv with bad|bad <;> omega
  exact (card_le_card sub).trans (by decide)

end OMA.Q47SourceHeight

/- The odd successors of actual seed primes charge distinct ordinary receivers in the balance. -/
namespace OMA.Q47ReceiverMass
open Finset Q47TerminalParity Q47SourceHeight

variable {p z D v : ℕ} {S : Finset ℕ}

private def halfProd (T : Finset ℕ) : ℕ := ∏t∈T,(t+1)/2

private theorem shift (src : Source p z D v S) (off : 257∉S) {t : ℕ}
    (tm : t∈(seed p).primeFactors) : Odd ((t+1)/2) ∧ 2*((t+1)/2)=t+1 := by
  obtain ⟨tp,dv,_⟩ := Nat.mem_primeFactors.mp tm
  have neq : t≠257 := fun e => off (e ▸ (terminal src tm).1)
  have step := (src.order t tp dv).resolve_left neq
  have four : 4∣t-1 := (show 4∣32*p from ⟨8*p,by ring⟩).trans step
  obtain ⟨k,ek⟩ := four
  have lo := tp.two_le
  exact ⟨Nat.odd_iff.mpr (by omega),by omega⟩

private theorem direct {T : Finset ℕ} {c : ℕ} (src : Source p z D v S) (off : 257∉S)
    (sub : T⊆(seed p).primeFactors) (cm : c∈S) (cd : c∣halfProd T) :
    ∃t∈T,c∣t+1 := by
  obtain ⟨t,tm,d⟩ := (Prime.dvd_finsetProd_iff (src.ordinary c cm).2.prime _).mp cd
  exact ⟨t,tm,d.trans ⟨2,by have := (shift src off (sub tm)).2;omega⟩⟩

private theorem receiver_divisor {T : Finset ℕ} (src : Source p z D v S) (off : 257∉S)
    (sub : T⊆(seed p).primeFactors) :
    halfProd T ∣ D*(∏c∈S.filter (fun c=>c∣halfProd T),c) := by
  classical
  let C := S.filter fun c=>c∣halfProd T
  have cs : C⊆S := filter_subset ..
  have ts : T⊆S := fun _ m=>(terminal src (sub m)).1
  have hv : halfProd T∣∏r∈S,(r+1) := by
    apply (prod_dvd_prod_of_dvd (fun t:ℕ=>(t+1)/2) (fun t:ℕ=>t+1)
      (fun t tm=>⟨2,by have := (shift src off (sub tm)).2;omega⟩)).trans
    exact ⟨∏r∈S\T,(r+1),by rw [←prod_sdiff ts];ac_rfl⟩
  have got : halfProd T∣2^(8*p+1)*D*(∏r∈S,r) := src.balance ▸ hv.mul_left _
  have co : (halfProd T).Coprime 2 := Nat.coprime_prod_left_iff.mpr fun t tm =>
    (shift src off (sub tm)).1.coprime_two_right
  rw [Nat.mul_assoc] at got
  have odd := (co.pow_right (8*p+1)).dvd_of_dvd_mul_left got
  have outside : (halfProd T).Coprime (∏c∈S\C,c) := Nat.coprime_prod_right_iff.mpr fun c cm =>
    ((src.ordinary c (mem_sdiff.mp cm).1).2.coprime_iff_not_dvd.mpr
      (fun d=>(mem_sdiff.mp cm).2 (mem_filter.mpr ⟨(mem_sdiff.mp cm).1,d⟩))).symm
  change halfProd T∣D*(∏c∈C,c)
  apply outside.dvd_of_dvd_mul_right
  rwa [Nat.mul_right_comm D, Nat.mul_assoc, prod_sdiff cs]

private theorem root_count (src : Source p z D v S)
    (size : ∀t∈(seed p).primeFactors,2^24≤t) :
    24*(seed p).primeFactors.card + 8 ≤ 8*p := by
  have prod := Nat.prod_primeFactors_of_squarefree (seed_squarefree src)
  have low : (∏_∈(seed p).primeFactors,(2:ℕ)^24) ≤ ∏r∈(seed p).primeFactors,r :=
    prod_le_prod' size
  rw [prod_const,←pow_mul,prod] at low
  have positive := Nat.pos_of_ne_zero (seed_squarefree src).ne_zero
  have upper := seed_exact (src.prime.odd_of_ne_two (by have := src.large;omega))
  have cmp : (2:ℕ)^(24*(seed p).primeFactors.card+8)≤2^(8*p) := by
    rw [pow_add]
    have by256 := Nat.mul_le_mul_right 256 low
    norm_num only [Nat.reducePow]
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cmp

/-- An upper bound on all ordinary receivers directly beneath large seed primes
forces a quantitative bound on the exponent of the original equation. -/
theorem receiver_budget (src : Source p z D v S) (off : 257∉S)
    (size : ∀t∈(seed p).primeFactors,2^24≤t)
    (L : ℕ) (lp : 0<L)
    (cap : ∀t∈(seed p).primeFactors,2^L<t → ∀c∈S,c∣t+1 → c≤2^L) :
    8*p < 42+(seed p).primeFactors.card + L*(tokens D+(exponents L).card) ∧
    24*(seed p).primeFactors.card + 8 ≤ 8*p := by
  classical
  let P := (seed p).primeFactors
  let T := P.filter (fun t=>2^L<t)
  let small := P\T
  let C := S.filter (fun c=>c∣halfProd T)
  let A := small∪C
  have sub : T⊆P := filter_subset ..
  have small_le {r : ℕ} (m : r∈small) : r≤2^L := by
    by_contra! more
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,more⟩)
  have edge {c : ℕ} (cm : c∈C) : ∃t∈T,c∣t+1 :=
    direct src off sub (mem_filter.mp cm).1 (mem_filter.mp cm).2
  have active (r : ℕ) (m : r∈A) : r∈S ∧ r≤2^L := by
    rcases mem_union.mp m with left|right
    · exact ⟨(terminal src (mem_sdiff.mp left).1).1,small_le left⟩
    · obtain ⟨t,tm,dv⟩ := edge right
      exact ⟨(mem_filter.mp right).1,cap t (sub tm) (mem_filter.mp tm).2 r (mem_filter.mp right).1 dv⟩
  have boundary (r : ℕ) (m : r∈A) (b : ℕ) (bm : b∈S) (low : b≤2^L) : ¬r∣b+1 := by
    intro dv
    rcases mem_union.mp m with left|right
    · exact (terminal src (mem_sdiff.mp left).1).2 b bm dv
    · obtain ⟨t,tm,hit⟩ := edge right
      have eq := unique src (mem_filter.mp right).1 bm (terminal src (sub tm)).1 dv hit
      have high := (mem_filter.mp tm).2
      omega
  have sep : Disjoint small C := disjoint_left.mpr fun r rm cm => by
    obtain ⟨t,tm,dv⟩ := edge cm
    exact (terminal src (mem_sdiff.mp rm).1).2 t (terminal src (sub tm)).1 dv
  have n := frontier_count src lp active boundary
  have n' : A.card≤tokens D+(exponents L).card :=
    n.trans (Nat.add_le_add_left (card_le_card (filter_subset ..)) _)
  have mass := receiver_divisor src off sub
  have dpos : 0<D := by have := src.row;simp only [mem_insert,mem_singleton] at this;omega
  have cp : 0<∏c∈C,c := prod_pos fun c cm=>(src.ordinary c (mem_filter.mp cm).1).2.pos
  have small_mass : halfProd T≤D*(∏c∈C,c) := Nat.le_of_dvd (Nat.mul_pos dpos cp) mass
  have ts : (∏t∈T,t)≤2^T.card * halfProd T := by
    calc
      _ ≤ ∏t∈T,(2*((t+1)/2)) := prod_le_prod' fun t tm=>by rw [(shift src off (sub tm)).2];omega
      _ = _ := by rw [prod_mul_distrib,prod_const];rfl
  have product : (∏t∈small,t)*(∏t∈T,t) = seed p :=
    (prod_sdiff sub).trans (Nat.prod_primeFactors_of_squarefree (seed_squarefree src))
  have kb : seed p≤2^P.card * D*(∏c∈A,c) := by
    rw [←product,prod_union sep]
    have two : (2:ℕ)^T.card≤2^P.card := Nat.pow_le_pow_right (by decide) (card_le_card sub)
    calc
      _ ≤ (∏t∈small,t)*(2^P.card*(D*(∏c∈C,c))) :=
        Nat.mul_le_mul_left _ (ts.trans (Nat.mul_le_mul two small_mass))
      _ = _ := by ring
  have entries : (∏r∈A,r)≤2^(L*(tokens D+(exponents L).card)) := by
    have b : (∏r∈A,r)≤∏_∈A,(2:ℕ)^L := prod_le_prod' fun r m=>(active r m).2
    rw [prod_const,←pow_mul] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ n'))
  have sc : 257*D≤2^42 := by
    have row := src.row
    simp only [mem_insert,mem_singleton] at row
    rcases row with rfl|rfl|rfl <;> decide
  have h := seed_exact (src.prime.odd_of_ne_two (by have := src.large;omega))
  have lim : 257*seed p ≤ (2:ℕ)^(42+P.card+L*(tokens D+(exponents L).card)) := by
    rw [pow_add,pow_add]
    calc
      _ ≤ 257*(2^P.card*D*(∏r∈A,r)) := Nat.mul_le_mul_left _ kb
      _ = (257*D)*2^P.card*(∏r∈A,r) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ sc) entries
  rw [h] at lim
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : (2:ℕ)^(8*p)<2^(42+P.card+L*(tokens D+(exponents L).card))),
    root_count src size⟩

end OMA.Q47ReceiverMass

/- Existence and unique ownership of a large, ordinary first-generation receiver. -/
namespace OMA.Q47ReceiverMass
open Finset Q47TerminalParity Q47SourceHeight

def Receipt (p : ℕ) (S : Finset ℕ) (L : ℕ) : Prop :=
  ∃t∈S,t.Prime ∧ t∣seed p ∧ ∃c∈S,c.Prime ∧ ¬c∣seed p ∧
    2^L<c ∧ c<t ∧ c∣t+1 ∧ ∀r∈S,c∣r+1 → r=t

theorem force_receiver {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (off : 257∉S) (h : FortySevenAllSeeds.Residual p D z S) {L : ℕ} (lp : 0<L)
    (enough : ∀n:ℕ,24*n+8≤8*p → 42+n+L*(tokens D+(exponents L).card)≤8*p) :
    Receipt p S L := by
  classical
  have above (t : ℕ) (tm : t∈(seed p).primeFactors) : 2^24≤t := by
    obtain ⟨tp,dv,_⟩ := Nat.mem_primeFactors.mp tm
    have big := Q47All20.all_seeds_above h src.prime src.large src.order off tp dv
    omega
  have found : ∃t∈(seed p).primeFactors,2^L<t ∧ ∃c∈S,c∣t+1 ∧ 2^L<c := by
    by_contra! absent
    have budget := receiver_budget src off above L lp absent
    exact (enough (seed p).primeFactors.card budget.2).not_gt budget.1
  obtain ⟨t,tm,_,c,cm,edge,large⟩ := found
  obtain ⟨tp,dv,_⟩ := Nat.mem_primeFactors.mp tm
  have ts := (terminal src tm).1
  have rc := src.ordinary c cm
  have rt := src.ordinary t ts
  have notSeed : ¬c∣seed p := fun dc=>(terminal src
    (Nat.mem_primeFactors.mpr ⟨rc.2,dc,(seed_squarefree src).ne_zero⟩)).2 t ts edge
  have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rc.2 (by omega) tp (by omega) edge
  refine ⟨t,ts,tp,dv,c,cm,rc.2,notSeed,large,by omega,edge,?_⟩
  exact fun r rm dv'=>unique src cm rm ts dv' edge

theorem receiver_34 {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (off : 257∉S) (h : FortySevenAllSeeds.Residual p D z S) : Receipt p S 34 := by
  apply force_receiver src off h (by decide)
  have costs : tokens D≤8 := by unfold tokens;split <;> decide
  have four := four_to_34
  have hi : 59≤p := by
    by_contra! le
    have short : ∀ i : Fin 59, 53 ≤ i.val → i.val.Prime → i.val = 53 := by decide +kernel
    have eq := short ⟨p,le⟩ src.large src.prime
    apply FortySevenAllSeeds.index_excluded h
    rw [show p=53 from eq]
    decide
  intro n bound
  omega

end OMA.Q47ReceiverMass

/- Restoring the registered 31,47 equation supplies the larger prime-index floor. -/
namespace OMA.Q47ReceiverMass
open Finset Q47TerminalParity Q47SourceHeight

private theorem registered_index {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (shape : z=if D=2152976517 then 40 else 42)
    (blocked : ∀r∈S,r∉({257,331,661}:Finset ℕ))
    (unused : Eleven47Index.Unused S) : 241≤p := by
  classical
  have restore : ∃(F:Finset ℕ) (b:ℕ),
      (∀r∈F,r≤127 ∧ Eleven47Index.Allowed r ∧ ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) ∧
      257*2^27*(47+1)*(∏r∈F,(r+1))=2^z*b ∧
      3^5*257*37*31*47*(∏r∈F,r)=D*b := by
    have row := src.row
    simp only [mem_insert,mem_singleton] at row
    rcases row with rfl|rfl|rfl
    · subst z;exact ⟨{61,71,127},215109,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · subst z;exact ⟨{61,73,127},884337,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · subst z;exact ⟨{71,73,127},256743,by decide +kernel,by decide +kernel,by decide +kernel⟩
  obtain ⟨F,b,old,num,den⟩ := restore
  have sep : Disjoint F S := disjoint_left.mpr fun r fm sm=>by
    have := (old r fm).1;have := (src.ordinary r sm).1;omega
  have allowed : ∀ r∈F∪S, Eleven47Index.Allowed r := by
    intro r m
    rcases mem_union.mp m with fm|sm
    · exact (old r fm).2.1
    · obtain ⟨hi,pr⟩ := src.ordinary r sm
      refine ⟨by omega,pr,by omega,?_⟩
      have bad := blocked r sm
      simp only [mem_insert,mem_singleton] at bad ⊢
      omega
  have un : Eleven47Index.Unused (F∪S) := by
    intro r m
    rcases mem_union.mp m with fm|sm
    · exact (old r fm).2.2
    · exact unused r sm
  have odd := src.prime.odd_of_ne_two (by have := src.large;omega)
  have eq := seed_exact odd
  have bal : Eleven47Index.Balance (8*p) (F∪S) := by
    unfold Eleven47Index.Balance
    rw [prod_union sep,prod_union sep,←eq]
    calc
      _ = (257*2^27*(47+1)*(∏r∈F,(r+1)))*(seed p*(∏r∈S,(r+1))) := by ring
      _ = b*(seed p*2^z*(∏r∈S,(r+1))) := by rw [num];ring
      _ = b*(2^(8*p+1)*D*(∏r∈S,r)) := by rw [src.balance]
      _ = 2^(8*p+1)*(3^5*257*37*31*47*(∏r∈F,r))*(∏r∈S,r) := by rw [den];ring
      _ = _ := by ring
  have mod16 : (8*p)%16=8 := by obtain ⟨k,ek⟩ := odd;omega
  have no := Eleven47Index.excluded_from_index mod16 allowed bal un
  by_contra! low
  have classify : ∀ i : Fin 241, 53 ≤ i.val → i.val.Prime →
      i.val ∈ Eleven47Index.excludedIndices := by decide +kernel
  exact no p (classify ⟨p,low⟩ src.large src.prime) (by simp)

private theorem possible_exp {L : ℕ} (lim : L≤126) : (exponents L).card≤7 := by
  let possible : Finset ℕ := {13,17,19,31,61,89,107}
  have subset : exponents L ⊆ possible := by
    intro e em
    obtain ⟨rng,lo,ep,mp⟩ := mem_filter.mp em
    have upper : e≤126 := by have := mem_range.mp rng;omega
    have table : ∀ i : Fin 127, 13 ≤ i.val → i.val.Prime → i.val ∈ possible ∨
        let m := 2^i.val-1
        Eleven47Pow.modPow m 3 127 (m-1) ≠ 1 := by decide +kernel
    rcases table ⟨e,by omega⟩ lo ep with done|bad
    · exact done
    · let m := 2^e-1
      change m.Prime at mp
      change Eleven47Pow.modPow m 3 127 (m-1) ≠ 1 at bad
      have mlo : 3 < m := by
        have v := Nat.pow_le_pow_right (by decide : 0<2) lo
        change 3 < 2^e-1
        omega
      have emod : m-1 < 2^127 := by
        have v := Nat.pow_le_pow_right (by decide : 0<2) upper
        change 2^e-1-1<2^127
        omega
      have cop : (3:ℕ).Coprime m := (Nat.coprime_primes (by decide : Nat.Prime 3) mp).mpr (by omega)
      have ferm := Nat.ModEq.pow_totient cop
      rw [Nat.totient_prime mp] at ferm
      change 3^(m-1)%m=1%m at ferm
      rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at ferm
      exact (bad ((Eleven47Pow.modPow_correct _ _ _ _ (by omega) emod).trans ferm)).elim
  exact (card_le_card subset).trans (by decide)

def height (D : ℕ) : ℕ := if D=2152976517 then 120 else 126

theorem receiver_high {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (off : 257∉S) (h : FortySevenAllSeeds.Residual p D z S)
    (shape : z=if D=2152976517 then 40 else 42)
    (blocked : ∀r∈S,r∉({257,331,661}:Finset ℕ))
    (unused : Eleven47Index.Unused S) : Receipt p S (height D) := by
  have index := registered_index src shape blocked unused
  by_cases row : D=2152976517
  · rw [height,if_pos row]
    apply force_receiver src off h (by decide)
    have caps := possible_exp (L:=120) (by decide)
    have costs : tokens D=8 := by simp [tokens,row]
    intro n hh
    omega
  · rw [height,if_neg row]
    apply force_receiver src off h (by decide)
    have caps := possible_exp (L:=126) (by decide)
    have costs : tokens D=7 := by simp [tokens,row]
    intro n hh
    omega

end OMA.Q47ReceiverMass

/- A first-generation receiver grows at least exponentially in the square root of the index. -/
namespace OMA.Q47ReceiverMass
open Q47TerminalParity Q47SourceHeight

theorem receiver_growing {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (off : 257∉S) (h : FortySevenAllSeeds.Residual p D z S) : Receipt p S (3*p.sqrt) := by
  let s := p.sqrt
  have seven : 7 ≤ s := Nat.le_sqrt.mpr (by have := src.large;omega : 7*7≤p)
  have floor : s*s ≤ p := Nat.sqrt_le p
  apply force_receiver src off h (L:=3*s) (by omega)
  intro n count
  have cost : tokens D≤8 := by unfold tokens;split <;> decide
  have bounded := exponent_count (3*s)
  have half : 2*(tokens D+(exponents (3*s)).card)≤3*s+6 := by omega
  have mass := Nat.mul_le_mul_left (3*s) half
  have room := Nat.mul_le_mul_right s seven
  have base := Nat.mul_le_mul seven seven
  nlinarith only [mass, room, base, floor, count]

theorem receiver_combined {p z D v : ℕ} {S : Finset ℕ} (src : Source p z D v S)
    (off : 257∉S) (h : FortySevenAllSeeds.Residual p D z S)
    (shape : z=if D=2152976517 then 40 else 42)
    (blocked : ∀r∈S,r∉({257,331,661}:Finset ℕ))
    (unused : Eleven47Index.Unused S) : Receipt p S (max (height D) (3*p.sqrt)) := by
  rcases le_total (height D) (3*p.sqrt) with lower|higher
  · rw [max_eq_right lower]
    exact receiver_growing src off h
  · rw [max_eq_left higher]
    exact receiver_high src off h shape blocked unused

end OMA.Q47ReceiverMass

/- Immediate nonseed receivers for the three registered 47-residual balances. -/
namespace OMA.Q47FirstGeneration

theorem h2_receiver : ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ))) →
  ∃t∈S,t.Prime ∧ t∣K ∧ ∃c∈S,c.Prime ∧ ¬c∣K ∧
    2^(max 126 (3*p.sqrt))<c ∧ c<t ∧ c∣t+1 ∧ ∀r∈S,c∣r+1 → r=t := by
  intro p S
  dsimp only
  intro prime large order support balance unused budget _supplier
  have src : Q47TerminalParity.Source p 42 8608629087 2 S :=
    ⟨prime,large,by decide,order,fun r m=>⟨(support r m).1,(support r m).2.1⟩,balance,budget⟩
  have h : FortySevenAllSeeds.Residual p 8608629087 42 S :=
    ⟨by decide,fun r m=>(support r m).1,fun r m=>(support r m).2.1,balance,budget⟩
  have off : 257∉S := fun m=>(support 257 m).2.2 (by decide)
  exact Q47ReceiverMass.receiver_combined src off h (by decide) (fun r m=>(support r m).2.2) unused

theorem h3_receiver : ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=4 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) →
  ∃t∈S,t.Prime ∧ t∣K ∧ ∃c∈S,c.Prime ∧ ¬c∣K ∧
    2^(max 120 (3*p.sqrt))<c ∧ c<t ∧ c∣t+1 ∧ ∀r∈S,c∣r+1 → r=t := by
  intro p S
  dsimp only
  intro prime large order support balance unused budget _supplier
  have src : Q47TerminalParity.Source p 40 2152976517 4 S :=
    ⟨prime,large,by decide,order,fun r m=>⟨(support r m).1,(support r m).2.1⟩,balance,budget⟩
  have h : FortySevenAllSeeds.Residual p 2152976517 40 S :=
    ⟨by decide,fun r m=>(support r m).1,fun r m=>(support r m).2.1,balance,budget⟩
  have off : 257∉S := fun m=>(support 257 m).2.2 (by decide)
  exact Q47ReceiverMass.receiver_combined src off h (by decide) (fun r m=>(support r m).2.2) unused

theorem h4_receiver : ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) →
  ∃t∈S,t.Prime ∧ t∣K ∧ ∃c∈S,c.Prime ∧ ¬c∣K ∧
    2^(max 126 (3*p.sqrt))<c ∧ c<t ∧ c∣t+1 ∧ ∀r∈S,c∣r+1 → r=t := by
  intro p S
  dsimp only
  intro prime large order support balance unused budget _supplier
  have src : Q47TerminalParity.Source p 42 8631514233 2 S :=
    ⟨prime,large,by decide,order,fun r m=>⟨(support r m).1,(support r m).2.1⟩,balance,budget⟩
  have h : FortySevenAllSeeds.Residual p 8631514233 42 S :=
    ⟨by decide,fun r m=>(support r m).1,fun r m=>(support r m).2.1,balance,budget⟩
  have off : 257∉S := fun m=>(support 257 m).2.2 (by decide)
  exact Q47ReceiverMass.receiver_combined src off h (by decide) (fun r m=>(support r m).2.2) unused

end OMA.Q47FirstGeneration

#print axioms OMA.Q47FirstGeneration.h2_receiver
#print axioms OMA.Q47FirstGeneration.h3_receiver
#print axioms OMA.Q47FirstGeneration.h4_receiver
