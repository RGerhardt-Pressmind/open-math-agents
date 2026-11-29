import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Actual terminal paths, quantitative seed-prime bounds and the least support prime in the registered Q47 equations. -/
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

abbrev Reaches (S : Finset ℕ) := Relation.ReflTransGen (fun r t : ℕ => t∈S ∧ r∣t+1)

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

/- The scalar pays for at most eight exceptional predecessor branches,
including all four powers of three in the 61,73,127 branch. -/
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

/- Count the actual pure Mersenne roots needed by distinct seed primes
below each cutoff. The charged roots spend factors of the scalar D. -/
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

theorem small_seed_count {p z D v S L} (src : Source p z D v S) (lp : 0<L) :
    ((seed p).primeFactors.filter (fun r=>r≤2^L)).card ≤ tokens D+(actualExponents S L).card := by
  apply frontier_count src lp
  · intro r m
    exact ⟨(terminal src (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩
  · intro r m b bm _
    exact (terminal src (mem_filter.mp m).1).2 b bm

theorem index_bound {p z D v S L} (src : Source p z D v S) (lp : 0<L)
    (cap : ∀r∈(seed p).primeFactors,r≤2^L) :
    8*p≤8+L*(tokens D+(actualExponents S L).card) := by
  have num := small_seed_count src lp
  rw [filter_eq_self.mpr cap] at num
  have prod := Nat.prod_primeFactors_of_squarefree (seed_squarefree src)
  have all : (∏r∈(seed p).primeFactors,r)≤∏_∈(seed p).primeFactors,2^L := prod_le_prod' cap
  rw [prod,prod_const,←pow_mul] at all
  have kn := (seed_squarefree src).ne_zero
  have scaled := Nat.mul_le_mul_left 257 all
  have room : 257*(2:ℕ)^(L*(seed p).primeFactors.card)<512*2^(L*(seed p).primeFactors.card) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  have eq := seed_exact (src.prime.odd_of_ne_two (by have := src.large;omega))
  rw [eq] at scaled
  have next := scaled.trans_lt room
  rw [show (512:ℕ)=2^9 by decide,←pow_add] at next
  have sl : 2^(8*p)<(2:ℕ)^(9+L*(seed p).primeFactors.card) := by omega
  have degree := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp sl
  have compare := Nat.mul_le_mul_left L num
  omega

end OMA.Q47SourceHeight

/- A large actual seed divisor, uniform in the three scalar rows. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

private theorem token_limit (D : ℕ) : tokens D≤8 := by unfold tokens;split <;> decide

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

theorem large_of_budget {p z D v S L} (src : Source p z D v S) (lp : 0<L)
    (small : 8+L*(tokens D+(exponents L).card)<8*p) :
    ∃r∈S,r.Prime ∧ r∣seed p ∧ 2^L<r ∧ ∀s∈S,¬r∣s+1 := by
  by_contra! missing
  have cap (r : ℕ) (m : r∈(seed p).primeFactors) : r≤2^L := by
    have parts := Nat.mem_primeFactors.mp m
    have on := terminal src m
    by_contra! big
    obtain ⟨s,sm,edge⟩ := missing r on.1 parts.1 parts.2.1 big
    exact on.2 s sm edge
  have act : (actualExponents S L).card≤(exponents L).card := card_le_card (filter_subset ..)
  exact small.not_ge ((index_bound src lp cap).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left L (Nat.add_le_add_left act (tokens D))) 8))

theorem seed_magnitude {p z D v S} (src : Source p z D v S) :
    ∃r∈S,r.Prime ∧ r∣seed p ∧ 32*p∣r-1 ∧ 2^(max 34 (4*p.sqrt-3))<r ∧ ∀s∈S,¬r∣s+1 := by
  let s := p.sqrt
  let L := 4*s-3
  have hi := src.large
  have s7 : 7 ≤ s := (Nat.le_sqrt).mpr (by omega : 7*7≤p)
  have lr : L+3=4*s := by dsimp only [L];omega
  have floor : s*s≤p := Nat.sqrt_le p
  have cost := token_limit D
  have bound : 8+(max 34 L)*(tokens D+(exponents (max 34 L)).card)<8*p := by
    by_cases short:L≤34
    · rw [max_eq_left short]
      have four := four_to_34
      omega
    · rw [max_eq_right (by omega : 34≤L)]
      have ct := exponent_count L
      have used : tokens D+(exponents L).card≤2*s+1 := by omega
      have x := Nat.mul_le_mul_left L used
      have scaled := congrArg (fun n:ℕ=>n*(2*s+1)) lr
      change (L+3)*(2*s+1)=(4*s)*(2*s+1) at scaled
      nlinarith only [x,scaled,floor,s7]
  obtain ⟨r,rm,rp,rd,big,endpt⟩ := large_of_budget src (by omega : 0 < max 34 L) bound
  have lower : 2^34≤(2:ℕ)^(max 34 L) := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left ..)
  have not257 : r≠257 := by omega
  exact ⟨r,rm,rp,rd,(src.order r rp rd).resolve_left not257,big,endpt⟩

end OMA.Q47SourceHeight

/- Distinct actual Mersenne shifts also spend distinct parts of the total
binary valuation. Each unused odd scalar charge saves at most one root. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

theorem dyadic_budget {p z D v S} (src : Source p z D v S) :
    z+(∑r∈S,(r+1).factorization 2)=8*p+1 := by
  have kn := (seed_squarefree src).ne_zero
  have row := src.row
  have evenD : ¬2∣D := by
    simp only [mem_insert,mem_singleton] at row
    rcases row with rfl|rfl|rfl <;> decide
  have dn : D≠0 := by rintro rfl;exact evenD (dvd_zero _)
  have no2 : ¬2∣∏r∈S,r := by
    intro d
    obtain ⟨r,m,x⟩ := Nat.prime_two.prime.exists_mem_finset_dvd d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (src.ordinary r m).2).mp x
    have hi := (src.ordinary r m).1
    omega
  have noK : ¬2∣seed p := fun d=>no2 (d.trans (seed_dvd_support src))
  have den : (∏r∈S,r)≠0 := (prod_pos (fun r m=>(src.ordinary r m).2.pos)).ne'
  have num : (∏r∈S,(r+1))≠0 := (prod_pos (fun r _=>Nat.succ_pos r)).ne'
  have f := congrArg Nat.factorization src.balance
  rw [Nat.factorization_mul (a:=seed p*2^z) (mul_ne_zero kn (by positivity)) num,
    Nat.factorization_mul (a:=seed p) kn (by positivity),
    Nat.factorization_mul (a:=2^(8*p+1)*D) (mul_ne_zero (by positivity) dn) den,
    Nat.factorization_mul (a:=2^(8*p+1)) (by positivity) dn,
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun r _=>Nat.succ_ne_zero r)] at f
  have val := congrArg (fun F:ℕ→₀ℕ=>F 2) f
  simpa [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    Nat.factorization_eq_zero_of_not_dvd evenD,Nat.factorization_eq_zero_of_not_dvd no2,
    Nat.factorization_eq_zero_of_not_dvd noK] using val

private theorem separated {J : Finset ℕ} {L : ℕ} (low : ∀x∈J,L≤x ∧ Odd x) :
    J.card*(J.card+L)≤(∑x∈J,x)+J.card := by
  classical
  refine (Finset.strongInductionOn (p:=fun S : Finset ℕ => ∀n:ℕ,(∀x∈S,n≤x ∧ Odd x) →
    S.card*(S.card+n)≤(∑x∈S,x)+S.card) J ?_) L low
  intro S ih L low
  by_cases ne : S.Nonempty
  · let x := S.min' ne
    have m : x∈S := min'_mem _ _
    have bound := (low x m).1
    have next : ∀y∈S.erase x,L+2≤y ∧ Odd y := by
      intro y my
      obtain ⟨ny,ym⟩ := mem_erase.mp my
      have ylo : x≤y := min'_le S y ym
      have oy := (low y ym).2
      have ox := (low x m).2
      refine ⟨?_,oy⟩
      obtain ⟨u,hu⟩ := ox
      obtain ⟨v,hv⟩ := oy
      omega
    have estimate := ih (S.erase x) (erase_ssubset m) (L+2) next
    have card := card_erase_add_one m
    have sum := sum_erase_add S (fun t:ℕ=>t) m
    rw [←card,←sum]
    calc
      ((S.erase x).card+1)*((S.erase x).card+1+L) =
          (S.erase x).card*((S.erase x).card+(L+2))+(L+1) := by ring
      _ ≤ ((∑y∈S.erase x,y)+(S.erase x).card)+(x+1) :=
        Nat.add_le_add estimate (Nat.succ_le_succ bound)
      _ = _ := by ring
  · have empty := not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem actual_cost {p z D v S L} (src : Source p z D v S) :
    (actualExponents S L).card*((actualExponents S L).card+12) ≤ 8*p+1-z := by
  classical
  let J := actualExponents S L
  let M := fun h:ℕ=>2^h-1
  have one (h : ℕ) (m : h∈J) : 13≤h ∧ Odd h ∧ M h∈S := by
    obtain ⟨ex,inside⟩ := mem_filter.mp m
    obtain ⟨_,lo,hp,_⟩ := mem_filter.mp ex
    exact ⟨lo,hp.odd_of_ne_two (by omega),inside⟩
  have inject : Set.InjOn M J := by
    intro h _ t _ same
    have a := Nat.two_pow_pos h
    have b := Nat.two_pow_pos t
    change 2^h-1=2^t-1 at same
    exact Nat.pow_right_injective (by decide : 2≤2) (show 2^h=2^t by omega)
  have sub : J.image M⊆S := by
    intro r rm
    obtain ⟨h,hm,rfl⟩ := mem_image.mp rm
    exact (one h hm).2.2
  have eq : (∑h∈J,h)=(∑r∈J.image M,(r+1).factorization 2) := by
    rw [sum_image (fun h hm t tm z=>inject hm tm z)]
    apply sum_congr rfl
    intro h m
    have pow : M h+1=2^h := by dsimp only [M];have := Nat.two_pow_pos h;omega
    rw [pow,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  have price := separated (L:=13) (J:=J) (fun h m=>⟨(one h m).1,(one h m).2.1⟩)
  have lower : J.card*(J.card+12)≤∑h∈J,h := by nlinarith only [price]
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun r:ℕ=>(r+1).factorization 2) sub (fun _ _ _=>Nat.zero_le _)
  rw [eq] at lower
  have total := dyadic_budget src
  change J.card*(J.card+12)≤_
  omega

theorem seed_factor_budget {p z D v S} (src : Source p z D v S) :
    let n := (seed p).primeFactors.card - tokens D
    n*(n+12)≤8*p+1-z := by
  let L := 8*p
  have pi := src.large
  have positive : 0<L := by dsimp [L];omega
  have eq := seed_exact (src.prime.odd_of_ne_two (by omega))
  have nz := (seed_squarefree src).ne_zero
  have cap : ∀r∈(seed p).primeFactors,r≤2^L := by
    intro r mem
    have val := (Nat.mem_primeFactors.mp mem).2.1
    have left := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) val
    change r≤2^(8*p)
    omega
  have cnt := small_seed_count src positive
  rw [filter_eq_self.mpr cap] at cnt
  have d : (seed p).primeFactors.card-tokens D≤(actualExponents S L).card := by omega
  exact (Nat.mul_le_mul d (Nat.add_le_add_right d 12)).trans (actual_cost src)

end OMA.Q47SourceHeight

/- Disjoint actual paths from different Fermat-type seed divisors back to
charged vertices or Mersenne primes in the original S. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

private theorem terminal_unique {p z D v S x r s} (src : Source p z D v S)
    (xm : x∈S) (rm : r∈(seed p).primeFactors) (sm : s∈(seed p).primeFactors)
    (one : Reaches S x r) (two : Reaches S x s) : r=s := by
  induction one using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain same|⟨c,edge,_⟩ := two.cases_head
    · exact same
    · exact ((terminal src rm).2 c edge.1 edge.2).elim
  | @head x c edge _ ih =>
    obtain same|⟨d,next,rest⟩ := two.cases_head
    · subst x
      exact ((terminal src sm).2 c edge.1 edge.2).elim
    · have eq := unique src xm edge.1 next.1 edge.2 next.2
      subst d
      exact ih edge.1 rest

private theorem predecessor {p z D v S r} (src : Source p z D v S) (rm : r∈S) :
    ∃x∈S,Reaches S x r ∧ x≤r ∧ (x∈paid D S ∨ ∃h:ℕ,13≤h ∧ h.Prime ∧ x+1=2^h) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have ro := src.ordinary r rm
    by_cases costly : r∈paid D S
    · exact ⟨r,rm,.refl,le_rfl,.inl costly⟩
    obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*b at shape
    by_cases one:b=1
    · have f : r+1=2^h := by simpa only [one,mul_one] using shape
      have eight : 8≤h := by
        by_contra! below
        have upper := Nat.pow_le_pow_right (by decide : 0<2) (show h≤7 by omega)
        omega
      have mp : (2^h-1).Prime := by rw [←f,Nat.add_sub_cancel];exact ro.2
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) mp).2
      have all : ∀ i : Fin 13, 8 ≤ i.val → i.val.Prime → ¬(2^i.val-1).Prime := by decide +kernel
      have floor : 13≤h := by by_contra! below;exact all ⟨h,below⟩ eight hp mp
      exact ⟨r,rm,.refl,le_rfl,.inr ⟨h,floor,hp,f⟩⟩
    obtain ⟨c,cp,cd⟩ := Nat.exists_prime_and_dvd one
    have c2 : c≠2 := by rintro rfl;obtain ⟨i,iv⟩ := odd;omega
    have edge : c∣r+1 := cd.trans (shape ▸ dvd_mul_left b _)
    have dn : D≠0 := by have row:=src.row;simp only [mem_insert,mem_singleton] at row;omega
    have off : ¬c∣D := fun d=>costly (mem_filter.mpr ⟨rm,c,Nat.mem_primeFactors.mpr ⟨cp,d,dn⟩,edge⟩)
    have cm := supported src rm cp c2 off edge
    have size := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le cp c2 ro.2 (by omega) edge
    have lower := cp.two_le
    have smaller : c<r := by omega
    obtain ⟨x,m,way,le,alt⟩ := ih c smaller cm
    exact ⟨x,m,way.tail ⟨rm,edge⟩,le.trans smaller.le,alt⟩

theorem actual_paths {p z D v S} (src : Source p z D v S) :
    ∃f:ℕ→ℕ,Set.InjOn f (seed p).primeFactors ∧ ∀r∈(seed p).primeFactors,
      f r∈S ∧ Reaches S (f r) r ∧ f r≤r ∧
        (f r∈paid D S ∨ ∃h:ℕ,13≤h ∧ h.Prime ∧ f r+1=2^h) := by
  classical
  have chooseRoot (r : ℕ) (m : r∈(seed p).primeFactors) := predecessor src (terminal src m).1
  let f (r:ℕ) := if m:r∈(seed p).primeFactors then (chooseRoot r m).choose else 0
  have ok (r:ℕ) (m:r∈(seed p).primeFactors) :
      f r∈S ∧ Reaches S (f r) r ∧ f r≤r ∧ (f r∈paid D S ∨ ∃h:ℕ,13≤h ∧ h.Prime ∧ f r+1=2^h) := by
    simpa only [f,dif_pos m] using (chooseRoot r m).choose_spec
  refine ⟨f,?_,ok⟩
  intro r rm s sm same
  have way := (ok s sm).2.1
  rw [←same] at way
  exact terminal_unique src (ok r rm).1 rm sm (ok r rm).2.1 way

end OMA.Q47SourceHeight

/- The first physical vertex of H3 is small. The eight paid vertices
and the separated Mersenne roots bound the mass of the entire forest. -/
namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def B (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
def mass (S : Finset ℕ) : ℚ := ∏r∈S,(1+1/(r:ℚ))

/-- Distinct odd Mersenne exponents force quadrupling of successive root heights. -/
theorem fourth_tail : ∀n:ℕ,∀(S:Finset ℕ)(a:ℕ),S.card=n → 4≤a → (∀p∈S,a≤p) →
    (∀p∈S,∀q∈S,p<q → 4*p+3≤q) → (∏p∈S,B p)≤(3*(a:ℚ)+3)/(3*(a:ℚ)-5) := by
  intro n
  induction n with
  | zero =>
    intro S a sz low _ _
    have four : (4:ℚ)≤a := by exact_mod_cast low
    rw [card_eq_zero.mp sz,prod_empty,le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro S a sz low large gap
    have ne : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' ne
    have pm : p∈S := min'_mem _ _
    have leq : a≤p := large p pm
    have next := ih (S.erase p) (4*p+3) (by rw [card_erase_of_mem pm,sz];rfl) (by omega)
      (fun q m=>gap p pm q (mem_of_mem_erase m) (lt_of_le_of_ne (min'_le S q (mem_of_mem_erase m)) (ne_of_mem_erase m).symm))
      (fun x m y w=>gap x (mem_of_mem_erase m) y (mem_of_mem_erase w))
    have ar : (4:ℚ)≤a := by exact_mod_cast low
    have pq : (a:ℚ)≤p := by exact_mod_cast leq
    have bp : 0≤B p := div_nonneg (by linarith) (by linarith)
    rw [←mul_prod_erase S B pm]
    calc
      _ ≤ B p*((3*((4*p+3:ℕ):ℚ)+3)/(3*((4*p+3:ℕ):ℚ)-5)) := mul_le_mul_of_nonneg_left next bp
      _ ≤ (3*(p:ℚ)+3)/(3*(p:ℚ)-5) := by
        unfold B
        push_cast
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem pure_exp {r : ℕ} (high : 127<r) (rp : r.Prime) {h : ℕ} (eq : r+1=2^h) :
    13≤h ∧ Odd h := by
  have eight : 8≤h := by
    by_contra! less
    have u := Nat.pow_le_pow_right (by decide : 0<2) (show h≤7 by omega)
    omega
  have mp : (2^h-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact rp
  have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) mp).2
  have floor : 13≤h := by
    by_contra! bad
    have check : ∀ i : Fin 13, 8 ≤ i.val → i.val.Prime → ¬(2^i.val-1).Prime := by decide +kernel
    exact check ⟨h,bad⟩ eight hp mp
  exact ⟨floor,hp.odd_of_ne_two (by omega)⟩

private theorem forest_mass {p z D v S} (src : Source p z D v S) (large : ∀r∈S,2700≤r) :
    mass S≤((2701:ℚ)/2699)^8*((3*8191+3)/(3*8191-5)) := by
  classical
  let g (r : ℕ) := if m:∃c∈S,c∣r+1 then m.choose else 0
  let R := S.filter fun r=>g r∉S
  let X := R.filter fun r=>r∈paid D S
  let Y := R\X
  have nozero : 0∉S := fun m=>by have := (src.ordinary 0 m).1;omega
  have edge {r : ℕ} (gm : g r∈S) : g r∣r+1 := by
    by_cases witness : ∃c∈S,c∣r+1
    · simpa only [g,dif_pos witness] using witness.choose_spec.2
    · exact (nozero (by simpa only [g,dif_neg witness] using gm)).elim
  have cs (r : ℕ) (rm : r∈S) (cm : g r∈S) : 2*g r≤r+1 := by
    obtain ⟨hc,cp⟩ := src.ordinary _ cm
    obtain ⟨hr,rp⟩ := src.ordinary _ rm
    exact two_mul_le cp (by omega) rp (by omega) (edge cm)
  have cap : mass S≤∏r∈R,B r := by
    apply path_bound g B S.card S rfl (fun r m=>(src.ordinary r m).2.pos)
    · intro r m v
      have := cs r m v
      have := (src.ordinary _ v).1
      omega
    · intro x xm y ym vm same
      have ym' : g y∈S := same ▸ vm
      exact unique src vm xm ym (edge vm) (same ▸ edge ym')
    · intro r m
      exact one_add_le_B (src.ordinary r m).2.two_le
    · intro r m v
      exact B_step (src.ordinary _ v).2.two_le (cs r m v)
  have xsub : X⊆R := filter_subset ..
  have rs : R⊆S := filter_subset ..
  have ys : Y⊆R := sdiff_subset
  have pure (r : ℕ) (rm : r∈Y) : ∃h:ℕ,r+1=2^h := by
    have rr := ys rm
    have sm := rs rr
    obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*b at shape
    by_cases one:b=1
    · exact ⟨h,by simpa only [one,mul_one] using shape⟩
    obtain ⟨c,cp,cd⟩ := Nat.exists_prime_and_dvd one
    have c2 : c≠2 := by rintro rfl;obtain ⟨u,eq⟩ := odd;omega
    have dv : c∣r+1 := cd.trans (shape ▸ dvd_mul_left b _)
    have uncharged : ¬c∣D := by
      intro paidHere
      have dn : D≠0 := by have row := src.row;simp only [mem_insert,mem_singleton] at row;omega
      exact (mem_sdiff.mp rm).2 (mem_filter.mpr ⟨rr,mem_filter.mpr ⟨sm,c,Nat.mem_primeFactors.mpr ⟨cp,paidHere,dn⟩,dv⟩⟩)
    have cm := supported src sm cp c2 uncharged dv
    have yes : ∃c∈S,c∣r+1 := ⟨c,cm,dv⟩
    have gm : g r∈S := by simpa only [g,dif_pos yes] using yes.choose_spec.1
    exact ((mem_filter.mp rr).2 gm).elim
  have start (r : ℕ) (rm : r∈Y) : 8191≤r := by
    obtain ⟨h,eq⟩ := pure r rm
    have a := src.ordinary r (rs (ys rm))
    have floor := (pure_exp a.1 a.2 eq).1
    have low := Nat.pow_le_pow_right (by decide : 0<2) floor
    omega
  have gap (r : ℕ) (rm : r∈Y) (q : ℕ) (qm : q∈Y) (less : r<q) : 4*r+3≤q := by
    obtain ⟨i,fe⟩ := pure r rm
    obtain ⟨j,se⟩ := pure q qm
    have ip := src.ordinary r (rs (ys rm))
    have jp := src.ordinary q (rs (ys qm))
    have ij : i<j := by
      by_contra! ha
      have le := Nat.pow_le_pow_right (by decide : 0<2) ha
      omega
    obtain ⟨u,ue⟩ := (pure_exp ip.1 ip.2 fe).2
    obtain ⟨v,ve⟩ := (pure_exp jp.1 jp.2 se).2
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j by omega)
    rw [pow_add,show (2:ℕ)^2=4 by decide,←fe,←se] at le
    omega
  have pureCap := fourth_tail Y.card Y 8191 rfl (by decide) start gap
  have paidCap : (∏r∈X,B r) ≤ ((2701:ℚ)/2699)^8 := by
    have ub (r : ℕ) (m : r∈X) : B r≤(2701:ℚ)/2699 := by
      convert B_anti (by decide : 2≤2700) (large r (rs (xsub m))) using 1 <;> norm_num [B]
    have good (r : ℕ) (m : r∈X) : 0≤B r := by
      have floor := large r (rs (xsub m))
      have pos : (2700:ℚ)≤r := by exact_mod_cast floor
      exact div_nonneg (by linarith) (by linarith)
    have pp := Finset.prod_le_prod good ub
    rw [prod_const] at pp
    have num : X.card≤tokens D := (card_le_card (show X⊆paid D S from fun _ m=>(mem_filter.mp m).2)).trans (paid_count src)
    have tk : tokens D≤8 := by unfold tokens;split <;> decide
    exact pp.trans (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2701/2699) (num.trans tk))
  have nonneg : 0≤∏r∈X,B r := by
    apply prod_nonneg
    intro r m
    have hl := large r (rs (xsub m))
    have hr : (2700:ℚ)≤r := by exact_mod_cast hl
    exact div_nonneg (by linarith) (by linarith)
  have parts := mul_le_mul pureCap paidCap nonneg (by norm_num)
  rw [←prod_sdiff xsub] at cap
  change mass S≤(∏r∈Y,B r)*(∏r∈X,B r) at cap
  rw [mul_comm (((2701:ℚ)/2699)^8)]
  exact cap.trans parts

private theorem mass_lower {p S} (src : Source p 40 2152976517 4 S) : (10064:ℚ)/10000 < mass S := by
  have den : 0<∏r∈S,(r:ℚ) := prod_pos (fun r m=>by exact_mod_cast (src.ordinary r m).2.pos)
  have combine : mass S*(∏r∈S,(r:ℚ))=∏r∈S,((r:ℚ)+1) := by
    rw [mass,←prod_mul_distrib]
    apply prod_congr rfl
    intro r m
    have pos : (0:ℚ)<r := by exact_mod_cast (src.ordinary r m).2.pos
    field_simp
  have rat : (seed p:ℚ)*2^40*(∏r∈S,((r:ℚ)+1))=(2:ℚ)^(8*p+1)*2152976517*(∏r∈S,(r:ℚ)) := by
    have val := congrArg (fun n:ℕ=>(n:ℚ)) src.balance
    push_cast at val
    exact val
  have scaled : (seed p:ℚ)*2^40*mass S=(2:ℚ)^(8*p+1)*2152976517 := by
    apply mul_right_cancel₀ den.ne'
    rw [mul_assoc,combine]
    exact rat
  have pp := src.large
  have exactSeed : (257:ℚ)*(seed p:ℚ)=(2:ℚ)^(8*p)+1 := by exact_mod_cast seed_exact (src.prime.odd_of_ne_two (by omega))
  let T : ℚ := 2^(8*p)
  have eq : (T+1)*2^40*mass S=257*T*(2*2152976517) := by
    calc
      _ = 257*((seed p:ℚ)*2^40*mass S) := by dsimp only [T];rw [←exactSeed];ring
      _ = _ := by rw [scaled,pow_succ];dsimp only [T];ring
  have tl : 16384≤T := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 14≤8*p by omega)
  by_contra! short
  have up := mul_le_mul_of_nonneg_left short (show 0≤(T+1)*2^40 by positivity)
  rw [eq] at up
  nlinarith only [up,tl]

/-- Every odd prime factor of the first shift must come from the fixed scalar. -/
theorem first_smooth {p z D v S m} (src : Source p z D v S) (mm : m∈S) (first : ∀r∈S,m≤r) :
    ∃h b:ℕ,Odd b ∧ b∣D ∧ m+1=2^h*b := by
  obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero m)
  change m+1=2^h*b at shape
  have dvs : b∣m+1 := shape ▸ dvd_mul_left b _
  have all := (dvs.trans (dvd_prod_of_mem (fun r:ℕ=>r+1) mm)).mul_left (seed p*2^z)
  rw [src.balance,mul_comm (2^(8*p+1)*D)] at all
  have native : b.Coprime (∏r∈S,r) := by
    apply Nat.coprime_of_dvd
    intro c cp cb cd
    obtain ⟨s,sm,dv⟩ := cp.prime.exists_mem_finset_dvd cd
    have ce := (Nat.prime_dvd_prime_iff_eq cp (src.ordinary s sm).2).mp dv
    subst c
    have lower := first s sm
    have sh := (src.ordinary s sm).1
    have mh := (src.ordinary m mm).1
    have two := two_mul_le (src.ordinary s sm).2 (by omega) (src.ordinary m mm).2 (by omega) (cb.trans dvs)
    omega
  have s := native.dvd_of_dvd_mul_left all
  have binary := (Nat.coprime_two_right.mpr odd).pow_right (8*p+1)
  exact ⟨h,b,odd,binary.dvd_of_dvd_mul_left s,shape⟩

def candidates : Finset ℕ := {191,281,383,431,487,563,647,751,761,863,1097,1151,1523,1951,2591}

private def pass (n : ℕ) : Bool :=
  decide (n≤127) || !decide (n+1∣2^12*2152976517) || !decide n.Prime || decide (n∈candidates)

private def checkPage (base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkPage base n && pass (base+n)

private theorem page_at {base n i : ℕ} (ok : checkPage base n=true) (lower : base ≤ i)
    (upper : i < base+n) : pass i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases endpt : i=base+n
    · exact endpt ▸ pair.2
    · exact ih pair.1 (by omega)

set_option maxRecDepth 10000 in
private theorem tables : ∀t:Fin 27,checkPage (t.val*100) 100=true := by
  intro t
  fin_cases t <;> decide +kernel

private theorem small_table : ∀i:Fin 2700,127 < i.val → i.val.Prime →
    i.val+1∣2^12*2152976517 → i.val∈candidates := by
  intro i low pr dv
  have below : i.val<2700 := i.isLt
  have ok := tables ⟨i.val/100,by omega⟩
  have atI := page_at ok (i:=i.val) (by dsimp;omega) (by dsimp;omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at dv
  simpa [pass,show ¬i.val≤127 by omega,pr,dv] using atI

/-- The smallest actual prime in H3 belongs to this fifteen-element set. -/
theorem first_minimum {p S} (src : Source p 40 2152976517 4 S) :
    ∃m∈S,m∈candidates ∧ ∀r∈S,m≤r := by
  have some : ∃r∈S,r<2700 := by
    by_contra! high
    have cap := forest_mass src high
    have low := mass_lower src
    have clash : ((2701:ℚ)/2699)^8*((3*8191+3)/(3*8191-5)) < 10064/10000 := by norm_num
    linarith
  obtain ⟨r,rm,rl⟩ := some
  let m := S.min' ⟨r,rm⟩
  have mm : m∈S := min'_mem .. 
  have first (q : ℕ) (qm : q∈S) : m≤q := min'_le S q qm
  obtain ⟨h,b,odd,bd,shape⟩ := first_smooth src mm first
  have tiny := (first r rm).trans_lt rl
  have bp := odd.pos
  have ml := Nat.mul_le_mul_left (2^h) (show 1≤b from bp)
  have exponent : h≤12 := by
    by_contra! big
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤h by omega)
    omega
  have div : m+1∣2^12*2152976517 := by rw [shape];exact Nat.mul_dvd_mul (pow_dvd_pow 2 exponent) bd
  have valid := src.ordinary m mm
  exact ⟨m,mm,small_table ⟨m,tiny⟩ valid.1 valid.2 div,first⟩

end OMA.Q47SourceHeight

/- Prime-counting estimates for the size of actual terminal primes in all three Q47 rows. -/
namespace OMA.Q47SourceHeight
open Finset Filter Q47TerminalParity

private theorem count_le_pi (L : ℕ) : (exponents L).card≤L.primeCounting := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro h mem
  obtain ⟨m,_,hp,_⟩ := mem_filter.mp mem
  have top := mem_range.mp m
  exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩

theorem sparse_budget (d : ℕ) : ∀ᶠ L:ℕ in atTop,d*(8+(exponents L).card)≤L := by
  have casts : Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ch := casts.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  have log_hi := (Real.tendsto_log_atTop.comp casts).eventually_ge_atTop (2*(d:ℝ)*(Real.log 4+1)+1)
  filter_upwards [ch,log_hi,eventually_ge_atTop (16*d)] with L pp loglo floor
  have pp' : (L.primeCounting:ℝ)≤(Real.log 4+1)*L/Real.log L := by simpa only [Nat.floor_natCast] using pp
  change 2*(d:ℝ)*(Real.log 4+1)+1≤Real.log L at loglo
  have price : 0<(Real.log 4+1) := by have := Real.log_pos (by norm_num : (1:ℝ)<4);linarith
  have dd : (0:ℝ)≤d := by positivity
  have LL : (0:ℝ)≤L := by positivity
  have logpos : 0<Real.log L := by nlinarith [mul_nonneg dd price.le]
  have h := (le_div_iff₀ logpos).mp pp'
  have scaled := mul_le_mul_of_nonneg_left h (show 0≤2*(d:ℝ) by positivity)
  have cutoff := mul_le_mul_of_nonneg_right (show 2*(d:ℝ)*(Real.log 4+1)≤Real.log L by linarith) LL
  have upper : 2*(d:ℝ)*L.primeCounting≤L := by
    apply (mul_le_mul_iff_left₀ logpos).mp
    nlinarith only [scaled,cutoff]
  have natUpper : 2*d*L.primeCounting≤L := by exact_mod_cast upper
  have cardUpper := Nat.mul_le_mul_left (2*d) (count_le_pi L)
  have twice : 2*(d*(8+(exponents L).card))=16*d+2*d*(exponents L).card := by ring
  omega

/-- If every prime factor of the seed has at most L binary digits, the
uniform logarithmic restriction follows from the actual root count. -/
theorem logarithmic_index {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ L:ℕ in atTop,∀(p z D v : ℕ)(S : Finset ℕ), Source p z D v S →
      (∀r∈(seed p).primeFactors,r≤2^L) →
      (8*(p:ℝ)-8)*Real.log L ≤ 8*(L:ℝ)*Real.log L+(Real.log 4+ε)*(L:ℝ)^2 := by
  have casts : Tendsto (fun x:ℕ=>(x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ch := casts.eventually (Chebyshev.eventually_primeCounting_le pos)
  filter_upwards [ch,eventually_ge_atTop 2] with L cheb big
  intro p z D v S src cap
  have lg : 0<Real.log L := Real.log_pos (by exact_mod_cast (show 1<L by omega))
  have pp : (L.primeCounting:ℝ)≤(Real.log 4+ε)*L/Real.log L := by simpa only [Nat.floor_natCast] using cheb
  have scaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ lg).mp pp) (show (0:ℝ)≤L by positivity)
  have t : tokens D≤8 := by unfold tokens;split <;> decide
  have e : (actualExponents S L).card≤L.primeCounting :=
    (card_le_card (filter_subset ..)).trans (count_le_pi L)
  have idx := (index_bound src (by omega : 0<L) cap).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left L (Nat.add_le_add t e)) 8)
  have frac : 8*(p:ℝ)≤8+(L:ℝ)*(8+L.primeCounting) := by exact_mod_cast idx
  have scaled' := mul_le_mul_of_nonneg_right frac lg.le
  nlinarith only [scaled,scaled']

/-- Uniformly over all three registered denominator rows, the binary size of
an actual terminal seed prime eventually exceeds C times the square root of p
for each fixed C. -/
theorem beyond_each_constant (C : ℕ) (positive : 0<C) :
    ∃P:ℕ,∀(p z D v : ℕ)(S : Finset ℕ),P≤p → Source p z D v S →
      ∃r∈S,r.Prime ∧ r∣seed p ∧ 32*p∣r-1 ∧ 2^(C*p.sqrt)<r ∧ ∀s∈S,¬r∣s+1 := by
  obtain ⟨B,threshold⟩ := eventually_atTop.mp (sparse_budget (C*C))
  refine ⟨(max B 10)*(max B 10),?_⟩
  intro p z D v S floor src
  let T := p.sqrt
  have bound : max B 10≤T := Nat.le_sqrt.mpr floor
  have bt := (le_max_left B 10).trans bound
  have tt := (le_max_right B 10).trans bound
  have lift : T≤C*T := by simpa only [one_mul] using Nat.mul_le_mul_right T (show 1≤C from positive)
  have supply := threshold (C*T) (bt.trans lift)
  have spare : C*(8+(exponents (C*T)).card)≤T := by
    apply Nat.le_of_mul_le_mul_left _ positive
    simpa only [mul_assoc] using supply
  have square : T*T≤p := Nat.sqrt_le p
  have t : tokens D≤8 := by unfold tokens;split <;> decide
  have enough : C*T*(tokens D+(exponents (C*T)).card)≤p := by
    calc
      _ ≤ (C*T)*(8+(exponents (C*T)).card) := Nat.mul_le_mul_left _ (Nat.add_le_add_right t _)
      _ = T*(C*(8+(exponents (C*T)).card)) := by ring
      _ ≤ T*T := Nat.mul_le_mul_left T spare
      _ ≤ p := square
  have large := src.large
  obtain ⟨r,rm,rp,rd,big,term⟩ := large_of_budget src (show 0<C*T by omega)
    (show 8+C*T*(tokens D+(exponents (C*T)).card)<8*p by omega)
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (tt.trans lift)
  exact ⟨r,rm,rp,rd,(src.order r rp rd).resolve_left (by omega),big,term⟩

end OMA.Q47SourceHeight

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

/-- The large terminal, binary budget and exact first-minimum alternatives
hold directly for the hypotheses of the registered 61,73,127 case. -/
theorem original_h3 {p : ℕ} {S : Finset ℕ}
    (prime : p.Prime) (large : 53≤p)
    (order : ∀t : ℕ, t.Prime → t∣(2^(8*p)+1)/257 → t=257 ∨ 32*p∣t-1)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (balance : ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1)) =
      2^(8*p+1)*2152976517*(∏r∈S,r))
    (_shift : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (budget : (∑r∈S,(r+1).factorization 3)=4)
    (_supplier : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) :
    let K := (2^(8*p)+1)/257
    let n := K.primeFactors.card-8
    (∃r∈S,r.Prime ∧ r∣K ∧ 32*p∣r-1 ∧ 2^(max 34 (4*p.sqrt-3))<r ∧ ∀s∈S,¬r∣s+1) ∧
      n*(n+12)≤8*p-39 ∧
      (∃m∈S,m∈({191,281,383,431,487,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset ℕ)
        ∧ ∀r∈S,m≤r) := by
  let src : Source p 40 2152976517 4 S :=
    ⟨prime,large,(by decide),order,fun r m=>⟨(pr r m).1,(pr r m).2.1⟩,balance,budget⟩
  refine ⟨seed_magnitude src,?_,first_minimum src⟩
  have limit := seed_factor_budget src
  have cost : tokens 2152976517=8 := by decide
  simpa only [cost,show 8*p+1-40=8*p-39 by omega,seed] using limit

end OMA.Q47SourceHeight

#print axioms OMA.Q47SourceHeight.logarithmic_index
#print axioms OMA.Q47SourceHeight.beyond_each_constant
#print axioms OMA.Q47SourceHeight.first_minimum
#print axioms OMA.Q47SourceHeight.actual_paths
#print axioms OMA.Q47SourceHeight.seed_factor_budget
#print axioms OMA.Q47SourceHeight.original_h3
