import SeventeenRepeatedIndexConstraints

/-! The two exponent sources in the repeated-17 branch of Erdős 1052.
Counts of shared prime factors retain multiplicities. At the fixed support {17,29},
the odd parts of all three nonlinear sources form a squarefree divisor of n.
The imported research module is the version at commit 0476dd46801c18848adfa2a43020ccf5adb42b8a. -/

/- Simultaneous prime-index bounds for an arbitrary source with odd exponent. -/

namespace OMA.Fresh0510.Layers

/-- Removing the largest prime of the exponent preserves each smaller binary prime divisor. -/
theorem strip_source_prime {B p L m : ℕ} (pp : p.Prime) (lp : L.Prime) (lo : Odd L) (leq : p≤L)
    (source : p∣B^(L*m)+1) : p∣B^m+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have pmin := pp.two_le
  have cop : Nat.Coprime L (p-1) :=
    lp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [←ZMod.natCast_eq_zero_iff] at source ⊢
  push_cast at source ⊢
  rw [Nat.mul_comm L m,pow_mul] at source
  let z := -((B:ZMod p)^m)
  have zl : z^L=1 := by
    unfold z
    rw [lo.neg_pow]
    linear_combination -source
  have nz : z≠0 := by
    intro zh
    rw [zh,zero_pow lp.ne_zero] at zl
    exact zero_ne_one zl
  have zp := ZMod.pow_card_sub_one_eq_one nz
  have id : z=1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one zl) (orderOf_dvd_of_pow_eq_one zp))
  unfold z at id
  linear_combination -id


theorem list_color_count {B : ℕ} (b3 : B%3=1) (P : List ℕ) (desc : P.Pairwise (·≥·))
    (good : ∀p∈P,p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣B^P.prod+1) :
    (colors (B+1)).card+P.length ≤ (colors (B^P.prod+1)).card := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨pp,p2,p3,ps⟩ := good p List.mem_cons_self
    have odd := pp.odd_of_ne_two p2
    obtain ⟨largest,tail⟩ := List.pairwise_cons.mp desc
    have remaining : ∀v∈P,v.Prime ∧ v≠2 ∧ v%3=2 ∧ v∣B^P.prod+1 := by
      intro v hv
      obtain ⟨vp,v2,v3,vs⟩ := good v (List.mem_cons_of_mem p hv)
      exact ⟨vp,v2,v3,strip_source_prime vp pp odd (largest v hv) vs⟩
    have previous := ih tail remaining
    have already := strip_source_prime pp pp odd (le_refl p) ps
    have bp : B^P.prod%3=1 := by rw [Nat.pow_mod,b3,one_pow]; decide
    have plus := layer_count pp odd p3 bp already 1
    rw [pow_one,←pow_mul,Nat.mul_comm P.prod p] at plus
    simp only [List.length_cons,List.prod_cons]
    omega

/-- All odd common prime factors congruent to two modulo three, with their multiplicities in M. -/
def shared (B M : ℕ) : List ℕ :=
  M.primeFactorsList.filter fun p => decide (p≠2 ∧ p%3=2 ∧ p∣B^M+1)

theorem shared_color_count {B M : ℕ} (B3 : B%3=1) (mo : Odd M) :
    (colors (B+1)).card+(shared B M).length ≤ (colors (B^M+1)).card := by
  let F := shared B M
  have asc : F.Pairwise (·≤·) := (Nat.primeFactorsList_sorted M).pairwise.filter _
  have desc : F.reverse.Pairwise (·≥·) := List.pairwise_reverse.mpr asc
  have prod : F.reverse.prod∣M := by
    rw [List.prod_reverse,←Nat.prod_primeFactorsList mo.pos.ne']
    apply List.Sublist.prod_dvd_prod
    exact List.filter_sublist
  obtain ⟨m,hm⟩ := prod
  have odd : Odd m := (Nat.odd_mul.mp (hm ▸ mo)).2
  have top : (B^m)^F.reverse.prod = B^M := by rw [←pow_mul,Nat.mul_comm m F.reverse.prod,←hm]
  have good : ∀p∈F.reverse,p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣(B^m)^F.reverse.prod+1 := by
    intro p hp
    have inside := List.mem_filter.mp (List.mem_reverse.mp hp : p∈F)
    rw [top]
    exact ⟨Nat.prime_of_mem_primeFactorsList inside.1,of_decide_eq_true inside.2⟩
  have base3 : B^m%3=1 := by rw [Nat.pow_mod,B3,one_pow]; decide
  have grow := list_color_count base3 F.reverse desc good
  rw [top,List.length_reverse] at grow
  have lift : B+1∣B^m+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow B 1
  have base : colors (B+1)⊆colors (B^m+1) := by
    intro p hp
    obtain ⟨pm,pr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors pm,
      (Nat.dvd_of_mem_primeFactors pm).trans lift,Nat.succ_ne_zero _⟩,pr⟩
  exact (Nat.add_le_add_right (Finset.card_le_card base) _).trans grow

/-- The first layer and the complete multiset of shared prime indices must all fit. -/
theorem shared_budget {B M q : ℕ} {S : Finset ℕ} (B3 : B%3=1) (mo : Odd M)
    (cover : ∀p,p.Prime → p≠2 → p%3=2 → p∣B^M+1 → p=q ∨ p∈S) :
    (colors (B+1)).card+(shared B M).length ≤ (insert q S).card := by
  apply (shared_color_count B3 mo).trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨pm,p2,p3⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_insert.mpr (cover p (Nat.prime_of_mem_primeFactors pm) p2 p3 (Nat.dvd_of_mem_primeFactors pm))


end OMA.Fresh0510.Layers

/- Prime powers shared by the binary source and its exponent are bounded by the size of the support. -/

namespace OMA.Fresh0510.Layers

theorem residual_phase {a d m : ℕ} (ha : a%8=4) (od : Odd d) (hm : a=d*m) : m%8=4 := by
  have dc : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr od).pow_left 2
  have d4 : 4∣m := dc.dvd_of_dvd_mul_left (hm ▸ (by omega : 4∣a))
  have n8 : ¬8∣m := fun h => (by omega : ¬8∣a) (hm ▸ dvd_mul_of_dvd_right h d)
  omega

theorem even_binary {m : ℕ} (hm : m%8=4) : 2^m%3=1 := by
  obtain ⟨k,ke⟩ : 2∣m := by omega
  rw [ke,pow_mul,Nat.pow_mod,show 2^2%3=1 by decide,one_pow]
  decide

private theorem lower_at_prime {p k m : ℕ} (cp : p.Prime) (hd : p∣2^(p^k*m)+1) :
    p∣2^m+1 := by
  let : Fact p.Prime := ⟨cp⟩
  rw [←ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rwa [Nat.mul_comm (p^k) m,pow_mul,ZMod.pow_card_pow] at hd

/-- This applies to every odd prime congruent to two modulo three dividing 2^a+1,
not just 17. Any such prime other than 17 leaves one fewer slot available. -/
theorem binary_common_power {a p k q : ℕ} {S : Finset ℕ} (ha : a%8=4)
    (cover : ∀ c, c.Prime → c%3=2 → c∣2^a+1 → c=q ∨ c∈S)
    (cp : p.Prime) (p2 : p≠2) (p3 : p%3=2) (source : p∣2^a+1) (index : p^k∣a) :
    (if p=17 then k else k+1)≤S.card := by
  obtain ⟨m,hm⟩ := index
  have co : Odd p := cp.odd_of_ne_two p2
  have mo := residual_phase ha co.pow hm
  have base : p∣2^m+1 := lower_at_prime cp (hm ▸ source)
  have total : (colors (2^m+1)).card+k≤(insert q S).card := by
    apply support_count cp co p3 (even_binary mo) base (mo:=co.pow) (M:=p^k) _ (dvd_refl (p^k))
    intro c cc _ cm cd
    apply cover c cc cm
    rwa [hm,Nat.mul_comm (p^k) m,pow_mul]
  have hp : p∈colors (2^m+1) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨cp,base,Nat.succ_ne_zero _⟩,p2,p3⟩
  have base17 : 17∣2^m+1 := (show 17∣2^(4*1)+1 by decide).trans
    (OMA.Fresh0510.Binary.bin_lift mo (one_dvd m) (by decide))
  have h17 : 17∈colors (2^m+1) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide,base17,Nat.succ_ne_zero _⟩,by decide,by decide⟩
  have ub := Finset.card_insert_le q S
  by_cases same : p=17
  · rw [if_pos same]
    have := Finset.card_pos.mpr ⟨p,hp⟩
    omega
  · rw [if_neg same]
    have inc : ({p,17}:Finset ℕ)⊆colors (2^m+1) := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr h17)
    have sz := Finset.card_le_card inc
    simp only [Finset.card_insert_of_notMem (by simpa using same : p∉({17}:Finset ℕ)),Finset.card_singleton] at sz
    omega


end OMA.Fresh0510.Layers

/- A single bound on all the shared prime exponents, counted with multiplicity. -/

namespace OMA.Fresh0510.Layers

/-- Each prime in L costs one distinct place among the odd binary divisors 2 modulo 3,
including each separate occurrence of a repeated prime in L. -/
theorem budget_list {a q : ℕ} {S : Finset ℕ} (L : List ℕ) (desc : L.Pairwise (·≥·))
    (phase : a%8=4) (cover : ∀p, p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S)
    (good : ∀p∈L, p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣2^a+1) (product : L.prod∣a) : L.length≤S.card := by
  obtain ⟨m,decomp⟩ := product
  have odd_product (xs : List ℕ) (h : ∀ y∈xs, Odd y) : Odd xs.prod := by
    induction xs with
    | nil => exact odd_one
    | cons y ys ih => exact (h y List.mem_cons_self).mul (ih (fun t ht => h t (List.mem_cons_of_mem y ht)))
  have mo : Odd L.prod := odd_product L (fun p mem => (good p mem).1.odd_of_ne_two (good p mem).2.1)
  have phase' := residual_phase phase mo decomp
  have d17 : 17∣2^m+1 := (show 17∣2^(4*1)+1 by decide).trans
    (OMA.Fresh0510.Binary.bin_lift phase' (one_dvd m) (by decide))
  have mem17 : 17∈colors (2^m+1) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide,d17,Nat.succ_ne_zero _⟩,by decide,by decide⟩
  have lower := Finset.card_pos.mpr ⟨17,mem17⟩
  have top : (2^m)^L.prod=2^a := by rw [←pow_mul,Nat.mul_comm m L.prod,←decomp]
  have lowerGood : ∀p∈L, p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣(2^m)^L.prod+1 := by
    simpa only [top] using good
  have bounds := list_color_count (even_binary phase') L desc lowerGood
  rw [top] at bounds
  have sub : colors (2^a+1) ⊆ insert q S := by
    intro p h
    obtain ⟨pm,_,p3⟩ := Finset.mem_filter.mp h
    exact Finset.mem_insert.mpr (cover p (Nat.prime_of_mem_primeFactors pm) p3 (Nat.dvd_of_mem_primeFactors pm))
  have upper := (Finset.card_le_card sub).trans (Finset.card_insert_le q S)
  omega

/-- The subsequence of the prime factorization of the exponent made up of the odd
common binary divisors congruent to 2 modulo 3, retaining every multiplicity. -/
def commonFactors (a : ℕ) : List ℕ :=
  a.primeFactorsList.filter fun p => decide (p≠2 ∧ p%3=2 ∧ p∣2^a+1)

theorem common_total {a q : ℕ} {S : Finset ℕ} (phase : a%8=4)
    (cover : ∀p, p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) :
    (commonFactors a).length≤S.card := by
  let F := commonFactors a
  have asc : F.Pairwise (·≤·) := (Nat.primeFactorsList_sorted a).pairwise.filter _
  have desc : F.reverse.Pairwise (·≥·) := List.pairwise_reverse.mpr asc
  have good : ∀p∈F.reverse,p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣2^a+1 := by
    intro p hp
    have inside := List.mem_filter.mp (List.mem_reverse.mp hp : p∈F)
    exact ⟨Nat.prime_of_mem_primeFactorsList inside.1,of_decide_eq_true inside.2⟩
  have prod : F.reverse.prod∣a := by
    rw [List.prod_reverse,←Nat.prod_primeFactorsList (by omega : a≠0)]
    apply List.Sublist.prod_dvd_prod
    exact List.filter_sublist
  simpa only [List.length_reverse] using budget_list F.reverse desc phase cover good prod


end OMA.Fresh0510.Layers

/- Joint rather than separate valuations in the odd part of the exponent of 17. -/

namespace OMA.Fresh0510.Layers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

theorem seventeen_shared_budget {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h17 : 17∈S) (even : Even (n.factorization 17))
    (unique : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q) :
    let s := padicValNat 2 (n.factorization 17)
    (colors (17^(2^s)+1)).card + (shared (17^(2^s)) (n.factorization 17/2^s)).length ≤ S.card := by
  let e := n.factorization 17
  let s := padicValNat 2 e
  let M := e/2^s
  have pr17 : Nat.Prime 17 := by decide
  have he : 2≤e := (pr17.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mp h17).2.2
  have ene : e≠0 := by omega
  have eq : 2^s*M=e := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have nd : ¬2∣M := by
    simpa only [M,s,←Nat.factorization_def e Nat.prime_two] using Nat.not_dvd_ordCompl Nat.prime_two ene
  have om : Odd M := Nat.odd_iff.mpr (by omega)
  have s1 : 1 ≤ s := (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1) ene).mp
    (by simpa using even_iff_two_dvd.mp even)
  have b3 : 17^(2^s)%3=1 := by
    obtain ⟨i,hi⟩ : ∃i, s=i+1 := ⟨s-1,by omega⟩
    rw [hi,Nat.pow_succ',pow_mul, Nat.pow_mod,show 17^2%3=1 by decide,one_pow]
    decide
  have mem17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr17,(dvd_pow_self 17 (by decide : (2:ℕ)≠0)).trans ((hs 17).mp h17).2.2,hn.2.ne'⟩
  have cover : ∀p, p.Prime → p≠2 → p%3=2 → p∣(17^(2^s))^M+1 → p=q ∨ p∈S.erase 17 := by
    intro p pp p2 p3 pd
    rw [←pow_mul,eq,add_comm _ 1] at pd
    by_cases pq : p=q
    · exact Or.inl pq
    · have dif : p≠17 := by
        intro eqp
        subst p
        have ds := dvd_pow_self 17 ene
        have imp : 17∣1 := (Nat.dvd_add_right ds).mp (by simpa only [Nat.add_comm 1] using pd)
        omega
      exact Or.inr (Finset.mem_erase.mpr ⟨dif,mem_S_of hn hs unique pp p2 p3 pq
        ((cop2 pp p2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn mem17 pd))⟩)
  have total := shared_budget b3 om cover
  have upper := Finset.card_insert_le q (S.erase 17)
  have size := Finset.card_erase_add_one h17
  apply total.trans
  omega



end OMA.Fresh0510.Layers

/- Exact common divisors of each nonlinear prime-power exponent with its source. -/

namespace OMA.Fresh0510.Binary

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2 (sq_dvd_one_add_pow_mul)

private theorem common_repeated {n B p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀x,x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n) (bm : B∈n.primeFactors)
    (pp : p.Prime) (p2 : p≠2) (index : p∣n.factorization B) (src : p∣B^(n.factorization B)+1) : p∈S := by
  obtain ⟨k,hk⟩ := index
  have lower := OMA.Fresh0510.Layers.strip_source_prime pp pp (pp.odd_of_ne_two p2) (le_refl p) (hk ▸ src)
  have square := sq_dvd_one_add_pow_mul pp p2 (by simpa only [add_comm 1] using lower : p∣1+B^k)
  rw [←hk] at square
  exact (hs p).mpr ⟨pp,p2,((cop2 pp p2).pow_left 2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn bm square)⟩

private theorem two_gcd {m N : ℕ} (m2 : 2∣m) (N4 : N%4=2)
    (oddless : ∀p,p.Prime → p≠2 → p∣m → p∣N → False) : m.gcd N=2 := by
  obtain ⟨u,eu⟩ := m2
  obtain ⟨v,ev⟩ : 2∣N := by omega
  have cop : u.Coprime v := Nat.coprime_of_dvd fun p pp pu pv => by
    by_cases p2 : p=2
    · subst p
      omega
    · exact oddless p pp p2 (eu ▸ dvd_mul_of_dvd_right pu 2) (ev ▸ dvd_mul_of_dvd_right pv 2)
  rw [eu,ev,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]

theorem no29 {a : ℕ} (ha : a%8=4) : ¬29∣2^a+1 := by
  intro hd
  rw [←ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  have neg : (2:ZMod 29)^a=-1 := by linear_combination hd
  have eq := congrArg (·^7) neg
  have exp : a*7=28*(a/4) := by omega
  rw [←pow_mul,exp,pow_mul,show (2:ZMod 29)^28=1 by decide +kernel,one_pow] at eq
  exact (by decide : (1:ZMod 29)≠(-1)^7) eq

theorem no17 {e : ℕ} (d16 : 16∣e) : ¬17∣29^e+1 := by
  obtain ⟨u,rfl⟩ := d16
  intro hd
  rw [←ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  rw [pow_mul,show (29:ZMod 17)^16=1 by decide +kernel,one_pow] at hd
  exact (by decide : (1:ZMod 17)+1≠0) hd

theorem no_self {B e : ℕ} (bp : B.Prime) (ep : e≠0) : ¬B∣B^e+1 :=
  fun hd => bp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self B ep)).mp hd)

theorem mod4 {B : ℕ} (b4 : B%4=1) (e : ℕ) : (B^e+1)%4=2 := by
  rw [Nat.add_mod,Nat.pow_mod,b4,one_pow]
  decide

/-- The three nonlinear sources in the fixed phase share precisely their unavoidable
power of two with their exponents. Only 16 dividing the exponent of 29 is required. -/
theorem fixed_three_gcd {n a q : ℕ} (X : TwoData n a q 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (d16 : 16∣n.factorization 29) :
    a.gcd (2^a+1)=1 ∧ (n.factorization 17).gcd (17^(n.factorization 17)+1)=2 ∧
      (n.factorization 29).gcd (29^(n.factorization 29)+1)=2 := by
  have mem {B : ℕ} (bm : B∈({17,29}:Finset ℕ)) :
      B∈n.primeFactors ∧ 2≤n.factorization B := by
    obtain ⟨bp,_,bs⟩ := (X.repeated B).mp bm
    exact ⟨Nat.mem_primeFactors.mpr ⟨bp,(dvd_pow_self B (by decide : (2:ℕ)≠0)).trans bs,X.perfect.2.ne'⟩,
      (bp.pow_dvd_iff_le_factorization X.perfect.2.ne').mp bs⟩
  have m17 := mem (by decide : 17∈({17,29}:Finset ℕ))
  have m29 := mem (by decide : 29∈({17,29}:Finset ℕ))
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩
  have ea : n.factorization 2=a := (fact2_eq n).trans X.exp2.symm
  have a17 := index17 X
  have a29 := no29 X.residue
  have b29 := (OMA.Fresh0510.Layers.fixed29_coprime_exponent X.perfect X.repeated X.unique phase).2
  have ed29 := no17 d16
  constructor
  · apply Nat.coprime_of_dvd
    intro p pp pa pd
    by_cases p2 : p=2
    · subst p
      have ha := X.residue
      have d := dvd_pow_self 2 (by omega : a≠0)
      have never := (Nat.dvd_add_right d).mp pd
      omega
    · have choice := common_repeated X.perfect X.repeated m2 pp p2 (ea ▸ pa) (ea ▸ pd)
      simp only [Finset.mem_insert,Finset.mem_singleton] at choice
      rcases choice with rfl|rfl
      · exact a17 pa
      · exact a29 pd
  constructor
  · have nz : n.factorization 17≠0 := by omega
    have even : 2∣n.factorization 17 := by
      have d : (2:ℕ)^1∣n.factorization 17 :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) nz).mpr phase.ge
      simpa using d
    apply two_gcd even (mod4 (by decide) _)
    intro p pp p2 pi pd
    have choice := common_repeated X.perfect X.repeated m17.1 pp p2 pi pd
    simp only [Finset.mem_insert,Finset.mem_singleton] at choice
    rcases choice with rfl|rfl
    · exact no_self (by decide) nz pd
    · exact b29 pi
  · have nz : n.factorization 29≠0 := by omega
    apply two_gcd ((by decide : 2∣16).trans d16) (mod4 (by decide) _)
    intro p pp p2 pi pd
    have choice := common_repeated X.perfect X.repeated m29.1 pp p2 pi pd
    simp only [Finset.mem_insert,Finset.mem_singleton] at choice
    rcases choice with rfl|rfl
    · exact ed29 pd
    · exact no_self (by decide) nz pd


end OMA.Fresh0510.Binary

/- The whole odd part of the three nonlinear sources is a squarefree divisor of n. -/

namespace OMA.Fresh0510.Binary

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2)

private theorem once {p B t : ℕ} (cp : p.Prime) (co : Odd p) (ot : Odd t)
    (base : p∣B+1) (b0 : ¬p∣B) (v1 : padicValNat p (B+1)=1) (nidx : ¬p∣t) :
    ¬p^2∣B^t+1 := by
  let : Fact p.Prime := ⟨cp⟩
  have lte := padicValNat.pow_add_pow co (y:=1) base b0 ot
  rw [one_pow,v1,padicValNat.eq_zero_of_not_dvd nidx,add_zero] at lte
  exact fun dv => (by omega : ¬2≤padicValNat p (B^t+1))
    ((Nat.pow_dvd_iff_le_padicValNat cp.ne_one (Nat.succ_ne_zero _)).mp dv)

def odd_sources (n a : ℕ) : ℕ :=
  (2^a+1)*(((17^(n.factorization 17)+1)/2)*((29^(n.factorization 29)+1)/2))

theorem fixed_sources {n a q : ℕ} (X : TwoData n a q 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (d16 : 16∣n.factorization 29) :
    Squarefree (odd_sources n a) ∧ odd_sources n a∣n := by
  let b := n.factorization 17
  change padicValNat 2 b=1 at phase
  let e := n.factorization 29
  let A := 2^a+1
  let B := (17^b+1)/2
  let C := (29^e+1)/2
  have mem {t : ℕ} (tm : t∈({17,29}:Finset ℕ)) :
      t∈n.primeFactors ∧ 2≤n.factorization t := by
    obtain ⟨tp,_,sq⟩ := (X.repeated t).mp tm
    exact ⟨Nat.mem_primeFactors.mpr ⟨tp,(dvd_pow_self t (by decide : (2:ℕ)≠0)).trans sq,X.perfect.2.ne'⟩,
      (tp.pow_dvd_iff_le_factorization X.perfect.2.ne').mp sq⟩
  have m17 := mem (by decide : 17∈({17,29}:Finset ℕ))
  have m29 := mem (by decide : 29∈({17,29}:Finset ℕ))
  have bpos : b≠0 := by have h := m17.2; omega
  have epos : e≠0 := by have h := m29.2; omega
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩
  have ea : n.factorization 2=a := (fact2_eq n).trans X.exp2.symm
  have modb : (17^b+1)%4=2 := mod4 (by decide) _
  have mode : (29^e+1)%4=2 := mod4 (by decide) _
  have db : B∣17^b+1 := ⟨2,by dsimp [B]; omega⟩
  have de : C∣29^e+1 := ⟨2,by dsimp [C]; omega⟩
  have oa : Odd A := by
    have phase2 := X.residue
    have d := dvd_pow_self 2 (by omega : a≠0)
    exact Nat.odd_iff.mpr (by unfold A; omega)
  have ob : Odd B := Nat.odd_iff.mpr (by unfold B; omega)
  have oc : Odd C := Nat.odd_iff.mpr (by unfold C; omega)
  have whole : A*(B*C)∣n := by
    have sub : ({2,17,29}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset m2 (Finset.insert_subset m17.1 (Finset.singleton_subset_iff.mpr m29.1))
    have raw : (∏ p∈({2,17,29}:Finset ℕ), (1+p^n.factorization p))∣2*n := by
      rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul X.perfect]
      exact Finset.prod_dvd_prod_of_subset _ _ _ sub
    rw [Finset.prod_insert (by decide : 2∉({17,29}:Finset ℕ)), Finset.prod_pair (by decide : (17:ℕ)≠29),ea] at raw
    have full : A*((17^b+1)*(29^e+1))∣2*n := by simpa only [A,b,e,Nat.add_comm 1] using raw
    have two : A*(B*C)∣2*n := (mul_dvd_mul (dvd_refl A) (mul_dvd_mul db de)).trans full
    exact ((Nat.coprime_two_left.mpr (oa.mul (ob.mul oc))).symm).dvd_of_dvd_mul_left two
  change Squarefree (A*(B*C)) ∧ A*(B*C)∣n
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,whole⟩
  intro p pp dd
  have p2 : p≠2 := by
    rintro rfl
    have d := (dvd_mul_right 2 2).trans dd
    have odd := Nat.odd_iff.mp (oa.mul (ob.mul oc))
    omega
  have sq : p^2∣A*(B*C) := by simpa only [pow_two] using dd
  have sm := (X.repeated p).mpr ⟨pp,p2,sq.trans whole⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at sm
  rcases sm with rfl|rfl
  · have nB : ¬17∣B := fun d => no_self (by decide) bpos (d.trans db)
    have nC : ¬17∣C := fun d => no17 d16 (d.trans de)
    have P : Nat.Prime 17 := by decide
    have cop := ((P.coprime_iff_not_dvd.mpr nB).mul_right (P.coprime_iff_not_dvd.mpr nC)).pow_left 2
    have simple := cop.dvd_of_dvd_mul_right sq
    have phase2 := X.residue
    have ot : Odd (a/4) := Nat.odd_iff.mpr (by omega)
    have rex : a=4*(a/4) := by omega
    have clear : ¬17∣a/4 := fun d => index17 X (rex ▸ dvd_mul_of_dvd_right d 4)
    have fail := once P (by decide) ot (B:=16) (by decide) (by decide) (by decide +kernel) clear
    apply fail
    change 17^2∣2^a+1 at simple
    rwa [rex,pow_mul] at simple
  · have nA : ¬29∣A := no29 X.residue
    have nC : ¬29∣C := fun d => no_self (by decide) epos (d.trans de)
    have P : Nat.Prime 29 := by decide
    have cop := ((P.coprime_iff_not_dvd.mpr nA).mul_right (P.coprime_iff_not_dvd.mpr nC)).pow_left 2
    have full : 29^2∣B*(A*C) := by simpa only [Nat.mul_left_comm] using sq
    have simple := (cop.dvd_of_dvd_mul_right full).trans db
    have b4 : b%4=2 := by
      have two : (2:ℕ)^1∣b := (Nat.pow_dvd_iff_le_padicValNat (by decide) bpos).mpr phase.ge
      have nofour : ¬(2:ℕ)^2∣b := fun h => (by omega : ¬2≤padicValNat 2 b)
        ((Nat.pow_dvd_iff_le_padicValNat (by decide) bpos).mp h)
      norm_num at two nofour
      omega
    have ot : Odd (b/2) := Nat.odd_iff.mpr (by omega)
    have rex : b=2*(b/2) := by omega
    have b29 : ¬29∣b := (OMA.Fresh0510.Layers.fixed29_coprime_exponent X.perfect X.repeated X.unique phase).2
    have clear : ¬29∣b/2 := fun d => b29 (rex ▸ dvd_mul_of_dvd_right d 2)
    have fail := once P (by decide) ot (B:=289) (by decide) (by decide) (by decide +kernel) clear
    apply fail
    rwa [rex,pow_mul] at simple


end OMA.Fresh0510.Binary

/- Direct numerical and prime-index consequences for the fixed-pair and unrestricted support cases. -/

namespace OMA.Fresh0510

/-- The fixed-pair hypotheses of the public reduction yield the complete gcd triple. -/
theorem fixed_from_original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a := padicValNat 2 n
    let b := n.factorization 17
    let e := n.factorization 29
    a.gcd (2^a+1)=1 ∧ b.gcd (17^b+1)=2 ∧ e.gcd (29^e+1)=2 :=
  Binary.fixed_three_gcd (⟨hn,rfl,ha,hs,e3,by decide,uniq,fun _ => no5⟩ :
    Binary.TwoData n (padicValNat 2 n) 5 29) phase ((by decide : 16∣1024).trans div29)



/-- The whole odd-source product is squarefree and divides n under the public fixed-pair hypotheses. -/
theorem squarefree_from_original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    Squarefree (Binary.odd_sources n (padicValNat 2 n)) ∧ Binary.odd_sources n (padicValNat 2 n)∣n :=
  Binary.fixed_sources (⟨hn,rfl,ha,hs,e3,by decide,uniq,fun _ => no5⟩ :
    Binary.TwoData n (padicValNat 2 n) 5 29) phase ((by decide : 16∣1024).trans div29)

end OMA.Fresh0510

#print axioms OMA.Fresh0510.Layers.shared_budget
#print axioms OMA.Fresh0510.Layers.common_total
#print axioms OMA.Fresh0510.Layers.seventeen_shared_budget
#print axioms OMA.Fresh0510.fixed_from_original
#print axioms OMA.Fresh0510.squarefree_from_original
