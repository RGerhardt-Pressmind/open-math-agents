import Weight257LowIndexBridge
import Weight257No186

/-! # Repeated prime 257, source index at least 391

From the two natural-number source equations in the registered
Erdős 1052 companion problem, both large exponents imply a dyadic index
of at least 391. The exact registered implication for every smaller fixed
index appears at the end. It separates the new 312, 320 and 364 forest
certificates from the published 44 certificate and the 186 census.

The prime-forest framework, root bounds, and attribution of earlier work
are recorded in Weight257CompanionRecords.lean. The exceptional 186
weight is discharged by Weight257No186.lean. -/

/- Source-wise forest bounds from the accepted prime path bound of
@kaleidoKurt, @MatriX- and @studer. The 33,554,432 root certificate
is the existing repeated-257 root enumeration. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxRecDepth 12000
set_option Elab.async false

structure KnownRange (P : Finset ℕ) (lo hi : ℚ) (cut : ℕ) (yes no : List ℕ) : Prop
    extends Weight257Strong.Known P yes no where
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)<hi
  small : ∀p∈P,p<cut → p∈yes

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(33554432/33554413) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257QuotaForest

/- Multiplicatively closed lists of small multipliers. Any divisor of a
successor inside a fixed source belongs to that source, which bounds the
entire coefficient by a finite list of allowable smooth numbers. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257FastRows
set_option maxRecDepth 12000

private theorem smooth {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t<limit → d*t∈K) {k : ℕ}
    (pos : 0<k) (bound : k<limit) (factors : ∀d : ℕ,d.Prime → d∣k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0<t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t<k := Nat.div_lt_self pos dp.one_lt
    have td : t∣k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

theorem sparse_window {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {p c lim : ℕ} (fs : List ℕ) (ks : List (ℕ×ℕ)) (xs : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d)
    (range : p+1<c*lim) (positive : 0<c) (small : lim≤cut)
    (tw : 2∈fs) (z : 257∈fs) (members : ∀q∈yes,c≤q→q∈fs)
    (one : 1∈ks.map Prod.fst)
    (closed : ∀t∈(ks.map Prod.fst),∀d∈fs,d*t<lim→d*t∈ks.map Prod.fst)
    (cert : ks.all (fun v => decide (row c v.1 xs v.2))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have kb : k<lim := by rwa [eq,Nat.mul_lt_mul_left positive] at range
  have kp : 0<k := by by_contra! h'; rw [show k=0 by omega,Nat.mul_zero] at eq; omega
  have good : k∈ks.map Prod.fst := by
    apply smooth one closed kp kb
    intro d pd dk
    by_cases d2 : d=2
    · simpa [d2] using tw
    by_cases dz : d=257
    · simpa [dz] using z
    have dp : d∣p+1 := eq ▸ (dk.trans (dvd_mul_left _ _))
    have member := h.r.child hp pd d2 dz dp
    have le := Nat.le_of_dvd kp dk
    exact members d (h.small d member (by omega)) (least d pd d2 (by simpa using dz) dp)
  obtain ⟨v,hv,pair⟩ := List.mem_map.mp good
  have check := of_decide_eq_true (List.all_eq_true.mp cert v hv)
  change row c v.1 xs v.2 at check
  rw [pair] at check
  have shift : c*k-1=p := by omega
  unfold row at check
  dsimp only at check
  rw [shift,←eq] at check
  split at check
  · exact check
  split at check
  · have := (h.r.prime p hp).two_le
    omega
  split at check
  · exact (check.2 (h.r.three hp check.1)).elim
  split at check
  · rcases (Nat.dvd_prime (h.r.prime p hp)).mp check.2.2 with v|v <;> omega
  · exact ((not_le_of_gt check.2.2.2.1) (least _ check.1 check.2.1
      (by simpa using check.2.2.1) check.2.2.2.2)).elim
end OMA.Weight257QuotaForest

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312A

private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]

private def tbl : List (ℕ×ℚ) := [(7,(11479887871/10000000000)),
  (31,(1290350463/1250000000)),
  (223,(10044901887/10000000000)),
  (16447,(312520831/312500000)),
  (63487,(1250027011/1250000000)),
  (131071,(5000068627/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({7,31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  exact h.lacks 3967 (by decide)
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,31,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*2986 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=92565) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=2986) h [2,31,223,257] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6)] [61,991,3967,7687,59581,63487] hp edge least
      (by omega : p+1<31*2986) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*1532 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=341635) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=1532) h [2,223,257] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14)] [1783] hp edge least
      (by omega : p+1<223*1532) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad1783 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*21 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=345386) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=21) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6)] [] hp edge least
      (by omega : p+1<16447*21) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→63487≤d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=380921) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,14),(4,6)] [] hp edge least
      (by omega : p+1<63487*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=393212) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<131071*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,16447,63487,131071] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step16447 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow312A

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312B

private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]

private def tbl : List (ℕ×ℚ) := [(7,(5739912501/5000000000)),
  (31,(2580686793/2500000000)),
  (223,(2511211719/2500000000)),
  (8191,(5000640949/5000000000)),
  (63487,(5000080661/5000000000)),
  (131071,(10000082489/10000000000)),
  (262111,(5000030519/5000000000)),
  (263167,(10000041809/10000000000)),
  (524221,(5000011443/5000000000)),
  (524287,(10000032421/10000000000)),
  (528391,(625001421/625000000)),
  (1048573,(10000013347/10000000000)),
  (2113567,(5000004271/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({7,31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  exact h.lacks 3967 (by decide)
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad123007 {P} (h : H P) : 123007∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,31,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,31,223,8191,16381}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({7,31,223,8191,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*4000 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=123999) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4000) h [2,31,223,257,8191] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6),(3568,6),(3844,6),(3968,0)] [61,991,3967,7687,59581,63487,123007] hp edge least
      (by omega : p+1<31*4000) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
    · exact ((bad123007 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*23543 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5250088) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=23543) h [2,223,257,8191] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8191,4),(8192,10),(8224,6),(14272,6),(16382,10),(16384,6),(16448,34)] [1783] hp edge least
      (by omega : p+1<223*23543) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad1783 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*41 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=335830) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have small := sparse_window (lim:=41) h [2,257,8191] [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111] hp edge least
      (by omega : p+1<8191*41) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→63487≤d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*83 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5269420) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=83) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,2102),(64,6)] [] hp edge least
      (by omega : p+1<63487*83) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*25 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3276774) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=25) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6)] [] hp edge least
      (by omega : p+1<131071*25) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→262111≤d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 262111)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,0)] [524221] hp edge least
      (by omega : p+1<262111*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*20 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5263339) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=20) h [2,257] [(1,4),(2,214),(4,6),(8,10),(16,6)] [] hp edge least
      (by omega : p+1<263167*20) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524221≤d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5766430) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524221)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,34),(4,6),(8,82)] [] hp edge least
      (by omega : p+1<524221*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*10 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5283909) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=10) h [2,257] [(1,4),(2,22),(4,6),(8,58)] [] hp edge least
      (by omega : p+1<528391*10) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6291437) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,10),(4,6)] [] hp edge least
      (by omega : p+1<1048573*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2113567≤d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6340700) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,94)] [] hp edge least
      (by omega : p+1<2113567*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,31,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,8191,63487,131071,262111,263167,524221,524287,528391,1048573,2113567] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step8191 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least
      · exact step2113567 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow312B

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow320

private abbrev H (P : Finset ℕ) := KnownRange P (57440661055771/50000000000000) (114881322138291/100000000000000) 24401 [7,223,1783,8191] [3,5,19,31,607,991,4111,7927]

private def tbl : List (ℕ×ℚ) := [(7,(11486317621/10000000000)),
  (223,(5025263959/5000000000)),
  (1783,(10005659489/10000000000)),
  (8191,(10001285119/10000000000)),
  (131071,(1000008571/1000000000)),
  (228223,(2000010187/2000000000)),
  (262111,(10000064259/10000000000)),
  (263167,(1000004503/1000000000)),
  (524221,(10000026107/10000000000)),
  (524287,(5000017821/5000000000)),
  (528391,(10000025957/10000000000)),
  (1048573,(1250002071/1250000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,223,1783,8191,16381}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
private theorem bad31 {P} (h : H P) : 31∉P := by
  exact h.lacks 31 (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({7,223,1783,8191,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  have eq := h.r.same (c:=223) hp (h.has 1783 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*221 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=394042) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have small := sparse_window (lim:=221) h [2,257,1783,8191] [(1,4),(2,10),(4,6),(8,34),(16,6),(32,10),(64,6),(128,0)] [228223] hp edge least
      (by omega : p+1<1783*221) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*38 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=311257) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have small := sparse_window (lim:=38) h [2,257,8191] [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111] hp edge least
      (by omega : p+1<8191*38) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*17 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2228206) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=17) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6)] [] hp edge least
      (by omega : p+1<131071*17) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2966898) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=13) h [2,257] [(1,4),(2,10),(4,6),(8,34)] [] hp edge least
      (by omega : p+1<228223*13) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→262111≤d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=786332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 262111)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [524221] hp edge least
      (by omega : p+1<262111*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2894836) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,214),(4,6),(8,10)] [] hp edge least
      (by omega : p+1<263167*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524221≤d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145325) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524221)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,34),(4,6)] [] hp edge least
      (by omega : p+1<524221*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3170345) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<528391*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145718) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,10)] [] hp edge least
      (by omega : p+1<1048573*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,1783,8191,131071,228223,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow320

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow364

private abbrev H (P : Finset ℕ) := KnownRange P (51667747912697/50000000000000) (20667099169891/20000000000000) 18699 [31,991] [3,5,7,19,223,1783,4111,8191]

private def tbl : List (ℕ×ℚ) := [(31,(2583255197/2500000000)),
  (991,(312816059/312500000)),
  (131071,(10000096799/10000000000)),
  (263167,(10000056119/10000000000)),
  (528391,(5000018523/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

private theorem bad7927 {P} (h : H P) : 7927∉P := by
  intro hp
  have cap := h.strict ({31,991,7927}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 31 (by decide))
    · exact (h.has 991 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
private theorem bad7 {P} (h : H P) : 7∉P := by
  exact h.lacks 7 (by decide)
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({31,991,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 31 (by decide))
    · exact (h.has 991 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  have eq := h.r.same (c:=31) hp (h.has 991 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*876 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=868115) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have small := sparse_window (lim:=876) h [2,257,991] [(1,4),(2,14),(4,6),(8,0),(16,6),(32,38),(64,6),(128,14),(256,6),(257,4),(512,134),(514,6)] [7927] hp edge least
      (by omega : p+1<991*876) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048567) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=8) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<131071*8) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1315834) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=5) h [2,257] [(1,4),(2,214),(4,6)] [] hp edge least
      (by omega : p+1<263167*5) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1585172) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<528391*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({31,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[31,991,131071,263167,528391] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl
      · exact step31 h hp edge least
      · exact step991 h hp edge least
      · exact step131071 h hp edge least
      · exact step263167 h hp edge least
      · exact step528391 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow364

/- Transfer the two exact source ratios to finite, rational inclusions
and exclude all unlisted small primes by a single monotonicity estimate. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)
set_option maxRecDepth 16000

structure MassWindow (P : Finset ℕ) (lo hi : ℚ) : Prop where
  r : Rules P
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)<hi

theorem pack {P : Finset ℕ} {lo hi : ℚ} (s : MassWindow P lo hi) (cut : ℕ) (yes no : List ℕ)
    (has : ∀p∈yes,p∈P) (lacks : ∀p∈no,p∉P)
    (overweight : hi ≤ A (cut-1) * ∏q∈yes.toFinset,A q) : KnownRange P lo hi cut yes no := by
  refine ⟨⟨s.r,has,lacks⟩,s.odd,s.lower,s.strict,?_⟩
  intro p hp hcut
  by_contra missing
  have fresh : p∉yes.toFinset := by simpa using missing
  have sub : yes.toFinset⊆P := fun q hq => has q (List.mem_toFinset.mp hq)
  have q := s.strict (insert p yes.toFinset) (insert_subset_iff.mpr ⟨hp,sub⟩)
  rw [prod_insert fresh] at q
  have pp : (0:ℚ)<p := by exact_mod_cast (s.r.prime p hp).pos
  have le : (p:ℚ)≤↑(cut-1) := by exact_mod_cast (show p≤cut-1 by omega)
  have cp : (0:ℚ)<↑(cut-1) := pp.trans_le le
  have anti : A (cut-1) ≤ A p := by
    unfold A
    linarith [one_div_le_one_div_of_le pp le]
  have m0 : 0≤∏q∈yes.toFinset,A q := prod_nonneg fun _ _ => by unfold A; positivity
  exact (not_le_of_gt q) (overweight.trans (mul_le_mul_of_nonneg_right anti m0))

private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0<U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

private theorem range_of_ratio {P : Finset ℕ} {U V : ℕ} {lo hi g : ℚ}
    (r : Rules P) (odd : 2∉P)
    (bound : 4294967296≤U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p))
    (scale : (V:ℚ)/(U:ℚ)=g) (sl : lo*(4294967297/4294967296)≤g) (sh : g≤hi) :
    MassWindow P lo hi := by
  have up : 0<U := by omega
  have uc : (4294967296:ℚ)≤U := by exact_mod_cast bound
  have mult := (ratio r.prime up eq).trans scale
  have posU : 0<(U:ℚ) := by positivity
  have facL : 1<((U:ℚ)+1)/(U:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((U:ℚ)+1)/(U:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  refine ⟨r,odd,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  · intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

theorem scales {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j ∧
    (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  constructor
  · rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  · rw [←s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp

private theorem shrink {P Q : Finset ℕ} {U i j : ℕ} (r : Rules P) (sub : Q⊆P)
    (prime : ∀p∈Q,p.Prime) (eq : U*(∏p∈Q,(p+1))=2^i*257^j*(∏p∈Q,p)) : Rules Q where
  prime := prime
  outside := fun d => r.outside (sub d)
  child := fun {_p _c} hp => child prime eq hp
  same := fun {_p _q _c} hp hq => r.same (sub hp) (sub hq)
  square := fun {_p _c} hp => r.square (sub hp)
  three := fun {_p} hp => r.three (sub hp)
  light := fun S hS => r.light S (fun _ h => sub (hS h))

theorem on_x {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (ha : 32≤a)
    (sl : lo*(4294967297/4294967296)≤weight j) (sh : weight j≤hi) : MassWindow X lo hi :=
  range_of_ratio (shrink r subset_union_left s.xp s.left)
    (fun hp => odd (mem_union_left _ hp)) (Nat.pow_le_pow_right (by decide : 0<2) ha)
    s.left (scales s).1 sl sh

theorem on_y {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (he : 32≤e)
    (sl : lo*(4294967297/4294967296)≤2/weight j) (sh : 2/weight j≤hi) : MassWindow Y lo hi :=
  range_of_ratio (shrink r subset_union_right s.yp s.right)
    (fun hp => odd (mem_union_right _ hp)) ((by decide : 4294967296≤(257:ℕ)^32).trans
      (Nat.pow_le_pow_right (by decide) he)) s.right (scales s).2 sl sh
end OMA.Weight257QuotaForest

/- Structural consequences of the two accepted natural source equations. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases

theorem union_balance {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
  _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union s.dis]; ring
  _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [s.left,s.right]; ring
  _ = _ := by rw [←pow_add,←pow_add,s.two,s.odd,prod_union s.dis]

theorem xfixed {X A : Finset ℕ} {p : ℕ} (shape : fixed∩X=A) (pa : p∈A) : p∈X :=
  (mem_inter.mp (show p∈fixed∩X from shape ▸ pa)).2

theorem yfixed {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {A : Finset ℕ} {p : ℕ}
    (shape : fixed∩X=A) (pf : p∈fixed) (pa : p∉A) : p∈Y :=
  (mem_union.mp (s.supp pf)).resolve_left fun x => pa (shape ▸ mem_inter.mpr ⟨pf,x⟩)

theorem parent_y {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cy : c∈Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣p+1) : p∈Y :=
  (mem_union.mp hp).resolve_left (fun px => disjoint_left.mp s.dis
    ((same_side s hp pc c2 cz ed).mp px) cy)

theorem xdis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈X) : p∉Y := disjoint_left.mp s m

theorem ydis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈Y) : p∉X :=
  fun x => disjoint_left.mp s x m

end OMA.Weight257QuotaForest

/- Neither assignment of 8191 can supply the companion mass at j=312. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257SmallCases Weight257Bands Weight257NextQuota
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

theorem no_312 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 312 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2) (outside : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) : False := by
  have five : 5∈X∪Y := s.supp (by decide)
  have balance := union_balance s
  have rules := buildRules pr outside five balance
  have branches := immediate_alternatives pr outside five ha he balance
  have n991 : 991∉X∪Y := no_991_at_312 s
  have first := branches.resolve_right (fun h => n991 h.2.1)
  have shape := (between_186_320 s (by decide) (by decide)).2
  have x3 := xfixed (p:=3) shape (by decide)
  have x5 := xfixed (p:=5) shape (by decide)
  have x19 := xfixed (p:=19) shape (by decide)
  have y7 := yfixed s (p:=7) shape (by decide) (by decide)
  have y31 := yfixed s (p:=31) shape (by decide) (by decide)
  have y223 := yfixed s (p:=223) shape (by decide) (by decide)
  have n3967 : 3967∉X∪Y := by
    intro u
    have y3967 := parent_y s u y31 (by decide) (by decide) (by decide) (by decide)
    have sub : ({7,31,223,3967}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have n4111y : 4111∉Y := by
    intro y4111
    have sub : ({7,31,223,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have x607 := (same_side s first.1 (c:=19) (by decide) (by decide) (by decide) (by decide)).mpr x19
  have n3y := xdis s.dis x3
  have n5y := xdis s.dis x5
  have n19y := xdis s.dis x19
  have n607y := xdis s.dis x607
  have n991y : 991∉Y := fun y => n991 (mem_union_right _ y)
  have n3967y : 3967∉Y := fun y => n3967 (mem_union_right _ y)
  have window : MassWindow Y (59260415679821/50000000000000) (59260415693619/50000000000000) :=
    on_y s rules (fun h => (pr 2 h).2 rfl) he (by decide +kernel) (by decide +kernel)
  by_cases y8191 : 8191∈Y
  · apply OMA.Weight257QuotaRow312B.reject
    apply pack window 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel
  · apply OMA.Weight257QuotaRow312A.reject
    apply pack window 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel
end OMA.Weight257QuotaForest

/- The 991–1783 successor branch forces each low prime into one source.
At indices 320 and 364 this leaves one source below its required mass. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257SmallCases Weight257Bands
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

private theorem deeper {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2) (outside : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) (nc : 607∉X∪Y) :
    991∈X∪Y ∧ 1783∈X∪Y ∧ 4111∈X∪Y ∧ (7927∈X∪Y ∨ 8191∈X∪Y) := by
  have five : 5∈X∪Y := s.supp (by decide)
  have balance := union_balance s
  have b := (immediate_alternatives pr outside five ha he balance).resolve_left (fun t => nc t.1)
  have prim (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(pr p hp).1,(pr p hp).2,fun eq => outside (eq ▸ hp)⟩
  have normalized : (2^a+1)*(257^e+1)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := by
    simpa only [Nat.add_comm (257^e) 1] using balance
  have hi := OMA.Weight257After1783.forced prim s.supp ha he normalized nc b.2.1 b.2.2.1
  exact ⟨b.2.1,b.2.2.1,hi.1,hi.2⟩

private theorem shape320 {a e i i' j' X Y} (s : Sources a e i 320 i' j' X Y) : fixed∩X={3,5,19,31} := by
  obtain ⟨blocks,_,left,right⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have finite : ∀v : {A : Finset ℕ // A∈fixed.powerset}, Blocks v.val →
      mass v.val<(5440397/3125000) → (174092703/100000000)< mass v.val*width → v.val={3,5,19,31} := by decide +kernel
  exact finite ⟨_,mem_powerset.mpr inter_subset_left⟩ blocks
    (left.trans (by decide +kernel : weight 320<(5440397/3125000)))
    ((by decide +kernel : (174092703/100000000)<weight 320).trans right)

theorem no_320 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 320 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2) (outside : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) : False := by
  have five : 5∈X∪Y := s.supp (by decide)
  have rules := buildRules pr outside five (union_balance s)
  have shape := shape320 s
  have x3 := xfixed (p:=3) shape (by decide)
  have x5 := xfixed (p:=5) shape (by decide)
  have x19 := xfixed (p:=19) shape (by decide)
  have x31 := xfixed (p:=31) shape (by decide)
  have y7 := yfixed s (p:=7) shape (by decide) (by decide)
  have y223 := yfixed s (p:=223) shape (by decide) (by decide)
  have n607 : 607∉X∪Y := by
    intro m
    have x607 := (same_side s m (c:=19) (by decide) (by decide) (by decide) (by decide)).mpr x19
    have sub : ({3,5,19,31,607}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  obtain ⟨p991,p1783,p4111,choice⟩ := deeper s pr outside ha he n607
  have x991 := (same_side s p991 (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr x31
  have y1783 := parent_y s p1783 y223 (by decide) (by decide) (by decide) (by decide)
  have n4111y : 4111∉Y := by
    intro y4111
    have sub : ({7,223,1783,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have x4111 := (mem_union.mp p4111).resolve_right n4111y
  have n7927 : 7927∉X∪Y := by
    intro u
    have x7927 := (same_side s u (c:=991) (by decide) (by decide) (by decide) (by decide)).mpr x991
    have sub : ({3,5,19,31,991,4111,7927}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have p8191 := choice.resolve_left n7927
  have n8191x : 8191∉X := by
    intro x8191
    have sub : ({3,5,19,31,991,4111,8191}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have y8191 := (mem_union.mp p8191).resolve_left n8191x
  have n3y := xdis s.dis x3
  have n5y := xdis s.dis x5
  have n19y := xdis s.dis x19
  have n31y := xdis s.dis x31
  have n991y := xdis s.dis x991
  have n607y : 607∉Y := fun y => n607 (mem_union_right _ y)
  have n7927y : 7927∉Y := fun y => n7927 (mem_union_right _ y)
  have window : MassWindow Y (57440661055771/50000000000000) (114881322138291/100000000000000) :=
    on_y s rules (fun hp => (pr 2 hp).2 rfl) he (by decide +kernel) (by decide +kernel)
  apply OMA.Weight257QuotaRow320.reject
  apply pack window 24401 [7,223,1783,8191] [3,5,19,31,607,991,4111,7927]
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · decide +kernel

private theorem shape364 {a e i i' j' X Y} (s : Sources a e i 364 i' j' X Y) : fixed∩X={31} := by
  obtain ⟨blocks,_,left,right⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have finite : ∀v : {A : Finset ℕ // A∈fixed.powerset}, Blocks v.val →
      mass v.val<(12916937/12500000) → (20667099/20000000)< mass v.val*width → v.val={31} := by decide +kernel
  exact finite ⟨_,mem_powerset.mpr inter_subset_left⟩ blocks
    (left.trans (by decide +kernel : weight 364<(12916937/12500000)))
    ((by decide +kernel : (20667099/20000000)<weight 364).trans right)

theorem no_364 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 364 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2) (outside : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) : False := by
  have five : 5∈X∪Y := s.supp (by decide)
  have rules := buildRules pr outside five (union_balance s)
  have shape := shape364 s
  have x31 := xfixed (p:=31) shape (by decide)
  have y3 := yfixed s (p:=3) shape (by decide) (by decide)
  have y5 := yfixed s (p:=5) shape (by decide) (by decide)
  have y7 := yfixed s (p:=7) shape (by decide) (by decide)
  have y19 := yfixed s (p:=19) shape (by decide) (by decide)
  have y223 := yfixed s (p:=223) shape (by decide) (by decide)
  have n607 : 607∉X∪Y := by
    intro m
    have y607 := parent_y s m y19 (by decide) (by decide) (by decide) (by decide)
    have sub : ({3,5,7,19,223,607}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  obtain ⟨p991,p1783,p4111,choice⟩ := deeper s pr outside ha he n607
  have x991 := (same_side s p991 (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr x31
  have y1783 := parent_y s p1783 y223 (by decide) (by decide) (by decide) (by decide)
  have n4111x : 4111∉X := by
    intro x4111
    have sub : ({31,991,4111}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have n7927 : 7927∉X∪Y := by
    intro u
    have x7927 := (same_side s u (c:=991) (by decide) (by decide) (by decide) (by decide)).mpr x991
    have sub : ({31,991,7927}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have p8191 := choice.resolve_left n7927
  have n8191x : 8191∉X := by
    intro x8191
    have sub : ({31,991,8191}:Finset ℕ)⊆X := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  have y8191 := (mem_union.mp p8191).resolve_left n8191x
  have n3x := ydis s.dis y3
  have n5x := ydis s.dis y5
  have n7x := ydis s.dis y7
  have n19x := ydis s.dis y19
  have n223x := ydis s.dis y223
  have n1783x := ydis s.dis y1783
  have window : MassWindow X (51667747912697/50000000000000) (20667099169891/20000000000000) :=
    on_x s rules (fun hp => (pr 2 hp).2 rfl) ha (by decide +kernel) (by decide +kernel)
  apply OMA.Weight257QuotaRow364.reject
  apply pack window 18699 [31,991] [3,5,7,19,223,1783,4111,8191]
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · decide +kernel

end OMA.Weight257QuotaForest

/- From the registered source equations the first possible large
dyadic-source weight is at least 391. The 186 certificate is the independent
uniform census; the 312, 320 and 364 certificates use the two source quotas. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Bands Weight257Strong Weight257SmallCases Weight257NextQuota
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 20000000

private def possibilities (j : ℕ) : Prop := j=320 ∨ j=347 ∨ j=356 ∨ j=364
private instance (j : ℕ) : Decidable (possibilities j) := by unfold possibilities; infer_instance
private def check (j : ℕ) : Bool := bands.all fun w =>
  decide (w<weight j → weight j<w*width → possibilities j)

private theorem in_slice {start size j : ℕ} (valid : (List.range size).all (fun i => check (start+i))=true)
    (left : start≤j) (right : j<start+size) {w : ℚ} (hw : w∈bands) :
    w<weight j → weight j<w*width → possibilities j := by
  have row := List.all_eq_true.mp valid (j-start) (List.mem_range.mpr (by omega))
  have eq : start+(j-start)=j := by omega
  rw [eq] at row
  exact of_decide_eq_true (List.all_eq_true.mp row w hw)

private theorem four_indices {j : ℕ} (lo : 320≤j) (hi : j<391) {w : ℚ} (hw : w∈bands) :
    w<weight j → weight j<w*width → possibilities j := by
  by_cases h320 : j<332
  · exact in_slice (start:=320) (size:=12) (by decide +kernel) (by omega) (by omega) hw
  by_cases h332 : j<344
  · exact in_slice (start:=332) (size:=12) (by decide +kernel) (by omega) (by omega) hw
  by_cases h344 : j<356
  · exact in_slice (start:=344) (size:=12) (by decide +kernel) (by omega) (by omega) hw
  by_cases h356 : j<368
  · exact in_slice (start:=356) (size:=12) (by decide +kernel) (by omega) (by omega) hw
  by_cases h368 : j<380
  · exact in_slice (start:=368) (size:=12) (by decide +kernel) (by omega) (by omega) hw
  exact in_slice (start:=380) (size:=11) (by decide +kernel) (by omega) (by omega) hw

private theorem reject347 {a e i i' j' X Y} (s : Sources a e i 347 i' j' X Y)
    (options : 607∈X∪Y ∨ 1783∈X∪Y) : False := by
  obtain ⟨blocks,_,left,right⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have finite : ∀v : {A : Finset ℕ // A∈fixed.powerset}, Blocks v.val →
      mass v.val < (48354383/25000000) → (193417531/100000000) < mass v.val*width → v.val={3,5,7,19,223} := by decide +kernel
  have shape := finite ⟨_,mem_powerset.mpr inter_subset_left⟩ blocks
    (left.trans (by decide +kernel : weight 347<(48354383/25000000)))
    ((by decide +kernel : (193417531/100000000)<weight 347).trans right)
  have x3 := xfixed (p:=3) shape (by decide)
  have x5 := xfixed (p:=5) shape (by decide)
  have x7 := xfixed (p:=7) shape (by decide)
  have x19 := xfixed (p:=19) shape (by decide)
  have x223 := xfixed (p:=223) shape (by decide)
  rcases options with p607|p1783
  · have x607 := (same_side s p607 (c:=19) (by decide) (by decide) (by decide) (by decide)).mpr x19
    have sub : ({3,5,7,19,223,607}:Finset ℕ)⊆X := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)
  · have x1783 := (same_side s p1783 (c:=223) (by decide) (by decide) (by decide) (by decide)).mpr x223
    have sub : ({3,5,7,19,223,1783}:Finset ℕ)⊆X := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).1 _ sub)) (by decide +kernel)

private theorem reject356 {a e i i' j' X Y} (s : Sources a e i 356 i' j' X Y)
    (options : 607∈X∪Y ∨ 1783∈X∪Y) : False := by
  obtain ⟨blocks,_,left,right⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have finite : ∀v : {A : Finset ℕ // A∈fixed.powerset}, Blocks v.val →
      mass v.val < (20032459/20000000) → (50081147/50000000) < mass v.val*width → v.val=∅ := by decide +kernel
  have shape := finite ⟨_,mem_powerset.mpr inter_subset_left⟩ blocks
    (left.trans (by decide +kernel : weight 356<(20032459/20000000)))
    ((by decide +kernel : (50081147/50000000)<weight 356).trans right)
  have y3 := yfixed s (p:=3) shape (by decide) (by decide)
  have y5 := yfixed s (p:=5) shape (by decide) (by decide)
  have y7 := yfixed s (p:=7) shape (by decide) (by decide)
  have y19 := yfixed s (p:=19) shape (by decide) (by decide)
  have y31 := yfixed s (p:=31) shape (by decide) (by decide)
  have y223 := yfixed s (p:=223) shape (by decide) (by decide)
  rcases options with p607|p1783
  · have y607 := parent_y s p607 y19 (by decide) (by decide) (by decide) (by decide)
    have sub : ({3,5,7,19,31,223,607}:Finset ℕ)⊆Y := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  · have y1783 := parent_y s p1783 y223 (by decide) (by decide) (by decide) (by decide)
    have sub : ({3,5,7,19,31,223,1783}:Finset ℕ)⊆Y := by
      intro q hq
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)

/-- All admissible decompositions with both exponents at least 32
have dyadic index at least 391. -/
theorem large_index_391 {a e i j i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i j i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2) (outside : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) : 391≤j := by
  have five : 5∈X∪Y := s.supp (by decide)
  have earlier : 178≤j := by
    by_contra! short
    have full := union_balance s
    have extra : 607∈X∪Y ∨ 991∈X∪Y :=
      (immediate_alternatives pr outside five ha he full).elim
        (fun t => Or.inl t.1) (fun t => Or.inr t.2.1)
    have eq := (only_44 s short extra).1
    subst j
    exact Weight257No44.no_44 s pr outside ha he extra full
  rcases (actual_indices_from_178 s pr outside ha he earlier).1 with rfl|rfl|lo
  · have full (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
      ⟨(pr p hp).1,(pr p hp).2,fun eq => outside (eq ▸ hp)⟩
    exact (Weight257Check186.raw_impossible (mem_union.mp five)
      (fun p hp => full p (mem_union_left _ hp)) (fun p hp => full p (mem_union_right _ hp))
      s.dis s.two s.odd s.left s.right).elim
  · exact (no_312 s pr outside ha he).elim
  by_contra! hi
  obtain ⟨_,lst,left,right⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have opts : 607∈X∪Y ∨ 1783∈X∪Y :=
    (immediate_alternatives pr outside five ha he (union_balance s)).elim
      (fun t => Or.inl t.1) (fun t => Or.inr t.2.2.1)
  rcases four_indices lo hi lst left right with rfl|rfl|rfl|rfl
  · exact no_320 s pr outside ha he
  · exact reject347 s opts
  · exact reject356 s opts
  · exact no_364 s pr outside ha he

private theorem direct_balance {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (dis : Disjoint X Y) (hi : i+i'=a+1) (hj : j+j'=e)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)) :
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
  _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union dis]; ring
  _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [left,right]; ring
  _ = _ := by rw [←pow_add,←pow_add,hi,hj,prod_union dis]

/-- The two original source equations, with neither a prescribed small
support nor any independently assumed weight or index bounds. -/
theorem raw_large_index {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (five : 5∈X ∨ 5∈Y) (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257)
    (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) (dis : Disjoint X Y) (hi : i+i'=a+1) (hj : j+j'=e)
    (ha : 32≤a) (he : 32≤e)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)) : 391≤j := by
  have full := direct_balance dis hi hj left right
  have prime (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp hp).elim (xp p) (yp p)
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 := ⟨(prime p hp).1,(prime p hp).2.1⟩
  have outside : 257∉X∪Y := fun hp => (prime _ hp).2.2 rfl
  have core := forced_support pr outside (mem_union.mpr five) ha he full
  exact large_index_391 ⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,
    dis,core,left,right,hi,hj⟩ pr outside ha he

/-- Exact registered fixed-weight statement for every natural j below 391. -/
theorem registered_before_391 (j : ℕ) (lt : j<391) :
    ∀ (a : ℕ) (X : Finset ℕ), let d := (257^j).log2
    a%16=8 → d≤a → (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) →
    (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
      (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) →
    (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) →
    a ≤ (if 4≤j then 0 else 24) := by
  intro a X
  dsimp only
  intro residue order xp comp left
  by_cases small : a≤24
  · by_cases four : 4≤j
    · have lower : (2:ℕ)^32 ≤ 257^j :=
        (by decide : (2:ℕ)^32≤257^4).trans (Nat.pow_le_pow_right (by decide) four)
      have lg := (Nat.le_log2 (by positivity : 257^j≠0)).mpr lower
      omega
    · simpa only [if_neg four] using small
  obtain ⟨e,j',Y,pos,even,sum,dis,five,yp,right⟩ := comp
  have ha : 32≤a := by omega
  have powers : (a-(257^j).log2)+((257^j).log2+1)=a+1 := by omega
  have prime (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp hp).elim (xp p) (yp p)
  have from_sources := direct_balance dis powers sum left right
  have divisor := Weight257Sieve.thousand_twenty_four
    (fun p hp => And.intro (prime p hp).1 (prime p hp).2.1) (mem_union.mpr five) even (by
      simpa only [Nat.add_comm (257^e) 1] using from_sources)
  have lower := Nat.le_of_dvd pos divisor
  have result := raw_large_index five xp yp dis powers sum ha (by omega) left right
  omega

end OMA.Weight257QuotaForest

#print axioms OMA.Weight257QuotaForest.raw_large_index
#print axioms OMA.Weight257QuotaForest.registered_before_391
