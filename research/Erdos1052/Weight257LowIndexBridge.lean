import Weight257CompanionRecords

/-! The previously verified 44 certificate over the public companion-records
foundation. The declarations below are extracted verbatim from
Weight257AllIndices.lean (SHA-256 fcd83b35b9d27fa164e4f218fe25d997ba3b92df4521b88f0d177aae12026887).
The prime-forest framework and contributor credits are recorded in the two
original public research files. -/
set_option exponentiation.threshold 4096
set_option Elab.async false
open OMA.Weight257ProofTable

/- Proper divisors and explicit small child primes certify finite coefficient tables. -/
namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣c*k ∧ p≠5
  else if w%2=0 then 1<w/2 ∧ w/2<p ∧ w/2∣p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2<c ∧ w/2∣c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

def rows (c : ℕ) (xs : List ℕ) (start : ℕ) (ws : List ℕ) : Bool :=
  (List.range ws.length).all (fun i => decide (row c (start+i) xs (ws[i]?.getD 0)))

theorem lookup {c start k : ℕ} {xs ws : List ℕ} (tab : rows c xs start ws=true)
    (low : start≤k) (high : k<start+ws.length) : ∃w,row c k xs w := by
  let i:=k-start
  have eq : start+i=k := by dsimp [i]; omega
  have within : i<ws.length := by dsimp [i]; omega
  have h := of_decide_eq_true (List.all_eq_true.mp tab i (List.mem_range.mpr within))
  exact ⟨_,eq ▸ h⟩

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ)
    (hp : p∈P) (edge : c∣p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣p+1 → c≤d)
    (far : p+1<c*K) (pos : 0<c)
    (table : ∀k<K,∃w,row c k xs w) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k<K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  obtain ⟨w,hw⟩ := table k h
  have shift : c*k-1=p := by omega
  unfold row at hw
  dsimp only at hw
  rw [shift,←eq] at hw
  split at hw
  · exact hw
  split at hw
  · have bound := (r.prime p hp).two_le
    omega
  split at hw
  · exact (hw.2 (r.three hp hw.1)).elim
  split at hw
  · rcases (Nat.dvd_prime (r.prime p hp)).mp hw.2.2 with h1|hp'
    · omega
    · omega
  · exact (Nat.not_le_of_lt hw.2.2.2.1) (least _ hw.1 hw.2.1 (by simpa using hw.2.2.1) hw.2.2.2.2)|>.elim

end OMA.Weight257FastRows

/- Larger verified root window for the 991–1783 branch. The forest bound is
adapted from OMA.Weight257Strong.cap and uses OMA.Weight257Roots.combined_threshold. -/
namespace OMA.Weight257SourceCap
open Finset
open OMA.Weight257Strong (A B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
/- Weights allowed by the dyadic component at j=44, together with the
ordinary prime forest rules inherited from the global balance. -/
set_option maxRecDepth 8192 in
structure Known44 (P : Finset ℕ) (yes no : List ℕ) : Prop extends Weight257Strong.Known P yes no where
  strict : ∀ S ⊆ P, (∏p∈S,A p)<(257^44/2^352:ℚ)

set_option maxRecDepth 8192 in
def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
set_option maxRecDepth 8192 in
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
set_option maxRecDepth 8192 in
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

set_option maxRecDepth 3000 in
set_option maxRecDepth 8192 in
theorem cap {a : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a)
    (balance : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)*(2^353/257^44)*(∏p∈R,w p)*(33554432/33554413) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^44 → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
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
  have x : (4294967296:ℚ)≤2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have z : (1:ℚ)/2^a≤1/4294967296 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have fac : (1+1/(2:ℚ)^a)*(((2^353:ℕ):ℚ)/((257^44:ℕ):ℚ)) ≤
      (4294967297/4294967296:ℚ)*(2^353/257^44) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)*(2^353/257^44))]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257SourceCap

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,7927] [3,5,19,607,4111]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11486315697/10000000000)),
  (31,(10334306119/10000000000)),
  (223,(5025263117/5000000000)),
  (991,(2502839763/2500000000)),
  (1783,(10005657813/10000000000)),
  (7927,(2500316739/2500000000)),
  (16447,(10000613459/10000000000)),
  (131071,(500004087/500000000)),
  (228223,(500002463/500000000)),
  (263167,(2500010861/2500000000)),
  (524287,(2000006811/2000000000)),
  (528391,(1000002437/1000000000)),
  (1048573,(10000014981/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,31,223,991,1783,7927,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 991 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 7927 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  have eq := h.r.same (c:=991) hp (h.has 7927 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<228) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<228) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*228 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=406523) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<228,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*228) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,166,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[58,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,11,2,6,4,2,4,26,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,62,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,14,2,6,4,2,4,59,2,6,4,2,4,1306,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,147,2,6,4,2,4,14,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,446,2,6,4,2,4,38,2,6,4,2,4,106,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4,2,4,142,2,6,4,2,4,14,2,6,4,2,4,458,2,6,4,2,4,10,2,6,4,2,4,255,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,718,2,6,4,2,4,254,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,134,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,26,2,6,4,2,4,34,2,6,4,2,4,694,2,6,4,2,4,10,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[14,2,6,4,2,4,94,2,6,4,2,4,802,2,6,4,2,4,10,2,6,4,2,4,87,2,6,4,2,4,262,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,122,2,6,4,2,4,15,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,86,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[3602,2,6,4,2,4,423,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,74,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927at448 {k : ℕ} (lo : 448≤k) (hi : k<464) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,278,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table7927 {k : ℕ} (h : k<464) :
    ∃w,OMA.Weight257FastRows.row 7927 k [] w := by
  by_cases cut : k<224
  · by_cases cut : k<96
    · by_cases cut : k<32
      · exact table7927at0 (by omega) (by omega)
      · by_cases cut : k<64
        · exact table7927at32 (by omega) (by omega)
        · exact table7927at64 (by omega) (by omega)
    · by_cases cut : k<160
      · by_cases cut : k<128
        · exact table7927at96 (by omega) (by omega)
        · exact table7927at128 (by omega) (by omega)
      · by_cases cut : k<192
        · exact table7927at160 (by omega) (by omega)
        · exact table7927at192 (by omega) (by omega)
  · by_cases cut : k<352
    · by_cases cut : k<288
      · by_cases cut : k<256
        · exact table7927at224 (by omega) (by omega)
        · exact table7927at256 (by omega) (by omega)
      · by_cases cut : k<320
        · exact table7927at288 (by omega) (by omega)
        · exact table7927at320 (by omega) (by omega)
    · by_cases cut : k<416
      · by_cases cut : k<384
        · exact table7927at352 (by omega) (by omega)
        · exact table7927at384 (by omega) (by omega)
      · by_cases cut : k<448
        · exact table7927at416 (by omega) (by omega)
        · exact table7927at448 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7927 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7927∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7927≤d) :
    A 7927*W tbl p ≤ W tbl 7927 := by
  by_cases far : 7927*464 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3678127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 7927)).trans (by decide +kernel)
  · have tabulated : ∀ k<464,∃w,OMA.Weight257FastRows.row 7927 k [] w := fun _ h => table7927 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<7927*464) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,15,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,75,2,6,4,2,4,58,2,6,4,2,4,14,2,6,4,2,4,47,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,46,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,38,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,34,2,6,4,2,4,11,2,6,4,2,4,147,2,6,4,2,4,39,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,1678,2,6,4,2,4,334,2,6,4,2,4,207,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<96
  · by_cases cut : k<32
    · exact table16447at0 (by omega) (by omega)
    · by_cases cut : k<64
      · exact table16447at32 (by omega) (by omega)
      · exact table16447at64 (by omega) (by omega)
  · by_cases cut : k<160
    · by_cases cut : k<128
      · exact table16447at96 (by omega) (by omega)
      · exact table16447at128 (by omega) (by omega)
    · by_cases cut : k<192
      · exact table16447at160 (by omega) (by omega)
      · exact table16447at192 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*224 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3684127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<224,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*224) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<29) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4,10,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<29) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*29 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3801058) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<29,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*29) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<17) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<17) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*17 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3879790) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<17,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*17) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<14) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<14) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*14 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3684337) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<14,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*14) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3698736) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<7,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*7) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,7927,16447,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step7927 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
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
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow0

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191,16447] [3,5,19,607,4111,7927]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5743157597/5000000000)),
  (31,(5166503619/5000000000)),
  (223,(5025262897/5000000000)),
  (991,(10010100761/10000000000)),
  (1783,(80045259/80000000)),
  (8191,(2000256619/2000000000)),
  (16447,(10000613021/10000000000)),
  (131071,(5000040651/5000000000)),
  (228223,(5000024411/5000000000)),
  (262111,(2000012447/2000000000)),
  (263167,(5000021503/5000000000)),
  (524221,(10000024083/10000000000)),
  (524287,(10000033617/10000000000)),
  (528391,(2500005983/2500000000)),
  (1048573,(10000014543/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad499 {P} (h : H P) : 499∉P := by
  intro hp
  exact h.r.square (c:=5) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 20000 in
private theorem bad997 {P} (h : H P) : 997∉P := by
  intro hp
  exact (bad499 h) (h.r.child (c:=499) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
private theorem bad1976053 {P} (h : H P) : 1976053∉P := by
  intro hp
  exact (bad997 h) (h.r.child (c:=997) hp (by norm_num) (by decide) (by decide) (by decide))
set_option maxRecDepth 20000 in
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,31,223,991,1783,8191,16381,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 991 (by decide))
    · exact (h.has 1783 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp
    · exact (h.has 16447 (by decide)))
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<672) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,335,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at672 {k : ℕ} (lo : 672≤k) (hi : k<704) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=672) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1142,2,6,4,2,4,26,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at704 {k : ℕ} (lo : 704≤k) (hi : k<736) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=704) (ws:=[34,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,422,2,6,4,2,4,122,2,6,4,2,4,1546,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at736 {k : ℕ} (lo : 736≤k) (hi : k<768) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=736) (ws:=[6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,95,2,6,4,2,4,14,2,6,4,2,4,94,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at768 {k : ℕ} (lo : 768≤k) (hi : k<800) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=768) (ws:=[2,4,146,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,538,2,6,4,2,4,46,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at800 {k : ℕ} (lo : 800≤k) (hi : k<832) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=800) (ws:=[14,2,6,4,2,4,10,2,6,4,2,4,1514,2,6,4,2,4,58,2,6,4,2,4,386,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at832 {k : ℕ} (lo : 832≤k) (hi : k<864) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=832) (ws:=[6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at864 {k : ℕ} (lo : 864≤k) (hi : k<896) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=864) (ws:=[2,4,10,2,6,4,2,4,219,2,6,4,2,4,879,2,6,4,2,4,14,2,6,4,2,4,206,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at896 {k : ℕ} (lo : 896≤k) (hi : k<928) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=896) (ws:=[10,2,6,4,2,4,23,2,6,4,2,4,34,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at928 {k : ℕ} (lo : 928≤k) (hi : k<960) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=928) (ws:=[6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,38,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at960 {k : ℕ} (lo : 960≤k) (hi : k<992) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=960) (ws:=[2,4,27,2,6,4,2,4,14,2,6,4,2,4,975,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at992 {k : ℕ} (lo : 992≤k) (hi : k<1024) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=992) (ws:=[58,2,6,4,2,4,118,2,6,4,2,4,503,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,62,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1024 {k : ℕ} (lo : 1024≤k) (hi : k<1056) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1024) (ws:=[6,4,2,4,214,2,6,4,2,4,23,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1056 {k : ℕ} (lo : 1056≤k) (hi : k<1088) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1056) (ws:=[2,4,38,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,10,2,6,4,2,4,254,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1088 {k : ℕ} (lo : 1088≤k) (hi : k<1120) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1088) (ws:=[26,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,27,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1120 {k : ℕ} (lo : 1120≤k) (hi : k<1152) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1120) (ws:=[6,4,2,4,563,2,6,4,2,4,346,2,6,4,2,4,10,2,6,4,2,4,1143,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1152 {k : ℕ} (lo : 1152≤k) (hi : k<1184) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1152) (ws:=[2,4,82,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1184 {k : ℕ} (lo : 1184≤k) (hi : k<1216) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1184) (ws:=[75,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1538,2,6,4,2,4,46,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1216 {k : ℕ} (lo : 1216≤k) (hi : k<1248) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1216) (ws:=[6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1874,2,6,4,2,4,1239,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1248 {k : ℕ} (lo : 1248≤k) (hi : k<1280) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1248) (ws:=[2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,635,2,6,4,2,4,562,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1280 {k : ℕ} (lo : 1280≤k) (hi : k<1312) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1280) (ws:=[11,2,6,4,2,4,10,2,6,4,2,4,35,2,6,4,2,4,178,2,6,4,2,4,14,2,6,4,2,4,22,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1312 {k : ℕ} (lo : 1312≤k) (hi : k<1344) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1312) (ws:=[6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,94,2,6,4,2,4,1198,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1344 {k : ℕ} (lo : 1344≤k) (hi : k<1376) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1344) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,15,2,6,4,2,4,982,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1376 {k : ℕ} (lo : 1376≤k) (hi : k<1408) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1376) (ws:=[10,2,6,4,2,4,1383,2,6,4,2,4,14,2,6,4,2,4,62,2,6,4,2,4,26,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1408 {k : ℕ} (lo : 1408≤k) (hi : k<1440) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1408) (ws:=[6,4,2,4,394,2,6,4,2,4,34,2,6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1440 {k : ℕ} (lo : 1440≤k) (hi : k<1472) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1440) (ws:=[2,4,22,2,6,4,2,4,502,2,6,4,2,4,1455,2,6,4,2,4,122,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1472 {k : ℕ} (lo : 1472≤k) (hi : k<1504) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1472) (ws:=[14,2,6,4,2,4,26,2,6,4,2,4,46,2,6,4,2,4,158,2,6,4,2,4,10,2,6,4,2,4,1503,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1504 {k : ℕ} (lo : 1504≤k) (hi : k<1536) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1504) (ws:=[6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,718,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1536 {k : ℕ} (lo : 1536≤k) (hi : k<1568) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1536) (ws:=[2,4,142,2,6,4,2,4,387,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1568 {k : ℕ} (lo : 1568≤k) (hi : k<1600) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1568) (ws:=[15,2,6,4,2,4,22,2,6,4,2,4,62,2,6,4,2,4,10,2,6,4,2,4,399,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1600 {k : ℕ} (lo : 1600≤k) (hi : k<1632) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1600) (ws:=[6,4,2,4,803,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4,38,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1632 {k : ℕ} (lo : 1632≤k) (hi : k<1664) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1632) (ws:=[2,4,26,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1934,2,6,4,2,4,1659,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1664 {k : ℕ} (lo : 1664≤k) (hi : k<1696) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1664) (ws:=[27,2,6,4,2,4,214,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1696 {k : ℕ} (lo : 1696≤k) (hi : k<1728) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1696) (ws:=[6,4,2,4,566,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,134,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1728 {k : ℕ} (lo : 1728≤k) (hi : k<1760) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1728) (ws:=[2,4,1082,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,39,2,6,4,2,4,1762,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1760 {k : ℕ} (lo : 1760≤k) (hi : k<1792) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1760) (ws:=[46,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,554,2,6,4,2,4,447,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1792 {k : ℕ} (lo : 1792≤k) (hi : k<1824) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1792) (ws:=[6,4,2,4,10,2,6,4,2,4,202,2,6,4,2,4,14,2,6,4,2,4,1815,2,6,4,2,4,662,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1824 {k : ℕ} (lo : 1824≤k) (hi : k<1856) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1824) (ws:=[2,4,10,2,6,4,2,4,178,2,6,4,2,4,22,2,6,4,2,4,254,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1856 {k : ℕ} (lo : 1856≤k) (hi : k<1888) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1856) (ws:=[10,2,6,4,2,4,58,2,6,4,2,4,26,2,6,4,2,4,706,2,6,4,2,4,194,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1888 {k : ℕ} (lo : 1888≤k) (hi : k<1920) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1888) (ws:=[6,4,2,4,14,2,6,4,2,4,46,2,6,4,2,4,22,2,6,4,2,4,74,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1920 {k : ℕ} (lo : 1920≤k) (hi : k<1952) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1920) (ws:=[2,4,63,2,6,4,2,4,34,2,6,4,2,4,14,2,6,4,2,4,398,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1952 {k : ℕ} (lo : 1952≤k) (hi : k<1984) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1952) (ws:=[62,2,6,4,2,4,23,2,6,4,2,4,142,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,386,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1984 {k : ℕ} (lo : 1984≤k) (hi : k<2016) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=1984) (ws:=[6,4,2,4,422,2,6,4,2,4,0,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,914,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at2016 {k : ℕ} (lo : 2016≤k) (hi : k<2032) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  apply OMA.Weight257FastRows.lookup (start:=2016) (ws:=[2,4,14,2,6,4,2,4,26,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<2032) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := by
  by_cases cut : k<1024
  · by_cases cut : k<512
    · by_cases cut : k<256
      · by_cases cut : k<128
        · by_cases cut : k<64
          · by_cases cut : k<32
            · exact table991at0 (by omega) (by omega)
            · exact table991at32 (by omega) (by omega)
          · by_cases cut : k<96
            · exact table991at64 (by omega) (by omega)
            · exact table991at96 (by omega) (by omega)
        · by_cases cut : k<192
          · by_cases cut : k<160
            · exact table991at128 (by omega) (by omega)
            · exact table991at160 (by omega) (by omega)
          · by_cases cut : k<224
            · exact table991at192 (by omega) (by omega)
            · exact table991at224 (by omega) (by omega)
      · by_cases cut : k<384
        · by_cases cut : k<320
          · by_cases cut : k<288
            · exact table991at256 (by omega) (by omega)
            · exact table991at288 (by omega) (by omega)
          · by_cases cut : k<352
            · exact table991at320 (by omega) (by omega)
            · exact table991at352 (by omega) (by omega)
        · by_cases cut : k<448
          · by_cases cut : k<416
            · exact table991at384 (by omega) (by omega)
            · exact table991at416 (by omega) (by omega)
          · by_cases cut : k<480
            · exact table991at448 (by omega) (by omega)
            · exact table991at480 (by omega) (by omega)
    · by_cases cut : k<768
      · by_cases cut : k<640
        · by_cases cut : k<576
          · by_cases cut : k<544
            · exact table991at512 (by omega) (by omega)
            · exact table991at544 (by omega) (by omega)
          · by_cases cut : k<608
            · exact table991at576 (by omega) (by omega)
            · exact table991at608 (by omega) (by omega)
        · by_cases cut : k<704
          · by_cases cut : k<672
            · exact table991at640 (by omega) (by omega)
            · exact table991at672 (by omega) (by omega)
          · by_cases cut : k<736
            · exact table991at704 (by omega) (by omega)
            · exact table991at736 (by omega) (by omega)
      · by_cases cut : k<896
        · by_cases cut : k<832
          · by_cases cut : k<800
            · exact table991at768 (by omega) (by omega)
            · exact table991at800 (by omega) (by omega)
          · by_cases cut : k<864
            · exact table991at832 (by omega) (by omega)
            · exact table991at864 (by omega) (by omega)
        · by_cases cut : k<960
          · by_cases cut : k<928
            · exact table991at896 (by omega) (by omega)
            · exact table991at928 (by omega) (by omega)
          · by_cases cut : k<992
            · exact table991at960 (by omega) (by omega)
            · exact table991at992 (by omega) (by omega)
  · by_cases cut : k<1536
    · by_cases cut : k<1280
      · by_cases cut : k<1152
        · by_cases cut : k<1088
          · by_cases cut : k<1056
            · exact table991at1024 (by omega) (by omega)
            · exact table991at1056 (by omega) (by omega)
          · by_cases cut : k<1120
            · exact table991at1088 (by omega) (by omega)
            · exact table991at1120 (by omega) (by omega)
        · by_cases cut : k<1216
          · by_cases cut : k<1184
            · exact table991at1152 (by omega) (by omega)
            · exact table991at1184 (by omega) (by omega)
          · by_cases cut : k<1248
            · exact table991at1216 (by omega) (by omega)
            · exact table991at1248 (by omega) (by omega)
      · by_cases cut : k<1408
        · by_cases cut : k<1344
          · by_cases cut : k<1312
            · exact table991at1280 (by omega) (by omega)
            · exact table991at1312 (by omega) (by omega)
          · by_cases cut : k<1376
            · exact table991at1344 (by omega) (by omega)
            · exact table991at1376 (by omega) (by omega)
        · by_cases cut : k<1472
          · by_cases cut : k<1440
            · exact table991at1408 (by omega) (by omega)
            · exact table991at1440 (by omega) (by omega)
          · by_cases cut : k<1504
            · exact table991at1472 (by omega) (by omega)
            · exact table991at1504 (by omega) (by omega)
    · by_cases cut : k<1792
      · by_cases cut : k<1664
        · by_cases cut : k<1600
          · by_cases cut : k<1568
            · exact table991at1536 (by omega) (by omega)
            · exact table991at1568 (by omega) (by omega)
          · by_cases cut : k<1632
            · exact table991at1600 (by omega) (by omega)
            · exact table991at1632 (by omega) (by omega)
        · by_cases cut : k<1728
          · by_cases cut : k<1696
            · exact table991at1664 (by omega) (by omega)
            · exact table991at1696 (by omega) (by omega)
          · by_cases cut : k<1760
            · exact table991at1728 (by omega) (by omega)
            · exact table991at1760 (by omega) (by omega)
      · by_cases cut : k<1920
        · by_cases cut : k<1856
          · by_cases cut : k<1824
            · exact table991at1792 (by omega) (by omega)
            · exact table991at1824 (by omega) (by omega)
          · by_cases cut : k<1888
            · exact table991at1856 (by omega) (by omega)
            · exact table991at1888 (by omega) (by omega)
        · by_cases cut : k<1984
          · by_cases cut : k<1952
            · exact table991at1920 (by omega) (by omega)
            · exact table991at1952 (by omega) (by omega)
          · by_cases cut : k<2016
            · exact table991at1984 (by omega) (by omega)
            · exact table991at2016 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*2032 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2013711) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<2032,∃w,OMA.Weight257FastRows.row 991 k [7927,1976053] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927,1976053] hp edge least (by omega : p+1<991*2032) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad7927 h) hp).elim
    · exact ((bad1976053 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<230) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<230) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*230 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=410089) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<230,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*230) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at32 {k : ℕ} (lo : 32≤k) (hi : k<40) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[0,2,6,4,2,4,58,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191 {k : ℕ} (h : k<40) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := by
  by_cases cut : k<32
  · exact table8191at0 (by omega) (by omega)
  · exact table8191at32 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*40 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=327639) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have tabulated : ∀ k<40,∃w,OMA.Weight257FastRows.row 8191 k [16381,262111] w := fun _ h => table8191 h
    have small := OMA.Weight257FastRows.window h.r [16381,262111] hp edge least (by omega : p+1<8191*40) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,15,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,10,2,6,4,2,4,75,2,6,4,2,4,58,2,6,4,2,4,14,2,6,4,2,4,47,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,10,2,6,4,2,4,46,2,6,4,2,4,11,2,6,4,2,4,22,2,6,4,2,4,38,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[10,2,6,4,2,4,34,2,6,4,2,4,11,2,6,4,2,4,147,2,6,4,2,4,39,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,1678,2,6,4,2,4,334,2,6,4,2,4,207,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at224 {k : ℕ} (lo : 224≤k) (hi : k<243) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[74,2,6,4,2,4,142,2,6,4,2,4,34,2,6,4,2,4,46]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<243) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table16447at0 (by omega) (by omega)
      · exact table16447at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table16447at64 (by omega) (by omega)
      · exact table16447at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table16447at128 (by omega) (by omega)
      · exact table16447at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table16447at192 (by omega) (by omega)
      · exact table16447at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*243 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3996620) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<243,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*243) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<31) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4,10,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<31) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*31 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4063200) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<31,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*31) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<18) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<18) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*18 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4108013) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<18,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*18) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table262111at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 262111 k [524221] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table262111 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 262111 k [524221] w := by
  exact table262111at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→262111≤d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 262111)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 262111 k [524221] w := fun _ h => table262111 h
    have small := OMA.Weight257FastRows.window h.r [524221] hp edge least (by omega : p+1<262111*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<16) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<16) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4210671) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<16,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*16) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524221at0 {k : ℕ} (lo : 0≤k) (hi : k<8) :
    ∃w,OMA.Weight257FastRows.row 524221 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524221 {k : ℕ} (h : k<8) :
    ∃w,OMA.Weight257FastRows.row 524221 k [] w := by
  exact table524221at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524221≤d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4193767) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524221)).trans (by decide +kernel)
  · have tabulated : ∀ k<8,∃w,OMA.Weight257FastRows.row 524221 k [] w := fun _ h => table524221 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<524221*8) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<8) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<8) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4227127) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<8,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*8) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16447,131071,228223,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow1

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783,8191] [3,5,19,607,4111,7927,16447]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5743158167/5000000000)),
  (31,(10333008263/10000000000)),
  (223,(1256315849/1250000000)),
  (991,(5005050877/5000000000)),
  (1783,(39084603/39062500)),
  (8191,(10001837391/10000000000)),
  (16381,(10000616463/10000000000)),
  (131071,(5000041147/5000000000)),
  (228223,(2000009963/2000000000)),
  (263167,(5000021999/5000000000)),
  (524287,(1000003461/1000000000)),
  (528391,(400000997/400000000)),
  (1048573,(625000971/625000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  exact h.lacks 16447 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<672) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4,82,2,6,4,2,4,335,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at672 {k : ℕ} (lo : 672≤k) (hi : k<704) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=672) (ws:=[2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1142,2,6,4,2,4,26,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at704 {k : ℕ} (lo : 704≤k) (hi : k<736) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=704) (ws:=[34,2,6,4,2,4,86,2,6,4,2,4,10,2,6,4,2,4,422,2,6,4,2,4,122,2,6,4,2,4,1546,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at736 {k : ℕ} (lo : 736≤k) (hi : k<768) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=736) (ws:=[6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,95,2,6,4,2,4,14,2,6,4,2,4,94,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at768 {k : ℕ} (lo : 768≤k) (hi : k<800) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=768) (ws:=[2,4,146,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,538,2,6,4,2,4,46,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at800 {k : ℕ} (lo : 800≤k) (hi : k<832) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=800) (ws:=[14,2,6,4,2,4,10,2,6,4,2,4,1514,2,6,4,2,4,58,2,6,4,2,4,386,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at832 {k : ℕ} (lo : 832≤k) (hi : k<864) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=832) (ws:=[6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,22,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at864 {k : ℕ} (lo : 864≤k) (hi : k<896) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=864) (ws:=[2,4,10,2,6,4,2,4,219,2,6,4,2,4,879,2,6,4,2,4,14,2,6,4,2,4,206,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at896 {k : ℕ} (lo : 896≤k) (hi : k<928) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=896) (ws:=[10,2,6,4,2,4,23,2,6,4,2,4,34,2,6,4,2,4,22,2,6,4,2,4,11,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at928 {k : ℕ} (lo : 928≤k) (hi : k<960) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=928) (ws:=[6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,38,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at960 {k : ℕ} (lo : 960≤k) (hi : k<992) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=960) (ws:=[2,4,27,2,6,4,2,4,14,2,6,4,2,4,975,2,6,4,2,4,22,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at992 {k : ℕ} (lo : 992≤k) (hi : k<1024) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=992) (ws:=[58,2,6,4,2,4,118,2,6,4,2,4,503,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,62,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1024 {k : ℕ} (lo : 1024≤k) (hi : k<1056) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1024) (ws:=[6,4,2,4,214,2,6,4,2,4,23,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1056 {k : ℕ} (lo : 1056≤k) (hi : k<1088) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1056) (ws:=[2,4,38,2,6,4,2,4,15,2,6,4,2,4,46,2,6,4,2,4,10,2,6,4,2,4,254,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1088 {k : ℕ} (lo : 1088≤k) (hi : k<1120) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1088) (ws:=[26,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,27,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1120 {k : ℕ} (lo : 1120≤k) (hi : k<1152) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1120) (ws:=[6,4,2,4,563,2,6,4,2,4,346,2,6,4,2,4,10,2,6,4,2,4,1143,2,6,4,2,4,15,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1152 {k : ℕ} (lo : 1152≤k) (hi : k<1184) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1152) (ws:=[2,4,82,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1184 {k : ℕ} (lo : 1184≤k) (hi : k<1216) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1184) (ws:=[75,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,1538,2,6,4,2,4,46,2,6,4,2,4,34,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1216 {k : ℕ} (lo : 1216≤k) (hi : k<1248) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1216) (ws:=[6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1874,2,6,4,2,4,1239,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1248 {k : ℕ} (lo : 1248≤k) (hi : k<1280) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1248) (ws:=[2,4,11,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,635,2,6,4,2,4,562,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1280 {k : ℕ} (lo : 1280≤k) (hi : k<1312) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1280) (ws:=[11,2,6,4,2,4,10,2,6,4,2,4,35,2,6,4,2,4,178,2,6,4,2,4,14,2,6,4,2,4,22,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1312 {k : ℕ} (lo : 1312≤k) (hi : k<1344) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1312) (ws:=[6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,94,2,6,4,2,4,1198,2,6,4,2,4,58,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1344 {k : ℕ} (lo : 1344≤k) (hi : k<1376) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1344) (ws:=[2,4,10,2,6,4,2,4,118,2,6,4,2,4,15,2,6,4,2,4,982,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1376 {k : ℕ} (lo : 1376≤k) (hi : k<1408) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1376) (ws:=[10,2,6,4,2,4,1383,2,6,4,2,4,14,2,6,4,2,4,62,2,6,4,2,4,26,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1408 {k : ℕ} (lo : 1408≤k) (hi : k<1440) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1408) (ws:=[6,4,2,4,394,2,6,4,2,4,34,2,6,4,2,4,179,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1440 {k : ℕ} (lo : 1440≤k) (hi : k<1472) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1440) (ws:=[2,4,22,2,6,4,2,4,502,2,6,4,2,4,1455,2,6,4,2,4,122,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1472 {k : ℕ} (lo : 1472≤k) (hi : k<1504) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1472) (ws:=[14,2,6,4,2,4,26,2,6,4,2,4,46,2,6,4,2,4,158,2,6,4,2,4,10,2,6,4,2,4,1503,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1504 {k : ℕ} (lo : 1504≤k) (hi : k<1536) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1504) (ws:=[6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,718,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1536 {k : ℕ} (lo : 1536≤k) (hi : k<1568) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1536) (ws:=[2,4,142,2,6,4,2,4,387,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1568 {k : ℕ} (lo : 1568≤k) (hi : k<1600) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1568) (ws:=[15,2,6,4,2,4,22,2,6,4,2,4,62,2,6,4,2,4,10,2,6,4,2,4,399,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1600 {k : ℕ} (lo : 1600≤k) (hi : k<1632) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1600) (ws:=[6,4,2,4,803,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4,38,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1632 {k : ℕ} (lo : 1632≤k) (hi : k<1664) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1632) (ws:=[2,4,26,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1934,2,6,4,2,4,1659,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1664 {k : ℕ} (lo : 1664≤k) (hi : k<1696) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1664) (ws:=[27,2,6,4,2,4,214,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1696 {k : ℕ} (lo : 1696≤k) (hi : k<1728) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1696) (ws:=[6,4,2,4,566,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,134,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1728 {k : ℕ} (lo : 1728≤k) (hi : k<1760) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1728) (ws:=[2,4,1082,2,6,4,2,4,10,2,6,4,2,4,38,2,6,4,2,4,39,2,6,4,2,4,1762,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1760 {k : ℕ} (lo : 1760≤k) (hi : k<1792) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1760) (ws:=[46,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,554,2,6,4,2,4,447,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1792 {k : ℕ} (lo : 1792≤k) (hi : k<1824) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1792) (ws:=[6,4,2,4,10,2,6,4,2,4,202,2,6,4,2,4,14,2,6,4,2,4,1815,2,6,4,2,4,662,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at1824 {k : ℕ} (lo : 1824≤k) (hi : k<1848) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=1824) (ws:=[2,4,10,2,6,4,2,4,178,2,6,4,2,4,22,2,6,4,2,4,254,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<1848) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  by_cases cut : k<928
  · by_cases cut : k<448
    · by_cases cut : k<224
      · by_cases cut : k<96
        · by_cases cut : k<32
          · exact table991at0 (by omega) (by omega)
          · by_cases cut : k<64
            · exact table991at32 (by omega) (by omega)
            · exact table991at64 (by omega) (by omega)
        · by_cases cut : k<160
          · by_cases cut : k<128
            · exact table991at96 (by omega) (by omega)
            · exact table991at128 (by omega) (by omega)
          · by_cases cut : k<192
            · exact table991at160 (by omega) (by omega)
            · exact table991at192 (by omega) (by omega)
      · by_cases cut : k<320
        · by_cases cut : k<256
          · exact table991at224 (by omega) (by omega)
          · by_cases cut : k<288
            · exact table991at256 (by omega) (by omega)
            · exact table991at288 (by omega) (by omega)
        · by_cases cut : k<384
          · by_cases cut : k<352
            · exact table991at320 (by omega) (by omega)
            · exact table991at352 (by omega) (by omega)
          · by_cases cut : k<416
            · exact table991at384 (by omega) (by omega)
            · exact table991at416 (by omega) (by omega)
    · by_cases cut : k<672
      · by_cases cut : k<544
        · by_cases cut : k<480
          · exact table991at448 (by omega) (by omega)
          · by_cases cut : k<512
            · exact table991at480 (by omega) (by omega)
            · exact table991at512 (by omega) (by omega)
        · by_cases cut : k<608
          · by_cases cut : k<576
            · exact table991at544 (by omega) (by omega)
            · exact table991at576 (by omega) (by omega)
          · by_cases cut : k<640
            · exact table991at608 (by omega) (by omega)
            · exact table991at640 (by omega) (by omega)
      · by_cases cut : k<800
        · by_cases cut : k<736
          · by_cases cut : k<704
            · exact table991at672 (by omega) (by omega)
            · exact table991at704 (by omega) (by omega)
          · by_cases cut : k<768
            · exact table991at736 (by omega) (by omega)
            · exact table991at768 (by omega) (by omega)
        · by_cases cut : k<864
          · by_cases cut : k<832
            · exact table991at800 (by omega) (by omega)
            · exact table991at832 (by omega) (by omega)
          · by_cases cut : k<896
            · exact table991at864 (by omega) (by omega)
            · exact table991at896 (by omega) (by omega)
  · by_cases cut : k<1376
    · by_cases cut : k<1152
      · by_cases cut : k<1024
        · by_cases cut : k<960
          · exact table991at928 (by omega) (by omega)
          · by_cases cut : k<992
            · exact table991at960 (by omega) (by omega)
            · exact table991at992 (by omega) (by omega)
        · by_cases cut : k<1088
          · by_cases cut : k<1056
            · exact table991at1024 (by omega) (by omega)
            · exact table991at1056 (by omega) (by omega)
          · by_cases cut : k<1120
            · exact table991at1088 (by omega) (by omega)
            · exact table991at1120 (by omega) (by omega)
      · by_cases cut : k<1248
        · by_cases cut : k<1184
          · exact table991at1152 (by omega) (by omega)
          · by_cases cut : k<1216
            · exact table991at1184 (by omega) (by omega)
            · exact table991at1216 (by omega) (by omega)
        · by_cases cut : k<1312
          · by_cases cut : k<1280
            · exact table991at1248 (by omega) (by omega)
            · exact table991at1280 (by omega) (by omega)
          · by_cases cut : k<1344
            · exact table991at1312 (by omega) (by omega)
            · exact table991at1344 (by omega) (by omega)
    · by_cases cut : k<1600
      · by_cases cut : k<1472
        · by_cases cut : k<1408
          · exact table991at1376 (by omega) (by omega)
          · by_cases cut : k<1440
            · exact table991at1408 (by omega) (by omega)
            · exact table991at1440 (by omega) (by omega)
        · by_cases cut : k<1536
          · by_cases cut : k<1504
            · exact table991at1472 (by omega) (by omega)
            · exact table991at1504 (by omega) (by omega)
          · by_cases cut : k<1568
            · exact table991at1536 (by omega) (by omega)
            · exact table991at1568 (by omega) (by omega)
      · by_cases cut : k<1728
        · by_cases cut : k<1664
          · by_cases cut : k<1632
            · exact table991at1600 (by omega) (by omega)
            · exact table991at1632 (by omega) (by omega)
          · by_cases cut : k<1696
            · exact table991at1664 (by omega) (by omega)
            · exact table991at1696 (by omega) (by omega)
        · by_cases cut : k<1792
          · by_cases cut : k<1760
            · exact table991at1728 (by omega) (by omega)
            · exact table991at1760 (by omega) (by omega)
          · by_cases cut : k<1824
            · exact table991at1792 (by omega) (by omega)
            · exact table991at1824 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*1848 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1831367) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<1848,∃w,OMA.Weight257FastRows.row 991 k [7927] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927] hp edge least (by omega : p+1<991*1848) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,14,2,6,4,2,4,122,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,382,2,6,4,2,4,86,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at224 {k : ℕ} (lo : 224≤k) (hi : k<226) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[15,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<226) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<128
  · by_cases cut : k<64
    · by_cases cut : k<32
      · exact table1783at0 (by omega) (by omega)
      · exact table1783at32 (by omega) (by omega)
    · by_cases cut : k<96
      · exact table1783at64 (by omega) (by omega)
      · exact table1783at96 (by omega) (by omega)
  · by_cases cut : k<192
    · by_cases cut : k<160
      · exact table1783at128 (by omega) (by omega)
      · exact table1783at160 (by omega) (by omega)
    · by_cases cut : k<224
      · exact table1783at192 (by omega) (by omega)
      · exact table1783at224 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*226 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=402957) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<226,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*226) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table8191 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 8191 k [16381] w := by
  exact table8191at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=32763) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 8191 k [16381] w := fun _ h => table8191 h
    have small := OMA.Weight257FastRows.window h.r [16381] hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,362,2,6,4,2,4,14,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,23,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,1366,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,146,2,6,4,2,4,62,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,122,2,6,4,2,4,1018,2,6,4,2,4,82,2,6,4,2,4,10,2,6,4,2,4,74,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[466,2,6,4,2,4,14,2,6,4,2,4,1966,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,626,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4,95,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381at192 {k : ℕ} (lo : 192≤k) (hi : k<204) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,195,2,6,4,2,4,11,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16381 {k : ℕ} (h : k<204) :
    ∃w,OMA.Weight257FastRows.row 16381 k [] w := by
  by_cases cut : k<96
  · by_cases cut : k<32
    · exact table16381at0 (by omega) (by omega)
    · by_cases cut : k<64
      · exact table16381at32 (by omega) (by omega)
      · exact table16381at64 (by omega) (by omega)
  · by_cases cut : k<160
    · by_cases cut : k<128
      · exact table16381at96 (by omega) (by omega)
      · exact table16381at128 (by omega) (by omega)
    · by_cases cut : k<192
      · exact table16381at160 (by omega) (by omega)
      · exact table16381at192 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16381∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16381≤d) :
    A 16381*W tbl p ≤ W tbl 16381 := by
  by_cases far : 16381*204 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3341723) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16381)).trans (by decide +kernel)
  · have tabulated : ∀ k<204,∃w,OMA.Weight257FastRows.row 16381 k [] w := fun _ h => table16381 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16381*204) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<26) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2,4,26,2,6,4,2,4,15,2,6,4,2,4,622,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<26) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*26 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3407845) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<26,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*26) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<15) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,15]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<15) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*15 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3423344) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<15,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*15) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<13) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214,2,6,4,2,4,10,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<13) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3421170) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<13,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*13) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,0]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table524287 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := by
  exact table524287at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 524287 k [1048573] w := fun _ h => table524287 h
    have small := OMA.Weight257FastRows.window h.r [1048573] hp edge least (by omega : p+1<524287*3) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391at0 {k : ℕ} (lo : 0≤k) (hi : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table528391 {k : ℕ} (h : k<7) :
    ∃w,OMA.Weight257FastRows.row 528391 k [] w := by
  exact table528391at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3698736) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have tabulated : ∀ k<7,∃w,OMA.Weight257FastRows.row 528391 k [] w := fun _ h => table528391 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<528391*7) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1048573 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 1048573 k [] w := by
  exact table1048573at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=4194291) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 1048573 k [] w := fun _ h => table1048573 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<1048573*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,8191,16381,131071,228223,263167,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step8191 h hp edge least
      · exact step16381 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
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
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow2

/- A dyadic-source forest certificate for a subcase at 257-weight 44.
The interval checking uses explicit small-prime and proper-factor witnesses.
Path-weight generation adapts OMA.Weight257Strong and its generator. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257ColorRow3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := OMA.Weight257SourceCap.Known44 P [7,31,223,991,1783] [3,5,19,607,4111,7927,8191]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11486339753/10000000000)),
  (31,(10333029331/10000000000)),
  (223,(10050547283/10000000000)),
  (991,(2502530541/2500000000)),
  (1783,(625354923/625000000)),
  (16447,(10000634403/10000000000)),
  (131071,(10000102683/10000000000)),
  (228223,(10000070203/10000000000)),
  (263167,(10000064387/10000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad7927 {P} (h : H P) : 7927∉P := by
  exact h.lacks 7927 (by decide)
set_option maxRecDepth 20000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 20000 in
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
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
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
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,0,2,6,4,2,4,15,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[38,2,6,4,2,4,39,2,6,4,2,4,14,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,63,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,158,2,6,4,2,4,26,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,15,2,6,4,2,4,46,2,6,4,2,4,134,2,6,4,2,4,10,2,6,4,2,4,22,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[14,2,6,4,2,4,74,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,26,2,6,4,2,4,159,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at160 {k : ℕ} (lo : 160≤k) (hi : k<192) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=160) (ws:=[6,4,2,4,83,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at192 {k : ℕ} (lo : 192≤k) (hi : k<224) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=192) (ws:=[2,4,34,2,6,4,2,4,94,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,219,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at224 {k : ℕ} (lo : 224≤k) (hi : k<256) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=224) (ws:=[278,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,46,2,6,4,2,4,358,2,6,4,2,4,14,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at256 {k : ℕ} (lo : 256≤k) (hi : k<288) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=256) (ws:=[6,4,2,4,38,2,6,4,2,4,10,2,6,4,2,4,206,2,6,4,2,4,62,2,6,4,2,4,862,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at288 {k : ℕ} (lo : 288≤k) (hi : k<320) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=288) (ws:=[2,4,118,2,6,4,2,4,10,2,6,4,2,4,303,2,6,4,2,4,26,2,6,4,2,4,315,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at320 {k : ℕ} (lo : 320≤k) (hi : k<352) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=320) (ws:=[22,2,6,4,2,4,10,2,6,4,2,4,146,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,11,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at352 {k : ℕ} (lo : 352≤k) (hi : k<384) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=352) (ws:=[6,4,2,4,10,2,6,4,2,4,122,2,6,4,2,4,47,2,6,4,2,4,38,2,6,4,2,4,14,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at384 {k : ℕ} (lo : 384≤k) (hi : k<416) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=384) (ws:=[2,4,10,2,6,4,2,4,15,2,6,4,2,4,34,2,6,4,2,4,298,2,6,4,2,4,11,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at416 {k : ℕ} (lo : 416≤k) (hi : k<448) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=416) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,215,2,6,4,2,4,15,2,6,4,2,4,542,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at448 {k : ℕ} (lo : 448≤k) (hi : k<480) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=448) (ws:=[6,4,2,4,22,2,6,4,2,4,459,2,6,4,2,4,14,2,6,4,2,4,58,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at480 {k : ℕ} (lo : 480≤k) (hi : k<512) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=480) (ws:=[2,4,94,2,6,4,2,4,38,2,6,4,2,4,27,2,6,4,2,4,34,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at512 {k : ℕ} (lo : 512≤k) (hi : k<544) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=512) (ws:=[134,2,6,4,2,4,22,2,6,4,2,4,263,2,6,4,2,4,866,2,6,4,2,4,10,2,6,4,2,4,26,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at544 {k : ℕ} (lo : 544≤k) (hi : k<576) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=544) (ws:=[6,4,2,4,14,2,6,4,2,4,555,2,6,4,2,4,11,2,6,4,2,4,10,2,6,4,2,4,23,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at576 {k : ℕ} (lo : 576≤k) (hi : k<608) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=576) (ws:=[2,4,74,2,6,4,2,4,22,2,6,4,2,4,14,2,6,4,2,4,10,2,6,4,2,4,34,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at608 {k : ℕ} (lo : 608≤k) (hi : k<640) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=608) (ws:=[922,2,6,4,2,4,166,2,6,4,2,4,26,2,6,4,2,4,10,2,6,4,2,4,14,2,6,4,2,4,23,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991at640 {k : ℕ} (lo : 640≤k) (hi : k<645) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  apply OMA.Weight257FastRows.lookup (start:=640) (ws:=[6,4,2,4,58]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table991 {k : ℕ} (h : k<645) :
    ∃w,OMA.Weight257FastRows.row 991 k [7927] w := by
  by_cases cut : k<320
  · by_cases cut : k<160
    · by_cases cut : k<64
      · by_cases cut : k<32
        · exact table991at0 (by omega) (by omega)
        · exact table991at32 (by omega) (by omega)
      · by_cases cut : k<96
        · exact table991at64 (by omega) (by omega)
        · by_cases cut : k<128
          · exact table991at96 (by omega) (by omega)
          · exact table991at128 (by omega) (by omega)
    · by_cases cut : k<224
      · by_cases cut : k<192
        · exact table991at160 (by omega) (by omega)
        · exact table991at192 (by omega) (by omega)
      · by_cases cut : k<256
        · exact table991at224 (by omega) (by omega)
        · by_cases cut : k<288
          · exact table991at256 (by omega) (by omega)
          · exact table991at288 (by omega) (by omega)
  · by_cases cut : k<480
    · by_cases cut : k<384
      · by_cases cut : k<352
        · exact table991at320 (by omega) (by omega)
        · exact table991at352 (by omega) (by omega)
      · by_cases cut : k<416
        · exact table991at384 (by omega) (by omega)
        · by_cases cut : k<448
          · exact table991at416 (by omega) (by omega)
          · exact table991at448 (by omega) (by omega)
    · by_cases cut : k<576
      · by_cases cut : k<512
        · exact table991at480 (by omega) (by omega)
        · by_cases cut : k<544
          · exact table991at512 (by omega) (by omega)
          · exact table991at544 (by omega) (by omega)
      · by_cases cut : k<608
        · exact table991at576 (by omega) (by omega)
        · by_cases cut : k<640
          · exact table991at608 (by omega) (by omega)
          · exact table991at640 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step991 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 991∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→991≤d) :
    A 991*W tbl p ≤ W tbl 991 := by
  by_cases far : 991*645 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=639194) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 991)).trans (by decide +kernel)
  · have tabulated : ∀ k<645,∃w,OMA.Weight257FastRows.row 991 k [7927] w := fun _ h => table991 h
    have small := OMA.Weight257FastRows.window h.r [7927] hp edge least (by omega : p+1<991*645) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad7927 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2,6,4,2,4,34,2,6,4,2,4,218,2,6,4,2,4,26,2,6,4,2,4,302,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at32 {k : ℕ} (lo : 32≤k) (hi : k<64) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[10,2,6,4,2,4,14,2,6,4,2,4,38,2,6,4,2,4,118,2,6,4,2,4,22,2,6,4,2,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at64 {k : ℕ} (lo : 64≤k) (hi : k<96) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=64) (ws:=[6,4,2,4,526,2,6,4,2,4,75,2,6,4,2,4,14,2,6,4,2,4,87,2,6,4,2,4,10,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at96 {k : ℕ} (lo : 96≤k) (hi : k<128) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=96) (ws:=[2,4,26,2,6,4,2,4,214,2,6,4,2,4,34,2,6,4,2,4,59,2,6,4,2,4,10,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783at128 {k : ℕ} (lo : 128≤k) (hi : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  apply OMA.Weight257FastRows.lookup (start:=128) (ws:=[0,2,6,4,2,4,135,2,6,4,2,4,46,2,6,4,2,4,147,2,6,4,2,4,10,2,6,4,2,4,38,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table1783 {k : ℕ} (h : k<160) :
    ∃w,OMA.Weight257FastRows.row 1783 k [228223] w := by
  by_cases cut : k<64
  · by_cases cut : k<32
    · exact table1783at0 (by omega) (by omega)
    · exact table1783at32 (by omega) (by omega)
  · by_cases cut : k<96
    · exact table1783at64 (by omega) (by omega)
    · by_cases cut : k<128
      · exact table1783at96 (by omega) (by omega)
      · exact table1783at128 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1783 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1783∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1783≤d) :
    A 1783*W tbl p ≤ W tbl 1783 := by
  by_cases far : 1783*160 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=285279) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1783)).trans (by decide +kernel)
  · have tabulated : ∀ k<160,∃w,OMA.Weight257FastRows.row 1783 k [228223] w := fun _ h => table1783 h
    have small := OMA.Weight257FastRows.window h.r [228223] hp edge least (by omega : p+1<1783*160) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at0 {k : ℕ} (lo : 0≤k) (hi : k<32) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,14,2,6,4,2,4,10,2,6,4,2,4,15,2,6,4,2,4,26,2,6,4,2,4,27,2,6,4,2,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447at32 {k : ℕ} (lo : 32≤k) (hi : k<47) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=32) (ws:=[34,2,6,4,2,4,10,2,6,4,2,4,14,2,6]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table16447 {k : ℕ} (h : k<47) :
    ∃w,OMA.Weight257FastRows.row 16447 k [] w := by
  by_cases cut : k<32
  · exact table16447at0 (by omega) (by omega)
  · exact table16447at32 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*47 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=773008) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have tabulated : ∀ k<47,∃w,OMA.Weight257FastRows.row 16447 k [] w := fun _ h => table16447 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<16447*47) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071at0 {k : ℕ} (lo : 0≤k) (hi : k<6) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,22,2,6,4]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table131071 {k : ℕ} (h : k<6) :
    ∃w,OMA.Weight257FastRows.row 131071 k [] w := by
  exact table131071at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=786425) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have tabulated : ∀ k<6,∃w,OMA.Weight257FastRows.row 131071 k [] w := fun _ h => table131071 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<131071*6) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223at0 {k : ℕ} (lo : 0≤k) (hi : k<4) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,10,2]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table228223 {k : ℕ} (h : k<4) :
    ∃w,OMA.Weight257FastRows.row 228223 k [] w := by
  exact table228223at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step228223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 228223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→228223≤d) :
    A 228223*W tbl p ≤ W tbl 228223 := by
  by_cases far : 228223*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=912891) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 228223)).trans (by decide +kernel)
  · have tabulated : ∀ k<4,∃w,OMA.Weight257FastRows.row 228223 k [] w := fun _ h => table228223 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<228223*4) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167at0 {k : ℕ} (lo : 0≤k) (hi : k<3) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  apply OMA.Weight257FastRows.lookup (start:=0) (ws:=[1,4,214]) (by decide +kernel) lo
  exact hi

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem table263167 {k : ℕ} (h : k<3) :
    ∃w,OMA.Weight257FastRows.row 263167 k [] w := by
  exact table263167at0 (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=789500) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have tabulated : ∀ k<3,∃w,OMA.Weight257FastRows.row 263167 k [] w := fun _ h => table263167 h
    have small := OMA.Weight257FastRows.window h.r [] hp edge least (by omega : p+1<263167*3) (by decide) tabulated
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a)
    (bal : (2^a+1)*2^353*(∏p∈P,(p+1))=2^(a+1)*257^44*(∏p∈P,p)) : False := by
  have final := OMA.Weight257SourceCap.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) pr ha bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,991,1783,16447,131071,228223,263167] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step991 h hp edge least
      · exact step1783 h hp edge least
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least
      · exact step228223 h hp edge least
      · exact step263167 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257SourceCap.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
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
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257ColorRow3

/- The dyadic source at weight 44 cannot reach its required abundancy.
The four independently checked forest bounds split on 7927, 8191 and
16447 and count large dyadic and mixed roots through the uniform tail. -/
namespace OMA.Weight257No44
open Finset Weight257Strong Weight257Bands Weight257SmallCases Weight257SourceCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

/- The numeric target comes directly from the two integer balance equations. -/
set_option maxRecDepth 8192 in
theorem reject_source {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (r : Rules (X∪Y))
    (pr : ∀p∈X,p.Prime ∧ p≠2) (ha : 32≤a)
    (set : fixed∩X={7,31,223}) (no607 : 607∉X∪Y) (m991 : 991∈X) (p1783 : 1783∈X∪Y) : False := by
  have inP {p : ℕ} (hp : p∈X) : p∈X∪Y := mem_union_left _ hp
  have rx : Rules X := {
    prime := s.xp
    outside := fun h => r.outside (inP h)
    child := fun {p c} hp => child s.xp s.left hp
    same := fun {p q c} hp hq => r.same (inP hp) (inP hq)
    square := fun {p c} hp => r.square (inP hp)
    three := fun {p} hp => r.three (inP hp)
    light := fun S hS => r.light S (fun _ h => inP (hS h)) }
  have log : (257^44:ℕ).log2=352 := by decide +kernel
  obtain ⟨order,exp,_⟩ := dyadic_index (fun p h => (s.xp p h).pos) (fun p h => (s.yp p h).pos)
    s.left s.right s.two s.odd
  rw [log] at order exp
  have powers : i+353=a+1 := by omega
  have bal : (2^a+1)*2^353*(∏p∈X,(p+1))=2^(a+1)*257^44*(∏p∈X,p) := calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*2^353 := by ring
    _ = (2^i*2^353)*257^44*(∏p∈X,p) := by rw [s.left]; ring
    _ = _ := by rw [←pow_add,powers]
  have target : weight 44=(257^44/2^352:ℚ) := by decide +kernel
  have strict (S : Finset ℕ) (sub : S⊆X) : (∏p∈S,A p)<(257^44/2^352:ℚ) := by
    have eq : (∏p∈S,A p)=mass S := by
      apply prod_congr rfl
      intro p hp
      have pos : (0:ℚ)<p := by exact_mod_cast (s.xp _ (sub hp)).pos
      unfold A quota
      field_simp
    rw [eq,←target]
    exact (source_caps s).1 S sub
  have good {p : ℕ} (hp : p∈({7,31,223}:Finset ℕ)) : p∈X := by
    rw [←set] at hp
    exact (mem_inter.mp hp).2
  have bad {p : ℕ} (pf : p∈fixed) (hp : p∉({7,31,223}:Finset ℕ)) : p∉X := by
    rw [←set] at hp
    exact fun h => hp (mem_inter.mpr ⟨pf,h⟩)
  have m7 := good (p:=7) (by decide)
  have m31 := good (p:=31) (by decide)
  have m223 := good (p:=223) (by decide)
  have n3 := bad (p:=3) (by decide) (by decide)
  have n5 := bad (p:=5) (by decide) (by decide)
  have n19 := bad (p:=19) (by decide) (by decide)
  have n607 (h : 607∈X) := no607 (inP h)
  have m1783 : 1783∈X := (same_side s p1783 (c:=223) (by decide) (by decide)
    (by decide) (by decide)).mpr m223
  have n4111 (h : 4111∈X) : False := by
    have b := strict {7,31,223,991,1783,4111} (by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
    exact (not_le_of_gt b) (by decide +kernel)
  by_cases m7927 : 7927∈X
  · apply Weight257ColorRow0.reject (P:=X) ?_ pr ha bal
    refine ⟨⟨rx,?_,?_⟩,strict⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  · by_cases m8191 : 8191∈X
    · by_cases m16447 : 16447∈X
      · apply Weight257ColorRow1.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · apply Weight257ColorRow2.reject (P:=X) ?_ pr ha bal
        refine ⟨⟨rx,?_,?_⟩,strict⟩
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · apply Weight257ColorRow3.reject (P:=X) ?_ pr ha bal
      refine ⟨⟨rx,?_,?_⟩,strict⟩
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

/- The union balance supplies 1783 from its already checked forest
certificate. Only source data and the 607/991 disjunction are needed. -/
set_option maxRecDepth 8192 in
theorem no_44 {a e i i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i 44 i' j' X Y) (prime : ∀p∈X∪Y,p.Prime ∧ p≠2)
    (no257 : 257∉X∪Y) (ha : 32≤a) (he : 32≤e)
    (extra : 607∈X∪Y ∨ 991∈X∪Y)
    (full : (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p)) : False := by
  obtain ⟨_,set,no607,m991⟩ := only_44 s (by decide) extra
  have r := buildRules prime no257 (s.supp (by decide : 5∈fixed)) full
  have m1783 : 1783∈X∪Y := by
    by_contra no
    apply OMA.Weight257Branch11.reject (P:=X∪Y) ?_ prime ha he full
    refine ⟨r,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact mem_union_left _ m991 | exact s.supp (by decide)
    · simpa using no
  exact reject_source s r (fun p hp => prime p (mem_union_left _ hp)) ha set no607 m991 m1783

end OMA.Weight257No44

#print axioms OMA.Weight257No44.no_44
