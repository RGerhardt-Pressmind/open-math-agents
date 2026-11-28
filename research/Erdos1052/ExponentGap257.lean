import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

/-!
# The dyadic exponent gap for unitary-perfect integers with repeated prime 257

If 257 is the sole repeated odd prime of n and a = v₂(n) ≥ 24, then a ≥ 352.
If 5 divides n and a is 8 modulo 16, then a ≥ 360. Both conclusions are
independent of the parity of the exponent of 257. See `Tree257.at_least_360`.

The forced six-prime prefix from a ≥ 24 is @parton69's `forced257`, commit
86bee282fa3c169571575977f26d82a06a22b0fc in parton69/open-math-agents.
It builds on @SlipstreamAI, @physbuzz and the public project's factor-graph
proofs. We then split the two source products, test the eight allocations of
three indivisible prime chains using exact rational bounds, and rule out a=8
using the finite dyadic budget and the strict abundancy required for perfection.
-/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

/-
# Forced simple components for the exceptional repeated prime 257

For a unitary perfect number with sole repeated odd prime 257 and two-adic valuation
at least 24, six exact finite certificates force 3, 5, 7, 19, 31, and 223 and exclude 13.
There is no upper bound on the exponent of 257 or the number or size of the simple primes.

Credit: @parton69, Codex, gpt-6.2-astra, CurioSAI Lab. The charging of prime-successor
paths follows the registered Graham-weight reductions and @SlipstreamAI's fixed-core
checker in PR #40220. The two-parameter tail bound, the unlimited exceptional exponent,
and the six certificates are new. The capped smooth generator is by our team's
literature and formalization agent. @edwardmcmurray's independent PR #42866 identified
the three exceptional-prime cases. This file does not require its unmerged results.
-/

namespace OMA.UnitarySearch

/-- Enumerate p-powers up to both an absolute size limit and an exponent limit. -/
def cappedPowers (p hi cap : ℕ) : List ℕ :=
  (List.range (min cap (Nat.log p hi) + 1)).map (p ^ ·)

theorem cappedPowers_complete {p hi cap e : ℕ} (hp : 1 < p)
    (he : e ≤ cap) (hu : p^e ≤ hi) : p^e ∈ cappedPowers p hi cap := by
  exact List.mem_map.mpr ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le
    (le_min he (Nat.le_log_of_pow_le hp hu))),rfl⟩

def smoothCapped (cap : ℕ → ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, hi => (cappedPowers p hi (cap p)).flatMap fun u =>
      (smoothCapped cap ps (hi / u)).map (u * ·)

theorem smoothCapped_complete {F : List ℕ} {cap : ℕ → ℕ} {x hi : ℕ}
    (hx : 0 < x) (hu : x ≤ hi) (hs : ∀ p, p.Prime → p ∣ x → p ∈ F)
    (hc : ∀ p ∈ F, x.factorization p ≤ cap p) : x ∈ smoothCapped cap F hi := by
  induction F generalizing x hi with
  | nil =>
      have hx1 : x=1 := by
        by_contra h
        obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h
        simpa using hs p hp hpx
      simp [smoothCapped,hx1]
  | cons p ps ih =>
      let u := p ^ x.factorization p
      let v := x / u
      have huv : u*v=x := Nat.ordProj_mul_ordCompl_eq_self x p
      have hv : 0<v := Nat.ordCompl_pos p hx.ne'
      have hvx : v ∣ x := Nat.ordCompl_dvd x p
      have hsup (r : ℕ) (hr : r.Prime) (hrv : r ∣ v) : r ∈ ps := by
        rcases List.mem_cons.mp (hs r hr (hrv.trans hvx)) with he | h
        · subst r
          exact (Nat.not_dvd_ordCompl hr hx.ne' hrv).elim
        · exact h
      have hu1 : 0<u := Nat.ordProj_pos x p
      have hub : u ≤ hi := (Nat.ordProj_le p hx.ne').trans hu
      have hmem : u ∈ cappedPowers p hi (cap p) := by
        by_cases hp : p.Prime
        · exact cappedPowers_complete hp.one_lt (hc p (by simp)) hub
        · have he : x.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega),by simp [u,he]⟩
      refine List.mem_flatMap.mpr ⟨u,hmem,List.mem_map.mpr ⟨v,ih hv ?_ hsup ?_,huv⟩⟩
      · exact (Nat.le_div_iff_mul_le hu1).mpr (by simpa [mul_comm,huv] using hu)
      · intro r hr
        exact ((Nat.factorization_le_iff_dvd hv.ne' hx.ne').mpr hvx r).trans
          (hc r (List.mem_cons_of_mem p hr))

end OMA.UnitarySearch

/- Tail estimate for roots of successor chains whose prime support is contained in {2,z}. -/
namespace OMA.UnitaryForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg tail_bound)

def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)

theorem pure_tail {z N J : ℕ} (hz : 4 ≤ z) (hN : 4 ≤ N) (hJ : 1 ≤ J) (L : Finset ℕ)
    (hge : ∀ q ∈ L, N ≤ q)
    (hl : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q + 1 = 2^k * z^j) :
    ∏ q ∈ L, B q ≤ (((N : ℚ) + 1) / (N - 3))^J * ((z : ℚ)^J / (z^J - 3)) := by
  classical
  choose! K E hK hKE using hl
  let S := L.filter (fun q => E q < J)
  let T := L.filter (fun q => ¬ E q < J)
  have hnonneg (q : ℕ) (hq : q ∈ L) : 0 ≤ B q :=
    B_nonneg (by have := hge q hq; omega)
  have hNq : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have hT : ∏ q ∈ T, B q ≤ (z : ℚ)^J / (z^J - 3) := by
    apply zleaf_bound hz J hJ
    intro q hq
    obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
    exact ⟨K q, E q, hK q hqL, by omega, hKE q hqL⟩
  have hS : ∏ q ∈ S, B q ≤ (((N : ℚ) + 1) / (N - 3))^J := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := E) (t := Finset.range J)
       (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    calc _ ≤ ∏ _j ∈ Finset.range J, (((N : ℚ) + 1) / (N - 3)) := by
          apply Finset.prod_le_prod
          · intro j hj
            apply Finset.prod_nonneg
            intro p hp
            exact hnonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          · intro j hj
            apply tail_bound _ _ N rfl hN
            · intro p hp
              exact hge p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            · intro p hp q hq hpq
              obtain ⟨hpS,hpj⟩ := Finset.mem_filter.mp hp
              obtain ⟨hqS,hqj⟩ := Finset.mem_filter.mp hq
              have h1 := hKE p (Finset.mem_filter.mp hpS).1
              have h2 := hKE q (Finset.mem_filter.mp hqS).1
              rw [hpj] at h1
              rw [hqj] at h2
              have hk : K p < K q := by
                by_contra! h
                have := Nat.mul_le_mul_right (z^j) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
                omega
              have hh := Nat.mul_le_mul_right (z^j)
                (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hk))
              rw [pow_succ, mul_right_comm, ← h1] at hh
              omega
         _ = _ := by rw [Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => E q < J)]
  exact mul_le_mul hS hT (Finset.prod_nonneg fun p hp => hnonneg p (Finset.mem_filter.mp hp).1)
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)

end OMA.UnitaryForest

/- Weighted successor-forest estimates. The path charging argument adapts the finite-state
procedure of @SlipstreamAI (#40220) to an unbounded exponent at the exceptional odd prime. -/
namespace OMA.UnitaryForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_mul_pow_of_odd_primes_eq)

def weight (p : ℕ) : ℚ := 1 + 1/(p : ℚ)
def opens (X : List ℕ) : List ℕ := X.filter (fun c => X.all fun q => (q+1)%c != 0)
def score (X : List ℕ) : ℚ := (X.map weight).prod

structure Ctx (P : Finset ℕ) (z : ℕ) : Prop where
  hz : z.Prime
  big : 4 ≤ z
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  close : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, c ∣ p+1 → c ∈ P
  unique : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q
  square : ∀ c, c.Prime → c ≠ 2 → c ≠ z → ∀ p ∈ P, ¬ c*c ∣ p+1

structure St (P : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop where
  subset : ∀ p ∈ X, p ∈ P
  nd : X.Nodup
  complete : ∀ p ∈ P, p<N → p ∈ X

theorem open_of_child {P : Finset ℕ} {z N : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) {c p : ℕ} (hcx : c ∈ X) (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ z)
    (hp : p ∈ P) (hpx : p ∉ X) (hd : c ∣ p+1) : c ∈ opens X := by
  apply List.mem_filter.mpr
  refine ⟨hcx, List.all_eq_true.mpr ?_⟩
  intro q hq
  simp only [bne_iff_ne]
  exact fun h => hpx ((C.unique c hc hc2 hcz p hp q (S.subset q hq) hd
    (Nat.dvd_of_mod_eq_zero h)) ▸ hq)

theorem rem_bound {P : Finset ℕ} {z N J : ℕ} (C : Ctx P z) {X : List ℕ}
    (S : St P X N) (hN : 4 ≤ N) (hJ : 1 ≤ J) :
    ∏ p ∈ P.filter (fun p => p ∉ X), weight p ≤
      B N ^ (opens X).length * ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3))) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({z} : Finset ℕ)
  let Q := P.filter (fun p => p ∉ X)
  have inP {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).1
  have outX {q : ℕ} (hq : q ∈ Q) := (Finset.mem_filter.mp hq).2
  have bigQ {q : ℕ} (hq : q ∈ Q) : N ≤ q := by
    by_contra! h
    exact outX hq (S.complete _ (inP hq) h)
  have child {p : ℕ} (hp : p ∈ Q) (h1 : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ z ∧ g p ∈ P ∧ 2*g p ≤ p+1 := by
    obtain ⟨hc,h2,hz⟩ := (hg p).2.2.1 h1
    have hz' : g p ≠ z := fun h => hz (Finset.mem_singleton.mpr h)
    exact ⟨hc,h2,hz', C.close _ hc h2 hz' _ (inP hp) (hg p).1,
      two_mul_le hc h2 (C.primes _ (inP hp)).1 (C.primes _ (inP hp)).2 (hg p).1⟩
  have nonone {p : ℕ} (hp : g p ∈ Q) : g p ≠ 1 := (C.primes _ (inP hp)).1.ne_one
  have path := path_bound g B Q.card Q rfl
    (fun q hq => (C.primes q (inP hq)).1.pos)
    (fun q hq hgp => by have hc := child hq (nonone hgp); have := hc.1.two_le; omega)
    (fun p hp q hq hgp he => by
      obtain ⟨hc,h2,hz,-⟩ := child hp (nonone hgp)
      exact C.unique _ hc h2 hz _ (inP hp) _ (inP hq) (hg p).1 (he ▸ (hg q).1))
    (fun q hq => one_add_le_B (C.primes _ (inP hq)).1.two_le)
    (fun q hq hgp => by
      obtain ⟨hc,-,-,-,h2⟩ := child hq (nonone hgp)
      exact B_step hc.two_le h2)
  let R := Q.filter (fun q => g q ∉ Q)
  let A := R.filter (fun q => g q ≠ 1)
  let F := R.filter (fun q => ¬g q ≠ 1)
  have inQ {q : ℕ} (hq : q ∈ R) := (Finset.mem_filter.mp hq).1
  have childOpen {q : ℕ} (hq : q ∈ A) : g q ∈ opens X := by
    obtain ⟨hr,h1⟩ := Finset.mem_filter.mp hq
    have hqQ := inQ hr
    obtain ⟨hc,h2,hz,hp,-⟩ := child hqQ h1
    have hx : g q ∈ X := by
      by_contra h
      exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact open_of_child C S hx hc h2 hz (inP hqQ) (outX hqQ) (hg q).1
  have hcard : A.card ≤ (opens X).length := by
    apply (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans
      (List.toFinset_card_le _)
    · intro q hq
      exact List.mem_toFinset.mpr (childOpen hq)
    · intro p hp q hq he
      obtain ⟨hpR,h1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqR,-⟩ := Finset.mem_filter.mp hq
      obtain ⟨hc,h2,hz,-⟩ := child (inQ hpR) h1
      exact C.unique _ hc h2 hz _ (inP (inQ hpR)) _ (inP (inQ hqR)) (hg p).1 (he ▸ (hg q).1)
  have hBN : 1 ≤ B N := by
    have : (4 : ℚ) ≤ N := by exact_mod_cast hN
    rw [B,le_div_iff₀ (by linarith)]
    linarith
  have hA : ∏ q ∈ A, B q ≤ B N^(opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN hcard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro q hq
      exact B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos
    · intro q hq
      exact B_anti (by omega) (bigQ (inQ (Finset.mem_filter.mp hq).1))
  have hF := pure_tail C.big hN hJ F (fun q hq => bigQ (inQ (Finset.mem_filter.mp hq).1)) (by
    intro q hq
    obtain ⟨hqR,h1⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=z) (M:=q+1) (by omega)
      (fun c hc hc2 hd => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp h1) c hc hc2 hd))
    refine ⟨k,j,?_,he⟩
    by_contra! h
    have hk : k=0 := by omega
    rw [hk,pow_zero,one_mul] at he
    have hodd := (C.primes _ (inP (inQ hqR))).1.odd_of_ne_two (C.primes _ (inP (inQ hqR))).2
    have hzo := (C.hz.odd_of_ne_two (by have := C.big; omega)).pow (n:=j)
    obtain ⟨u,hu⟩ := hodd
    obtain ⟨v,hv⟩ := hzo
    omega)
  apply path.trans
  change ∏ q ∈ R, B q ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)]
  exact mul_le_mul hA hF (Finset.prod_nonneg fun q hq =>
    B_nonneg (C.primes _ (inP (inQ (Finset.mem_filter.mp hq).1))).1.pos)
    (pow_nonneg (zero_le_one.trans hBN) _)

theorem split_score {P : Finset ℕ} {X : List ℕ} {N : ℕ} (S : St P X N) :
    (∏ p ∈ P, weight p) = score X * ∏ p ∈ P.filter (fun p => p ∉ X), weight p := by
  have e : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    exact ⟨fun h => List.mem_toFinset.mpr (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨S.subset _ (List.mem_toFinset.mp h),List.mem_toFinset.mp h⟩⟩
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X), e, List.prod_toFinset _ S.nd]
  rfl

end OMA.UnitaryForest

/- A finite certificate for successor-chain exclusions. Computational checks are kernel reductions. -/
namespace OMA.UnitaryForest
open OMA.UnitarySearch (smoothCapped smoothCapped_complete)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def winOk (z : ℕ) (admit : ℕ → Bool) (X : List ℕ) (N U : ℕ) : Bool :=
  decide (U < 2*N) && (smoothCapped (fun p => if p=2 ∨ p=z then Nat.log 2 U else 1)
    (2::z::opens X) U).all (fun d =>
      let p := d-1
      p<N || U≤p || p ∈ X || !admit p || p.minFac != p)

theorem window {z N U : ℕ} {P : Finset ℕ} (C : Ctx P z) {admit : ℕ → Bool}
    (had : ∀ p ∈ P, admit p = true) {X : List ℕ} (S : St P X N)
    (h : winOk z admit X N U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hU,h⟩ := h
  have support {c : ℕ} (hc : c.Prime) (hd : c ∣ p+1) :
      c ∈ 2::z::opens X := by
    by_cases hc2 : c=2
    · simp [hc2]
    by_cases hcz : c=z
    · simp [hcz]
    have hcp := C.close c hc hc2 hcz p hp hd
    have hd2 := two_mul_le hc hc2 (C.primes p hp).1 (C.primes p hp).2 hd
    have hcx := S.complete _ hcp (by omega)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (open_of_child C S hcx hc hc2 hcz hp hx hd))
  have he : ∀ c ∈ 2::z::opens X, (p+1).factorization c ≤
      if c=2 ∨ c=z then Nat.log 2 U else 1 := by
    intro c _
    split_ifs with hs
    · have hcp : c.Prime := by rcases hs with rfl | rfl <;> first | exact Nat.prime_two | exact C.hz
      apply Nat.le_log_of_pow_le (by decide)
      exact (Nat.pow_le_pow_left hcp.two_le _).trans
        ((Nat.ordProj_le c (by omega : p+1 ≠ 0)).trans (by omega))
    · by_cases hcp : c.Prime
      · by_contra! hbad
        have h2 := (hcp.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr
          (by omega : 2 ≤ (p+1).factorization c)
        exact C.square c hcp (fun e => hs (Or.inl e)) (fun e => hs (Or.inr e)) _ hp
          (by simpa [pow_two] using h2)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hcp]
  have check := h (p+1) (smoothCapped_complete (by omega) (by omega) (fun _ => support) he)
  have hn : ¬p<N := fun h => hx (S.complete p hp h)
  simpa [hn, Nat.not_le_of_lt hpU, hx, had p hp, (C.primes p hp).1.minFac_eq] using check

def lowOk (z : ℕ) (K : ℚ) (X : List ℕ) (N J : ℕ) : Bool :=
  decide (4 ≤ N ∧ 1 ≤ J ∧ K * score X * (B N ^ (opens X).length *
    ((((N : ℚ)+1)/(N-3))^J * ((z : ℚ)^J/(z^J-3)))) < 2)

theorem low {z N J : ℕ} {P : Finset ℕ} (C : Ctx P z) {K : ℚ} (hK : 0 ≤ K)
    (hlo : 2 ≤ K * ∏ p ∈ P, weight p) {X : List ℕ} (S : St P X N)
    (h : lowOk z K X N J = true) : False := by
  obtain ⟨hN,hJ,ht⟩ := of_decide_eq_true h
  rw [split_score S, ← mul_assoc] at hlo
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro p hp
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hp
    unfold weight
    positivity
  exact (not_lt_of_ge (hlo.trans (mul_le_mul_of_nonneg_left (rem_bound C S hN hJ)
    (mul_nonneg hK hs)))) ht

def jumpOk (X : List ℕ) (U : ℕ) : Bool := decide (2 ≤ U ∧ 2 ≤ score X * weight (U-1))

theorem jump {P : Finset ℕ} {z N U : ℕ} (C : Ctx P z) (hi : ∏ p ∈ P, weight p < 2)
    {X : List ℕ} (S : St P X N) (h : jumpOk X U = true) : St P X U := by
  refine ⟨S.subset,S.nd,?_⟩
  intro p hp hpU
  by_contra hx
  obtain ⟨hU,hj⟩ := of_decide_eq_true h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (C.primes p hp).1.pos
  have hle : (p : ℚ) ≤ (U-1 : ℕ) := by exact_mod_cast (by omega : p ≤ U-1)
  have hwp : weight (U-1) ≤ weight p := by
    unfold weight
    gcongr
  have hs : 0 ≤ score X := by
    apply List.prod_nonneg
    intro v hv
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp hv
    unfold weight
    positivity
  have hsub : insert p X.toFinset ⊆ P :=
    Finset.insert_subset hp (fun q hq => S.subset q (List.mem_toFinset.mp hq))
  have hball : (∏ q ∈ insert p X.toFinset, weight q) ≤ ∏ q ∈ P, weight q :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun i _ => by unfold weight; positivity)
      (fun i _ _ => by unfold weight; exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_insert (fun h => hx (List.mem_toFinset.mp h)), List.prod_toFinset _ S.nd,mul_comm] at hball
  exact (not_lt_of_ge ((hj.trans (mul_le_mul_of_nonneg_left hwp hs)).trans hball)) hi

end OMA.UnitaryForest

/- Proof combinators for separately checking branches of a finite successor certificate. -/
namespace OMA.UnitaryForest

def Impossible (z : ℕ) (K : ℚ) (admit : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ P : Finset ℕ, Ctx P z → 0 ≤ K → 2 ≤ K * ∏ p ∈ P, weight p →
    (∏ p ∈ P, weight p) < 2 → (∀ p ∈ P, admit p = true) → St P X N → False

namespace Impossible
variable {z N U J : ℕ} {K : ℚ} {admit : ℕ → Bool} {X : List ℕ}

theorem stop (J : ℕ) (h : lowOk z K X N J = true) : Impossible z K admit X N :=
  fun _ C hK hlo _ _ S => low C hK hlo S h

theorem move (U : ℕ) (h : jumpOk X U = true) (t : Impossible z K admit X U) :
    Impossible z K admit X N := fun P C hK hlo hi had S => t P C hK hlo hi had (jump C hi S h)

theorem skip (U : ℕ) (h : winOk z admit X N U = true) (t : Impossible z K admit X U) :
    Impossible z K admit X N := fun P C hK hlo hi had S => t P C hK hlo hi had (window C had S h)

theorem cases (h : N ∉ X) (yes : Impossible z K admit (N::X) (N+1))
    (no : Impossible z K admit X (N+1)) : Impossible z K admit X N := by
  intro P C hK hlo hi had S
  by_cases hm : N∈P
  · apply yes P C hK hlo hi had
    refine ⟨fun p hp => ?_,List.nodup_cons.mpr ⟨h,S.nd⟩, fun q hq hN => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hq
      · exact hm
      · exact S.subset _ hq
    · by_cases e : q=N
      · simp [e]
      · exact List.mem_cons_of_mem _ (S.complete _ hq (by omega))
  · apply no P C hK hlo hi had
    refine ⟨S.subset,S.nd,fun q hq hN => S.complete q hq ?_⟩
    have : q≠N := fun h => hm (h ▸ hq)
    omega

end Impossible
end OMA.UnitaryForest

/- The prime components of a unitary perfect number furnish a weighted successor forest. -/
namespace OMA.UnitaryForest
set_option maxRecDepth 4096

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)

abbrev simple (n z : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))

theorem prepare {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    Ctx (simple n 257) 257 ∧
    2 ≤ (65537/65536 : ℚ) * ∏ p ∈ simple n 257, weight p ∧
    (∏ p ∈ simple n 257, weight p) < 2 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have he : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn0).mp ((hs 257).mpr rfl).2.2
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  have hs1 (p : ℕ) (hp : p∈n.primeFactors) (hp2 : p≠2) (hpz : p≠257) : n.factorization p=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have h2 : ¬2≤n.factorization p := fun h => hpz ((hs p).mp
      ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hp,bal⟩ := kernel_balance_one hn hzpf (by decide) hs1
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 257^n.factorization 257) : c ∈ ({257} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨mem,_,un,_,_,sq,_,_⟩ := facts hp hK bal
  have C : Ctx (simple n 257) 257 := ⟨hz,by decide,hp,
    fun c hc h2 hz => mem c hc h2 (by simpa using hz),
    fun c hc h2 hz => un c hc h2 (by simpa using hz),
    fun c hc h2 hz => sq c hc h2 (by simpa using hz)⟩
  refine ⟨C,?_⟩
  let m := n.factorization 2
  let e := n.factorization 257
  have hm' : 24 ≤ m := by simpa [m,Nat.factorization_def n Nat.prime_two] using hm
  have small : 0 < (∏ p ∈ simple n 257, (p:ℚ)) :=
    Finset.prod_pos fun p h => by exact_mod_cast (C.primes p h).1.pos
  have weight_form : (∏ p ∈ simple n 257, weight p) =
      (∏ p ∈ simple n 257, ((p:ℚ)+1)) / (∏ p ∈ simple n 257, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (C.primes p hp).1.ne_zero
    unfold weight
    field_simp
  have hq := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at hq
  change ((2:ℚ)^m+1)*(1+257^e)*(∏ p ∈ simple n 257, ((p:ℚ)+1)) =
    2^(m+1)*257^e*(∏ p ∈ simple n 257, (p:ℚ)) at hq
  have hbal : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)*(∏ p ∈ simple n 257, weight p) = 2 := by
    rw [weight_form]
    field_simp
    rw [pow_succ] at hq
    linarith only [hq]
  have hpProd : 0 < ∏ p ∈ simple n 257, weight p := Finset.prod_pos fun _ _ => by unfold weight; positivity
  have s2 : 1 + 1 / (2:ℚ)^m ≤ 1 + 1 / 2^24 := by
    gcongr <;> norm_num
  have sz : 1 + 1 / (257:ℚ)^e ≤ 1 + 1 / 257^2 := by
    gcongr <;> norm_num
  have u : (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ 65537/65536 :=
    (mul_le_mul s2 sz (by positivity) (by positivity)).trans (by norm_num)
  have v : 1 < (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) := by
    have x : 0 < 1/(2:ℚ)^m := by positivity
    have y : 0 < 1/(257:ℚ)^e := by positivity
    nlinarith [mul_pos x y]
  exact ⟨hbal.symm.le.trans (mul_le_mul_of_nonneg_right u hpProd.le), by
    simpa only [one_mul,hbal] using (mul_lt_mul_of_pos_right v hpProd)⟩

theorem allowed {P : Finset ℕ} (C : Ctx P 257) (h5 : 5∈P) :
    ∀ p ∈ P, (decide (p≤5) || decide (p%3=1)) = true := by
  intro p hp
  by_cases h : p ≤ 5
  · simp [h]
  have h3 : ¬3 ∣ p := fun hd => by
    have := ((C.primes _ hp).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have no : ¬3 ∣ p+1 := fun hd => by
    have := C.unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 hd (by decide)
    omega
  have hp3 : p%3=1 := by omega
  simp [hp3]

end OMA.UnitaryForest

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.with13
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
private theorem s0 : I [131071, 16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 262143 := Impossible.stop 3 (by decide +kernel)
private theorem s1 : I [131071, 16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131072 := Impossible.skip 262143 (by decide +kernel) s0
private theorem s2 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 262143 := Impossible.stop 2 (by decide +kernel)
private theorem s3 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131072 := Impossible.skip 262143 (by decide +kernel) s2
private theorem s4 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s4
private theorem s6 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s5
private theorem s7 : I [16447, 16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s6
private theorem s8 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s8
private theorem s10 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s9
private theorem s11 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s10
private theorem s12 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s7 s11
private theorem s13 : I [16381, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s12
private theorem s14 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 3 (by decide +kernel)
private theorem s15 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s14
private theorem s16 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s15
private theorem s17 : I [16447, 8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s16
private theorem s18 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s19 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.skip 131071 (by decide +kernel) s18
private theorem s20 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s19
private theorem s21 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s20
private theorem s22 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s17 s21
private theorem s23 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s22
private theorem s24 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s13 s23
private theorem s25 : I [8221, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s24
private theorem s26 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s27 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s26
private theorem s28 : I [32887, 16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s27
private theorem s29 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s30 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s29
private theorem s31 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s30
private theorem s32 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s28 s31
private theorem s33 : I [16447, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s32
private theorem s34 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s35 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s34
private theorem s36 : I [32887, 16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s35
private theorem s37 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s38 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s37
private theorem s39 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s36 s38
private theorem s40 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s39
private theorem s41 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s33 s40
private theorem s42 : I [16381, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s41
private theorem s43 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s44 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s43
private theorem s45 : I [32887, 16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s44
private theorem s46 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 131071 := Impossible.stop 2 (by decide +kernel)
private theorem s47 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.skip 131071 (by decide +kernel) s46
private theorem s48 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s47
private theorem s49 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s45 s48
private theorem s50 : I [16447, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s49
private theorem s51 : I [32887, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s52 : I [32887, 8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s51
private theorem s53 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s53
private theorem s55 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s52 s54
private theorem s56 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s55
private theorem s57 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s50 s56
private theorem s58 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s57
private theorem s59 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s42 s58
private theorem s60 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s59
private theorem s61 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s25 s60
private theorem s62 : I [8191, 4111, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s61
private theorem s63 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
private theorem s64 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s63
private theorem s65 : I [16447, 8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s64
private theorem s66 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
private theorem s67 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s66
private theorem s68 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s67
private theorem s69 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s65 s68
private theorem s70 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 16443 := Impossible.skip 16447 (by decide +kernel) s69
private theorem s71 : I [8221, 4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s70
private theorem s72 : I [32887, 16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s73 : I [32887, 16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s72
private theorem s74 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 65775 := Impossible.stop 2 (by decide +kernel)
private theorem s75 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32888 := Impossible.skip 65775 (by decide +kernel) s74
private theorem s76 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.cases (by decide +kernel) s73 s75
private theorem s77 : I [16447, 4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s76
private theorem s78 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s79 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s78
private theorem s80 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s77 s79
private theorem s81 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 16443 := Impossible.skip 16447 (by decide +kernel) s80
private theorem s82 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s81
private theorem s83 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s71 s82
private theorem s84 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s83
private theorem s85 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s62 s84
private theorem s86 : I [4111, 1663, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s85
private theorem s87 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 65789 := Impossible.stop 2 (by decide +kernel)
private theorem s88 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.skip 65789 (by decide +kernel) s87
private theorem s89 : I [16447, 16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s88
private theorem s90 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s91 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s90
private theorem s92 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s89 s91
private theorem s93 : I [16381, 8191, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s92
private theorem s94 : I [16447, 8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s95 : I [16447, 8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s94
private theorem s96 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s97 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s96
private theorem s98 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s95 s97
private theorem s99 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s98
private theorem s100 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s93 s99
private theorem s101 : I [8191, 1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16381 (by decide +kernel) s100
private theorem s102 : I [16447, 1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s103 : I [16447, 1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s102
private theorem s104 : I [1663, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s105 : I [1663, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s104
private theorem s106 : I [1663, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s103 s105
private theorem s107 : I [1663, 631, 79, 3, 5, 7, 13] 16383 := Impossible.skip 16447 (by decide +kernel) s106
private theorem s108 : I [1663, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16383 (by decide +kernel) s107
private theorem s109 : I [1663, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s101 s108
private theorem s110 : I [1663, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s109
private theorem s111 : I [1663, 631, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s86 s110
private theorem s112 : I [1663, 631, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s111
private theorem s113 : I [1663, 631, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s112
private theorem s114 : I [16447, 16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s115 : I [16447, 16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s114
private theorem s116 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s117 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s116
private theorem s118 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s115 s117
private theorem s119 : I [16381, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s118
private theorem s120 : I [16447, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s121 : I [16447, 8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s120
private theorem s122 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s123 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32895 (by decide +kernel) s122
private theorem s124 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s121 s123
private theorem s125 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s124
private theorem s126 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s119 s125
private theorem s127 : I [8221, 8191, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s126
private theorem s128 : I [16447, 16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s129 : I [16447, 16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s128
private theorem s130 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s131 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s130
private theorem s132 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s129 s131
private theorem s133 : I [16381, 8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s132
private theorem s134 : I [16447, 8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s135 : I [16447, 8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s134
private theorem s136 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 32887 := Impossible.stop 2 (by decide +kernel)
private theorem s137 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16448 := Impossible.skip 32887 (by decide +kernel) s136
private theorem s138 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16447 := Impossible.cases (by decide +kernel) s135 s137
private theorem s139 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16382 := Impossible.skip 16447 (by decide +kernel) s138
private theorem s140 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 16381 := Impossible.cases (by decide +kernel) s133 s139
private theorem s141 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16381 (by decide +kernel) s140
private theorem s142 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s127 s141
private theorem s143 : I [8191, 4111, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s142
private theorem s144 : I [8221, 4111, 631, 79, 3, 5, 7, 13] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s145 : I [8221, 4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s144
private theorem s146 : I [4111, 631, 79, 3, 5, 7, 13] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s147 : I [4111, 631, 79, 3, 5, 7, 13] 8222 := Impossible.skip 16443 (by decide +kernel) s146
private theorem s148 : I [4111, 631, 79, 3, 5, 7, 13] 8221 := Impossible.cases (by decide +kernel) s145 s147
private theorem s149 : I [4111, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 8221 (by decide +kernel) s148
private theorem s150 : I [4111, 631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s143 s149
private theorem s151 : I [4111, 631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s150
private theorem s152 : I [8191, 631, 79, 3, 5, 7, 13] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s153 : I [8191, 631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16381 (by decide +kernel) s152
private theorem s154 : I [631, 79, 3, 5, 7, 13] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s155 : I [631, 79, 3, 5, 7, 13] 8192 := Impossible.skip 16383 (by decide +kernel) s154
private theorem s156 : I [631, 79, 3, 5, 7, 13] 8191 := Impossible.cases (by decide +kernel) s153 s155
private theorem s157 : I [631, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s156
private theorem s158 : I [631, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s151 s157
private theorem s159 : I [631, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s158
private theorem s160 : I [631, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s159
private theorem s161 : I [631, 79, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s113 s160
private theorem s162 : I [631, 79, 3, 5, 7, 13] 1489 := Impossible.skip 1663 (by decide +kernel) s161
private theorem s163 : I [631, 79, 3, 5, 7, 13] 745 := Impossible.skip 1489 (by decide +kernel) s162
private theorem s164 : I [631, 79, 3, 5, 7, 13] 632 := Impossible.move 745 (by decide +kernel) s163
private theorem s165 : I [4111, 1663, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s166 : I [4111, 1663, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s165
private theorem s167 : I [1663, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s168 : I [1663, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s167
private theorem s169 : I [1663, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s166 s168
private theorem s170 : I [1663, 79, 3, 5, 7, 13] 3327 := Impossible.skip 4111 (by decide +kernel) s169
private theorem s171 : I [1663, 79, 3, 5, 7, 13] 1664 := Impossible.skip 3327 (by decide +kernel) s170
private theorem s172 : I [4111, 2053, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s173 : I [4111, 2053, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s172
private theorem s174 : I [2053, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s175 : I [2053, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s174
private theorem s176 : I [2053, 79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s173 s175
private theorem s177 : I [2053, 79, 3, 5, 7, 13] 4107 := Impossible.skip 4111 (by decide +kernel) s176
private theorem s178 : I [2053, 79, 3, 5, 7, 13] 2054 := Impossible.skip 4107 (by decide +kernel) s177
private theorem s179 : I [4111, 79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s180 : I [4111, 79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s179
private theorem s181 : I [79, 3, 5, 7, 13] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s182 : I [79, 3, 5, 7, 13] 4112 := Impossible.skip 8191 (by decide +kernel) s181
private theorem s183 : I [79, 3, 5, 7, 13] 4111 := Impossible.cases (by decide +kernel) s180 s182
private theorem s184 : I [79, 3, 5, 7, 13] 4107 := Impossible.skip 4111 (by decide +kernel) s183
private theorem s185 : I [79, 3, 5, 7, 13] 2054 := Impossible.skip 4107 (by decide +kernel) s184
private theorem s186 : I [79, 3, 5, 7, 13] 2053 := Impossible.cases (by decide +kernel) s178 s185
private theorem s187 : I [79, 3, 5, 7, 13] 1664 := Impossible.skip 2053 (by decide +kernel) s186
private theorem s188 : I [79, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s171 s187
private theorem s189 : I [79, 3, 5, 7, 13] 1263 := Impossible.skip 1663 (by decide +kernel) s188
private theorem s190 : I [79, 3, 5, 7, 13] 632 := Impossible.skip 1263 (by decide +kernel) s189
private theorem s191 : I [79, 3, 5, 7, 13] 631 := Impossible.cases (by decide +kernel) s164 s190
private theorem s192 : I [79, 3, 5, 7, 13] 342 := Impossible.skip 631 (by decide +kernel) s191
private theorem s193 : I [79, 3, 5, 7, 13] 80 := Impossible.move 342 (by decide +kernel) s192
private theorem s194 : I [2557, 1279, 823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s195 : I [2557, 1279, 823, 103, 3, 5, 7, 13] 2558 := Impossible.skip 4111 (by decide +kernel) s194
private theorem s196 : I [1279, 823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s197 : I [1279, 823, 103, 3, 5, 7, 13] 2558 := Impossible.skip 4111 (by decide +kernel) s196
private theorem s198 : I [1279, 823, 103, 3, 5, 7, 13] 2557 := Impossible.cases (by decide +kernel) s195 s197
private theorem s199 : I [1279, 823, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2557 (by decide +kernel) s198
private theorem s200 : I [823, 103, 3, 5, 7, 13] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s201 : I [823, 103, 3, 5, 7, 13] 2559 := Impossible.skip 4111 (by decide +kernel) s200
private theorem s202 : I [823, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2559 (by decide +kernel) s201
private theorem s203 : I [823, 103, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s199 s202
private theorem s204 : I [823, 103, 3, 5, 7, 13] 824 := Impossible.skip 1279 (by decide +kernel) s203
private theorem s205 : I [1279, 103, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
private theorem s206 : I [1279, 103, 3, 5, 7, 13] 1280 := Impossible.skip 2557 (by decide +kernel) s205
private theorem s207 : I [103, 3, 5, 7, 13] 2559 := Impossible.stop 2 (by decide +kernel)
private theorem s208 : I [103, 3, 5, 7, 13] 1280 := Impossible.skip 2559 (by decide +kernel) s207
private theorem s209 : I [103, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s206 s208
private theorem s210 : I [103, 3, 5, 7, 13] 824 := Impossible.skip 1279 (by decide +kernel) s209
private theorem s211 : I [103, 3, 5, 7, 13] 823 := Impossible.cases (by decide +kernel) s204 s210
private theorem s212 : I [103, 3, 5, 7, 13] 681 := Impossible.skip 823 (by decide +kernel) s211
private theorem s213 : I [103, 3, 5, 7, 13] 341 := Impossible.skip 681 (by decide +kernel) s212
private theorem s214 : I [103, 3, 5, 7, 13] 171 := Impossible.skip 341 (by decide +kernel) s213
private theorem s215 : I [103, 3, 5, 7, 13] 104 := Impossible.move 171 (by decide +kernel) s214
private theorem s216 : I [1039, 127, 3, 5, 7, 13] 2079 := Impossible.stop 2 (by decide +kernel)
private theorem s217 : I [1039, 127, 3, 5, 7, 13] 1040 := Impossible.skip 2079 (by decide +kernel) s216
private theorem s218 : I [1663, 1279, 127, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
private theorem s219 : I [1663, 1279, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2557 (by decide +kernel) s218
private theorem s220 : I [1279, 127, 3, 5, 7, 13] 2557 := Impossible.stop 2 (by decide +kernel)
private theorem s221 : I [1279, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2557 (by decide +kernel) s220
private theorem s222 : I [1279, 127, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s219 s221
private theorem s223 : I [1279, 127, 3, 5, 7, 13] 1280 := Impossible.skip 1663 (by decide +kernel) s222
private theorem s224 : I [1663, 127, 3, 5, 7, 13] 2539 := Impossible.stop 2 (by decide +kernel)
private theorem s225 : I [1663, 127, 3, 5, 7, 13] 1664 := Impossible.skip 2539 (by decide +kernel) s224
private theorem s226 : I [127, 3, 5, 7, 13] 2539 := Impossible.stop 2 (by decide +kernel)
private theorem s227 : I [127, 3, 5, 7, 13] 1664 := Impossible.skip 2539 (by decide +kernel) s226
private theorem s228 : I [127, 3, 5, 7, 13] 1663 := Impossible.cases (by decide +kernel) s225 s227
private theorem s229 : I [127, 3, 5, 7, 13] 1280 := Impossible.skip 1663 (by decide +kernel) s228
private theorem s230 : I [127, 3, 5, 7, 13] 1279 := Impossible.cases (by decide +kernel) s223 s229
private theorem s231 : I [127, 3, 5, 7, 13] 1040 := Impossible.skip 1279 (by decide +kernel) s230
private theorem s232 : I [127, 3, 5, 7, 13] 1039 := Impossible.cases (by decide +kernel) s217 s231
private theorem s233 : I [127, 3, 5, 7, 13] 521 := Impossible.skip 1039 (by decide +kernel) s232
private theorem s234 : I [127, 3, 5, 7, 13] 261 := Impossible.skip 521 (by decide +kernel) s233
private theorem s235 : I [127, 3, 5, 7, 13] 131 := Impossible.skip 261 (by decide +kernel) s234
private theorem s236 : I [127, 3, 5, 7, 13] 128 := Impossible.move 131 (by decide +kernel) s235
private theorem s237 : I [3, 5, 7, 13] 1017 := Impossible.stop 2 (by decide +kernel)
private theorem s238 : I [3, 5, 7, 13] 509 := Impossible.skip 1017 (by decide +kernel) s237
private theorem s239 : I [3, 5, 7, 13] 255 := Impossible.skip 509 (by decide +kernel) s238
private theorem s240 : I [3, 5, 7, 13] 128 := Impossible.skip 255 (by decide +kernel) s239
private theorem s241 : I [3, 5, 7, 13] 127 := Impossible.cases (by decide +kernel) s236 s240
private theorem s242 : I [3, 5, 7, 13] 104 := Impossible.skip 127 (by decide +kernel) s241
private theorem s243 : I [3, 5, 7, 13] 103 := Impossible.cases (by decide +kernel) s215 s242
private theorem s244 : I [3, 5, 7, 13] 80 := Impossible.skip 103 (by decide +kernel) s243
private theorem s245 : I [3, 5, 7, 13] 79 := Impossible.cases (by decide +kernel) s193 s244
private theorem s246 : I [3, 5, 7, 13] 65 := Impossible.skip 79 (by decide +kernel) s245
private theorem s247 : I [3, 5, 7, 13] 14 := Impossible.move 65 (by decide +kernel) s246
theorem ruled : I [3, 5, 7, 13] 14 := s247
end OMA.UnitaryForest.with13

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.none
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
private theorem s0 : I [2503, 1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [2503, 1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s0
private theorem s2 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s3 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s2
private theorem s4 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [1783, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 2503 (by decide +kernel) s4
private theorem s6 : I [2503, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s7 : I [2503, 487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s6
private theorem s8 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s8
private theorem s10 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 2503 (by decide +kernel) s10
private theorem s12 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s12
private theorem s14 : I [487, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s13
private theorem s15 : I [2503, 1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s16 : I [2503, 1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s15
private theorem s17 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s18 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2504 := Impossible.skip 4111 (by decide +kernel) s17
private theorem s19 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.cases (by decide +kernel) s16 s18
private theorem s20 : I [1951, 1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s19
private theorem s21 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s22 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s21
private theorem s23 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1951 := Impossible.cases (by decide +kernel) s20 s22
private theorem s24 : I [1783, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 1951 (by decide +kernel) s23
private theorem s25 : I [1951, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s26 : I [1951, 313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s25
private theorem s27 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 2503 := Impossible.stop 2 (by decide +kernel)
private theorem s28 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1952 := Impossible.skip 2503 (by decide +kernel) s27
private theorem s29 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1951 := Impossible.cases (by decide +kernel) s26 s28
private theorem s30 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 1951 (by decide +kernel) s29
private theorem s31 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s24 s30
private theorem s32 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s31
private theorem s33 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s32
private theorem s34 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s14 s33
private theorem s35 : I [313, 223, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s34
private theorem s36 : I [1783, 487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 3567 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [1783, 487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 3567 (by decide +kernel) s36
private theorem s38 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 3567 := Impossible.stop 2 (by decide +kernel)
private theorem s39 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1784 := Impossible.skip 3567 (by decide +kernel) s38
private theorem s40 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.cases (by decide +kernel) s37 s39
private theorem s41 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s40
private theorem s42 : I [487, 223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s41
private theorem s43 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s44 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s43
private theorem s45 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s44
private theorem s46 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s42 s45
private theorem s47 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s46
private theorem s48 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s35 s47
private theorem s49 : I [223, 157, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s48
private theorem s50 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 1777 := Impossible.stop 2 (by decide +kernel)
private theorem s51 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1777 (by decide +kernel) s50
private theorem s52 : I [487, 313, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s51
private theorem s53 : I [853, 313, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s54 : I [853, 313, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s53
private theorem s55 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s56 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s55
private theorem s57 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.cases (by decide +kernel) s54 s56
private theorem s58 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s57
private theorem s59 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s52 s58
private theorem s60 : I [313, 157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s59
private theorem s61 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 1777 := Impossible.stop 2 (by decide +kernel)
private theorem s62 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1777 (by decide +kernel) s61
private theorem s63 : I [487, 157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s62
private theorem s64 : I [853, 157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s65 : I [853, 157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s64
private theorem s66 : I [157, 127, 79, 61, 31, 3, 5, 7] 1707 := Impossible.stop 2 (by decide +kernel)
private theorem s67 : I [157, 127, 79, 61, 31, 3, 5, 7] 854 := Impossible.skip 1707 (by decide +kernel) s66
private theorem s68 : I [157, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.cases (by decide +kernel) s65 s67
private theorem s69 : I [157, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s68
private theorem s70 : I [157, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s63 s69
private theorem s71 : I [157, 127, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s70
private theorem s72 : I [157, 127, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s60 s71
private theorem s73 : I [157, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s72
private theorem s74 : I [157, 127, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s49 s73
private theorem s75 : I [157, 127, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s74
private theorem s76 : I [631, 487, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s77 : I [631, 487, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s76
private theorem s78 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s79 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s78
private theorem s80 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s77 s79
private theorem s81 : I [487, 223, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s80
private theorem s82 : I [631, 223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s83 : I [631, 223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s82
private theorem s84 : I [223, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s85 : I [223, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s84
private theorem s86 : I [223, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s83 s85
private theorem s87 : I [223, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s86
private theorem s88 : I [223, 127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s81 s87
private theorem s89 : I [223, 127, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s88
private theorem s90 : I [223, 127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s89
private theorem s91 : I [631, 487, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s92 : I [631, 487, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s91
private theorem s93 : I [487, 127, 79, 61, 31, 3, 5, 7] 1263 := Impossible.stop 2 (by decide +kernel)
private theorem s94 : I [487, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 1263 (by decide +kernel) s93
private theorem s95 : I [487, 127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s92 s94
private theorem s96 : I [487, 127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s95
private theorem s97 : I [631, 127, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s98 : I [631, 127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 853 (by decide +kernel) s97
private theorem s99 : I [127, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s100 : I [127, 79, 61, 31, 3, 5, 7] 632 := Impossible.skip 853 (by decide +kernel) s99
private theorem s101 : I [127, 79, 61, 31, 3, 5, 7] 631 := Impossible.cases (by decide +kernel) s98 s100
private theorem s102 : I [127, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s101
private theorem s103 : I [127, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s96 s102
private theorem s104 : I [127, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s103
private theorem s105 : I [127, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s104
private theorem s106 : I [127, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s90 s105
private theorem s107 : I [127, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s106
private theorem s108 : I [127, 79, 61, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s75 s107
private theorem s109 : I [127, 79, 61, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s108
private theorem s110 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s111 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.skip 1783 (by decide +kernel) s110
private theorem s112 : I [487, 313, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s111
private theorem s113 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s114 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s113
private theorem s115 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s112 s114
private theorem s116 : I [313, 223, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s115
private theorem s117 : I [487, 223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s118 : I [487, 223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s117
private theorem s119 : I [223, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s120 : I [223, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s119
private theorem s121 : I [223, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s118 s120
private theorem s122 : I [223, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s121
private theorem s123 : I [223, 157, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s116 s122
private theorem s124 : I [223, 157, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s123
private theorem s125 : I [487, 313, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s126 : I [487, 313, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s125
private theorem s127 : I [313, 157, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s128 : I [313, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s127
private theorem s129 : I [313, 157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s126 s128
private theorem s130 : I [313, 157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s129
private theorem s131 : I [487, 157, 79, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s132 : I [487, 157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s131
private theorem s133 : I [157, 79, 61, 31, 3, 5, 7] 853 := Impossible.stop 2 (by decide +kernel)
private theorem s134 : I [157, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 853 (by decide +kernel) s133
private theorem s135 : I [157, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s132 s134
private theorem s136 : I [157, 79, 61, 31, 3, 5, 7] 314 := Impossible.skip 487 (by decide +kernel) s135
private theorem s137 : I [157, 79, 61, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s130 s136
private theorem s138 : I [157, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s137
private theorem s139 : I [157, 79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s124 s138
private theorem s140 : I [157, 79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s139
private theorem s141 : I [487, 223, 79, 61, 31, 3, 5, 7] 631 := Impossible.stop 2 (by decide +kernel)
private theorem s142 : I [487, 223, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s141
private theorem s143 : I [223, 79, 61, 31, 3, 5, 7] 631 := Impossible.stop 2 (by decide +kernel)
private theorem s144 : I [223, 79, 61, 31, 3, 5, 7] 488 := Impossible.skip 631 (by decide +kernel) s143
private theorem s145 : I [223, 79, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s142 s144
private theorem s146 : I [223, 79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s145
private theorem s147 : I [223, 79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s146
private theorem s148 : I [79, 61, 31, 3, 5, 7] 487 := Impossible.stop 2 (by decide +kernel)
private theorem s149 : I [79, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s148
private theorem s150 : I [79, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s149
private theorem s151 : I [79, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s147 s150
private theorem s152 : I [79, 61, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s151
private theorem s153 : I [79, 61, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s140 s152
private theorem s154 : I [79, 61, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s153
private theorem s155 : I [79, 61, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s109 s154
private theorem s156 : I [79, 61, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s155
private theorem s157 : I [487, 277, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 2 (by decide +kernel)
private theorem s158 : I [487, 277, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s157
private theorem s159 : I [277, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s160 : I [277, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s159
private theorem s161 : I [277, 139, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s158 s160
private theorem s162 : I [277, 139, 127, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s161
private theorem s163 : I [487, 139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s164 : I [487, 139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s163
private theorem s165 : I [139, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s166 : I [139, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s165
private theorem s167 : I [139, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s164 s166
private theorem s168 : I [139, 127, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s167
private theorem s169 : I [139, 127, 61, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s162 s168
private theorem s170 : I [139, 127, 61, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s169
private theorem s171 : I [487, 223, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s172 : I [487, 223, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s171
private theorem s173 : I [223, 127, 61, 31, 3, 5, 7] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s174 : I [223, 127, 61, 31, 3, 5, 7] 488 := Impossible.skip 975 (by decide +kernel) s173
private theorem s175 : I [223, 127, 61, 31, 3, 5, 7] 487 := Impossible.cases (by decide +kernel) s172 s174
private theorem s176 : I [223, 127, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s175
private theorem s177 : I [223, 127, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s176
private theorem s178 : I [127, 61, 31, 3, 5, 7] 487 := Impossible.stop 2 (by decide +kernel)
private theorem s179 : I [127, 61, 31, 3, 5, 7] 447 := Impossible.skip 487 (by decide +kernel) s178
private theorem s180 : I [127, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s179
private theorem s181 : I [127, 61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s177 s180
private theorem s182 : I [127, 61, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s181
private theorem s183 : I [127, 61, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s170 s182
private theorem s184 : I [127, 61, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s183
private theorem s185 : I [277, 139, 61, 31, 3, 5, 7] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s186 : I [277, 139, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s185
private theorem s187 : I [139, 61, 31, 3, 5, 7] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s188 : I [139, 61, 31, 3, 5, 7] 278 := Impossible.skip 487 (by decide +kernel) s187
private theorem s189 : I [139, 61, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s186 s188
private theorem s190 : I [139, 61, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s189
private theorem s191 : I [223, 61, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s192 : I [223, 61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s191
private theorem s193 : I [61, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s194 : I [61, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s193
private theorem s195 : I [61, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s192 s194
private theorem s196 : I [61, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s195
private theorem s197 : I [61, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s190 s196
private theorem s198 : I [61, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s197
private theorem s199 : I [61, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s184 s198
private theorem s200 : I [61, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s199
private theorem s201 : I [61, 31, 3, 5, 7] 79 := Impossible.cases (by decide +kernel) s156 s200
private theorem s202 : I [61, 31, 3, 5, 7] 62 := Impossible.skip 79 (by decide +kernel) s201
private theorem s203 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 991 := Impossible.stop 2 (by decide +kernel)
private theorem s204 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 627 := Impossible.skip 991 (by decide +kernel) s203
private theorem s205 : I [313, 223, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s204
private theorem s206 : I [223, 157, 127, 79, 31, 3, 5, 7] 627 := Impossible.stop 2 (by decide +kernel)
private theorem s207 : I [223, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s206
private theorem s208 : I [223, 157, 127, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s205 s207
private theorem s209 : I [223, 157, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s208
private theorem s210 : I [433, 313, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s211 : I [433, 313, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s210
private theorem s212 : I [313, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s213 : I [313, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s212
private theorem s214 : I [313, 157, 127, 79, 31, 3, 5, 7] 433 := Impossible.cases (by decide +kernel) s211 s213
private theorem s215 : I [313, 157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s214
private theorem s216 : I [433, 157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s217 : I [433, 157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s216
private theorem s218 : I [157, 127, 79, 31, 3, 5, 7] 867 := Impossible.stop 1 (by decide +kernel)
private theorem s219 : I [157, 127, 79, 31, 3, 5, 7] 434 := Impossible.skip 867 (by decide +kernel) s218
private theorem s220 : I [157, 127, 79, 31, 3, 5, 7] 433 := Impossible.cases (by decide +kernel) s217 s219
private theorem s221 : I [157, 127, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s220
private theorem s222 : I [157, 127, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s215 s221
private theorem s223 : I [157, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s222
private theorem s224 : I [157, 127, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s209 s223
private theorem s225 : I [157, 127, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s224
private theorem s226 : I [223, 127, 79, 31, 3, 5, 7] 631 := Impossible.stop 1 (by decide +kernel)
private theorem s227 : I [223, 127, 79, 31, 3, 5, 7] 447 := Impossible.skip 631 (by decide +kernel) s226
private theorem s228 : I [223, 127, 79, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s227
private theorem s229 : I [127, 79, 31, 3, 5, 7] 433 := Impossible.stop 2 (by decide +kernel)
private theorem s230 : I [127, 79, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s229
private theorem s231 : I [127, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s228 s230
private theorem s232 : I [127, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s231
private theorem s233 : I [127, 79, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s225 s232
private theorem s234 : I [127, 79, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s233
private theorem s235 : I [313, 223, 157, 79, 31, 3, 5, 7] 627 := Impossible.stop 1 (by decide +kernel)
private theorem s236 : I [313, 223, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s235
private theorem s237 : I [223, 157, 79, 31, 3, 5, 7] 627 := Impossible.stop 1 (by decide +kernel)
private theorem s238 : I [223, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 627 (by decide +kernel) s237
private theorem s239 : I [223, 157, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s236 s238
private theorem s240 : I [223, 157, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s239
private theorem s241 : I [313, 157, 79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s242 : I [313, 157, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s241
private theorem s243 : I [157, 79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s244 : I [157, 79, 31, 3, 5, 7] 314 := Impossible.skip 433 (by decide +kernel) s243
private theorem s245 : I [157, 79, 31, 3, 5, 7] 313 := Impossible.cases (by decide +kernel) s242 s244
private theorem s246 : I [157, 79, 31, 3, 5, 7] 224 := Impossible.skip 313 (by decide +kernel) s245
private theorem s247 : I [157, 79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s240 s246
private theorem s248 : I [157, 79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s247
private theorem s249 : I [223, 79, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s250 : I [223, 79, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s249
private theorem s251 : I [79, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s252 : I [79, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s251
private theorem s253 : I [79, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s250 s252
private theorem s254 : I [79, 31, 3, 5, 7] 158 := Impossible.skip 223 (by decide +kernel) s253
private theorem s255 : I [79, 31, 3, 5, 7] 157 := Impossible.cases (by decide +kernel) s248 s254
private theorem s256 : I [79, 31, 3, 5, 7] 128 := Impossible.skip 157 (by decide +kernel) s255
private theorem s257 : I [79, 31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s234 s256
private theorem s258 : I [79, 31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s257
private theorem s259 : I [277, 139, 127, 31, 3, 5, 7] 555 := Impossible.stop 1 (by decide +kernel)
private theorem s260 : I [277, 139, 127, 31, 3, 5, 7] 278 := Impossible.skip 555 (by decide +kernel) s259
private theorem s261 : I [139, 127, 31, 3, 5, 7] 555 := Impossible.stop 1 (by decide +kernel)
private theorem s262 : I [139, 127, 31, 3, 5, 7] 278 := Impossible.skip 555 (by decide +kernel) s261
private theorem s263 : I [139, 127, 31, 3, 5, 7] 277 := Impossible.cases (by decide +kernel) s260 s262
private theorem s264 : I [139, 127, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s263
private theorem s265 : I [223, 127, 31, 3, 5, 7] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s266 : I [223, 127, 31, 3, 5, 7] 224 := Impossible.skip 447 (by decide +kernel) s265
private theorem s267 : I [127, 31, 3, 5, 7] 433 := Impossible.stop 1 (by decide +kernel)
private theorem s268 : I [127, 31, 3, 5, 7] 224 := Impossible.skip 433 (by decide +kernel) s267
private theorem s269 : I [127, 31, 3, 5, 7] 223 := Impossible.cases (by decide +kernel) s266 s268
private theorem s270 : I [127, 31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s269
private theorem s271 : I [127, 31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s264 s270
private theorem s272 : I [127, 31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s271
private theorem s273 : I [139, 31, 3, 5, 7] 277 := Impossible.stop 1 (by decide +kernel)
private theorem s274 : I [139, 31, 3, 5, 7] 140 := Impossible.skip 277 (by decide +kernel) s273
private theorem s275 : I [31, 3, 5, 7] 223 := Impossible.stop 1 (by decide +kernel)
private theorem s276 : I [31, 3, 5, 7] 140 := Impossible.skip 223 (by decide +kernel) s275
private theorem s277 : I [31, 3, 5, 7] 139 := Impossible.cases (by decide +kernel) s274 s276
private theorem s278 : I [31, 3, 5, 7] 128 := Impossible.skip 139 (by decide +kernel) s277
private theorem s279 : I [31, 3, 5, 7] 127 := Impossible.cases (by decide +kernel) s272 s278
private theorem s280 : I [31, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s279
private theorem s281 : I [31, 3, 5, 7] 79 := Impossible.cases (by decide +kernel) s258 s280
private theorem s282 : I [31, 3, 5, 7] 62 := Impossible.skip 79 (by decide +kernel) s281
private theorem s283 : I [31, 3, 5, 7] 61 := Impossible.cases (by decide +kernel) s202 s282
private theorem s284 : I [31, 3, 5, 7] 32 := Impossible.skip 61 (by decide +kernel) s283
private theorem s285 : I [79, 3, 5, 7] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s286 : I [79, 3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s285
private theorem s287 : I [3, 5, 7] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s288 : I [3, 5, 7] 80 := Impossible.skip 127 (by decide +kernel) s287
private theorem s289 : I [3, 5, 7] 79 := Impossible.cases (by decide +kernel) s286 s288
private theorem s290 : I [3, 5, 7] 63 := Impossible.skip 79 (by decide +kernel) s289
private theorem s291 : I [3, 5, 7] 32 := Impossible.skip 63 (by decide +kernel) s290
private theorem s292 : I [3, 5, 7] 31 := Impossible.cases (by decide +kernel) s284 s291
private theorem s293 : I [3, 5, 7] 20 := Impossible.skip 31 (by decide +kernel) s292
theorem ruled : I [3, 5, 7] 20 := s293
end OMA.UnitaryForest.none

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no31
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p≤5 || p%3=1)
private theorem s0 : I [1777, 127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [1777, 127, 37, 3, 5, 7, 19] 3555 := Impossible.skip 4111 (by decide +kernel) s0
private theorem s2 : I [1777, 127, 37, 3, 5, 7, 19] 1778 := Impossible.skip 3555 (by decide +kernel) s1
private theorem s3 : I [3583, 127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s4 : I [3583, 127, 37, 3, 5, 7, 19] 3584 := Impossible.skip 4111 (by decide +kernel) s3
private theorem s5 : I [127, 37, 3, 5, 7, 19] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s6 : I [127, 37, 3, 5, 7, 19] 3584 := Impossible.skip 4111 (by decide +kernel) s5
private theorem s7 : I [127, 37, 3, 5, 7, 19] 3583 := Impossible.cases (by decide +kernel) s4 s6
private theorem s8 : I [127, 37, 3, 5, 7, 19] 3555 := Impossible.skip 3583 (by decide +kernel) s7
private theorem s9 : I [127, 37, 3, 5, 7, 19] 1778 := Impossible.skip 3555 (by decide +kernel) s8
private theorem s10 : I [127, 37, 3, 5, 7, 19] 1777 := Impossible.cases (by decide +kernel) s2 s9
private theorem s11 : I [127, 37, 3, 5, 7, 19] 1049 := Impossible.skip 1777 (by decide +kernel) s10
private theorem s12 : I [127, 37, 3, 5, 7, 19] 525 := Impossible.skip 1049 (by decide +kernel) s11
private theorem s13 : I [127, 37, 3, 5, 7, 19] 263 := Impossible.skip 525 (by decide +kernel) s12
private theorem s14 : I [127, 37, 3, 5, 7, 19] 128 := Impossible.move 263 (by decide +kernel) s13
private theorem s15 : I [223, 37, 3, 5, 7, 19] 1783 := Impossible.stop 2 (by decide +kernel)
private theorem s16 : I [223, 37, 3, 5, 7, 19] 893 := Impossible.skip 1783 (by decide +kernel) s15
private theorem s17 : I [223, 37, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s16
private theorem s18 : I [223, 37, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s17
private theorem s19 : I [37, 3, 5, 7, 19] 1785 := Impossible.stop 2 (by decide +kernel)
private theorem s20 : I [37, 3, 5, 7, 19] 893 := Impossible.skip 1785 (by decide +kernel) s19
private theorem s21 : I [37, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s20
private theorem s22 : I [37, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s21
private theorem s23 : I [37, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s18 s22
private theorem s24 : I [37, 3, 5, 7, 19] 128 := Impossible.skip 223 (by decide +kernel) s23
private theorem s25 : I [37, 3, 5, 7, 19] 127 := Impossible.cases (by decide +kernel) s14 s24
private theorem s26 : I [37, 3, 5, 7, 19] 86 := Impossible.skip 127 (by decide +kernel) s25
private theorem s27 : I [37, 3, 5, 7, 19] 38 := Impossible.move 86 (by decide +kernel) s26
private theorem s28 : I [223, 151, 127, 3, 5, 7, 19] 893 := Impossible.stop 2 (by decide +kernel)
private theorem s29 : I [223, 151, 127, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s28
private theorem s30 : I [223, 151, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s29
private theorem s31 : I [151, 127, 3, 5, 7, 19] 893 := Impossible.stop 1 (by decide +kernel)
private theorem s32 : I [151, 127, 3, 5, 7, 19] 447 := Impossible.skip 893 (by decide +kernel) s31
private theorem s33 : I [151, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s32
private theorem s34 : I [151, 127, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s30 s33
private theorem s35 : I [151, 127, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s34
private theorem s36 : I [223, 127, 3, 5, 7, 19] 607 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [223, 127, 3, 5, 7, 19] 447 := Impossible.skip 607 (by decide +kernel) s36
private theorem s38 : I [223, 127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s37
private theorem s39 : I [127, 3, 5, 7, 19] 607 := Impossible.stop 1 (by decide +kernel)
private theorem s40 : I [127, 3, 5, 7, 19] 447 := Impossible.skip 607 (by decide +kernel) s39
private theorem s41 : I [127, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s40
private theorem s42 : I [127, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s38 s41
private theorem s43 : I [127, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s42
private theorem s44 : I [127, 3, 5, 7, 19] 151 := Impossible.cases (by decide +kernel) s35 s43
private theorem s45 : I [127, 3, 5, 7, 19] 128 := Impossible.skip 151 (by decide +kernel) s44
private theorem s46 : I [223, 151, 3, 5, 7, 19] 447 := Impossible.stop 2 (by decide +kernel)
private theorem s47 : I [223, 151, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s46
private theorem s48 : I [151, 3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s49 : I [151, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s48
private theorem s50 : I [151, 3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s47 s49
private theorem s51 : I [151, 3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s50
private theorem s52 : I [223, 3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s53 : I [223, 3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s52
private theorem s54 : I [3, 5, 7, 19] 447 := Impossible.stop 1 (by decide +kernel)
private theorem s55 : I [3, 5, 7, 19] 224 := Impossible.skip 447 (by decide +kernel) s54
private theorem s56 : I [3, 5, 7, 19] 223 := Impossible.cases (by decide +kernel) s53 s55
private theorem s57 : I [3, 5, 7, 19] 152 := Impossible.skip 223 (by decide +kernel) s56
private theorem s58 : I [3, 5, 7, 19] 151 := Impossible.cases (by decide +kernel) s51 s57
private theorem s59 : I [3, 5, 7, 19] 128 := Impossible.skip 151 (by decide +kernel) s58
private theorem s60 : I [3, 5, 7, 19] 127 := Impossible.cases (by decide +kernel) s45 s59
private theorem s61 : I [3, 5, 7, 19] 75 := Impossible.skip 127 (by decide +kernel) s60
private theorem s62 : I [3, 5, 7, 19] 38 := Impossible.skip 75 (by decide +kernel) s61
private theorem s63 : I [3, 5, 7, 19] 37 := Impossible.cases (by decide +kernel) s27 s62
private theorem s64 : I [3, 5, 7, 19] 32 := Impossible.skip 37 (by decide +kernel) s63
theorem ruled : I [3, 5, 7, 19] 32 := s64
end OMA.UnitaryForest.no31

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no223
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => (p≤5 || p%3=1) && p != 223)
private theorem s0 : I [16447, 16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [16447, 16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16448 := Impossible.skip 32895 (by decide +kernel) s0
private theorem s2 : I [16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s3 : I [16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16448 := Impossible.skip 32895 (by decide +kernel) s2
private theorem s4 : I [16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16447 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [16381, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16382 := Impossible.skip 16447 (by decide +kernel) s4
private theorem s6 : I [16447, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s7 : I [16447, 8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16448 := Impossible.skip 32895 (by decide +kernel) s6
private theorem s8 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 32895 := Impossible.stop 2 (by decide +kernel)
private theorem s9 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16448 := Impossible.skip 32895 (by decide +kernel) s8
private theorem s10 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16447 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16382 := Impossible.skip 16447 (by decide +kernel) s10
private theorem s12 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16381 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [8221, 8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16381 (by decide +kernel) s12
private theorem s14 : I [8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s15 : I [8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16381 (by decide +kernel) s14
private theorem s16 : I [8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8221 := Impossible.cases (by decide +kernel) s13 s15
private theorem s17 : I [8191, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 8221 (by decide +kernel) s16
private theorem s18 : I [8221, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s19 : I [8221, 4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16443 (by decide +kernel) s18
private theorem s20 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s21 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16443 (by decide +kernel) s20
private theorem s22 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8221 := Impossible.cases (by decide +kernel) s19 s21
private theorem s23 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 8221 (by decide +kernel) s22
private theorem s24 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.cases (by decide +kernel) s17 s23
private theorem s25 : I [4111, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s24
private theorem s26 : I [8191, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s27 : I [8191, 3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 16381 (by decide +kernel) s26
private theorem s28 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 16383 := Impossible.stop 2 (by decide +kernel)
private theorem s29 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 16383 (by decide +kernel) s28
private theorem s30 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.cases (by decide +kernel) s27 s29
private theorem s31 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s30
private theorem s32 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s25 s31
private theorem s33 : I [3463, 1213, 607, 433, 3, 5, 7, 19, 31] 3464 := Impossible.skip 4111 (by decide +kernel) s32
private theorem s34 : I [8221, 8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s35 : I [8221, 8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16381 (by decide +kernel) s34
private theorem s36 : I [8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 16381 := Impossible.stop 2 (by decide +kernel)
private theorem s37 : I [8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16381 (by decide +kernel) s36
private theorem s38 : I [8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8221 := Impossible.cases (by decide +kernel) s35 s37
private theorem s39 : I [8191, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 8221 (by decide +kernel) s38
private theorem s40 : I [8221, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s41 : I [8221, 4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16443 (by decide +kernel) s40
private theorem s42 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 16443 := Impossible.stop 2 (by decide +kernel)
private theorem s43 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8222 := Impossible.skip 16443 (by decide +kernel) s42
private theorem s44 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8221 := Impossible.cases (by decide +kernel) s41 s43
private theorem s45 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8192 := Impossible.skip 8221 (by decide +kernel) s44
private theorem s46 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.cases (by decide +kernel) s39 s45
private theorem s47 : I [4111, 1213, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s46
private theorem s48 : I [1213, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s49 : I [1213, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s48
private theorem s50 : I [1213, 607, 433, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s47 s49
private theorem s51 : I [1213, 607, 433, 3, 5, 7, 19, 31] 3464 := Impossible.skip 4111 (by decide +kernel) s50
private theorem s52 : I [1213, 607, 433, 3, 5, 7, 19, 31] 3463 := Impossible.cases (by decide +kernel) s33 s51
private theorem s53 : I [1213, 607, 433, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3463 (by decide +kernel) s52
private theorem s54 : I [1213, 607, 433, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s53
private theorem s55 : I [4111, 3463, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s56 : I [4111, 3463, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s55
private theorem s57 : I [3463, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s58 : I [3463, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s57
private theorem s59 : I [3463, 607, 433, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s56 s58
private theorem s60 : I [3463, 607, 433, 3, 5, 7, 19, 31] 3464 := Impossible.skip 4111 (by decide +kernel) s59
private theorem s61 : I [4111, 607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s62 : I [4111, 607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s61
private theorem s63 : I [607, 433, 3, 5, 7, 19, 31] 8191 := Impossible.stop 2 (by decide +kernel)
private theorem s64 : I [607, 433, 3, 5, 7, 19, 31] 4112 := Impossible.skip 8191 (by decide +kernel) s63
private theorem s65 : I [607, 433, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s62 s64
private theorem s66 : I [607, 433, 3, 5, 7, 19, 31] 3464 := Impossible.skip 4111 (by decide +kernel) s65
private theorem s67 : I [607, 433, 3, 5, 7, 19, 31] 3463 := Impossible.cases (by decide +kernel) s60 s66
private theorem s68 : I [607, 433, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3463 (by decide +kernel) s67
private theorem s69 : I [607, 433, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s68
private theorem s70 : I [607, 433, 3, 5, 7, 19, 31] 1213 := Impossible.cases (by decide +kernel) s54 s69
private theorem s71 : I [607, 433, 3, 5, 7, 19, 31] 608 := Impossible.skip 1213 (by decide +kernel) s70
private theorem s72 : I [433, 3, 5, 7, 19, 31] 3463 := Impossible.stop 2 (by decide +kernel)
private theorem s73 : I [433, 3, 5, 7, 19, 31] 2429 := Impossible.skip 3463 (by decide +kernel) s72
private theorem s74 : I [433, 3, 5, 7, 19, 31] 1215 := Impossible.skip 2429 (by decide +kernel) s73
private theorem s75 : I [433, 3, 5, 7, 19, 31] 608 := Impossible.skip 1215 (by decide +kernel) s74
private theorem s76 : I [433, 3, 5, 7, 19, 31] 607 := Impossible.cases (by decide +kernel) s71 s75
private theorem s77 : I [433, 3, 5, 7, 19, 31] 434 := Impossible.skip 607 (by decide +kernel) s76
private theorem s78 : I [4111, 3583, 1213, 991, 607, 3, 5, 7, 19, 31] 7927 := Impossible.stop 2 (by decide +kernel)
private theorem s79 : I [4111, 3583, 1213, 991, 607, 3, 5, 7, 19, 31] 4112 := Impossible.skip 7927 (by decide +kernel) s78
private theorem s80 : I [3583, 1213, 991, 607, 3, 5, 7, 19, 31] 7927 := Impossible.stop 2 (by decide +kernel)
private theorem s81 : I [3583, 1213, 991, 607, 3, 5, 7, 19, 31] 4112 := Impossible.skip 7927 (by decide +kernel) s80
private theorem s82 : I [3583, 1213, 991, 607, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s79 s81
private theorem s83 : I [3583, 1213, 991, 607, 3, 5, 7, 19, 31] 3584 := Impossible.skip 4111 (by decide +kernel) s82
private theorem s84 : I [4111, 1213, 991, 607, 3, 5, 7, 19, 31] 7927 := Impossible.stop 2 (by decide +kernel)
private theorem s85 : I [4111, 1213, 991, 607, 3, 5, 7, 19, 31] 4112 := Impossible.skip 7927 (by decide +kernel) s84
private theorem s86 : I [1213, 991, 607, 3, 5, 7, 19, 31] 7927 := Impossible.stop 2 (by decide +kernel)
private theorem s87 : I [1213, 991, 607, 3, 5, 7, 19, 31] 4112 := Impossible.skip 7927 (by decide +kernel) s86
private theorem s88 : I [1213, 991, 607, 3, 5, 7, 19, 31] 4111 := Impossible.cases (by decide +kernel) s85 s87
private theorem s89 : I [1213, 991, 607, 3, 5, 7, 19, 31] 3584 := Impossible.skip 4111 (by decide +kernel) s88
private theorem s90 : I [1213, 991, 607, 3, 5, 7, 19, 31] 3583 := Impossible.cases (by decide +kernel) s83 s89
private theorem s91 : I [1213, 991, 607, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3583 (by decide +kernel) s90
private theorem s92 : I [1213, 991, 607, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s91
private theorem s93 : I [3583, 991, 607, 3, 5, 7, 19, 31] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s94 : I [3583, 991, 607, 3, 5, 7, 19, 31] 3584 := Impossible.skip 4111 (by decide +kernel) s93
private theorem s95 : I [991, 607, 3, 5, 7, 19, 31] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s96 : I [991, 607, 3, 5, 7, 19, 31] 3584 := Impossible.skip 4111 (by decide +kernel) s95
private theorem s97 : I [991, 607, 3, 5, 7, 19, 31] 3583 := Impossible.cases (by decide +kernel) s94 s96
private theorem s98 : I [991, 607, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3583 (by decide +kernel) s97
private theorem s99 : I [991, 607, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s98
private theorem s100 : I [991, 607, 3, 5, 7, 19, 31] 1213 := Impossible.cases (by decide +kernel) s92 s99
private theorem s101 : I [991, 607, 3, 5, 7, 19, 31] 992 := Impossible.skip 1213 (by decide +kernel) s100
private theorem s102 : I [1213, 607, 3, 5, 7, 19, 31] 3583 := Impossible.stop 2 (by decide +kernel)
private theorem s103 : I [1213, 607, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3583 (by decide +kernel) s102
private theorem s104 : I [1213, 607, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s103
private theorem s105 : I [607, 3, 5, 7, 19, 31] 3583 := Impossible.stop 2 (by decide +kernel)
private theorem s106 : I [607, 3, 5, 7, 19, 31] 2427 := Impossible.skip 3583 (by decide +kernel) s105
private theorem s107 : I [607, 3, 5, 7, 19, 31] 1214 := Impossible.skip 2427 (by decide +kernel) s106
private theorem s108 : I [607, 3, 5, 7, 19, 31] 1213 := Impossible.cases (by decide +kernel) s104 s107
private theorem s109 : I [607, 3, 5, 7, 19, 31] 992 := Impossible.skip 1213 (by decide +kernel) s108
private theorem s110 : I [607, 3, 5, 7, 19, 31] 991 := Impossible.cases (by decide +kernel) s101 s109
private theorem s111 : I [607, 3, 5, 7, 19, 31] 608 := Impossible.skip 991 (by decide +kernel) s110
private theorem s112 : I [1063, 991, 3, 5, 7, 19, 31] 4111 := Impossible.stop 2 (by decide +kernel)
private theorem s113 : I [1063, 991, 3, 5, 7, 19, 31] 2127 := Impossible.skip 4111 (by decide +kernel) s112
private theorem s114 : I [1063, 991, 3, 5, 7, 19, 31] 1064 := Impossible.skip 2127 (by decide +kernel) s113
private theorem s115 : I [991, 3, 5, 7, 19, 31] 3583 := Impossible.stop 2 (by decide +kernel)
private theorem s116 : I [991, 3, 5, 7, 19, 31] 2127 := Impossible.skip 3583 (by decide +kernel) s115
private theorem s117 : I [991, 3, 5, 7, 19, 31] 1064 := Impossible.skip 2127 (by decide +kernel) s116
private theorem s118 : I [991, 3, 5, 7, 19, 31] 1063 := Impossible.cases (by decide +kernel) s114 s117
private theorem s119 : I [991, 3, 5, 7, 19, 31] 992 := Impossible.skip 1063 (by decide +kernel) s118
private theorem s120 : I [1063, 3, 5, 7, 19, 31] 3967 := Impossible.stop 2 (by decide +kernel)
private theorem s121 : I [1063, 3, 5, 7, 19, 31] 2127 := Impossible.skip 3967 (by decide +kernel) s120
private theorem s122 : I [1063, 3, 5, 7, 19, 31] 1064 := Impossible.skip 2127 (by decide +kernel) s121
private theorem s123 : I [3, 5, 7, 19, 31] 3583 := Impossible.stop 2 (by decide +kernel)
private theorem s124 : I [3, 5, 7, 19, 31] 2127 := Impossible.skip 3583 (by decide +kernel) s123
private theorem s125 : I [3, 5, 7, 19, 31] 1064 := Impossible.skip 2127 (by decide +kernel) s124
private theorem s126 : I [3, 5, 7, 19, 31] 1063 := Impossible.cases (by decide +kernel) s122 s125
private theorem s127 : I [3, 5, 7, 19, 31] 992 := Impossible.skip 1063 (by decide +kernel) s126
private theorem s128 : I [3, 5, 7, 19, 31] 991 := Impossible.cases (by decide +kernel) s119 s127
private theorem s129 : I [3, 5, 7, 19, 31] 608 := Impossible.skip 991 (by decide +kernel) s128
private theorem s130 : I [3, 5, 7, 19, 31] 607 := Impossible.cases (by decide +kernel) s111 s129
private theorem s131 : I [3, 5, 7, 19, 31] 434 := Impossible.skip 607 (by decide +kernel) s130
private theorem s132 : I [3, 5, 7, 19, 31] 433 := Impossible.cases (by decide +kernel) s77 s131
private theorem s133 : I [3, 5, 7, 19, 31] 303 := Impossible.skip 433 (by decide +kernel) s132
private theorem s134 : I [3, 5, 7, 19, 31] 152 := Impossible.skip 303 (by decide +kernel) s133
private theorem s135 : I [3, 5, 7, 19, 31] 32 := Impossible.move 152 (by decide +kernel) s134
theorem ruled : I [3, 5, 7, 19, 31] 32 := s135
end OMA.UnitaryForest.no223

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no5
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p != 2 && p != 257 && p != 5)
private theorem s0 : I [487, 127, 103, 61, 43, 31, 13, 11, 7, 3] 823 := Impossible.stop 2 (by decide +kernel)
private theorem s1 : I [487, 127, 103, 61, 43, 31, 13, 11, 7, 3] 488 := Impossible.skip 823 (by decide +kernel) s0
private theorem s2 : I [127, 103, 61, 43, 31, 13, 11, 7, 3] 823 := Impossible.stop 2 (by decide +kernel)
private theorem s3 : I [127, 103, 61, 43, 31, 13, 11, 7, 3] 488 := Impossible.skip 823 (by decide +kernel) s2
private theorem s4 : I [127, 103, 61, 43, 31, 13, 11, 7, 3] 487 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [127, 103, 61, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s4
private theorem s6 : I [127, 103, 61, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s5
private theorem s7 : I [103, 61, 43, 31, 13, 11, 7, 3] 487 := Impossible.stop 2 (by decide +kernel)
private theorem s8 : I [103, 61, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s7
private theorem s9 : I [103, 61, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s8
private theorem s10 : I [103, 61, 43, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s6 s9
private theorem s11 : I [103, 61, 43, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s10
private theorem s12 : I [487, 127, 61, 43, 31, 13, 11, 7, 3] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s13 : I [487, 127, 61, 43, 31, 13, 11, 7, 3] 488 := Impossible.skip 975 (by decide +kernel) s12
private theorem s14 : I [127, 61, 43, 31, 13, 11, 7, 3] 975 := Impossible.stop 1 (by decide +kernel)
private theorem s15 : I [127, 61, 43, 31, 13, 11, 7, 3] 488 := Impossible.skip 975 (by decide +kernel) s14
private theorem s16 : I [127, 61, 43, 31, 13, 11, 7, 3] 487 := Impossible.cases (by decide +kernel) s13 s15
private theorem s17 : I [127, 61, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s16
private theorem s18 : I [127, 61, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s17
private theorem s19 : I [61, 43, 31, 13, 11, 7, 3] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s20 : I [61, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s19
private theorem s21 : I [61, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s20
private theorem s22 : I [61, 43, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s18 s21
private theorem s23 : I [61, 43, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s22
private theorem s24 : I [61, 43, 31, 13, 11, 7, 3] 103 := Impossible.cases (by decide +kernel) s11 s23
private theorem s25 : I [61, 43, 31, 13, 11, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s24
private theorem s26 : I [127, 103, 43, 31, 13, 11, 7, 3] 509 := Impossible.stop 1 (by decide +kernel)
private theorem s27 : I [127, 103, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 509 (by decide +kernel) s26
private theorem s28 : I [127, 103, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s27
private theorem s29 : I [103, 43, 31, 13, 11, 7, 3] 509 := Impossible.stop 1 (by decide +kernel)
private theorem s30 : I [103, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 509 (by decide +kernel) s29
private theorem s31 : I [103, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s30
private theorem s32 : I [103, 43, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s28 s31
private theorem s33 : I [103, 43, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s32
private theorem s34 : I [127, 43, 31, 13, 11, 7, 3] 509 := Impossible.stop 1 (by decide +kernel)
private theorem s35 : I [127, 43, 31, 13, 11, 7, 3] 255 := Impossible.skip 509 (by decide +kernel) s34
private theorem s36 : I [127, 43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s35
private theorem s37 : I [43, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s38 : I [43, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s37
private theorem s39 : I [43, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s36 s38
private theorem s40 : I [43, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s39
private theorem s41 : I [43, 31, 13, 11, 7, 3] 103 := Impossible.cases (by decide +kernel) s33 s40
private theorem s42 : I [43, 31, 13, 11, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s41
private theorem s43 : I [43, 31, 13, 11, 7, 3] 61 := Impossible.cases (by decide +kernel) s25 s42
private theorem s44 : I [43, 31, 13, 11, 7, 3] 44 := Impossible.skip 61 (by decide +kernel) s43
private theorem s45 : I [127, 103, 61, 31, 13, 11, 7, 3] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s46 : I [127, 103, 61, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s45
private theorem s47 : I [127, 103, 61, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s46
private theorem s48 : I [103, 61, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s49 : I [103, 61, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s48
private theorem s50 : I [103, 61, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s47 s49
private theorem s51 : I [103, 61, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s50
private theorem s52 : I [127, 61, 31, 13, 11, 7, 3] 487 := Impossible.stop 1 (by decide +kernel)
private theorem s53 : I [127, 61, 31, 13, 11, 7, 3] 255 := Impossible.skip 487 (by decide +kernel) s52
private theorem s54 : I [127, 61, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s53
private theorem s55 : I [61, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s56 : I [61, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s55
private theorem s57 : I [61, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s54 s56
private theorem s58 : I [61, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s57
private theorem s59 : I [61, 31, 13, 11, 7, 3] 103 := Impossible.cases (by decide +kernel) s51 s58
private theorem s60 : I [61, 31, 13, 11, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s59
private theorem s61 : I [127, 103, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s62 : I [127, 103, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s61
private theorem s63 : I [103, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s64 : I [103, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s63
private theorem s65 : I [103, 31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s62 s64
private theorem s66 : I [103, 31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s65
private theorem s67 : I [127, 31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s68 : I [127, 31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s67
private theorem s69 : I [31, 13, 11, 7, 3] 255 := Impossible.stop 1 (by decide +kernel)
private theorem s70 : I [31, 13, 11, 7, 3] 128 := Impossible.skip 255 (by decide +kernel) s69
private theorem s71 : I [31, 13, 11, 7, 3] 127 := Impossible.cases (by decide +kernel) s68 s70
private theorem s72 : I [31, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s71
private theorem s73 : I [31, 13, 11, 7, 3] 103 := Impossible.cases (by decide +kernel) s66 s72
private theorem s74 : I [31, 13, 11, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s73
private theorem s75 : I [31, 13, 11, 7, 3] 61 := Impossible.cases (by decide +kernel) s60 s74
private theorem s76 : I [31, 13, 11, 7, 3] 44 := Impossible.skip 61 (by decide +kernel) s75
private theorem s77 : I [31, 13, 11, 7, 3] 43 := Impossible.cases (by decide +kernel) s44 s76
private theorem s78 : I [31, 13, 11, 7, 3] 32 := Impossible.skip 43 (by decide +kernel) s77
private theorem s79 : I [103, 43, 13, 11, 7, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s80 : I [103, 43, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s79
private theorem s81 : I [43, 13, 11, 7, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s82 : I [43, 13, 11, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s81
private theorem s83 : I [43, 13, 11, 7, 3] 103 := Impossible.cases (by decide +kernel) s80 s82
private theorem s84 : I [43, 13, 11, 7, 3] 87 := Impossible.skip 103 (by decide +kernel) s83
private theorem s85 : I [43, 13, 11, 7, 3] 44 := Impossible.skip 87 (by decide +kernel) s84
private theorem s86 : I [13, 11, 7, 3] 87 := Impossible.stop 1 (by decide +kernel)
private theorem s87 : I [13, 11, 7, 3] 44 := Impossible.skip 87 (by decide +kernel) s86
private theorem s88 : I [13, 11, 7, 3] 43 := Impossible.cases (by decide +kernel) s85 s87
private theorem s89 : I [13, 11, 7, 3] 32 := Impossible.skip 43 (by decide +kernel) s88
private theorem s90 : I [13, 11, 7, 3] 31 := Impossible.cases (by decide +kernel) s78 s89
private theorem s91 : I [13, 11, 7, 3] 27 := Impossible.skip 31 (by decide +kernel) s90
private theorem s92 : I [13, 11, 7, 3] 14 := Impossible.skip 27 (by decide +kernel) s91
private theorem s93 : I [61, 43, 31, 11, 7, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s94 : I [61, 43, 31, 11, 7, 3] 62 := Impossible.skip 123 (by decide +kernel) s93
private theorem s95 : I [43, 31, 11, 7, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s96 : I [43, 31, 11, 7, 3] 62 := Impossible.skip 123 (by decide +kernel) s95
private theorem s97 : I [43, 31, 11, 7, 3] 61 := Impossible.cases (by decide +kernel) s94 s96
private theorem s98 : I [43, 31, 11, 7, 3] 44 := Impossible.skip 61 (by decide +kernel) s97
private theorem s99 : I [61, 31, 11, 7, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s100 : I [61, 31, 11, 7, 3] 62 := Impossible.skip 123 (by decide +kernel) s99
private theorem s101 : I [31, 11, 7, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s102 : I [31, 11, 7, 3] 62 := Impossible.skip 123 (by decide +kernel) s101
private theorem s103 : I [31, 11, 7, 3] 61 := Impossible.cases (by decide +kernel) s100 s102
private theorem s104 : I [31, 11, 7, 3] 44 := Impossible.skip 61 (by decide +kernel) s103
private theorem s105 : I [31, 11, 7, 3] 43 := Impossible.cases (by decide +kernel) s98 s104
private theorem s106 : I [31, 11, 7, 3] 32 := Impossible.skip 43 (by decide +kernel) s105
private theorem s107 : I [43, 11, 7, 3] 87 := Impossible.stop 1 (by decide +kernel)
private theorem s108 : I [43, 11, 7, 3] 44 := Impossible.skip 87 (by decide +kernel) s107
private theorem s109 : I [11, 7, 3] 87 := Impossible.stop 1 (by decide +kernel)
private theorem s110 : I [11, 7, 3] 44 := Impossible.skip 87 (by decide +kernel) s109
private theorem s111 : I [11, 7, 3] 43 := Impossible.cases (by decide +kernel) s108 s110
private theorem s112 : I [11, 7, 3] 32 := Impossible.skip 43 (by decide +kernel) s111
private theorem s113 : I [11, 7, 3] 31 := Impossible.cases (by decide +kernel) s106 s112
private theorem s114 : I [11, 7, 3] 27 := Impossible.skip 31 (by decide +kernel) s113
private theorem s115 : I [11, 7, 3] 14 := Impossible.skip 27 (by decide +kernel) s114
private theorem s116 : I [11, 7, 3] 13 := Impossible.cases (by decide +kernel) s92 s115
private theorem s117 : I [11, 7, 3] 12 := Impossible.skip 13 (by decide +kernel) s116
private theorem s118 : I [103, 61, 31, 23, 13, 7, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s119 : I [103, 61, 31, 23, 13, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s118
private theorem s120 : I [61, 31, 23, 13, 7, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s121 : I [61, 31, 23, 13, 7, 3] 104 := Impossible.skip 127 (by decide +kernel) s120
private theorem s122 : I [61, 31, 23, 13, 7, 3] 103 := Impossible.cases (by decide +kernel) s119 s121
private theorem s123 : I [61, 31, 23, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s122
private theorem s124 : I [31, 23, 13, 7, 3] 103 := Impossible.stop 1 (by decide +kernel)
private theorem s125 : I [31, 23, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s124
private theorem s126 : I [31, 23, 13, 7, 3] 61 := Impossible.cases (by decide +kernel) s123 s125
private theorem s127 : I [31, 23, 13, 7, 3] 32 := Impossible.skip 61 (by decide +kernel) s126
private theorem s128 : I [23, 13, 7, 3] 63 := Impossible.stop 1 (by decide +kernel)
private theorem s129 : I [23, 13, 7, 3] 32 := Impossible.skip 63 (by decide +kernel) s128
private theorem s130 : I [23, 13, 7, 3] 31 := Impossible.cases (by decide +kernel) s127 s129
private theorem s131 : I [23, 13, 7, 3] 24 := Impossible.skip 31 (by decide +kernel) s130
private theorem s132 : I [61, 47, 31, 13, 7, 3] 103 := Impossible.stop 1 (by decide +kernel)
private theorem s133 : I [61, 47, 31, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s132
private theorem s134 : I [47, 31, 13, 7, 3] 103 := Impossible.stop 1 (by decide +kernel)
private theorem s135 : I [47, 31, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s134
private theorem s136 : I [47, 31, 13, 7, 3] 61 := Impossible.cases (by decide +kernel) s133 s135
private theorem s137 : I [47, 31, 13, 7, 3] 48 := Impossible.skip 61 (by decide +kernel) s136
private theorem s138 : I [61, 31, 13, 7, 3] 103 := Impossible.stop 1 (by decide +kernel)
private theorem s139 : I [61, 31, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s138
private theorem s140 : I [31, 13, 7, 3] 103 := Impossible.stop 1 (by decide +kernel)
private theorem s141 : I [31, 13, 7, 3] 62 := Impossible.skip 103 (by decide +kernel) s140
private theorem s142 : I [31, 13, 7, 3] 61 := Impossible.cases (by decide +kernel) s139 s141
private theorem s143 : I [31, 13, 7, 3] 48 := Impossible.skip 61 (by decide +kernel) s142
private theorem s144 : I [31, 13, 7, 3] 47 := Impossible.cases (by decide +kernel) s137 s143
private theorem s145 : I [31, 13, 7, 3] 32 := Impossible.skip 47 (by decide +kernel) s144
private theorem s146 : I [13, 7, 3] 47 := Impossible.stop 1 (by decide +kernel)
private theorem s147 : I [13, 7, 3] 32 := Impossible.skip 47 (by decide +kernel) s146
private theorem s148 : I [13, 7, 3] 31 := Impossible.cases (by decide +kernel) s145 s147
private theorem s149 : I [13, 7, 3] 24 := Impossible.skip 31 (by decide +kernel) s148
private theorem s150 : I [13, 7, 3] 23 := Impossible.cases (by decide +kernel) s131 s149
private theorem s151 : I [13, 7, 3] 14 := Impossible.skip 23 (by decide +kernel) s150
private theorem s152 : I [31, 23, 7, 3] 61 := Impossible.stop 1 (by decide +kernel)
private theorem s153 : I [31, 23, 7, 3] 32 := Impossible.skip 61 (by decide +kernel) s152
private theorem s154 : I [23, 7, 3] 63 := Impossible.stop 1 (by decide +kernel)
private theorem s155 : I [23, 7, 3] 32 := Impossible.skip 63 (by decide +kernel) s154
private theorem s156 : I [23, 7, 3] 31 := Impossible.cases (by decide +kernel) s153 s155
private theorem s157 : I [23, 7, 3] 24 := Impossible.skip 31 (by decide +kernel) s156
private theorem s158 : I [41, 31, 7, 3] 42 := Impossible.stop 1 (by decide +kernel)
private theorem s159 : I [31, 7, 3] 47 := Impossible.stop 1 (by decide +kernel)
private theorem s160 : I [31, 7, 3] 42 := Impossible.skip 47 (by decide +kernel) s159
private theorem s161 : I [31, 7, 3] 41 := Impossible.cases (by decide +kernel) s158 s160
private theorem s162 : I [31, 7, 3] 32 := Impossible.skip 41 (by decide +kernel) s161
private theorem s163 : I [7, 3] 32 := Impossible.stop 1 (by decide +kernel)
private theorem s164 : I [7, 3] 31 := Impossible.cases (by decide +kernel) s162 s163
private theorem s165 : I [7, 3] 24 := Impossible.skip 31 (by decide +kernel) s164
private theorem s166 : I [7, 3] 23 := Impossible.cases (by decide +kernel) s157 s165
private theorem s167 : I [7, 3] 14 := Impossible.skip 23 (by decide +kernel) s166
private theorem s168 : I [7, 3] 13 := Impossible.cases (by decide +kernel) s151 s167
private theorem s169 : I [7, 3] 12 := Impossible.skip 13 (by decide +kernel) s168
private theorem s170 : I [7, 3] 11 := Impossible.cases (by decide +kernel) s117 s169
private theorem s171 : I [7, 3] 8 := Impossible.skip 11 (by decide +kernel) s170
private theorem s172 : I [11, 3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s173 : I [11, 3] 12 := Impossible.skip 23 (by decide +kernel) s172
private theorem s174 : I [3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s175 : I [3] 12 := Impossible.skip 23 (by decide +kernel) s174
private theorem s176 : I [3] 11 := Impossible.cases (by decide +kernel) s173 s175
private theorem s177 : I [3] 8 := Impossible.skip 11 (by decide +kernel) s176
private theorem s178 : I [3] 7 := Impossible.cases (by decide +kernel) s171 s177
private theorem s179 : I [3] 4 := Impossible.skip 7 (by decide +kernel) s178
private theorem s180 : I [7] 13 := Impossible.stop 1 (by decide +kernel)
private theorem s181 : I [7] 8 := Impossible.skip 13 (by decide +kernel) s180
private theorem s182 : I [] 8 := Impossible.stop 1 (by decide +kernel)
private theorem s183 : I [] 7 := Impossible.cases (by decide +kernel) s181 s182
private theorem s184 : I [] 4 := Impossible.skip 7 (by decide +kernel) s183
private theorem s185 : I [] 3 := Impossible.cases (by decide +kernel) s179 s184
private theorem s186 : I [] 2 := Impossible.skip 3 (by decide +kernel) s185
theorem ruled : I [] 2 := s186
end OMA.UnitaryForest.no5

/- Kernel-checked finite certificate. -/
namespace OMA.UnitaryForest.no7
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
private abbrev I := Impossible 257 (65537/65536) (fun p => p != 2 && p != 257 && p != 7)
private theorem s0 : I [73, 61, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s1 : I [73, 61, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s0
private theorem s2 : I [61, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s3 : I [61, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s2
private theorem s4 : I [61, 37, 31, 19, 5, 3] 73 := Impossible.cases (by decide +kernel) s1 s3
private theorem s5 : I [61, 37, 31, 19, 5, 3] 62 := Impossible.skip 73 (by decide +kernel) s4
private theorem s6 : I [73, 37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s7 : I [73, 37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s6
private theorem s8 : I [37, 31, 19, 5, 3] 127 := Impossible.stop 1 (by decide +kernel)
private theorem s9 : I [37, 31, 19, 5, 3] 74 := Impossible.skip 127 (by decide +kernel) s8
private theorem s10 : I [37, 31, 19, 5, 3] 73 := Impossible.cases (by decide +kernel) s7 s9
private theorem s11 : I [37, 31, 19, 5, 3] 62 := Impossible.skip 73 (by decide +kernel) s10
private theorem s12 : I [37, 31, 19, 5, 3] 61 := Impossible.cases (by decide +kernel) s5 s11
private theorem s13 : I [37, 31, 19, 5, 3] 38 := Impossible.skip 61 (by decide +kernel) s12
private theorem s14 : I [61, 31, 19, 5, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s15 : I [61, 31, 19, 5, 3] 62 := Impossible.skip 123 (by decide +kernel) s14
private theorem s16 : I [31, 19, 5, 3] 123 := Impossible.stop 1 (by decide +kernel)
private theorem s17 : I [31, 19, 5, 3] 62 := Impossible.skip 123 (by decide +kernel) s16
private theorem s18 : I [31, 19, 5, 3] 61 := Impossible.cases (by decide +kernel) s15 s17
private theorem s19 : I [31, 19, 5, 3] 38 := Impossible.skip 61 (by decide +kernel) s18
private theorem s20 : I [31, 19, 5, 3] 37 := Impossible.cases (by decide +kernel) s13 s19
private theorem s21 : I [31, 19, 5, 3] 32 := Impossible.skip 37 (by decide +kernel) s20
private theorem s22 : I [37, 19, 5, 3] 73 := Impossible.stop 1 (by decide +kernel)
private theorem s23 : I [37, 19, 5, 3] 38 := Impossible.skip 73 (by decide +kernel) s22
private theorem s24 : I [19, 5, 3] 75 := Impossible.stop 1 (by decide +kernel)
private theorem s25 : I [19, 5, 3] 38 := Impossible.skip 75 (by decide +kernel) s24
private theorem s26 : I [19, 5, 3] 37 := Impossible.cases (by decide +kernel) s23 s25
private theorem s27 : I [19, 5, 3] 32 := Impossible.skip 37 (by decide +kernel) s26
private theorem s28 : I [19, 5, 3] 31 := Impossible.cases (by decide +kernel) s21 s27
private theorem s29 : I [19, 5, 3] 20 := Impossible.skip 31 (by decide +kernel) s28
private theorem s30 : I [5, 3] 31 := Impossible.stop 1 (by decide +kernel)
private theorem s31 : I [5, 3] 20 := Impossible.skip 31 (by decide +kernel) s30
private theorem s32 : I [5, 3] 19 := Impossible.cases (by decide +kernel) s29 s31
private theorem s33 : I [5, 3] 11 := Impossible.skip 19 (by decide +kernel) s32
private theorem s34 : I [5, 3] 6 := Impossible.skip 11 (by decide +kernel) s33
private theorem s35 : I [11, 3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s36 : I [11, 3] 12 := Impossible.skip 23 (by decide +kernel) s35
private theorem s37 : I [3] 23 := Impossible.stop 1 (by decide +kernel)
private theorem s38 : I [3] 12 := Impossible.skip 23 (by decide +kernel) s37
private theorem s39 : I [3] 11 := Impossible.cases (by decide +kernel) s36 s38
private theorem s40 : I [3] 6 := Impossible.skip 11 (by decide +kernel) s39
private theorem s41 : I [3] 5 := Impossible.cases (by decide +kernel) s34 s40
private theorem s42 : I [3] 4 := Impossible.skip 5 (by decide +kernel) s41
private theorem s43 : I [] 13 := Impossible.stop 1 (by decide +kernel)
private theorem s44 : I [] 7 := Impossible.skip 13 (by decide +kernel) s43
private theorem s45 : I [] 4 := Impossible.skip 7 (by decide +kernel) s44
private theorem s46 : I [] 3 := Impossible.cases (by decide +kernel) s42 s45
private theorem s47 : I [] 2 := Impossible.skip 3 (by decide +kernel) s46
theorem ruled : I [] 2 := s47
end OMA.UnitaryForest.no7

/- Consequences of the four finite successor-forest certificates for the exceptional prime 257. -/
namespace OMA.UnitaryForest
set_option maxRecDepth 16384

/-- In the large-valuation branch, 13 is absent and 19,31,223 are all forced simple primes. -/
theorem forced257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (hm : 24 ≤ padicValNat 2 n) :
    ¬13 ∣ n ∧ 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n := by
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hz : p≠257) : p∈P ↔ p∣n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hz⟩⟩
  obtain ⟨C,lo,hi⟩ := prepare hn hs hm
  have start : St P [] 2 := ⟨by simp,by simp, fun q hq hlt => by
    have := (C.primes _ hq).1.two_le
    omega⟩
  have unblocked (p q : ℕ) (h : p∉P) (hq : q∈P) :
      (q != 2 && q != 257 && q != p) = true := by
    have h2 := (C.primes _ hq).2
    have hz : q≠257 := fun e => (Finset.mem_filter.mp hq).2 (Finset.mem_singleton.mpr e)
    have hb : q≠p := fun e => h (e ▸ hq)
    simp [h2,hz,hb]
  have h5p : 5 ∈ P := by
    by_contra h
    exact no5.ruled P C (by norm_num) lo hi (fun q hq => unblocked 5 q h hq) start
  have h7p : 7 ∈ P := by
    by_contra h
    exact no7.ruled P C (by norm_num) lo hi (fun q hq => unblocked 7 q h hq) start
  have h3p : 3 ∈ P := C.close 3 (by decide) (by decide) (by decide) 5 h5p (by decide)
  have had := allowed C h5p
  have small (p : ℕ) (hp : p∈P) (hlt : p<32) : p ∈ [3,5,7,13,19,31] := by
    have htab : ∀ p : Fin 32, (p:ℕ).Prime → p.val≠2 →
        (decide (p.val≤5) || decide (p.val%3=1))=true → p.val∈[3,5,7,13,19,31] := by decide +kernel
    exact htab ⟨p,hlt⟩ (C.primes _ hp).1 (C.primes _ hp).2 (had p hp)
  have h13 : 13 ∉ P := by
    intro h
    apply with13.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 13∈P from ⟨h3p,h5p,h7p,h⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h19 : 19 ∈ P := by
    by_contra h
    apply none.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P from ⟨h3p,h5p,h7p⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp (by omega)
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    have h2 : p≠19 := fun e => h (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h31 : 31 ∈ P := by
    by_contra h
    apply no31.ruled P C (by norm_num) lo hi had
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P from ⟨h3p,h5p,h7p,h19⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp hlt
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    have h2 : p≠31 := fun e => h (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  have h223 : 223 ∈ P := by
    by_contra h
    have had' (q : ℕ) (hq : q∈P) : ((decide (q≤5) || decide (q%3=1)) && q != 223) = true := by
      have he : q≠223 := fun e => h (e ▸ hq)
      simp [had q hq,he]
    apply no223.ruled P C (by norm_num) lo hi had'
    refine ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P from ⟨h3p,h5p,h7p,h19,h31⟩),by decide,?_⟩
    intro p hp hlt
    have hc := small p hp hlt
    have h1 : p≠13 := fun e => h13 (e ▸ hp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc ⊢
    omega
  exact ⟨fun h => h13 ((memP (by decide) (by decide) (by decide)).mpr h),
    (memP (by decide) (by decide) (by decide)).mp h3p,
    (memP (by decide) (by decide) (by decide)).mp h5p,
    (memP (by decide) (by decide) (by decide)).mp h7p,
    (memP (by decide) (by decide) (by decide)).mp h19,
    (memP (by decide) (by decide) (by decide)).mp h31,
    (memP (by norm_num) (by decide) (by decide)).mp h223⟩

end OMA.UnitaryForest

/- Splitting a unitary-product identity between its two sources. -/
namespace Tree257

lemma allocate_powers {U V b e : ℕ} (E : U*V=2^b*257^e) :
    ∃ i j i' j' : ℕ, U=2^i*257^j ∧ V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e := by
  have divides : U∣2^b*257^e := E ▸ dvd_mul_right U V
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 257)).mp hv
  have ib : i+(b-i)=b := by omega
  have je : j+(e-j)=e := by omega
  refine ⟨i,j,b-i,e-j,rfl,?_,ib,je⟩
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*257^j)
  calc (2^i*257^j)*V = 2^b*257^e := E
       _ = (2^i*257^j)*(2^(b-i)*257^(e-j)) := by
         conv_lhs => rw [← ib, ← je, pow_add, pow_add]
         ring

lemma allocation {P : Finset ℕ} {U V b e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠257)
    (E : U*V*(∏ p ∈ P, (p+1))=2^b*257^e*(∏ p ∈ P, p)) :
    ∃ X ⊆ P, ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V*(∏ p ∈ P \ X, (p+1))=2^i'*257^j'*(∏ p ∈ P \ X, p) ∧
      i+i'=b ∧ j+j'=e := by
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    simpa using (show ∃ X ⊆ (∅ : Finset ℕ), ∃ i j i' j' : ℕ,
      U*(∏ p ∈ X, (p+1))=2^i*257^j*(∏ p ∈ X, p) ∧
      V=2^i'*257^j' ∧ i+i'=b ∧ j+j'=e from by
      obtain ⟨i,j,i',j',hU,hV,hb,he⟩ := allocate_powers (by simpa using E)
      exact ⟨∅,by simp,i,j,i',j',by simpa using hU,hV,hb,he⟩)
  | insert p S hlt ih =>
    have hps : p∉S := fun h => (lt_irrefl p) (hlt p h)
    have hp := (hP p (Finset.mem_insert_self ..)).1
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (hP p (Finset.mem_insert_self ..)).2.1)
    have hs : ∀ t ∈ S, t.Prime ∧ t≠2 ∧ t≠257 := fun t ht => hP t (Finset.mem_insert_of_mem ht)
    simp only [Finset.prod_insert hps] at E
    have rest : ¬p ∣ ∏ t ∈ S, (t+1) := by
      intro hd
      obtain ⟨t,ht,htd⟩ := hp.prime.exists_mem_finset_dvd hd
      have htlt := hlt t ht
      have to_ := Nat.odd_iff.mp ((hs t ht).1.odd_of_ne_two (hs t ht).2.1)
      have tle := Nat.le_of_dvd (Nat.succ_pos t) htd
      omega
    have not_next : ¬p∣p+1 := fun H => hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp H))
    have hd : p∣U*V*((p+1)*∏ t ∈ S, (t+1)) := by
      rw [E]
      exact (dvd_mul_right p _).mul_left _
    have left_or_right := hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right
      (fun H => (hp.dvd_mul.mp H).elim not_next rest))
    have reduce {A B : ℕ}
        (H : (p*A)*B*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t)) :
        (A*(p+1))*B*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      simpa only [mul_assoc,mul_comm,mul_left_comm] using H
    rcases left_or_right with ⟨u,rfl⟩|⟨v,rfl⟩
    · obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs (reduce E)
      have hpx : p∉X := fun H => hps (hX H)
      have comp : insert p S \ insert p X = S \ X := by
        ext t
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        by_cases eq : t=p
        · subst t; simp [hps]
        · simp [eq]
      refine ⟨insert p X,Finset.insert_subset_insert p hX,i,j,i',j',?_,?_,hb,he⟩
      · simp only [Finset.prod_insert hpx]
        simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hU
      · simpa only [comp] using hV
    · have swapped : (p*v)*U*((p+1)*∏ t ∈ S, (t+1))=2^b*257^e*(p*∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using E
      have back : U*(v*(p+1))*(∏ t ∈ S, (t+1))=2^b*257^e*(∏ t ∈ S, t) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using reduce swapped
      obtain ⟨X,hX,i,j,i',j',hU,hV,hb,he⟩ := ih hs back
      have hpx : p∉X := fun H => hps (hX H)
      have hpc : p∉S\X := fun H => hps (Finset.mem_sdiff.mp H).1
      refine ⟨X,hX.trans (Finset.subset_insert _ _),i,j,i',j',hU,?_,hb,he⟩
      rw [Finset.insert_sdiff_of_notMem _ hpx]
      simp only [Finset.prod_insert hpc]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using congrArg (p*·) hV

end Tree257

set_option maxRecDepth 8192
namespace Tree257
open Finset

/-- The contribution of the simple odd factors in one source component. -/
def weight (T : Finset ℕ) : ℚ := ∏ t ∈ T, (1 + 1 / (t : ℚ))

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j).log2

lemma weight_mono {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T := by
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))

lemma weight_pos (T : Finset ℕ) : 0 < weight T := prod_pos (fun _ _ => by positivity)

lemma weight_one_le (T : Finset ℕ) : 1 ≤ weight T := by
  simpa [weight] using (weight_mono (S:=∅) (T:=T) (empty_subset T))

lemma pool_ratio {S : Finset ℕ} {u t : ℕ} (pos : ∀ p ∈ S, 0 < p)
    (bal : u * (∏ p ∈ S, (p+1)) = t * (∏ p ∈ S, p)) :
    (u : ℚ) * weight S = t := by
  have den : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast pos p hp
  have rat := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at rat
  have w : weight S = (∏ p ∈ S, ((p : ℚ)+1)) / ∏ p ∈ S, (p : ℚ) := by
    rw [weight, ← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have nonzero : (p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [w, ← mul_div_assoc]
  exact (div_eq_iff den.ne').mpr rat

/-- A prime dividing the successor of a vertex belongs to the same source component. -/
lemma same_pool {S : Finset ℕ} {u i j c q : ℕ}
    (prime : ∀ p ∈ S, p.Prime) (bal : u * (∏ p ∈ S, (p+1)) = 2^i * 257^j * ∏ p ∈ S,p)
    (hc : c.Prime) (h2 : c ≠ 2) (hz : c ≠ 257) (hq : q ∈ S) (edge : c ∣ q+1) : c ∈ S := by
  have h := (edge.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hq)).mul_left u
  rw [bal] at h
  rcases hc.dvd_mul.mp h with hd|hp
  · rcases hc.dvd_mul.mp hd with h|h
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)))
    · exact False.elim (hz ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)))
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hc (prime p hp)).mp hd).symm ▸ hp

/-- Each normalized source sits strictly between its assigned prefix weight and twice
    the reciprocal of the complementary prefix weight. The normalization is forced. -/
theorem pool_phase {X Y : Finset ℕ} {a e i j i' j' : ℕ}
    (xp : ∀ p ∈ X, 0 < p) (yp : ∀ p ∈ Y, 0 < p)
    (bx : (2^a+1) * (∏ p ∈ X,(p+1)) = 2^i*257^j*(∏ p ∈ X,p))
    (by' : (257^e+1) * (∏ p ∈ Y,(p+1)) = 2^i'*257^j'*(∏ p ∈ Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    i ≤ a ∧ (257^j).log2 = a-i ∧ weight X < phase j ∧ phase j * weight Y < 2 := by
  have x := pool_ratio xp bx
  have y := pool_ratio yp by'
  push_cast at x y
  have xw := weight_one_le X
  have yw := weight_one_le Y
  have x0 := weight_pos X
  have y0 := weight_pos Y
  have ysmall : (257 : ℚ)^e < 2^i' * 257^j' := by nlinarith [mul_nonneg (show 0 ≤ (257:ℚ)^e by positivity) (sub_nonneg.mpr yw)]
  have ip : 0 < i' := by
    by_contra! h
    have hi0 : i'=0 := by omega
    rw [← hj, pow_add, hi0, pow_zero, one_mul] at ysmall
    have ysm : (257:ℚ)^j * 257^j' < 1 * 257^j' := by simpa using ysmall
    have small := lt_of_mul_lt_mul_right ysm (by positivity : 0 ≤ (257 : ℚ)^j')
    exact (not_lt_of_ge (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 257))) small
  have ia : i ≤ a := by omega
  let d := a-i
  have ad : a=i+d := by dsimp [d]; omega
  have id' : i'=d+1 := by dsimp [d]; omega
  rw [ad, pow_add] at x
  rw [← hj, pow_add, id'] at y
  have xle : (2:ℚ)^d * weight X < 257^j := by
    apply lt_of_mul_lt_mul_left (a:=(2:ℚ)^i) _ (by positivity)
    nlinarith only [x,x0]
  have yle : (257:ℚ)^j * weight Y < 2^(d+1) := by
    apply lt_of_mul_lt_mul_right (a:=(257:ℚ)^j') _ (by positivity)
    nlinarith only [y,y0]
  have lo : (2 : ℚ)^d ≤ 257^j := le_trans (by simpa using (mul_le_mul_of_nonneg_left xw (by positivity : 0 ≤ (2:ℚ)^d))) xle.le
  have up : (257 : ℚ)^j < 2^(d+1) := lt_of_le_of_lt (by simpa using (mul_le_mul_of_nonneg_left yw (by positivity : 0 ≤ (257:ℚ)^j))) yle
  have nd : (257^j).log2 = d := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast lo) (by exact_mod_cast up)
  refine ⟨ia,nd,?_,?_⟩ <;> rw [phase,nd]
  · apply (lt_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm (weight X)] using xle
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    simpa [pow_succ,mul_comm] using yle

end Tree257

namespace Tree257
open Finset

/-- Strict rational bounds for the normalized power, checked with integer products. -/
def insideWindow (loN loD hiN hiD j : ℕ) : Bool :=
  let z := 257^j
  let t := 2^z.log2
  decide (loN*t < loD*z ∧ hiD*z < hiN*t)

theorem window_lower {j K loN loD hiN hiD : ℕ} (D : 0 < loD) (E : 0 < hiD)
    (low : (loN:ℚ)/loD < phase j) (high : phase j < (hiN:ℚ)/hiD)
    (cert : (List.range K).all (fun k => !(insideWindow loN loD hiN hiD k)) = true) : K ≤ j := by
  by_contra! small
  have s := List.all_eq_true.mp cert j (List.mem_range.mpr small)
  have d1 : (0 : ℚ) < loD := by exact_mod_cast D
  have d2 : (0 : ℚ) < hiD := by exact_mod_cast E
  have t : (0 : ℚ) < 2^(257^j).log2 := by positivity
  have L := (div_lt_div_iff₀ d1 t).mp low
  have H := (div_lt_div_iff₀ t d2).mp high
  rw [mul_comm ((257:ℚ)^j)] at L H
  have ok : insideWindow loN loD hiN hiD j = true := by
    apply decide_eq_true
    exact ⟨by exact_mod_cast L, by exact_mod_cast H⟩
  simp [ok] at s

theorem window_of_clusters {X Y L R : Finset ℕ} {j : ℕ} {lo hi : ℚ}
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (lsub : L ⊆ X) (rsub : R ⊆ Y) (lower : weight L = lo) (upper : hi * weight R = 2) :
    lo < phase j ∧ phase j < hi := by
  refine ⟨lower ▸ (weight_mono lsub).trans_lt lb,?_⟩
  apply lt_of_mul_lt_mul_right (a:=weight R) _ (weight_pos R).le
  rw [upper]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (weight_mono rsub) (by unfold phase; positivity)) ub

end Tree257

namespace Tree257
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem cluster19 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p19 : 19 ∈ T) : ({19,5,3} : Finset ℕ) ⊆ T := by
  have p5 := closed 5 19 (by norm_num) (by decide) (by decide) p19 (by decide)
  have p3 := closed 3 5 (by norm_num) (by decide) (by decide) p5 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

private theorem cluster223 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p223 : 223 ∈ T) : ({223,7} : Finset ℕ) ⊆ T := by
  have p7 := closed 7 223 (by norm_num) (by decide) (by decide) p223 (by decide)
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl <;> assumption

private theorem cluster31 {T : Finset ℕ}
    (closed : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈T → c∣q+1 → c∈T)
    (p31 : 31 ∈ T) : ({31} : Finset ℕ) ⊆ T := by
  simpa using p31

/-- Integer comparisons certify every assignment of the three forced chains. -/
theorem six_prefix_exponent {P X Y : Finset ℕ} {j : ℕ}
    (cover : ∀ p ∈ P, p∈X ∨ p∈Y)
    (closedX : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X)
    (closedY : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y)
    (lb : weight X < phase j) (ub : phase j * weight Y < 2)
    (p19 : 19∈P) (p223 : 223∈P) (p31 : 31∈P) : 44 ≤ j := by
  have s0 := (cover 19 p19).imp (cluster19 closedX) (cluster19 closedY)
  have s1 := (cover 223 p223).imp (cluster223 closedX) (cluster223 closedY)
  have s2 := (cover 31 p31).imp (cluster31 closedX) (cluster31 closedY)
  rcases s0 with s0|s0 <;> rcases s1 with s1|s1 <;> rcases s2 with s2|s2
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(262144:ℚ)/131347) (hi:=(2:ℚ)/1) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) s2) (Finset.empty_subset Y)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=262144) (loD:=131347) (hiN:=2) (hiD:=1)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(8192:ℚ)/4237) (hi:=(31:ℚ)/16) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s1) (Finset.union_subset (Finset.empty_subset Y) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=8192) (loD:=4237) (hiN:=31) (hiD:=16)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1024:ℚ)/589) (hi:=(223:ℚ)/128) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s0) s2) (Finset.union_subset (Finset.empty_subset Y) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=1024) (loD:=589) (hiN:=223) (hiD:=128)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32:ℚ)/19) (hi:=(6913:ℚ)/4096) lb ub
      (Finset.union_subset (Finset.empty_subset X) s0) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=32) (loD:=19) (hiN:=6913) (hiD:=4096)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(8192:ℚ)/6913) (hi:=(19:ℚ)/16) lb ub
      (Finset.union_subset (Finset.union_subset (Finset.empty_subset X) s1) s2) (Finset.union_subset (Finset.empty_subset Y) s0)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=8192) (loD:=6913) (hiN:=19) (hiD:=16)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(256:ℚ)/223) (hi:=(589:ℚ)/512) lb ub
      (Finset.union_subset (Finset.empty_subset X) s1) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=256) (loD:=223) (hiN:=589) (hiD:=512)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(32:ℚ)/31) (hi:=(4237:ℚ)/4096) lb ub
      (Finset.union_subset (Finset.empty_subset X) s2) (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=32) (loD:=31) (hiN:=4237) (hiD:=4096)
      (by decide) (by decide) lo hi (by decide +kernel)
  · obtain ⟨lo,hi⟩ := window_of_clusters (lo:=(1:ℚ)/1) (hi:=(131347:ℚ)/131072) lb ub
      (Finset.empty_subset X) (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.empty_subset Y) s0) s1) s2)
      (by decide +kernel) (by decide +kernel)
    exact window_lower (K:=44) (loN:=1) (loD:=1) (hiN:=131347) (hiD:=131072)
      (by decide) (by decide) lo hi (by decide +kernel)

end Tree257

/-
Combines the two source partition with @parton69's unconditional six-prime
prefix for a ≥ 24. Prefix source:
https://github.com/parton69/open-math-agents/blob/86bee282fa3c169571575977f26d82a06a22b0fc/research/erdos1052/curiosai/Exceptional257.lean .
-/
namespace Tree257
open Finset
set_option maxRecDepth 8192

theorem gap_of_three_chains {P : Finset ℕ} {a e : ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 257)
    (balance : (2^a+1)*(257^e+1)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (h19 : 19 ∈ P) (h31 : 31 ∈ P) (h223 : 223 ∈ P) : 352 ≤ a := by
  obtain ⟨X,hX,i,j,i',j',bx,by',hi,hj⟩ := allocation pr balance
  let Y := P \ X
  have hY : Y ⊆ P := sdiff_subset
  have px q (h : q∈X) := (pr q (hX h)).1
  have py q (h : q∈Y) := (pr q (hY h)).1
  obtain ⟨_,hd,lb,ub⟩ := pool_phase (X:=X) (Y:=Y) (fun q h => (px q h).pos)
    (fun q h => (py q h).pos) bx by' hi hj
  have cover (q : ℕ) (hq : q∈P) : q ∈ X ∨ q ∈ Y := by
    by_cases x : q ∈ X
    · exact Or.inl x
    · exact Or.inr (mem_sdiff.mpr ⟨hq,x⟩)
  have xclose : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈X → c∣q+1 → c∈X :=
    fun _ _ hp h2 hz hq h => same_pool px bx hp h2 hz hq h
  have yclose : ∀ c q : ℕ, c.Prime → c≠2 → c≠257 → q∈Y → c∣q+1 → c∈Y :=
    fun _ _ hp h2 hz hq h => same_pool py by' hp h2 hz hq h
  have j44 := six_prefix_exponent cover xclose yclose lb ub h19 h223 h31
  have le : (257^44 : ℕ).log2 ≤ (257^j).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.pow_le_pow_right (by decide : 0 < 257) j44)
  have base : (257^44 : ℕ).log2 = 352 := by decide +kernel
  omega

/-- This gap is valid without restricting a modulo 16, parity of e, or imposing 5 ∣ n. -/
theorem gap_for_257 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=257)
    (large : 24 ≤ padicValNat 2 n) : 352 ≤ padicValNat 2 n := by
  obtain ⟨_,_,_,_,p19,p31,p223⟩ := OMA.UnitaryForest.forced257 perfect rep large
  let P := OMA.UnitaryForest.simple n 257
  have prime257 : Nat.Prime 257 := by decide
  have ze : 2 ≤ n.factorization 257 :=
    (prime257.pow_dvd_iff_le_factorization perfect.2.ne').mp ((rep 257).mpr rfl).2.2
  have zpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime257,Nat.dvd_of_factorization_pos (by omega),perfect.2.ne'⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors) (q2 : q ≠ 2) (q257 : q ≠ 257) : n.factorization q=1 := by
    have p := Nat.prime_of_mem_primeFactors hq
    have pos := p.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have ln : ¬2 ≤ n.factorization q := fun k =>
      q257 ((rep q).mp ⟨p,q2,(p.pow_dvd_iff_le_factorization perfect.2.ne').mpr k⟩)
    omega
  obtain ⟨pr,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect zpf
    (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have prime (q : ℕ) (hq : q∈P) : q.Prime ∧ q ≠ 2 ∧ q ≠ 257 := by
    refine ⟨(pr q hq).1,(pr q hq).2,?_⟩
    exact fun heq => (mem_filter.mp hq).2 (mem_singleton.mpr heq)
  have member (q : ℕ) (hp : q.Prime) (h2 : q≠2) (hz : q≠257) (d : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,d,perfect.2.ne'⟩⟩, by simpa using hz⟩
  apply gap_of_three_chains (P:=P) (e:=n.factorization 257) prime
  · change (2^padicValNat 2 n+1)*(1+257^n.factorization 257)*(∏ q ∈ P, (q+1)) =
      2^(padicValNat 2 n+1)*257^n.factorization 257*(∏ q ∈ P,q) at E
    simpa only [Nat.add_comm 1 (257^n.factorization 257)] using E
  · exact member 19 (by decide) (by decide) (by decide) p19
  · exact member 31 (by decide) (by decide) (by decide) p31
  · exact member 223 (by decide) (by decide) (by decide) p223

theorem small_branch_or_360 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2∣n ↔ p=257)
    (class8 : padicValNat 2 n % 16 = 8) :
    padicValNat 2 n = 8 ∨ 360 ≤ padicValNat 2 n := by
  by_cases h : 24 ≤ padicValNat 2 n
  · have := gap_for_257 perfect rep h; omega
  · omega

end Tree257

/-
# Excluding two-adic valuation eight in the 5-divisor case

Primes below 97 are charged by the two-adic valuation of their successors.
Closure removes 43 and 67, leaving eight optional primes besides 3 and 5.
The rational balance follows the argument in @physbuzz's 257 certificate.
-/
namespace Tree257Eight
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem finite_table :
    ∀ S ∈ ({3,5,7,13,19,31,37,61,73,79} : Finset ℕ).powerset,
      3 ∈ S → 5 ∈ S → (13 ∈ S → 7 ∈ S) → (37 ∈ S → 19 ∈ S) →
      (61 ∈ S → 31 ∈ S) → (73 ∈ S → 37 ∈ S) →
      (∑ p ∈ S,(p+1).factorization 2) ≤ 8 →
      (∏ p ∈ S,(1+1/(p:ℚ))) * (98/97 : ℚ)^(8-∑ p ∈ S,(p+1).factorization 2) ≤ 12544/6305 := by
  decide +kernel

private theorem dyadic_budget {P : Finset ℕ} {e : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^8+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(8+1)*257^e*∏ p ∈ P,p) :
    (∑ p ∈ P,(p+1).factorization 2) ≤ 8 := by
  have ev : 2 ∣ 1+257^e := by
    have h : Odd (257^e : ℕ) := (by decide : Odd (257:ℕ)).pow
    obtain ⟨k,hk⟩ := h
    omega
  have hv : 0 < (1+257^e).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd (by positivity) ev
  have hzero : ∑ p ∈ P,p.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h => (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h).symm
  have hs : ∏ q ∈ P, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro q _; omega)
  have hp : ∏ q ∈ P, q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).1.ne_zero)
  have xx := congrArg (fun m : ℕ => m.factorization 2) E
  change ((2^8+1)*(1+257^e)*(∏ p ∈ P,(p+1))).factorization 2 =
    (2^(8+1)*257^e*(∏ p ∈ P,p)).factorization 2 at xx
  rw [Nat.factorization_mul (by positivity) hs, Nat.factorization_mul (by norm_num : 2^8+1≠0) (by positivity),
    Nat.factorization_mul (by positivity) hp, Nat.factorization_mul (by norm_num : 2^(8+1)≠0) (by positivity),
    Nat.factorization_prod (fun q (_ : q ∈ P) => by omega : ∀ q ∈ P, q+1≠0),
    Nat.factorization_prod (fun q hq => (hP q hq).1.ne_zero),Nat.prime_two.factorization_pow,
    (by norm_num : Nat.Prime 257).factorization_pow] at xx
  simp only [Finsupp.add_apply,Finsupp.finsetSum_apply,hzero,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2:ℕ)≠257),add_zero] at xx
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem capped_product {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (h5 : 5 ∈ P)
    (closure : ∀ c, c.Prime → c≠2 → c ∉ ({257}:Finset ℕ) → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (unique : ∀ c, c.Prime → c≠2 → c ∉ ({257}:Finset ℕ) → ∀ p ∈ P, ∀ r ∈ P, c ∣ p+1 → c ∣ r+1 → p=r)
    (hb : (∑ p ∈ P,(p+1).factorization 2) ≤ 8) : (∏ p ∈ P,(1+1/(p:ℚ))) ≤ 12544/6305 := by
  classical
  let S := P.filter (fun q => q<97)
  let T := P.filter (fun q => ¬q<97)
  have h3 := closure 3 (by decide) (by decide) (by decide) 5 h5 (by decide)
  have own (q : ℕ) (hq : q ∈ P) (hd : 3 ∣ q+1) : q=5 :=
    unique 3 (by decide) (by decide) (by decide) q hq 5 h5 hd (by decide)
  have no11 : 11 ∉ P := fun h => (by decide : 11≠5) (own _ h (by decide))
  have no17 : 17 ∉ P := fun h => (by decide : 17≠5) (own _ h (by decide))
  have known : ∀ x : Fin 97, x.val.Prime → x.val≠2 → (3 ∣ x.val+1 → x.val=5) →
      ¬11 ∣ x.val+1 → ¬17 ∣ x.val+1 → x.val ∈ ({3,5,7,13,19,31,37,61,73,79}:Finset ℕ) := by decide +kernel
  have hsub : S ⊆ ({3,5,7,13,19,31,37,61,73,79}:Finset ℕ) := by
    intro q hq
    obtain ⟨hqP,hql⟩ := Finset.mem_filter.mp hq
    exact known ⟨q,hql⟩ (hP q hqP).1 (hP q hqP).2 (own q hqP)
      (fun h => no11 (closure 11 (by decide) (by decide) (by decide) q hqP h))
      (fun h => no17 (closure 17 (by decide) (by decide) (by decide) q hqP h))
  have down (r q : ℕ) (hr : r.Prime) (hr2 : r≠2) (hr257 : r ∉ ({257}:Finset ℕ))
      (hl : r<97) (hd : r ∣ q+1) (hq : q ∈ S) : r ∈ S :=
    Finset.mem_filter.mpr ⟨closure r hr hr2 hr257 q (Finset.mem_filter.mp hq).1 hd,hl⟩
  have hsum : (∑ q ∈ S,(q+1).factorization 2)+(∑ q ∈ T,(q+1).factorization 2)
      = ∑ q ∈ P,(q+1).factorization 2 :=
    Finset.sum_filter_add_sum_filter_not P (fun q => q<97) (fun q => (q+1).factorization 2)
  have hs := finite_table S (Finset.mem_powerset.mpr hsub)
    (Finset.mem_filter.mpr ⟨h3,by decide⟩) (Finset.mem_filter.mpr ⟨h5,by decide⟩)
    (down 7 13 (by decide) (by decide) (by decide) (by decide) (by decide))
    (down 19 37 (by decide) (by decide) (by decide) (by decide) (by decide))
    (down 31 61 (by decide) (by decide) (by decide) (by decide) (by decide))
    (down 37 73 (by decide) (by decide) (by decide) (by decide) (by decide)) (by omega)
  have hcard : T.card ≤ ∑ p ∈ T,(p+1).factorization 2 := by
    calc
      _ = ∑ _p ∈ T,1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun p hpt => by
        have hpr := hP p (Finset.mem_filter.mp hpt).1
        have hod := hpr.1.eq_two_or_odd.resolve_left hpr.2
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega))
  have ht : (∏ p ∈ T,(1+1/(p:ℚ))) ≤ (98/97:ℚ)^(8-∑ q ∈ S,(q+1).factorization 2) := by
    calc
      _ ≤ ∏ _p ∈ T,(98/97:ℚ) := Finset.prod_le_prod (fun _ _ => by positivity) (fun p hpt => by
        have hp : (97:ℚ) ≤ p := by exact_mod_cast (show 97 ≤ p by have := (Finset.mem_filter.mp hpt).2; omega)
        have hdiv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<97) hp
        linarith only [hdiv])
      _ = (98/97:ℚ)^T.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun q => q<97) (fun q => 1+1/(q:ℚ))]
  exact (mul_le_mul_of_nonneg_left ht (by exact Finset.prod_nonneg (fun _ _ => by positivity))).trans hs

set_option maxRecDepth 8192 in
theorem eight_impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=257) (h5 : 5 ∣ n) :
    padicValNat 2 n ≠ 8 := by
  intro ha
  obtain ⟨hn,hs⟩ := simple_of_unique_repeated h.2.ne' rep
  have h257 : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hn,h.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one h h257 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,ha] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
  let e := n.factorization 257
  change (2^8+1)*(1+257^e)*(∏ p ∈ P,(p+1)) = 2^(8+1)*257^e*∏ p ∈ P,p at E
  have h5P : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h5,h.2.ne'⟩⟩,by decide⟩
  obtain ⟨cl,-,un,-⟩ := facts hp (prime_dvd_prime_pow (z:=257) (e:=e) (by norm_num)) E
  have hwt := capped_product hp h5P cl un (dyadic_budget hp E)
  have el : 2 ≤ e := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization h.2.ne').mp ((rep 257).mpr rfl).2.2
  have hden : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos (fun p hq => by exact_mod_cast (hp p hq).1.pos)
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have hratio : (∏ p ∈ P,(1+1/(p:ℚ))) = (∏ p ∈ P,((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hq
    have : (0:ℚ) < p := by exact_mod_cast (hp p hq).1.pos
    field_simp
  have heq : (1+1/(2:ℚ)^8)*(1+1/(257:ℚ)^e)*(∏ p ∈ P,(1+1/(p:ℚ))) = 2 := by
    rw [hratio]
    field_simp
    norm_num at hcast ⊢
    linarith only [hcast]
  have limit : 1+1/(257:ℚ)^e ≤ 1+1/(257:ℚ)^2 :=
    add_le_add (le_refl 1) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) el))
  have bounded := mul_le_mul (mul_le_mul_of_nonneg_left limit (by norm_num : (0:ℚ) ≤ 1+1/(2:ℚ)^8))
    hwt (by exact Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  rw [heq] at bounded
  norm_num at bounded

end Tree257Eight

namespace Tree257
/-- The 5-divisor branch of the 257 problem has no dyadic exponent below 360. -/
theorem at_least_360 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (residue : padicValNat 2 n % 16 = 8) (five : 5 ∣ n) :
    360 ≤ padicValNat 2 n :=
  (small_branch_or_360 hn rep residue).resolve_left (Tree257Eight.eight_impossible hn rep five)
end Tree257
#print axioms Tree257.gap_for_257
#print axioms Tree257Eight.eight_impossible
#print axioms Tree257.at_least_360
