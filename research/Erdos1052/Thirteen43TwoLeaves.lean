import Thirteen43PrimeOnly
import Eleven37PrimeBlock

/-! Both original 43 residuals force two distinct vertices whose successors have no ordinary prime divisor in the support. -/
namespace OMA.Thirteen43TwoLeaves
open Finset OMA.QIndex OMA.QSquare OMA.PrimeBlock OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev permitted (x : ℕ) := x.Prime ∧ x∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)

private def bound (r : ℕ) : ℚ := if r=23 then 15/14 else B r

private theorem cap_B (r : ℕ) : bound r≤B r := by
  by_cases e : r=23
  · rw [e];norm_num [bound,B]
  · exact le_of_eq (if_neg e)

private theorem cap_all {r : ℕ} (low : r=23 ∨ 29≤r) : bound r≤15/14 := by
  rcases low with rfl|big
  · norm_num [bound]
  · calc
      bound r≤B r := cap_B r
      _ ≤ B 29 := B_anti (by decide) big
      _ = _ := by norm_num [B]

private theorem cap_step {c r : ℕ} (cp : c.Prime) (c2 : c≠2) (rp : r.Prime) (r2 : r≠2)
    (edge : c∣r+1) : (1+1/(c:ℚ))*bound r ≤ bound c := by
  have ht := two_mul_le cp c2 rp r2 edge
  by_cases special : c=23
  · subst c
    obtain ⟨k,eq⟩ := edge
    have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    have high : 91≤r := by
      by_contra! no
      have val : r=45 := by omega
      exact (by decide : ¬Nat.Prime 45) (val ▸ rp)
    calc
      (1+1/(23:ℚ))*bound r ≤ (1+1/(23:ℚ))*B 91 :=
        mul_le_mul_of_nonneg_left ((cap_B r).trans (B_anti (by decide) high)) (by norm_num)
      _ ≤ _ := by norm_num [bound,B]
  · calc
      _ ≤ (1+1/(c:ℚ))*B r := mul_le_mul_of_nonneg_left (cap_B _) (by positivity)
      _ ≤ B c := B_step cp.two_le ht
      _ = _ := (if_neg special).symm

private theorem same_supplier {D G n : ℕ} {R : Finset ℕ}
    (pg : 0<G) (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ ¬r∣G)
    (bal : D*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r))
    {c p q : ℕ} (cm : c∈R) (mp : p∈R) (mq : q∈R) (ep : c∣p+1) (eq : c∣q+1) : p=q := by
  by_contra ne
  have v := outside_valuation (fun r m => (pr r m).1) pg bal c (pr _ cm).2.1 (pr _ cm).2.2
  have more := single_le_sum (f:=fun r:ℕ => (r+1).factorization c) (fun _ _ => Nat.zero_le _)
    (show q∈R.erase p from mem_erase.mpr ⟨Ne.symm ne,mq⟩)
  have back := sum_erase_add R (fun r : ℕ => (r+1).factorization c) mp
  have pv : 0<(p+1).factorization c := (pr c cm).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
  have qv : 0<(q+1).factorization c := (pr c cm).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
  rw [if_pos cm] at v
  omega

theorem path_cap {D G n : ℕ} {R : Finset ℕ} (pg : 0<G)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ ¬r∣G) (bal : D*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r))
    (β : ℕ → ℚ) (C : ℚ) (cost : ∀r∈R,0≤β r ∧ β r≤C)
    (term : ∀r∈R,1+1/(r:ℚ)≤β r)
    (transition : ∀c∈R,∀r∈R,c∣r+1 → (1+1/(c:ℚ))*β r≤β c) :
    mass R ≤ C^(leaves R).card := by
  classical
  let g (r : ℕ) := if h : ∃c∈R,c∣r+1 then h.choose else 1
  have spec {r : ℕ} (h : ∃c∈R,c∣r+1) : g r∈R ∧ g r∣r+1 := by simpa only [g,dif_pos h] using h.choose_spec
  have any {r : ℕ} (m : g r∈R) : ∃c∈R,c∣r+1 := by
    by_contra none
    have eq : g r=1 := by simp only [g,dif_neg none]
    exact Nat.not_prime_one (pr _ (eq ▸ m)).1
  have path : mass R≤∏x∈R.filter (fun r => g r∉R),β x := by
    apply path_bound g β R.card R rfl (fun r m => (pr r m).1.pos)
    · intro r m gm
      have h := two_mul_le (pr _ gm).1 (pr _ gm).2.1 (pr _ m).1 (pr _ m).2.1 (spec (any gm)).2
      have c := (pr _ gm).1.two_le
      omega
    · intro p mp q mq gm id
      exact same_supplier pg pr bal gm mp mq (spec (any gm)).2 (id ▸ (spec (any (id ▸ gm))).2)
    · exact term
    · intro r m gm;exact transition (g r) gm r m (spec (any gm)).2
  have id : R.filter (fun x => g x∉R)=leaves R := by
    ext r
    simp only [leaves,mem_filter]
    refine and_congr_right fun _ => ⟨fun n c m d => n (spec ⟨c,m,d⟩).1,?_⟩
    intro none gm
    obtain ⟨c,m,dv⟩ := any gm
    exact none c m dv
  rw [id] at path
  have prodle : (∏r∈leaves R,β r)≤∏_r∈leaves R,C := by
    apply prod_le_prod
    · intro r m;exact (cost r (mem_filter.mp m).1).1
    · intro r m;exact (cost r (mem_filter.mp m).1).2
  rw [prod_const] at prodle
  exact path.trans prodle

theorem mass_forces_leaves {D G n : ℕ} {R : Finset ℕ} (pg : 0<G)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ ¬r∣G) (low : ∀r∈R,r=23 ∨ 29≤r)
    (bal : D*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r)) (high : (15:ℚ)/14 < mass R) :
    2≤(leaves R).card := by
  have path := path_cap pg pr bal bound (15/14) (fun r m => ⟨?_,cap_all (low r m)⟩)
    (fun r m => ?_) (fun c cm r rm edge => cap_step (pr c cm).1 (pr c cm).2.1 (pr r rm).1 (pr r rm).2.1 edge)
  · by_contra! small
    have cap := pow_le_pow_right₀ (by norm_num : 1≤(15:ℚ)/14) (show (leaves R).card≤1 by omega)
    rw [pow_one] at cap
    exact (not_lt_of_ge (path.trans cap)) high
  · by_cases e : r=23
    · rw [bound,if_pos e];norm_num
    · have big := (pr r m).1.two_le
      have rb : (2:ℚ)≤r := by exact_mod_cast big
      rw [bound,if_neg e,B];exact div_nonneg (by positivity) (by linarith)
  · by_cases e : r=23
    · subst r;norm_num [bound]
    · rw [bound,if_neg e];exact one_add_le_B (pr r m).1.two_le

theorem raw_data {a G : ℕ} {V : Finset ℕ} (pool : G=3^7*257 ∨ G=3^6*773)
    (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*G*(∏r∈V,r)) :
    0<G ∧ (∀r∈V,r.Prime ∧ r≠2 ∧ ¬r∣G) ∧ (∀r∈V,r=23 ∨ 29≤r) ∧ (15:ℚ)/14 < mass V := by
  have pg : 0<G := by rcases pool with rfl|rfl <;> decide
  have loG : 562059≤G := by rcases pool with rfl|rfl <;> decide
  have fixed : ∀c∈G.primeFactors,c∈({3,257,773}:Finset ℕ) := by
    rcases pool with rfl|rfl <;> decide +kernel
  have permitted' {r : ℕ} (m : r∈V) : r.Prime ∧ r≠2 ∧ ¬r∣G := by
    obtain ⟨rp,off⟩ := pr r m
    have n2 : r≠2 := fun eq => by subst r;exact off (by decide)
    refine ⟨rp,n2,fun dv => ?_⟩
    have member := fixed r (Nat.mem_primeFactors.mpr ⟨rp,dv,pg.ne'⟩)
    apply off
    exact (show ({3,257,773}:Finset ℕ)⊆{2,3,5,7,11,13,17,19,43,103,257,617,773,398581} by decide) member
  have low {r : ℕ} (m : r∈V) : r=23 ∨ 29≤r := by
    by_contra! n
    have table : ∀x∈List.range 29,permitted x → x=23 := by decide +kernel
    exact n.1 (table _ (List.mem_range.mpr n.2) (pr r m))
  have scalar := ThirteenPhase.scalar (fun r m => (pr r m).1.pos) bal
  change (((2^a+1)*2^20:ℕ):ℚ)*mass V=((2^(a+1)*G:ℕ):ℚ) at scalar
  push_cast at scalar
  rw [pow_succ (2:ℚ) a] at scalar
  have before : (65536:ℚ)≤2^a := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) floor
  have lb : (562059:ℚ)≤G := by exact_mod_cast loG
  have high : (15:ℚ)/14 < mass V := by
    by_contra! sm
    have cap := mul_le_mul_of_nonneg_left sm (by positivity : 0≤((2:ℚ)^a+1)*2^20)
    have min := mul_le_mul_of_nonneg_left lb (by positivity : 0≤(2:ℚ)^a)
    nlinarith only [cap,before,scalar,min]
  exact ⟨pg,fun _ m => permitted' m,fun _ m => low m,high⟩

theorem raw_two_leaves {a G : ℕ} {V : Finset ℕ} (pool : G=3^7*257 ∨ G=3^6*773)
    (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*G*(∏r∈V,r)) : 2≤(leaves V).card := by
  obtain ⟨pg,rp,low,high⟩ := raw_data pool floor pr bal
  exact mass_forces_leaves pg rp low bal high

/-- A residual must have two binary source primes or some vertex with two ordinary children. -/
theorem roots_or_fork {a G : ℕ} {V : Finset ℕ} (pool : G=3^7*257 ∨ G=3^6*773)
    (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*G*(∏r∈V,r)) :
    (∃x∈V,∃y∈V,x≠y ∧ x∣2^a+1 ∧ y∣2^a+1) ∨
      ∃z∈V,∃x∈V,∃y∈V,x≠y ∧ x∣z+1 ∧ y∣z+1 := by
  classical
  have leafCount := raw_two_leaves pool floor pr bal
  have subset : leaves V⊆V := filter_subset _ _
  have cardBound := card_le_card subset
  have live : V.Nonempty := card_pos.mp (by omega)
  have odd {r : ℕ} (m : r∈V) : r≠2 := by intro e;subst r;exact (pr 2 m).2 (by decide)
  have supplier {c : ℕ} (m : c∈V) (off : ¬c∣2^a+1) : ∃z∈V,c∣z+1 := by
    have dv : c∣2^(a+1)*G*(∏r∈V,r) := (dvd_prod_of_mem (fun x:ℕ => x) m).mul_left _
    rw [←bal] at dv
    rcases (pr c m).1.dvd_mul.mp dv with eq|ed
    · rcases (pr c m).1.dvd_mul.mp eq with seed|two
      · exact (off seed).elim
      · exact (odd m ((Nat.prime_dvd_prime_iff_eq (pr c m).1 Nat.prime_two).mp
          ((pr c m).1.dvd_of_dvd_pow two))).elim
    · exact (pr c m).1.prime.exists_mem_finset_dvd ed
  let r := V.max' live
  have rm : r∈V := max'_mem _ _
  have root : r∣2^a+1 := by
    by_contra n
    obtain ⟨z,zm,edge⟩ := supplier rm n
    have high := two_mul_le (pr r rm).1 (odd rm) (pr z zm).1 (odd zm) edge
    have bound : z≤r := le_max' _ _ zm
    have pos := (pr r rm).1.two_le
    omega
  by_cases more : ∃x∈V,∃y∈V,x≠y ∧ x∣2^a+1 ∧ y∣2^a+1
  · exact .inl more
  · right
    have child (c : ℕ) (m : c∈V.erase r) : ∃z∈V,c∣z+1 :=
      supplier (mem_erase.mp m).2 fun cd => more ⟨c,(mem_erase.mp m).2,r,rm,(mem_erase.mp m).1,cd,root⟩
    let parent (c : ℕ) := if h : c∈V.erase r then (child c h).choose else 0
    have props {c : ℕ} (m : c∈V.erase r) : parent c∈V ∧ c∣parent c+1 := by
      simpa only [parent,dif_pos m] using (child c m).choose_spec
    by_contra! nf
    have card : (V.erase r).card≤(V\leaves V).card := by
      apply card_le_card_of_injOn parent
      · intro c m
        refine mem_sdiff.mpr ⟨(props m).1,?_⟩
        intro last
        exact (mem_filter.mp last).2 c (mem_erase.mp m).2 (props m).2
      · intro x mx y my e
        by_contra ne
        exact nf (parent x) (props mx).1 x (mem_erase.mp mx).2 y (mem_erase.mp my).2 ne (props mx).2 (e ▸ (props my).2)
    rw [card_erase_of_mem rm,card_sdiff_of_subset subset] at card
    omega

/-- A single reduced binary prime requires a genuine fork even when a fixed omitted prime was removed from the source. -/
theorem prime_part_fork {a G C P : ℕ} {V : Finset ℕ} (pool : G=3^7*257 ∨ G=3^6*773)
    (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*G*(∏r∈V,r))
    (seed : 2^a+1=C*P) (prime : P.Prime) (fixed : ∀r∈V,¬r∣C) :
    ∃z∈V,∃x∈V,∃y∈V,x≠y ∧ x∣z+1 ∧ y∣z+1 := by
  rcases roots_or_fork pool floor pr bal with ⟨x,xm,y,ym,ne,xd,yd⟩|fork
  · have eq {r : ℕ} (m : r∈V) (d : r∣2^a+1) : r=P := by
      rw [seed] at d
      exact (Nat.prime_dvd_prime_iff_eq (pr r m).1 prime).mp (((pr r m).1.dvd_mul.mp d).resolve_left (fixed r m))
    exact (ne ((eq xm xd).trans (eq ym yd).symm)).elim
  · exact fork

end OMA.Thirteen43TwoLeaves
#print axioms OMA.Thirteen43TwoLeaves.mass_forces_leaves
#print axioms OMA.Thirteen43TwoLeaves.raw_two_leaves
#print axioms OMA.Thirteen43TwoLeaves.roots_or_fork
#print axioms OMA.Thirteen43TwoLeaves.prime_part_fork
