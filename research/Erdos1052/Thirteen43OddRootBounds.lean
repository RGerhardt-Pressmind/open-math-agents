import Thirteen43OddIndices

/-!
# Number and size of the primitive odd-source primes

At most seven or six primitive source primes can draw on an external odd
factor anywhere in their predecessor trees. The other primes have different
Mersenne leaves. The total dyadic valuation of all shifts gives the quadratic
count bound, and the squarefree factorization of the source forces a prime
divisor of size exponential in the square root of the index.
-/

section
/- For the two 43-supplier residuals, the ternary budget limits whole predecessor trees of primitive terminals. A Sophie prime source forces recursively admissible and squarefree shifts. -/

section

/- The fixed odd budget bounds the number of exceptional primitive divisors.
Each such divisor consumes a three directly, or else has its own predecessor
that consumes a three, or else receives the single external supplier. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem factor_balance {D n j q : ℕ} {V : Finset ℕ} (qp : q.Prime)
    (pr : ∀p∈V,p.Prime)
    (bal : D*(∏r∈V,(r+1))=2^n*(3^j*q)*(∏r∈V,r)) (c : ℕ) (c2 : c≠2) :
    D.factorization c+(∑r∈V,(r+1).factorization c) =
      (if 3=c then j else 0)+(if q=c then 1 else 0)+(if c∈V then 1 else 0) := by
  have den : (∏r∈V,r)≠0 := (prod_pos (fun r m => (pr r m).pos)).ne'
  have num : (∏r∈V,(r+1))≠0 := (prod_pos (fun r _ => Nat.succ_pos r)).ne'
  have low : 0<2^n*(3^j*q)*(∏r∈V,r) := by have := qp.pos;positivity
  rw [←bal] at low
  have nz := (Nat.pos_of_mul_pos_right low).ne'
  have f := congrArg Nat.factorization bal
  rw [Nat.factorization_mul nz num,Nat.factorization_mul (a:=2^n*(3^j*q)) (by have := qp.pos;positivity) den,
    Nat.factorization_mul (a:=2^n) (by positivity) (by have := qp.pos;positivity),
    Nat.factorization_mul (a:=3^j) (by positivity) qp.ne_zero,qp.factorization,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (g:=fun r:ℕ=>r) (fun r m => (pr r m).ne_zero)] at f
  have values := congrArg (fun F : ℕ →₀ ℕ => F c) f
  have simple : (∑r∈V,r.factorization c)=if c∈V then 1 else 0 := by
    calc (∑r∈V,r.factorization c) = ∑r∈V, (if r=c then 1 else 0) := by
          apply sum_congr rfl
          intro r m
          rw [(pr r m).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm c2,if_false,zero_add] using values

def charged_vertices (V : Finset ℕ) : Finset ℕ := V.filter fun r => 3∣r+1
def exceptional_terminals (a : ℕ) : Finset ℕ := (wagstaff a).primeFactors.filter fun r => r%24≠1

theorem charged_vertices_bound {k a q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (three : 3∣2^a+1) (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (charged_vertices V).card≤k := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q3 : q≠3 := by rcases sup with rfl|rfl <;> decide
  have off : 3∉V := fun m => (pr 3 m).2 (by decide)
  have eq := reduced_eq three eqn
  have f := factor_balance qp (fun p m => (pr p m).1) eq 3 (by decide)
  simp [q3,off] at f
  calc
    (charged_vertices V).card = ∑r∈charged_vertices V,1 := by simp
    _ ≤ ∑r∈charged_vertices V,(r+1).factorization 3 := by
      apply sum_le_sum
      intro r m
      exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp m).2
    _ ≤ ∑r∈V,(r+1).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ k := by omega

private theorem mod_three_factor {N : ℕ} (two : N%3=2) :
    ∃s : ℕ, s.Prime ∧ s∣N ∧ s%3=2 := by
  by_contra! no
  have ones : ∀s∈N.primeFactorsList,s≡1 [MOD 3] := by
    intro s m
    have sp := Nat.prime_of_mem_primeFactorsList m
    have sd := Nat.dvd_of_mem_primeFactorsList m
    have ne := no s sp sd
    have nz : ¬3∣s := fun h => by have h' := h.trans sd;omega
    change s%3=1%3
    omega
  have product (ls : List ℕ) (h : ∀s∈ls,s≡1 [MOD 3]) : ls.prod≡1 [MOD 3] := by
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      simpa only [List.prod_cons,one_mul] using
        (h x (by simp)).mul (ih (fun s m => h s (by simp [m])))
  have prod := product _ ones
  rw [Nat.prod_primeFactorsList (by omega : N≠0)] at prod
  change N%3=1%3 at prod
  omega

/-- A primitive divisor not congruent to 1 modulo 24 either consumes a
three on its own shift or has a predecessor congruent to 2 modulo 3. -/
theorem terminal_charge {r a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (rm : r∈exceptional_terminals a) :
    r∈V ∧ (∀v∈V,¬r∣v+1) ∧
      ∃s∈insert q (charged_vertices V),s=r ∨ s∣r+1 := by
  obtain ⟨m,r24⟩ := mem_filter.mp rm
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp m
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  obtain ⟨three,no9⟩ := source_charge lower odd ap
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' three
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  have not3 : r≠3 := by
    rintro rfl
    obtain ⟨n,en⟩ := rd
    exact no9 ⟨n,by rw [←val,en];ring⟩
  obtain ⟨rv,classes,_,_,term,_⟩ := all_terminals_have_predecessor route lower odd pr eqn rp not3 (rd.trans drop)
  refine ⟨rv,term,?_⟩
  by_cases own : 3∣r+1
  · exact ⟨r,mem_insert_of_mem (mem_filter.mpr ⟨rv,own⟩), Or.inl rfl⟩
  have no3 : ¬3∣r := fun h => not3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h).symm
  have one : r%3=1 := by omega
  have residues : ∀i:Fin 24, (i.val%8=1 ∨ i.val%8=3) → i.val%3=1 → i.val≠1 → i.val=19 := by decide
  have case19 : r%24=19 :=
    residues ⟨r%24,Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 8∣24)] using classes)
      (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3∣24)] using one) r24
  obtain ⟨s,sp,sd,s3⟩ := mod_three_factor (N:=(r+1)/4) (by omega)
  have dv : (r+1)/4∣r+1 := ⟨4,by omega⟩
  have edge := sd.trans dv
  by_cases sq : s=q
  · exact ⟨s,mem_insert.mpr (Or.inl sq),Or.inr edge⟩
  have s2 : s≠2 := by rintro rfl;omega
  have snot3 : s≠3 := by omega
  have qp : q.Prime := by rcases route with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  have sv : s∈V := by
    by_contra off
    exact forbidden_shift qp (fun p m => (pr p m).1) eqn sp s2 snot3 sq off rv edge
  exact ⟨s,mem_insert_of_mem (mem_filter.mpr ⟨sv,by omega⟩), Or.inr edge⟩

theorem unique_supported_shift {a j q c : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V)
    (eligible : c∈insert q V) {r s : ℕ}
    (rm : r∈V) (sm : s∈V) (rd : c∣r+1) (sd : c∣s+1) : r=s := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have qoff : q∉V := by
    intro h
    have o := (pr q h).2
    rcases sup with rfl|rfl <;> exact o (by decide)
  have cp : c.Prime ∧ c≠2 ∧ c≠3 := by
    rcases mem_insert.mp eligible with rfl|active
    · exact ⟨qp,by rcases sup with rfl|rfl <;> decide,by rcases sup with rfl|rfl <;> decide⟩
    · obtain ⟨prime,off⟩ := pr c active
      exact ⟨prime,by rintro rfl;exact off (by decide),by rintro rfl;exact off (by decide)⟩
  have val := factor_balance qp (fun p m => (pr p m).1) eqn c cp.2.1
  have cap : (∑v∈V,(v+1).factorization c)≤1 := by
    simp only [if_neg (Ne.symm cp.2.2),zero_add] at val
    by_cases h : q=c
    · subst c
      simp [qoff] at val
      omega
    · simp only [if_neg h,zero_add] at val
      split at val <;> omega
  by_contra ne
  have more := single_le_sum (f:=fun v:ℕ => (v+1).factorization c) (fun _ _ => Nat.zero_le _)
    (show s∈V.erase r from mem_erase.mpr ⟨Ne.symm ne,sm⟩)
  have back := sum_erase_add V (fun v:ℕ => (v+1).factorization c) rm
  have rpos : 0<(r+1).factorization c := cp.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) rd
  have spos : 0<(s+1).factorization c := cp.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) sd
  omega

/-- All but at most k+1 primitive prime divisors must be 1 modulo 24.
Here k counts the threes remaining after canceling the source's factor 3. -/
theorem exceptional_terminal_bound {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (exceptional_terminals a).card≤k+1 := by
  classical
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  let ends (r : ℕ) (m : r∈exceptional_terminals a) := terminal_charge route lower odd pr eqn m
  let g (r : ℕ) := if h : r∈exceptional_terminals a then (ends r h).2.2.choose else 0
  have assignment {r : ℕ} (m : r∈exceptional_terminals a) :
      g r∈insert q (charged_vertices V) ∧ (g r=r ∨ g r∣r+1) := by
    simpa only [g,dif_pos m] using (ends r m).2.2.choose_spec
  have inj : Set.InjOn g (exceptional_terminals a) := by
    intro r rm s sm same
    obtain ⟨active,ar⟩ := assignment rm
    obtain ⟨_,as⟩ := assignment sm
    rw [←same] at as
    rcases ar with er|dr <;> rcases as with es|ds
    · exact er.symm.trans es
    · exact ((ends r rm).2.1 s (ends s sm).1 (er ▸ ds)).elim
    · exact ((ends s sm).2.1 r (ends r rm).1 (es ▸ dr)).elim
    · exact unique_supported_shift sup pr eqn (by
        rcases mem_insert.mp active with atq|cv
        · exact mem_insert.mpr (Or.inl atq)
        · exact mem_insert_of_mem (mem_filter.mp cv).1) (ends r rm).1 (ends s sm).1 dr ds
  have sub : (exceptional_terminals a).image g⊆insert q (charged_vertices V) := by
    intro v m
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact (assignment mr).1
  have cap := charged_vertices_bound sup (source_charge lower odd ap).1 pr eqn
  calc
    (exceptional_terminals a).card = ((exceptional_terminals a).image g).card := (card_image_of_injOn inj).symm
    _ ≤ (insert q (charged_vertices V)).card := card_le_card sub
    _ ≤ (charged_vertices V).card+1 := card_insert_le _ _
    _ ≤ k+1 := by omega

end OMA.Thirteen43Odd
end
section

/- The shift-factor tree of a prime is determined by the prime itself. At
most seven (respectively six) primitive terminals can have any branch of
this tree that reaches the three budget or the external supplier. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- A finite sequence of ordinary prime divisors of successive shifts ends
at a shift divisible by 3 or by the supplier. -/
inductive charged_history (q : ℕ) : ℕ → Prop where
  | three {r : ℕ} (h : 3∣r+1) : charged_history q r
  | supplier {r : ℕ} (h : q∣r+1) : charged_history q r
  | earlier {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (pq : p≠q)
      (edge : p∣r+1) (before : charged_history q p) : charged_history q r

private inductive Path (V : Finset ℕ) : ℕ → ℕ → Prop where
  | nil (c : ℕ) : Path V c c
  | cons {c x r : ℕ} (m : x∈V) (e : c∣x+1) (tail : Path V x r) : Path V c r

private theorem Path.extend {V : Finset ℕ} {c x r : ℕ} (p : Path V c x) (m : r∈V) (e : x∣r+1) :
    Path V c r := by
  induction p with
  | nil => exact .cons m e (.nil _)
  | cons mx ex _ ih => exact .cons mx ex (ih e)

private theorem same_ending {a j q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V) {c r s : ℕ}
    (first : Path V c r) (second : Path V c s) (cm : c∈insert q V)
    (endR : ∀v∈V,¬r∣v+1) (endS : ∀v∈V,¬s∣v+1) : r=s := by
  induction first generalizing s with
  | nil c =>
    cases second with
    | nil => rfl
    | cons m e _ => exact (endR _ m e).elim
  | cons m e _ ih =>
    cases second with
    | nil => exact (endS _ m e).elim
    | cons m' e' walk =>
      have id := unique_supported_shift sup pr eqn cm m m' e e'
      subst_vars
      exact ih walk (mem_insert_of_mem m) endR endS

private theorem charge_path {a j q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V) {r : ℕ}
    (w : charged_history q r) (rm : r∈V) :
    ∃c∈insert q (charged_vertices V),Path V c r := by
  induction w with
  | three h => exact ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨rm,h⟩),.nil _⟩
  | supplier h => exact ⟨_,mem_insert_self _ _,.cons rm h (.nil _)⟩
  | @earlier p r pp p2 p3 pq edge _ ih =>
    have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
    have inside : p∈V := by
      by_contra off
      exact forbidden_shift qp (fun p m => (pr p m).1) eqn pp p2 p3 pq off rm edge
    obtain ⟨c,m,path⟩ := ih inside
    exact ⟨c,m,path.extend rm edge⟩

theorem wagstaff_terminal {r a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (rm : r∈(wagstaff a).primeFactors) :
    r∈V ∧ 2*a∣r-1 ∧ (r%8=1 ∨ r%8=3) ∧ ∀v∈V,¬r∣v+1 := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  obtain ⟨three,no9⟩ := source_charge lower odd ap
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' three
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have not3 : r≠3 := by
    rintro rfl
    obtain ⟨n,en⟩ := rd
    exact no9 ⟨n,by rw [←val,en];ring⟩
  obtain ⟨rv,mod8,ord,_,out,_⟩ := all_terminals_have_predecessor route lower odd pr eqn rp not3 (rd.trans drop)
  exact ⟨rv,ord,mod8,out⟩

/-- This finite set depends only on a and q. -/
noncomputable def terminals_with_charge (a q : ℕ) : Finset ℕ := by
  classical
  exact (wagstaff a).primeFactors.filter (charged_history q)

theorem history_budget {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (terminals_with_charge a q).card≤(charged_vertices V).card+1 := by
  classical
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have orig {r : ℕ} (m : r∈terminals_with_charge a q) := wagstaff_terminal route lower odd pr eqn (mem_filter.mp m).1
  have represented (r : ℕ) (m : r∈terminals_with_charge a q) :
      ∃c∈insert q (charged_vertices V), Path V c r :=
    charge_path sup pr eqn (mem_filter.mp m).2 (orig m).1
  let f (r : ℕ) := if h : r∈terminals_with_charge a q then (represented r h).choose else 0
  have spec {r : ℕ} (m : r∈terminals_with_charge a q) :
      f r∈insert q (charged_vertices V) ∧ Path V (f r) r := by
    simpa only [f,dif_pos m] using (represented r m).choose_spec
  have inj : Set.InjOn f (terminals_with_charge a q) := by
    intro r rm s sm same
    obtain ⟨cm,er⟩ := spec rm
    obtain ⟨_,es⟩ := spec sm
    rw [←same] at es
    have member : f r∈insert q V := by
      rcases mem_insert.mp cm with v|cv
      · exact mem_insert.mpr (Or.inl v)
      · exact mem_insert_of_mem (mem_filter.mp cv).1
    exact same_ending sup pr eqn er es member (orig rm).2.2.2 (orig sm).2.2.2
  have sub : (terminals_with_charge a q).image f⊆insert q (charged_vertices V) := by
    intro t m
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact (spec mr).1
  calc
    (terminals_with_charge a q).card = ((terminals_with_charge a q).image f).card := (card_image_of_injOn inj).symm
    _ ≤ (insert q (charged_vertices V)).card := card_le_card sub
    _ ≤ (charged_vertices V).card+1 := card_insert_le _ _

/-- Every shift in the complete predecessor tree of an uncharged terminal
avoids both the external supplier and a factor 3. -/
theorem clean_predecessor {r p q : ℕ} (clean : ¬charged_history q r)
    (pp : p.Prime) (p2 : p≠2) (edge : p∣r+1) :
    p≠3 ∧ p≠q ∧ ¬charged_history q p := by
  have p3 : p≠3 := by rintro rfl;exact clean (.three edge)
  have pq : p≠q := by rintro rfl;exact clean (.supplier edge)
  exact ⟨p3,pq,fun h => clean (.earlier pp p2 p3 pq edge h)⟩

theorem complete_history_bound {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (terminals_with_charge a q).card≤k+1 := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact (history_budget route lower odd pr eqn).trans <|
    Nat.add_le_add_right (charged_vertices_bound sup (source_charge lower odd ap).1 pr eqn) 1

/-- At a clean terminal both the primitive index and the residue modulo 24
hold, so the terminal is at least 24a+1. -/
theorem clean_terminal_floor {a k q r : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V)
    (m : r∈(wagstaff a).primeFactors) (clean : ¬charged_history q r) :
    24*a∣r-1 ∧ 24*a+1≤r := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  obtain ⟨rv,idx,_,_⟩ := wagstaff_terminal route lower odd pr eqn m
  have mod24 : r%24=1 := by
    by_contra ne
    obtain ⟨_,_,c,cp,charge⟩ := terminal_charge route lower odd pr eqn (mem_filter.mpr ⟨m,ne⟩)
    rcases mem_insert.mp cp with rfl|active
    · rcases charge with rfl|ed
      · have off := (pr _ rv).2
        rcases route with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact off (by decide)
      · exact clean (.supplier ed)
    · obtain ⟨cv,c3⟩ := mem_filter.mp active
      rcases charge with rfl|ed
      · exact clean (.three c3)
      · have cp' := pr c cv
        have n2 : c≠2 := by rintro rfl;exact cp'.2 (by decide)
        exact (clean_predecessor clean cp'.1 n2 ed).2.2 (.three c3)
  have cop : Nat.Coprime a 24 := ap.coprime_iff_not_dvd.mpr fun d => by
    have member : a∈(24:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨ap,d,by decide⟩
    rw [show (24:ℕ).primeFactors={2,3} by decide +kernel] at member
    simp only [mem_insert,mem_singleton] at member
    omega
  have dv := cop.symm.mul_dvd_of_dvd_of_dvd (show 24∣r-1 by omega) ((dvd_mul_left a 2).trans idx)
  have lo := (pr r rv).1.two_le
  have small := Nat.le_of_dvd (by omega : 0<r-1) dv
  exact ⟨dv,by omega⟩

end OMA.Thirteen43Odd
end
section

/- Shift-factor obstructions for a Sophie Germain index. The square test
can exclude a prime source even when every predecessor is a permitted prime. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem no_square_in_shift {a k q p v : ℕ} {V : Finset ℕ}
    (sup : q=257 ∨ q=773) (pr : ∀r∈V,permitted r) (eqn : residual a k q V)
    (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (m : v∈V) : ¬p^2∣v+1 := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have off : q∉V := by
    intro v
    have no := (pr q v).2
    rcases sup with rfl|rfl <;> exact no (by decide)
  have f := factor_balance qp (fun r h => (pr r h).1) eqn p p2
  simp only [if_neg (Ne.symm p3),zero_add] at f
  have cap : (∑r∈V,(r+1).factorization p)≤1 := by
    by_cases e : q=p
    · subst p;simp [off] at f;omega
    · simp only [if_neg e,zero_add] at f
      split at f <;> omega
  have shift : (v+1).factorization p≤1 :=
    (single_le_sum (f:=fun r:ℕ=>(r+1).factorization p) (fun _ _ => Nat.zero_le _) m).trans cap
  intro sq
  have e := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 pp.ne_zero) (Nat.succ_ne_zero v)).mpr sq p
  have low : 2≤(v+1).factorization p := by simpa only [pp.factorization_pow,Finsupp.single_eq_same] using e
  omega

/-- A forbidden odd prime occurs on some branch of the iterated shift factorization. -/
inductive forbidden_history (q:ℕ) : ℕ → Prop where
  | absent {p:ℕ} (m : p∈excluded_odd_factors) : forbidden_history q p
  | step {p r:ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (pq : p≠q)
      (edge : p∣r+1) (previous : forbidden_history q p) : forbidden_history q r

theorem impossible_history {a k q r : ℕ} {V : Finset ℕ}
    (sup : q=257 ∨ q=773) (pr : ∀r∈V,permitted r) (eqn : residual a k q V)
    (blocked : forbidden_history q r) (m : r∈V) : False := by
  induction blocked with
  | absent hit =>
    have sub : excluded_odd_factors⊆({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) := by decide
    exact (pr _ m).2 (sub hit)
  | @step p r pp p2 p3 pq edge _ ih =>
    have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
    by_cases inside : p∈V
    · exact ih inside
    · exact forbidden_shift qp (fun r h => (pr r h).1) eqn pp p2 p3 pq inside m edge

private theorem lifted {a t r:ℕ} (sd : r∣2^t+1) (progression : a%(2*t)=t) : r∣2^a+1 := by
  have grouped : a=t*(2*(a/(2*t))+1) := by
    calc a = a%(2*t)+(2*t)*(a/(2*t)) := (Nat.mod_add_div a (2*t)).symm
         _ = t*(2*(a/(2*t))+1) := by rw [progression];ring
  have odd : Odd (2*(a/(2*t))+1) := ⟨a/(2*t),by omega⟩
  have up := odd.nat_add_dvd_pow_add_pow (x:=2^t) (y:=1)
  simpa only [one_pow,←pow_mul,←grouped] using sd.trans up

theorem safe_membership {t a k q:ℕ} {V:Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀r∈V,permitted r) (eqn : residual a k q V) (big : 2≤t)
    (mod4 : t%4=1) (prime : (2*t+1).Prime) (idx : a%(2*t)=t) : 2*t+1∈V := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have rq : 2*t+1≠q := by rcases sup with rfl|rfl <;> omega
  exact member_of_seed qp (fun r m => (pr r m).1) eqn prime (by omega) (by omega) rq
    (lifted (safe_prime_source prime mod4) idx)

theorem excluded_square_progression {t p a k q:ℕ} {V:Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀r∈V,permitted r) (eqn : residual a k q V) (big : 2≤t)
    (mod4 : t%4=1) (prime : (2*t+1).Prime) (pp : p.Prime) (p2 : p≠2) (p3 : p≠3)
    (sq : p^2∣t+1) : a%(2*t)≠t := by
  intro idx
  have hit := no_square_in_shift sup pr eqn pp p2 p3 (safe_membership sup pr eqn big mod4 prime idx)
  apply hit
  rw [show 2*t+1+1=2*(t+1) by ring]
  exact dvd_mul_of_dvd_right sq _

open OMA.Thirteen43

private theorem prime2741 : Nat.Prime 2741 := by
  let fs : List ℕ := [2,2,5,137]
  refine Pratt.certify (p:=2741) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2741) (g:=2) (r:=1) 12 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=5 ∨ z=137 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=2741) (g:=2) (r:=2740) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=2741) (g:=2) (r:=1775) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=2741) (g:=2) (r:=1514) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime5483 : Nat.Prime 5483 := by
  let fs : List ℕ := [2,2741]
  refine Pratt.certify (p:=5483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5483) (g:=2) (r:=1) 13 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=2741 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=5483) (g:=2) (r:=5482) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime2741,?_⟩
      rw [Pratt.binary_pow (p:=5483) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime12973 : Nat.Prime 12973 := by
  let fs : List ℕ := [2,2,3,23,47]
  refine Pratt.certify (p:=12973) (g:=14) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=12973) (g:=14) (r:=1) 14 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=23 ∨ z=47 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=12973) (g:=14) (r:=12972) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=12973) (g:=14) (r:=7086) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=12973) (g:=14) (r:=5682) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=12973) (g:=14) (r:=12151) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime51893 : Nat.Prime 51893 := by
  let fs : List ℕ := [2,2,12973]
  refine Pratt.certify (p:=51893) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=51893) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=12973 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=51893) (g:=2) (r:=51892) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime12973,?_⟩
      rw [Pratt.binary_pow (p:=51893) (g:=2) (r:=16) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime103787 : Nat.Prime 103787 := by
  let fs : List ℕ := [2,51893]
  refine Pratt.certify (p:=103787) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=103787) (g:=2) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=51893 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=103787) (g:=2) (r:=103786) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime51893,?_⟩
      rw [Pratt.binary_pow (p:=103787) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem no_51893 {a k q:ℕ} {V:Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀r∈V,permitted r) (eqn : residual a k q V) : a%103786≠51893 :=
  excluded_square_progression (t:=51893) (p:=31) sup pr eqn (by decide) (by decide)
    prime103787 (by decide) (by decide) (by decide) (by decide)

/-- A three-step obstruction whose first two intermediate primes are permitted. -/
theorem no_2741 {a k q:ℕ} {V:Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀r∈V,permitted r) (eqn : residual a k q V) : a%5482≠2741 := by
  intro e
  have m := safe_membership (t:=2741) sup pr eqn (by decide) (by decide) prime5483 e
  have a5 : forbidden_history q 5 := .absent (by decide)
  have b229 : forbidden_history q 229 := .step (p:=5) (by decide) (by decide) (by decide)
    (by rcases sup with rfl|rfl <;> decide) (by decide) a5
  have c457 : forbidden_history q 457 := .step (p:=229) (by decide +kernel) (by decide) (by decide)
    (by rcases sup with rfl|rfl <;> decide) (by decide) b229
  have block : forbidden_history q 5483 := .step (p:=457) (by decide +kernel) (by decide) (by decide)
    (by rcases sup with rfl|rfl <;> decide) (by decide) c457
  exact impossible_history sup pr eqn block m

end OMA.Thirteen43Odd
end
end

section
/- A whole family of compulsory three-adic costs from the predecessor
factorization of a Sophie Germain source terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem available_threes {a k q:ℕ} {V J:Finset ℕ} (sup : q=257 ∨ q=773)
    (odd : Odd a) (pr : ∀r∈V,permitted r) (eqn : residual a (k+1) q V) (sub : J⊆V) :
    (∑s∈J,(s+1).factorization 3)≤k := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q3 : q≠3 := by rcases sup with rfl|rfl <;> decide
  have off : 3∉V := fun m => (pr 3 m).2 (by decide)
  have one : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have eq := reduced_eq one eqn
  have f := factor_balance qp (fun p m => (pr p m).1) eq 3 (by decide)
  simp [q3,off] at f
  exact (sum_le_sum_of_subset_of_nonneg sub (f:=fun r:ℕ=>(r+1).factorization 3)
    (fun _ _ _=>Nat.zero_le _)).trans (by omega)

theorem forced_sophie_cost {a k q t:ℕ} {V J:Finset ℕ} (sup : q=257 ∨ q=773)
    (odd : Odd a) (pr : ∀r∈V,permitted r) (eqn : residual a (k+1) q V)
    (floor : 2≤t) (mod4 : t%4=1) (safe : (2*t+1).Prime) (idx : a%(2*t)=t)
    (factors : ∀s∈J,s.Prime ∧ s≠2 ∧ s≠3 ∧ s≠q ∧ s∣t+1) :
    (t+1).factorization 3+(∑s∈J,(s+1).factorization 3)≤k := by
  have rmem := safe_membership sup pr eqn floor mod4 safe idx
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have sub : J⊆V := by
    intro s m
    obtain ⟨sp,s2,s3,sq,d⟩ := factors s m
    by_contra off
    have ed : s∣2*t+1+1 := by rw [show 2*t+1+1=2*(t+1) by ring];exact dvd_mul_of_dvd_right d _
    exact forbidden_shift qp (fun p w => (pr p w).1) eqn sp s2 s3 sq off rmem ed
  have fresh : 2*t+1∉J := by
    intro m
    have le := Nat.le_of_dvd (Nat.succ_pos t) (factors _ m).2.2.2.2
    omega
  have all := available_threes sup odd pr eqn (insert_subset rmem sub)
  rw [sum_insert fresh,show 2*t+1+1=2*(t+1) by ring,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) (Nat.succ_ne_zero t),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] at all
  exact all

open OMA.Thirteen43

private theorem prime17333 : Nat.Prime 17333 := by
  let fs : List ℕ := [2,2,7,619]
  refine Pratt.certify (p:=17333) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=17333) (g:=2) (r:=1) 15 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=7 ∨ z=619 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=17333) (g:=2) (r:=17332) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=17333) (g:=2) (r:=10507) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=17333) (g:=2) (r:=16618) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime34667 : Nat.Prime 34667 := by
  let fs : List ℕ := [2,17333]
  refine Pratt.certify (p:=34667) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=34667) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=17333 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=34667) (g:=2) (r:=34666) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime17333,?_⟩
      rw [Pratt.binary_pow (p:=34667) (g:=2) (r:=4) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem no_17333 {a k q:ℕ} {V:Finset ℕ} (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5))
    (odd : Odd a) (pr : ∀r∈V,permitted r) (eqn : residual a (k+1) q V) : a%34666≠17333 := by
  intro idx
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have sum := forced_sophie_cost (t:=17333) (J:={107}) sup odd pr eqn (by decide) (by decide) prime34667 idx
    (by
      intro s m
      have es := mem_singleton.mp m
      subst s
      exact ⟨by decide,by decide,by decide,by rcases sup with rfl|rfl <;> decide,by decide⟩)
  simp only [sum_singleton] at sum
  have charge {n e:ℕ} (nz : n≠0) (div : 3^e∣n) : e≤n.factorization 3 := by
    have s := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide : (3:ℕ)≠0)) nz).mpr div 3
    simpa only [Nat.prime_three.factorization_pow,Finsupp.single_eq_same] using s
  have left := charge (n:=17333+1) (e:=4) (by decide) (by decide)
  have right := charge (n:=107+1) (e:=3) (by decide) (by decide)
  have cap : k≤6 := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  omega

end OMA.Thirteen43Odd
end

section
/- The total dyadic valuation of all shifts and a lower bound for sums of
distinct admissible Mersenne exponents. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem dyadic_budget {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773) (ap : 0<a)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) :
    20+(∑p∈V,(p+1).factorization 2)=a+1 := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q2 : q≠2 := by rcases sup with rfl|rfl <;> decide
  have den : (∏p∈V,p)≠0 := (prod_pos (fun p h => (pr p h).1.pos)).ne'
  have num : (∏p∈V,(p+1))≠0 := (prod_pos (fun p _ => Nat.succ_pos p)).ne'
  have seed : 2^a+1≠0 := Nat.succ_ne_zero _
  have notseed : ¬2∣2^a+1 := by have h := dvd_pow_self 2 ap.ne';omega
  have no2 : ¬2∣(∏p∈V,p) := by
    intro h
    obtain ⟨p,m,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p m).1).mp d
    exact (pr 2 m).2 (by decide)
  have f := congrArg Nat.factorization eqn
  rw [Nat.factorization_mul (a:=(2^a+1)*2^20) (by positivity) num,
      Nat.factorization_mul (a:=2^a+1) seed (by decide),
      Nat.factorization_mul (a:=2^(a+1)*(3^k*q)) (by have := qp.pos;positivity) den,
      Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by have := qp.pos;positivity),
      Nat.factorization_mul (a:=3^k) (by positivity) qp.ne_zero,qp.factorization,
      Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
      Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun _ _ => Nat.succ_ne_zero _)] at f
  have values := congrArg (fun F : ℕ →₀ ℕ => F 2) f
  simpa [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,q2,
    Nat.factorization_eq_zero_of_not_dvd notseed,Nat.factorization_eq_zero_of_not_dvd no2] using values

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

theorem distinct_mersenne_exponents {H : Finset ℕ} (floor : ∀h∈H,5≤h ∧ Odd h) :
    H.card*(H.card+4)≤∑h∈H,h := by
  have b := separated floor
  nlinarith only [b]

end OMA.Thirteen43Odd
end

section
/- Each terminal with a completely clean predecessor tree has a different
Mersenne prime leaf. Their exponents use the finite budget of factors of two. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

private inductive root_path (V : Finset ℕ) : ℕ → ℕ → Prop where
  | nil (c : ℕ) : root_path V c c
  | cons {c x r : ℕ} (m : x∈V) (edge : c∣x+1) (tail : root_path V x r) : root_path V c r

private theorem root_path.extend {V : Finset ℕ} {c s r : ℕ} (w : root_path V c s)
    (m : r∈V) (edge : s∣r+1) : root_path V c r := by
  induction w with
  | nil => exact .cons m edge (.nil _)
  | cons sm e _ ih => exact .cons sm e (ih edge)

private theorem no_shared_leaf {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) {c r s : ℕ}
    (x : root_path V c r) (y : root_path V c s) (cm : c∈V)
    (rx : ∀v∈V,¬r∣v+1) (sx : ∀v∈V,¬s∣v+1) : r=s := by
  induction x generalizing s with
  | nil =>
    cases y with
    | nil => rfl
    | cons m e _ => exact (rx _ m e).elim
  | cons m e _ ih =>
    cases y with
    | nil => exact (sx _ m e).elim
    | cons n f w =>
      have same := unique_supported_shift sup pr eqn (mem_insert_of_mem cm) m n e f
      subst_vars
      exact ih w m rx sx

private theorem root_of_clean {a k q r : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) (m : r∈V) (clean : ¬charged_history q r) :
    ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have rp := (pr r m).1
    have r2 : r≠2 := by rintro rfl;exact (pr _ m).2 (by decide)
    obtain ⟨h,y,oddY,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*y at shape
    by_cases one : y=1
    · have val : r+1=2^h := by simpa only [one,mul_one] using shape
      have e : 2^h-1=r := by omega
      have big : 19<r := by
        by_contra! small
        have table : ∀i:Fin 20,¬permitted i.val := by decide +kernel
        exact table ⟨r,by omega⟩ (pr r m)
      have five : 5≤h := by
        by_contra! small
        have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h≤4)
        omega
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) (e ▸ rp)).2
      exact ⟨h,five,hp.odd_of_ne_two (by omega),e ▸ m,e ▸ .nil _⟩
    · obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd one
      have s2 : s≠2 := by rintro rfl; obtain ⟨n,hn⟩ := oddY;omega
      have edge : s∣r+1 := sd.trans (shape ▸ dvd_mul_left y _)
      obtain ⟨s3,sq,sc⟩ := clean_predecessor clean sp s2 edge
      have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
      have sm : s∈V := by
        by_contra off
        exact forbidden_shift qp (fun p w => (pr p w).1) eqn sp s2 s3 sq off m edge
      have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le sp s2 rp r2 edge
      have low := sp.two_le
      obtain ⟨n,nb,odd,mm,path⟩ := ih s (by omega) sm sc
      exact ⟨n,nb,odd,mm,path.extend m edge⟩

noncomputable def clean_source_factors (a q : ℕ) : Finset ℕ :=
  (wagstaff a).primeFactors \ terminals_with_charge a q

theorem clean_root_budget {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (clean_source_factors a q).card*((clean_source_factors a q).card+4)+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  let T := clean_source_factors a q
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have roots (r : ℕ) (m : r∈T) :
      ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
    obtain ⟨rm,noc⟩ := mem_sdiff.mp m
    have inside := (wagstaff_terminal route lower odd pr eqn rm).1
    have clean : ¬charged_history q r := fun h => noc (mem_filter.mpr ⟨rm,h⟩)
    exact root_of_clean sup pr eqn inside clean
  let g (r:ℕ) := if h : r∈T then (roots r h).choose else 0
  have ok {r:ℕ} (m:r∈T) :
      5≤g r ∧ Odd (g r) ∧ 2^(g r)-1∈V ∧ root_path V (2^(g r)-1) r := by
    simpa only [g,dif_pos m] using (roots r m).choose_spec
  have inj : Set.InjOn g T := by
    intro r rm s sm same
    have ro := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp rm).1).2.2.2
    have so := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp sm).1).2.2.2
    have w := (ok sm).2.2.2
    rw [←same] at w
    exact no_shared_leaf sup pr eqn (ok rm).2.2.2 w (ok rm).2.2.1 ro so
  let H := T.image g
  have hc : H.card=T.card := card_image_of_injOn inj
  have hex {h:ℕ} (m : h∈H) : 5≤h ∧ Odd h ∧ 2^h-1∈V := by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact ⟨(ok mr).1,(ok mr).2.1,(ok mr).2.2.1⟩
  let leaf (h:ℕ) := 2^h-1
  have leaves : H.image leaf⊆V := by
    intro w m
    obtain ⟨h,hm,rfl⟩ := mem_image.mp m
    exact (hex hm).2.2
  have li : Set.InjOn leaf H := by
    intro x _ y _ eq
    have xp := Nat.two_pow_pos x
    have yp := Nat.two_pow_pos y
    dsimp [leaf] at eq
    exact Nat.pow_right_injective (by decide : 2≤2) (show 2^x=2^y by omega)
  have sum : (∑r∈H.image leaf,(r+1).factorization 2)=∑h∈H,h := by
    rw [sum_image (fun x hx y hy h => li hx hy h)]
    apply sum_congr rfl
    intro h _
    have positive := Nat.two_pow_pos h
    rw [show leaf h+1=2^h by dsimp [leaf];omega,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  let P := (wagstaff a).primeFactors
  have separated : Disjoint (H.image leaf) P := by
    apply disjoint_left.mpr
    intro u hm pm
    obtain ⟨h,mh,rfl⟩ := mem_image.mp hm
    have dv : 8∣2^h := pow_dvd_pow 2 (by have := (hex mh).1;omega : 3≤h)
    have high := Nat.two_pow_pos h
    have residues := (wagstaff_terminal route lower odd pr eqn pm).2.2.1
    dsimp only [leaf] at residues
    omega
  have members : P⊆V := fun _ m => (wagstaff_terminal route lower odd pr eqn m).1
  have small : P.card≤∑p∈P,(p+1).factorization 2 := by
    calc P.card = ∑_p∈P,1 := by simp
         _ ≤ _ := by
           apply sum_le_sum
           intro p pm
           have allowed := pr p (members pm)
           have p2 : p≠2 := by rintro rfl;exact allowed.2 (by decide)
           have op := Nat.odd_iff.mp (allowed.1.odd_of_ne_two p2)
           exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  have smaller := sum_le_sum_of_subset_of_nonneg (union_subset leaves members) (f:=fun r:ℕ=>(r+1).factorization 2)
    (fun _ _ _=>Nat.zero_le _)
  rw [sum_union separated,sum] at smaller
  change (wagstaff a).primeFactors.card≤_ at small
  have triangle := distinct_mersenne_exponents (H:=H) (fun _ m => ⟨(hex m).1,(hex m).2.1⟩)
  rw [hc] at triangle
  have budget := dyadic_budget sup (by omega) pr eqn
  change T.card*(T.card+4)+(wagstaff a).primeFactors.card≤a-19
  omega

/-- If N is the number of distinct prime factors of the primitive odd
source, its excess m above the outside budget satisfies m(m+4)+N ≤ a-19. -/
theorem all_source_factor_count {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    let m := (wagstaff a).primeFactors.card-(k+1)
    m*(m+4)+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  dsimp only
  have charged := complete_history_bound route lower odd pr eqn
  have sub : terminals_with_charge a q⊆(wagstaff a).primeFactors := filter_subset _ _
  have cap := clean_root_budget route lower odd pr eqn
  unfold clean_source_factors at cap
  rw [card_sdiff_of_subset sub] at cap
  apply le_trans _ cap
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

end OMA.Thirteen43Odd
end

section
/- A quantitative lower bound on the largest prime divisor of the odd
primitive source in both supplier residuals. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem wagstaff_squarefree {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) : Squarefree (wagstaff a) := by
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  have nz : wagstaff a≠0 := by
    intro zero
    rw [zero,mul_zero] at val
    exact Nat.succ_ne_zero _ val.symm
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r rp square
  have rd : r∣wagstaff a := (dvd_mul_right r r).trans square
  have m := (wagstaff_terminal route floor odd pr bal (Nat.mem_primeFactors.mpr ⟨rp,rd,nz⟩)).1
  have avoid := (pr r m).2
  have r2 : r≠2 := by rintro rfl;exact avoid (by decide)
  have r3 : r≠3 := by rintro rfl;exact avoid (by decide)
  have rq : r≠q := by rintro rfl;rcases sup with rfl|rfl <;> exact avoid (by decide)
  have once := (seed_terminal qp (fun x w => (pr x w).1) bal rp r2 r3 rq (rd.trans drop)).2.1
  exact once (by simpa only [pow_two] using square.trans drop)

theorem size_of_bounded_terminals {a k q s:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V)
    (small : ∀r∈(wagstaff a).primeFactors,r≤2^s) :
    Nat.sqrt a<s+(k-1) ∧ a<(s+(k-1))^2 := by
  let N := (wagstaff a).primeFactors.card
  let m := N-(k+1)
  let z := Nat.sqrt a
  let d := k-1
  have cost : m*(m+4)+N≤a-19 := all_source_factor_count route floor odd pr bal
  have td := dyadic_budget (route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) (by omega) pr bal
  have low : 19≤a := by omega
  have sq : (m+2)^2≤a := by
    rw [show (m+2)^2=m*(m+4)+4 by ring]
    omega
  have zm : m+2≤z := Nat.le_sqrt'.mpr sq
  have d2 : 2≤d := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have nn : N≤z+d := by dsimp only [m,d] at *;omega
  have sf := wagstaff_squarefree route floor odd pr bal
  have product : wagstaff a≤(2^s)^N := by
    calc wagstaff a = ∏r∈(wagstaff a).primeFactors,r := (Nat.prod_primeFactors_of_squarefree sf).symm
         _ ≤ ∏_r∈(wagstaff a).primeFactors,2^s := by
           apply prod_le_prod'
           exact small
         _ = _ := by simp [N]
  have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
  rw [←pow_mul] at product
  have expo : a<s*N+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    have pos := Nat.two_pow_pos (s*N)
    omega
  have root : z*z≤a := Nat.sqrt_le a
  have bound : z<s+d := by
    by_contra! hz
    have upper := Nat.mul_le_mul_left s nn
    have terms := Nat.mul_le_mul_left z hz
    have offset := Nat.mul_le_mul_right d hz
    have big : 1<d*d := by nlinarith only [d2]
    nlinarith only [expo,root,upper,terms,offset,big]
  exact ⟨bound,Nat.sqrt_lt'.mp bound⟩

/-- In particular a supported prime divisor is larger than the indicated
power of two: floor(sqrt(a))-5 for supplier 257 and floor(sqrt(a))-4 for 773. -/
theorem exists_exponential_terminal {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) :
    ∃r∈V,r.Prime ∧ r∣wagstaff a ∧ 2^(Nat.sqrt a-(k-1))<r ∧ 2*a∣r-1 := by
  let s := Nat.sqrt a-(k-1)
  by_contra! missing
  have cap : ∀r∈(wagstaff a).primeFactors,r≤2^s := by
    intro r m
    obtain ⟨inside,index,_,_⟩ := wagstaff_terminal route floor odd pr bal m
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! big
    exact (missing r inside rp rd big) index
  have bound := (size_of_bounded_terminals route floor odd pr bal cap).1
  by_cases enough : k-1≤Nat.sqrt a
  · dsimp only [s] at bound
    omega
  · have small : s=0 := by dsimp [s];omega
    have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
    have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
    have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
    have nontriv : wagstaff a≠1 := by omega
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd nontriv
    have up := cap r (Nat.mem_primeFactors.mpr ⟨rp,rd,by omega⟩)
    rw [small,pow_zero] at up
    have := rp.two_le
    omega

private theorem fourth_power_bound {n : ℕ} (floor : 24≤n) : (n+1)^4≤2^(n-5) := by
  induction n, floor using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have grow : (n+2)^4≤2*(n+1)^4 := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hn
      rw [hz]
      ring_nf
      omega
    rw [show n+1-5=(n-5)+1 by omega,pow_succ]
    exact grow.trans (by omega)

/-- A direct consequence usable without logarithms or square roots. -/
theorem exists_terminal_above_square {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 576≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) :
    ∃r∈V,r.Prime ∧ r∣wagstaff a ∧ a^2<r ∧ 2*a∣r-1 := by
  have low : 24≤Nat.sqrt a := Nat.le_sqrt'.mpr (by omega)
  have high : a<(Nat.sqrt a+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have rise : a^2<(Nat.sqrt a+1)^4 := by
    calc a^2 < ((Nat.sqrt a+1)^2)^2 := Nat.pow_lt_pow_left high (by decide)
         _ = _ := by ring
  obtain ⟨r,rm,rp,rd,strict,idx⟩ := exists_exponential_terminal route (by omega) odd pr bal
  have cap : k≤6 := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have scale := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : Nat.sqrt a-5≤Nat.sqrt a-(k-1))
  exact ⟨r,rm,rp,rd,(rise.trans_le ((fourth_power_bound low).trans scale)).trans strict,idx⟩

end OMA.Thirteen43Odd
end
