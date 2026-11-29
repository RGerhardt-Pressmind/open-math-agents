import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Fifteen alternatives for the least physical support prime after cancelling 61, 73 and 127. -/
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

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem cap_by_roots {p z D v S} {M : ℚ} (src : Source p z D v S)
    (price : ∀X : Finset ℕ,X⊆paid D S → (∀r∈X,∀c∈S,¬c∣r+1) → (∏r∈X,B r)≤M) :
    mass S≤M*((3*8191+3)/(3*8191-5)) := by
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
  have paidCap : (∏r∈X,B r)≤M := by
    apply price X (fun r m=>(mem_filter.mp m).2)
    intro r rm c cm div
    have rr := xsub rm
    have yes : ∃t∈S,t∣r+1 := ⟨c,cm,div⟩
    have gm : g r∈S := by simpa only [g,dif_pos yes] using yes.choose_spec.1
    exact (mem_filter.mp rr).2 gm
  have nonneg : 0≤∏r∈X,B r := by
    apply prod_nonneg
    intro r m
    have hl := (src.ordinary r (rs (xsub m))).1
    have hr : (127:ℚ)<r := by exact_mod_cast hl
    exact div_nonneg (by linarith) (by linarith)
  have parts := mul_le_mul pureCap paidCap nonneg (by norm_num)
  rw [←prod_sdiff xsub] at cap
  change mass S≤(∏r∈Y,B r)*(∏r∈X,B r) at cap
  rw [mul_comm M]
  exact cap.trans parts

end OMA.Q47SourceHeight

namespace OMA.Q47SourceHeight
open Finset Q47TerminalParity OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def atom (r : ℕ) : ℕ := ∑c∈(2152976517:ℕ).primeFactors,(r+1).factorization c
private def rootA : ℚ := 4001/3999
private def rootT : ℚ := 100037/100000
private def rootE : ℚ := 100053/100000

private theorem atom_budget {p S X} (src : Source p 40 2152976517 4 S) (sub : X⊆S) :
    (∑r∈X,atom r)≤8 := by
  obtain ⟨_,small,bound⟩ := scalar_row src.row
  have one (c : ℕ) (mem : c∈(2152976517:ℕ).primeFactors) :
      (∑r∈S,(r+1).factorization c)≤(2152976517:ℕ).factorization c := by
    obtain ⟨c2,lim⟩ := small c mem
    have off : c∉S := fun cm=>(not_lt_of_ge lim) (src.ordinary c cm).1
    have row := ledger src c2
    rw [if_neg off,add_zero] at row
    omega
  calc
    _ ≤ ∑r∈S,atom r := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
    _ = ∑c∈(2152976517:ℕ).primeFactors,∑r∈S,(r+1).factorization c := sum_comm
    _ ≤ ∑c∈(2152976517:ℕ).primeFactors,(2152976517:ℕ).factorization c := sum_le_sum one
    _ ≤ _ := by simpa only [show tokens 2152976517=8 by decide] using bound

private theorem smooth_root {p S r} (src : Source p 40 2152976517 4 S) (rm : r∈S)
    (free : ∀c∈S,¬c∣r+1) (low : r<4000) : r+1∣2^12*2152976517 := by
  obtain ⟨h,b,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
  change r+1=2^h*b at shape
  have dvs : b∣r+1 := shape ▸ dvd_mul_left b _
  have all := (dvs.trans (dvd_prod_of_mem (fun r:ℕ=>r+1) rm)).mul_left (seed p*2^40)
  rw [src.balance,mul_comm (2^(8*p+1)*2152976517)] at all
  have cop : b.Coprime (∏c∈S,c) := by
    apply Nat.coprime_of_dvd
    intro t tp db ds
    obtain ⟨c,cm,dv⟩ := tp.prime.exists_mem_finset_dvd ds
    have eq := (Nat.prime_dvd_prime_iff_eq tp (src.ordinary c cm).2).mp dv
    exact free c cm (eq ▸ db.trans dvs)
  have oddDiv := ((Nat.coprime_two_right.mpr odd).pow_right (8*p+1)).dvd_of_dvd_mul_left
    (cop.dvd_of_dvd_mul_left all)
  have powle : h≤12 := by
    have pos := odd.pos
    have mulle := Nat.mul_le_mul_left (2^h) (show 1≤b from pos)
    by_contra! bad
    have huge := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤h by omega)
    omega
  rw [shape]
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 powle) oddDiv

private def medium : Finset ℕ := {863,1097,1151,1523,1951,2591,2927}

private def okay (n : ℕ) : Bool := decide (n<863) || !decide (n+1∣2^12*2152976517) ||
  !decide n.Prime || decide (n∈medium)

private def mids (base : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => mids base n && okay (base+n)

private theorem mids_at {base n i : ℕ} (ok : mids base n=true) (low : base ≤ i)
    (high : i < base+n) : okay i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases atEnd : i=base+n
    · exact atEnd ▸ pair.2
    · exact ih pair.1 (by omega)

set_option maxRecDepth 10000 in
private theorem midpages : ∀t:Fin 40,mids (t.val*100) 100=true := by
  intro t
  fin_cases t <;> decide +kernel

private theorem middle_list {r : ℕ} (low : 863≤r) (high : r<4000) (pr : r.Prime)
    (dvd : r+1∣2^12*2152976517) : r∈medium := by
  have spec := midpages ⟨r/100,by omega⟩
  have ok := mids_at spec (i:=r) (by dsimp;omega) (by dsimp;omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at dvd
  simpa [okay,show ¬ r<863 by omega,pr,dvd] using ok

private theorem prices : ∀r∈medium, B r≤rootA^(atom r)*rootT^((r+1).factorization 3)*
    (if r=1951 then rootE else 1) := by decide +kernel

private theorem eight_credits {p S X} (src : Source p 40 2152976517 4 S) (allHigh : ∀r∈S,863≤r)
    (sub : X⊆paid 2152976517 S) (free : ∀r∈X,∀c∈S,¬c∣r+1) :
    (∏r∈X,B r) ≤ rootA^8*rootT^4*rootE := by
  classical
  have xs : X⊆S := sub.trans (filter_subset ..)
  have a : (1:ℚ)≤rootA := by norm_num [rootA]
  have b : (1:ℚ)≤rootT := by norm_num [rootT]
  have e : (1:ℚ)≤rootE := by norm_num [rootE]
  have an : 0≤rootA := by linarith
  have bn : 0≤rootT := by linarith
  have single (r : ℕ) (mem : r∈X) : 1≤atom r := by
    obtain ⟨c,cm,dv⟩ := (mem_filter.mp (sub mem)).2
    have cost := (Nat.mem_primeFactors.mp cm).1.factorization_pos_of_dvd (Nat.succ_ne_zero r) dv
    exact cost.trans_le (single_le_sum (f:=fun c:ℕ=>(r+1).factorization c) (fun _ _=>Nat.zero_le _) cm)
  have bound (r : ℕ) (mem : r∈X) : B r≤rootA^(atom r)*rootT^((r+1).factorization 3)*
      (if r=1951 then rootE else 1) := by
    by_cases hi:4000≤r
    · have basic : B r≤rootA := by
        convert B_anti (by decide : 2≤4000) hi using 1 <;> norm_num [B,rootA]
      have power : rootA≤rootA^(atom r) := by simpa only [pow_one] using pow_le_pow_right₀ a (single r mem)
      have term := one_le_pow₀ b (n:=(r+1).factorization 3)
      have no : r≠1951 := by omega
      rw [if_neg no,mul_one]
      exact basic.trans (power.trans (le_mul_of_one_le_right (by positivity) term))
    · have low : 863≤r := allHigh r (xs mem)
      exact prices _ (middle_list low (by omega) (src.ordinary r (xs mem)).2 (smooth_root src (xs mem) (free r mem) (by omega)))
  have nonneg (r : ℕ) (m : r∈X) : 0≤B r := by
    have n : (127:ℚ)<r := by exact_mod_cast (src.ordinary r (xs m)).1
    exact div_nonneg (by linarith) (by linarith)
  have mult := prod_le_prod nonneg bound
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum] at mult
  have exp3 : (∑r∈X,(r+1).factorization 3)≤4 :=
    (sum_le_sum_of_subset_of_nonneg xs (fun _ _ _=>Nat.zero_le _)).trans_eq src.budget
  have fac : (∏r∈X,if r=1951 then rootE else 1)≤rootE := by
    simp only [prod_ite_eq']
    split <;> linarith
  have main := mul_le_mul (pow_le_pow_right₀ a (atom_budget src xs)) (pow_le_pow_right₀ b exp3)
    (by positivity) (by positivity)
  exact mult.trans (mul_le_mul main fac
    (prod_nonneg (fun _ _=>by split <;> linarith)) (by positivity))

/-- From 863 onwards the seven possible small charged roots cost too much of
the fixed 3 and total prime-factor budgets to attain the exact mass. -/
theorem nine_minimum {p S} (src : Source p 40 2152976517 4 S) :
    ∃m∈S,m∈({191,281,383,431,487,563,647,751,761}:Finset ℕ) ∧ ∀r∈S,m≤r := by
  obtain ⟨m,mm,mc,least⟩ := first_minimum src
  have low : m<863 := by
    by_contra! bad
    have allR (r : ℕ) (mem : r∈S) : 863≤r := bad.trans (least r mem)
    have cap := cap_by_roots src (fun _=>eight_credits src allR)
    have clash : (rootA^8*rootT^4*rootE)*((3*8191+3)/(3*8191-5)) < 10064/10000 := by
      norm_num [rootA,rootT,rootE]
    exact (mass_lower src).not_ge (cap.trans clash.le)
  refine ⟨m,mm,?_,least⟩
  simp only [candidates,mem_insert,mem_singleton] at mc
  simp only [mem_insert,mem_singleton]
  omega

/-- The literal hypotheses of the registered H3 imply this nine-element list. -/
theorem original_nine_minima {p : ℕ} {S : Finset ℕ}
    (prime : p.Prime) (large : 53≤p)
    (order : ∀t : ℕ, t.Prime → t∣(2^(8*p)+1)/257 → t=257 ∨ 32*p∣t-1)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (balance : ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1)) =
      2^(8*p+1)*2152976517*(∏r∈S,r))
    (_shift : ∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1)
    (budget : (∑r∈S,(r+1).factorization 3)=4)
    (_supplier : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) :
    ∃m∈S,m∈({191,281,383,431,487,563,647,751,761}:Finset ℕ) ∧
      ∀r∈S,m≤r := by
  let src : Source p 40 2152976517 4 S :=
    ⟨prime,large,(by decide),order,fun r m=>⟨(pr r m).1,(pr r m).2.1⟩,balance,budget⟩
  exact nine_minimum src

end OMA.Q47SourceHeight

#print axioms OMA.Q47SourceHeight.original_nine_minima
