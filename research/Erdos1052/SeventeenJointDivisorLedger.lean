import SeventeenSourceBudgets

-- Credit: @RGerhardt-Pressmind

/-! Counts the divisors of three exponent indices through disjoint prime-order layers and the dyadic product of a unitary-perfect number. The proof includes the seven-divisibility argument from the accompanying 17/29 package. -/

/- Primitive prime counts for both even and odd source bases in the 17/29 branch. The cyclotomic divisibility identity is taken from the 16381 component proof. -/
namespace OMA.Fixed1729Families
open Finset Polynomial

private theorem cyclotomic_plus {b k : ℕ} (hk : 0< k) (hb : 2≤ b) :
    ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs ∣ b^k+1 := by
  have proper : k∈(2*k).properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have poly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  have val := map_dvd (evalRingHom (b:ℤ)) poly
  simp only [coe_evalRingHom,eval_mul,eval_pow,eval_X,eval_sub,eval_one] at val
  have twice : (b:ℤ)^(2*k)-1=((b:ℤ)^k-1)*((b:ℤ)^k+1) := by
    rw [Nat.mul_comm,pow_mul]; ring
  rw [twice] at val
  have lb : (1:ℤ)<(b:ℤ)^k := one_lt_pow₀ (by exact_mod_cast (by omega : 1< b)) hk.ne'
  have dvd := (mul_dvd_mul_iff_left (by omega : (b:ℤ)^k-1≠0)).mp val
  have av := Int.natAbs_dvd_natAbs.mpr dvd
  simpa only [←Nat.cast_pow,←Nat.cast_add_one,Int.natAbs_natCast] using av

theorem order_at_divisor {b e C h k : ℕ} (hb : 4≤b) (hk : 0<k)
    (div : k∣e) (oddQuotient : Odd (e/k)) (comp : b^e+1=h*C)
    (small : h≤2) (ph : 0<h) (odd : ¬2∣C) (cop : C.Coprime e) :
    ∃ r∈C.primeFactors,orderOf (b:ZMod r)=2*k := by
  let v := ((cyclotomic (2*k) ℤ).eval (b:ℤ)).natAbs
  have gt : 2<v := (show 2≤b-1 by omega).trans_lt
    (sub_one_lt_natAbs_cyclotomic_eval (by omega : 1<2*k) (by omega : b≠1))
  have powdiv : b^k+1∣b^e+1 := by
    have pow1 := oddQuotient.nat_add_dvd_pow_add_pow (b^k) 1
    rwa [one_pow,←pow_mul,Nat.mul_div_cancel' div] at pow1
  have dv : v∣h*C := comp ▸ (cyclotomic_plus hk (by omega : 2≤b)).trans powdiv
  have shared : ¬v.Coprime C := by
    intro cp
    have bound := Nat.le_of_dvd ph (cp.dvd_of_dvd_mul_right dv)
    omega
  obtain ⟨r,rp,rv,rc⟩ := Nat.Prime.not_coprime_iff_dvd.mp shared
  have : Fact r.Prime := ⟨rp⟩
  have exclude : ¬r∣2*k := by
    intro hit
    rcases rp.dvd_mul.mp hit with two|factor
    · exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp two) ▸ rc)
    · exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rc (factor.trans div))
  let _ : NeZero ((2*k:ℕ):ZMod r) := NeZero.of_not_dvd (ZMod r) exclude
  have root : IsRoot (cyclotomic (2*k) (ZMod r)) (b:ZMod r) := by
    have id : (Int.castRingHom (ZMod r)) (b:ℤ)=(b:ZMod r) := by simp
    rw [IsRoot.def,←map_cyclotomic_int (2*k) (ZMod r),eval_map,←id,eval₂_hom,
      Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_natAbs.mp (by exact_mod_cast rv)
  have nz : C≠0 := by rintro rfl;simp at comp
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rc,nz⟩,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩

theorem order_spectrum {b e C h u s : ℕ} (hb : 4≤b) (oddU : Odd u) (phase : e=2^s*u)
    (comp : b^e+1=h*C) (small : h≤2) (ph : 0<h) (odd : ¬2∣C) (cop : C.Coprime e) :
    ∀d∈u.divisors,∃r∈C.primeFactors,orderOf (b:ZMod r)=2*(2^s*d) := by
  intro d hd
  obtain ⟨v,hv⟩ := (Nat.mem_divisors.mp hd).1
  have dp := Nat.pos_of_mem_divisors hd
  have vo := (Nat.odd_mul.mp (hv ▸ oddU : Odd (d*v))).2
  have eu : e=(2^s*d)*v := by rw [phase,hv,Nat.mul_assoc]
  have kp : 0<2^s*d := by positivity
  exact order_at_divisor hb kp ⟨v,eu⟩
    (by simpa only [eu,Nat.mul_div_cancel_left _ kp] using vo) comp small ph odd cop

theorem size_of_orders {b u s : ℕ} {T : Finset ℕ}
    (witness : ∀d∈u.divisors,∃r∈T,orderOf (b:ZMod r)=2*(2^s*d)) :
    u.divisors.card≤T.card := by
  classical
  let pick (d : ℕ) := if hd : d∈u.divisors then (witness d hd).choose else 0
  have w {d : ℕ} (hd : d∈u.divisors) : pick d∈T ∧ orderOf (b:ZMod (pick d))=2*(2^s*d) := by
    have sel : pick d=(witness d hd).choose := dif_pos hd
    rw [sel];exact (witness d hd).choose_spec
  apply card_le_card_of_injOn pick (fun d hd => (w hd).1)
  intro d hd t ht eq
  have one := (w hd).2
  rw [eq] at one
  exact Nat.mul_left_cancel (by positivity : 0<2^s)
    (Nat.mul_left_cancel (by decide : 0<2) (one.symm.trans (w ht).2))

end OMA.Fixed1729Families

/- Disjoint prime layers across all three sources, including both roots of the first 17-layer. -/
namespace OMA.Fixed1729Families
open Finset

private theorem four_five : orderOf ((17:ℕ):ZMod 5)=4 :=
  orderOf_eq_prime_pow (p:=2) (n:=1) (by decide +kernel) (by decide +kernel)
private theorem four_twenty_nine : orderOf ((17:ℕ):ZMod 29)=4 :=
  orderOf_eq_prime_pow (p:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem component_count {a b e s u v w D E F : ℕ} (sa : a=4*u) (sb : b=2*v)
    (se : e=2^s*w) (ou : Odd u) (ov : Odd v) (ow : Odd w)
    (sd : D=2^a+1) (sE : 17^b+1=2*E) (sF : 29^e+1=2*F)
    (oddD : ¬2∣D) (oddE : ¬2∣E) (oddF : ¬2∣F)
    (cD : D.Coprime u) (cE : E.Coprime b) (cF : F.Coprime e)
    (sq : Squarefree (D*(E*F))) :
    u.divisors.card+v.divisors.card+w.divisors.card+1 ≤ (D*(E*F)).primeFactors.card := by
  have dx : 16^u+1=1*D := by rw [one_mul,sd,sa,pow_mul];rfl
  have dcount := size_of_orders (order_spectrum (by decide : 4≤16) ou
    (show u=2^0*u by simp) dx (by decide) (by decide) oddD cD)
  have fcount := size_of_orders (order_spectrum (by decide : 4≤29) ow se sF
    (by decide) (by decide) oddF cF)
  have spec := order_spectrum (by decide : 4≤17) ov
    (show b=2^1*v by simpa only [pow_one] using sb) sE (by decide) (by decide) oddE cE
  have E0 : E≠0 := by rintro rfl;simp at sE
  have base (r : ℕ) (rp : r.Prime) (nr : r≠2) (short : r∣17^2+1) : r∈E.primeFactors := by
    have seed : 17^2+1∣17^b+1 := by
      rw [sb,pow_mul];simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (17^2) 1
    have dv : r∣2*E := sE ▸ short.trans seed
    exact Nat.mem_primeFactors.mpr ⟨rp,(rp.dvd_mul.mp dv).resolve_left
      (fun hit => nr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hit)),E0⟩
  have m5 := base 5 Nat.prime_five (by decide) (by decide)
  have m29 := base 29 (by decide) (by decide) (by decide)
  have hit : ∀d∈v.divisors,∃r∈E.primeFactors.erase 5,orderOf (17:ZMod r)=2*(2^1*d) := by
    intro d hd
    by_cases one : d=1
    · exact ⟨29,mem_erase.mpr ⟨by decide,m29⟩,by rw [one]; exact four_twenty_nine⟩
    obtain ⟨r,mr,order⟩ := spec d hd
    refine ⟨r,mem_erase.mpr ⟨?_,mr⟩,order⟩
    rintro rfl
    rw [four_five] at order
    simp only [pow_one] at order
    omega
  have ecount := size_of_orders hit
  have sizeE := card_erase_add_one m5
  have esq := (squarefree_mul_iff.mp sq).2.2
  have cf := Nat.coprime_of_squarefree_mul esq
  have cd := Nat.coprime_of_squarefree_mul sq
  have f0 : F≠0 := by rintro rfl;simp at sF
  have d0 : D≠0 := sd ▸ Nat.succ_ne_zero _
  rw [Nat.primeFactors_mul d0 (Nat.mul_ne_zero E0 f0),card_union_of_disjoint cd.disjoint_primeFactors,
    Nat.primeFactors_mul E0 f0,card_union_of_disjoint cf.disjoint_primeFactors]
  omega

end OMA.Fixed1729Families

/- The dyadic contribution from all three source factors leaves five units for the primes 3 and 7. -/
namespace OMA.Fixed1729Families
open Finset

theorem outside_sources {r a b e D E F : ℕ} (rp : r.Prime) (res : r%4=3)
    (ea : Even a) (eb : Even b) (ee : Even e)
    (sd : D=2^a+1) (sE : 17^b+1=2*E) (sF : 29^e+1=2*F) :
    r∉(D*(E*F)).primeFactors := by
  intro mem
  have : Fact r.Prime := ⟨rp⟩
  have kill (x t : ℕ) (even : Even t) : ¬r∣x^t+1 := by
    intro h
    obtain ⟨w,eq⟩ := even
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at z
    have sq : ((x:ZMod r)^w)^2= -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [eq,pow_add,pow_two] using z
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq res
  rcases rp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors mem) with hd|hef
  · exact kill 2 a ea (sd ▸ hd)
  rcases rp.dvd_mul.mp hef with hE|hF
  · exact kill 17 b eb (sE ▸ hE.trans (dvd_mul_left _ _))
  · exact kill 29 e ee (sF ▸ hF.trans (dvd_mul_left _ _))

theorem ledger_capacity {n : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (inc : T⊆n.primeFactors) (off2 : 2∉T) (off3 : 3∉T) (off7 : 7∉T)
    (m3 : 3∈n.primeFactors) (m7 : 7∈n.primeFactors)
    (e3 : n.factorization 3=1) (e7 : n.factorization 7=1) :
    T.card+4≤padicValNat 2 n := by
  let f := fun p : ℕ => 1+p^n.factorization p
  let B : Finset ℕ := {3,7}
  have weight : (∏p∈B,f p)=32 := by
    simp only [B,prod_insert (by decide : 3∉({7}:Finset ℕ)),prod_singleton,f,e3,e7,pow_one]
    decide
  have basic : 2^T.card∣∏p∈T,f p := by
    rw [←prod_const]
    apply prod_dvd_prod_of_dvd
    intro p m
    have pr := Nat.prime_of_mem_primeFactors (inc m)
    have odd := pr.odd_of_ne_two (fun he => off2 (he ▸ m))
    simpa only [f,Nat.add_comm,←even_iff_two_dvd] using (odd.pow (n:=n.factorization p)).add_one
  have ds : Disjoint T B := by
    apply disjoint_left.mpr
    intro p m h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact off3 m
    · exact off7 m
  have sub : B⊆n.primeFactors := by
    intro p h
    simp only [B,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact m3
    · exact m7
  have tot := prod_dvd_prod_of_subset _ _ f (union_subset inc sub)
  have pow : 2^(T.card+5)∣∏p∈T∪B,f p := by
    rw [prod_union ds,pow_add,weight]
    exact mul_dvd_mul basic (dvd_refl 32)
  have full := pow.trans tot
  have ident : (∏p∈n.primeFactors,f p)=2*n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  rw [ident] at full
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have val := (padicValNat_dvd_iff_le (p:=2) (a:=2*n) (Nat.mul_ne_zero (by decide) hn.2.ne')).mp full
  rw [padicValNat.mul (by decide) hn.2.ne',padicValNat_self] at val
  omega

end OMA.Fixed1729Families

/- The small-prime mass argument establishing the seven used in the joint dyadic count. These three components are reproduced from the verified 17/29 source package. -/

/- Root weights for the fixed pair 17,29. The general finite-product and Mersenne estimates below are adapted from the previously checked OMA.Weight257Roots module. -/
namespace OMA.Fixed1729.Weights
open Finset
def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  let f (p : ℕ) := if hp : p∈s then (repr p hp).choose else 0
  have hf (p : ℕ) (hp : p∈s) : p+1=2^(f p) := by
    simpa only [f,dif_pos hp] using (repr p hp).choose_spec
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/-- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result


end OMA.Fixed1729.Weights

/- The total root weight when the repeated primes are 17 and 29.
Five explicit composite roots are removed before bounding the geometric sums. -/
namespace OMA.Fixed1729.Weights
open Finset
set_option maxRecDepth 16000

def cubeWeight (z : ℕ×ℕ×ℕ) : ℚ := 2*((1/2:ℚ)^z.1*((1/17:ℚ)^z.2.1*(1/29:ℚ)^z.2.2))
def rootValue (z : ℕ×ℕ×ℕ) : ℕ := 2^z.1*17^z.2.1*29^z.2.2
def missing : Finset (ℕ×ℕ×ℕ) := {(1,1,0),(3,1,0),(1,0,1),(2,0,1),(3,0,1)}

private theorem box (s : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ)
    (lo : ∀z∈s,a≤z.1 ∧ b≤z.2.1 ∧ c≤z.2.2) :
    ∑z∈s,cubeWeight z ≤ 2*(((1/2:ℚ)^a/(1-1/2))*
      (((1/17:ℚ)^b/(1-1/17))*((1/29:ℚ)^c/(1-1/29)))) := by
  let X := s.image Prod.fst
  let Y := s.image fun z => z.2.1
  let Z := s.image fun z => z.2.2
  have hx := sum_powers X a (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).1)
  have hy := sum_powers Y b (x:=(1/17:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact (lo z hz).2.1)
  have hz := sum_powers Z c (x:=(1/29:ℚ)) (by norm_num) (by norm_num) (by
    intro u hu; obtain ⟨z,hm,rfl⟩ := mem_image.mp hu; exact (lo z hm).2.2)
  have inc : s⊆X ×ˢ (Y ×ˢ Z) := fun z m => Finset.mem_product.mpr ⟨mem_image_of_mem _ m,
    Finset.mem_product.mpr ⟨mem_image_of_mem _ m,mem_image_of_mem _ m⟩⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=cubeWeight) inc (by intros; dsimp [cubeWeight]; positivity)
  have eql : ∑z∈X ×ˢ (Y ×ˢ Z),cubeWeight z =
      2*((∑i∈X,(1/2:ℚ)^i)*((∑j∈Y,(1/17:ℚ)^j)*(∑k∈Z,(1/29:ℚ)^k))) := by
    simp only [cubeWeight,sum_product,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=X) (t:=Y)]
    simp_rw [Finset.sum_comm (s:=X) (t:=Z)]
    rw [Finset.sum_comm (s:=Y) (t:=Z)]
  rw [eql] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul hx _ (by positivity) (by positivity)
  exact mul_le_mul hy hz (by positivity) (by positivity)

private theorem mixed_cube (s : Finset (ℕ×ℕ×ℕ))
    (lo : ∀z∈s,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) : ∑z∈s,cubeWeight z ≤ 23/112 := by
  have a := box (s.filter (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)) 1 1 0 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h; exact ⟨(lo z m).1,lo',Nat.zero_le _⟩)
  have b := box (s.filter (fun (z:ℕ×ℕ×ℕ) => ¬1≤z.2.1)) 1 0 1 (by
    intro z h; obtain ⟨m,lo'⟩ := mem_filter.mp h
    exact ⟨(lo z m).1,Nat.zero_le _,((lo z m).2).resolve_left lo'⟩)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun (z:ℕ×ℕ×ℕ) => 1≤z.2.1)]
  norm_num at a b ⊢
  linarith

private theorem deficit_eq {p : ℕ} {z : ℕ×ℕ×ℕ} (eq : p+1=rootValue z) : deficit p=cubeWeight z := by
  have e : (p:ℚ)+1=(2:ℚ)^z.1*17^z.2.1*29^z.2.2 := by exact_mod_cast eq
  rw [deficit,e,cubeWeight]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]

theorem mixed_product (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (shape : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) :
    ∏p∈s,beta p ≤ 55216/51269 := by
  classical
  let f (p : ℕ) := if hp : p∈s then (shape p hp).choose else (1,0,0)
  have hf (p : ℕ) (hp : p∈s) :
      p+1=rootValue (f p) ∧ 1≤(f p).1 ∧ (1≤(f p).2.1 ∨ 1≤(f p).2.2) := by
    simpa only [f,dif_pos hp] using (shape p hp).choose_spec
  let A := s.image f
  have inj : Set.InjOn f (s : Set ℕ) := by
    intro p mp q mq same
    have h1 := (hf p mp).1
    have h2 := (hf q mq).1
    rw [same,←h2] at h1; omega
  have bad : ∀z∈missing,¬(rootValue z-1).Prime := by decide +kernel
  have dis : Disjoint A missing := by
    apply Finset.disjoint_left.mpr; intro z ma mb
    obtain ⟨p,mp,rfl⟩ := mem_image.mp ma
    exact bad _ mb (by rw [←(hf p mp).1,Nat.add_sub_cancel]; exact pr p mp)
  have bound := mixed_cube (A∪missing) (by
    intro z mz
    rcases mem_union.mp mz with inA|inBad
    · obtain ⟨p,mp,rfl⟩ := mem_image.mp inA; exact (hf _ mp).2
    · exact (by decide +kernel : ∀z∈missing,1≤z.1 ∧ (1≤z.2.1 ∨ 1≤z.2.2)) _ inBad)
  rw [sum_union dis,show ∑z∈missing,cubeWeight z=66/493 by decide +kernel] at bound
  have shift : ∑p∈s,deficit p = ∑z∈A,cubeWeight z := by
    rw [show A=s.image f by rfl,sum_image inj]
    exact Finset.sum_congr rfl (fun p mp => deficit_eq (hf p mp).1)
  have sb : ∑p∈s,deficit p ≤ 3947/55216 := by rw [shift];linarith
  have bnd := product_bound s (fun p mp => (pr p mp).two_le) (by norm_num : (3947/55216:ℚ)<1) sb
  norm_num at bnd
  exact bnd

theorem all_products (s : Finset ℕ) (pr : ∀p∈s,p.Prime) (off : ∀p∈s,p≠3 ∧ p≠7)
    (repr : ∀p∈s,∃z : ℕ×ℕ×ℕ,p+1=rootValue z ∧ 1≤z.1) :
    ∏p∈s,beta p ≤ (512/471)*(55216/51269) := by
  classical
  let pure (p : ℕ) := ∃k : ℕ,p+1=2^k
  let M := s.filter pure
  let R := s.filter (fun p => ¬pure p)
  have a := mersenne_bound M (fun p h => pr p (mem_filter.mp h).1)
    (fun _ m => (mem_filter.mp m).2) (by
      intro p m
      obtain ⟨k,eq⟩ := (mem_filter.mp m).2
      by_contra! low
      have lt : k<5 := by
        by_contra! ge
        have h := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ge
        omega
      have sub : 2^k-1=p := by omega
      have tests : ∀i : Fin 5,(2^i.val-1).Prime → 2^i.val-1=3 ∨ 2^i.val-1=7 := by decide +kernel
      have branch := tests ⟨k,lt⟩ (sub ▸ pr _ (mem_filter.mp m).1)
      rw [sub] at branch
      exact branch.elim (off _ (mem_filter.mp m).1).1 (off _ (mem_filter.mp m).1).2)
  have b := mixed_product R (fun p m => pr p (mem_filter.mp m).1) (by
    intro p m
    obtain ⟨ms,neg⟩ := mem_filter.mp m
    obtain ⟨⟨i,j,k⟩,eq,pos⟩ := repr p ms
    refine ⟨(i,j,k),eq,pos,?_⟩
    dsimp
    by_contra! z
    have jz : j=0 := by omega
    have kz : k=0 := by omega
    apply neg
    exact ⟨i,by simpa only [rootValue,jz,kz,pow_zero,mul_one] using eq⟩)
  rw [←prod_filter_mul_prod_filter_not s pure]
  exact mul_le_mul a b (prod_nonneg (fun p m => by
    have t := (pr p (mem_filter.mp m).1).two_le
    have tp : (2:ℚ)≤p := by exact_mod_cast t
    unfold beta; apply div_nonneg (by positivity); linarith)) (by norm_num)

end OMA.Fixed1729.Weights

/- Seven is forced by the full abundance equation in the fixed 17/29 branch. -/
namespace OMA.Fixed1729
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect kernel_balance one_add_pow_dvd_of_odd_mul master_gen one_add_le_B prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq le_fact_of_sq two_src)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem leaf_form {r : ℕ} (pp : r.Prime) (r2 : r≠2)
    (allowed : ∀c : ℕ,c.Prime → c∣r+1 → c∈({2,17,29}:Finset ℕ)) :
    ∃z : ℕ×ℕ×ℕ,r+1=Weights.rootValue z ∧ 1≤z.1 := by
  let M := r+1
  have nz : M≠0 := Nat.succ_ne_zero _
  have sub : M.primeFactors⊆({2,17,29}:Finset ℕ) := fun c mc =>
    allowed c (Nat.prime_of_mem_primeFactors mc) (Nat.dvd_of_mem_primeFactors mc)
  have d : 2∣M := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two r2; exact ⟨k+1,by dsimp [M];omega⟩
  have p2 : 2∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,nz⟩
  have val : 1≤M.factorization 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos p2
  have ext : (∏c∈M.primeFactors,c^M.factorization c) =
      ∏c∈({2,17,29}:Finset ℕ),c^M.factorization c := prod_subset sub (by
    intro c _ off
    have notsupport : c∉M.factorization.support := by rwa [Nat.support_factorization]
    rw [Finsupp.notMem_support_iff.mp notsupport,pow_zero])
  refine ⟨(M.factorization 2,M.factorization 17,M.factorization 29),?_,val⟩
  change M=2^M.factorization 2*17^M.factorization 17*29^M.factorization 29
  rw [prod_primeFactors_pow_self nz] at ext
  simpa [mul_assoc] using ext

private theorem kernel_factors {b e c : ℕ} (pp : c.Prime) (dvd : c∣15*17^b*29^e) :
    c∈({3,5,17,29}:Finset ℕ) := by
  rcases pp.dvd_mul.mp dvd with d|d
  · rcases pp.dvd_mul.mp d with v|v
    · rcases pp.dvd_mul.mp (show c∣3*5 from v) with t|t
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp t; simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp t; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp (pp.dvd_of_dvd_pow v); simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 29)).mp (pp.dvd_of_dvd_pow d); simp [this]

theorem seven {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p,p∈S↔p.Prime ∧ p≠2 ∧ p^2∣n) (card : S.card=2) (m17 : 17∈S)
    (v : padicValNat 2 (n.factorization 17)=1) (q9 : q%9=5)
    (uq : ∀r∈n.primeFactors,r%3=2 → n.factorization r%2=1 → r=q)
    (ha : padicValNat 2 n%8=4) (three : n.factorization 3=1) : 7∈n.primeFactors := by
  classical
  by_contra no7
  obtain ⟨pair,rfl,p29,p5,five,_,_⟩ := support h spec card m17 v q9 uq
  let N : Finset ℕ := {3,5,17,29}
  let P := (n.primeFactors.erase 2).filter (fun r => r∉N)
  let a := n.factorization 2
  let b := n.factorization 17
  let e := n.factorization 29
  have b2 : 2≤b := ((by decide : Nat.Prime 17).pow_dvd_iff_le_factorization h.2.ne').mp ((spec _).mp m17).2.2
  have e2 : 2≤e := ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization h.2.ne').mp
    ((spec 29).mp (by simp [pair])).2.2
  have a4 : 4≤a := by dsimp [a]; rw [fact2_eq]; omega
  have p17 : 17∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans ((spec 17).mp m17).2.2,h.2.ne'⟩
  have p3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have pres : N⊆n.primeFactors := by
    intro p m
    simp only [N,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl <;> assumption
  have pProps (r:ℕ) (m:r∈P) : r∈n.primeFactors ∧ r≠2 ∧ r∉N :=
    ⟨mem_of_mem_erase (mem_filter.mp m).1,ne_of_mem_erase (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  have prime (r:ℕ) (m:r∈P) : r.Prime ∧ r≠2 :=
    ⟨Nat.prime_of_mem_primeFactors (pProps r m).1,(pProps r m).2.1⟩
  have indexOne (r : ℕ) (mr : r∈n.primeFactors) (r2 : r≠2) (off : r∉N) : n.factorization r=1 :=
    simple h spec pair mr r2 (by rintro rfl;exact off (by decide)) (by rintro rfl;exact off (by decide))
  have specN : (n.primeFactors.erase 2).filter (fun r => r∈N)=N := by
    ext r
    simp only [mem_filter,mem_erase]
    exact ⟨And.right,fun m => ⟨⟨by rintro rfl; exact (by decide : (2:ℕ)∉N) m,pres m⟩,m⟩⟩
  have eq := kernel_balance (N:=N) h (two_dvd_of_isUnitaryPerfect h) indexOne
  rw [specN] at eq
  change (2^a+1)*(∏z∈N,(1+z^n.factorization z))*∏p∈P,(p+1) =
    2^(a+1)*(∏z∈N,z^n.factorization z)*∏p∈P,p at eq
  have mtop : ∏z∈N,(1+z^n.factorization z)=24*(1+17^b)*(1+29^e) := by
    simp [N,three,five,b,e];ring
  have mbot : ∏z∈N,z^n.factorization z=15*17^b*29^e := by
    simp [N,three,five,b,e];ring
  rw [mtop,mbot] at eq
  obtain ⟨L,sub,root,lower⟩ := master_gen prime (N:=N) (K:=15*17^b*29^e)
    (fun _ => kernel_factors) (by positivity) eq Weights.beta
    (fun p m => ⟨one_add_le_B (prime p m).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ contra => (contra rfl).elim)
  have fiveSrc : 5∣1+17^n.factorization 17 := (by decide : 5∣1+17^2).trans
    (one_add_pow_dvd_of_odd_mul (phase17 h spec m17 v))
  have free5 (r : ℕ) (mr : r∈P) : ¬5∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have ne : r≠17 := by rintro rfl;exact off (by decide)
    have sq := two_src h m p17 ne (by rw [indexOne r m r2 off,pow_one,add_comm];exact dv) fiveSrc
    have bound := le_fact_of_sq h.2.ne' (by decide : Nat.Prime 5) (by decide) sq
    omega
  have free3 (r : ℕ) (mr : r∈P) : ¬3∣r+1 := by
    intro dv
    obtain ⟨m,r2,off⟩ := pProps r mr
    have same := uq r m (by omega) (by rw [indexOne r m r2 off])
    exact off (same ▸ (by decide : (5:ℕ)∈N))
  have upper := Weights.all_products L (fun p m => (prime p (sub m)).1) (fun p m =>
    ⟨fun en => (pProps p (sub m)).2.2 (en ▸ (by decide : (3:ℕ)∈N)),fun en => no7 (en ▸ (pProps p (sub m)).1)⟩)
    (fun r mr => leaf_form (prime r (sub mr)).1 (prime r (sub mr)).2 (by
      intro c cp dv
      by_cases c2 : c=2
      · simp [c2]
      have mv := root r mr c cp c2 dv
      simp only [N,mem_insert,mem_singleton] at mv
      rcases mv with rfl|rfl|rfl|rfl
      · exact ((free3 r (sub mr)) dv).elim
      · exact ((free5 r (sub mr)) dv).elim
      · decide
      · decide))
  have ratio : ((24*(1+17^b)*(1+29^e) : ℕ) : ℚ)/(15*17^b*29^e : ℕ) =
      (8/5:ℚ)*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e) := by
    push_cast
    field_simp
    ring
  rw [ratio] at lower
  have aa : 1+1/(2:ℚ)^a≤17/16 := calc
    _ ≤ 1+1/(2:ℚ)^4 := by gcongr; norm_num
    _ = _ := by norm_num
  have bb : 1+1/(17:ℚ)^b≤290/289 := calc
    _ ≤ 1+1/(17:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have ee : 1+1/(29:ℚ)^e≤842/841 := calc
    _ ≤ 1+1/(29:ℚ)^2 := by gcongr; norm_num
    _ = _ := by norm_num
  have bound : (1+1/(2:ℚ)^a)*(8/5*(1+1/(17:ℚ)^b)*(1+1/(29:ℚ)^e))*(∏r∈L,Weights.beta r) ≤
      (17/16)*(8/5*(290/289)*(842/841))*((512/471)*(55216/51269)) := by
    have po : 0≤∏r∈L,Weights.beta r := Finset.prod_nonneg (fun p mp => by
      have q := (prime p (sub mp)).1.two_le
      have qp : (2:ℚ)≤p := by exact_mod_cast q
      unfold Weights.beta; apply div_nonneg (by positivity);linarith)
    gcongr
  linarith

end OMA.Fixed1729

/- The divisors of three exponent indices consume distinct positions in the dyadic ledger of the fixed 17/29 branch. -/
namespace OMA.Fixed1729Families
open Finset

private theorem half_coprime {x t C : ℕ} (g : t.gcd (x^t+1)=2)
    (fac : x^t+1=2*C) (odd : ¬2∣C) : C.Coprime t := by
  apply Nat.coprime_of_dvd
  intro r rp rc rt
  have d : r∣x^t+1 := fac ▸ rc.trans (dvd_mul_left _ _)
  have small : r∣2 := g ▸ Nat.dvd_gcd rt d
  exact odd (((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp small) ▸ rc)

theorem three_index_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (div29 : 1024∣n.factorization 29)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) (no5 : ¬5∣padicValNat 2 n) :
    let a:=padicValNat 2 n
    let b:=n.factorization 17
    let e:=n.factorization 29
    let s:=padicValNat 2 e
    (a/4).divisors.card+(b/2).divisors.card+(e/2^s).divisors.card+5≤a := by
  dsimp only
  let a:=padicValNat 2 n
  let b:=n.factorization 17
  let e:=n.factorization 29
  let s:=padicValNat 2 e
  let u:=a/4
  let v:=b/2
  let w:=e/2^s
  let D:=2^a+1
  let E:=(17^b+1)/2
  let F:=(29^e+1)/2
  let N:=D*(E*F)
  change a%8=4 at ha
  have member17 : 17∈({17,29}:Finset ℕ) := by decide
  have b4 : b%4=2 := OMA.Fixed1729.phase17 hn hs member17 phase
  have a4 : a=4*u := by dsimp [u];omega
  have b2 : b=2*v := by dsimp [v];omega
  have ou : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have ov : Odd v := Nat.odd_iff.mpr (by dsimp [v];omega)
  have epos : 0<e := lt_of_lt_of_le (by decide : 0<2)
    (((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 29).mp (by decide)).2.2)
  have ow : Odd w := by
    have v := Nat.not_dvd_ordCompl Nat.prime_two epos.ne'
    change ¬2∣e/2^e.factorization 2 at v
    rw [Nat.factorization_def _ Nat.prime_two] at v
    exact Nat.odd_iff.mpr (by change e/2^(padicValNat 2 e)%2=1;omega)
  have es : e=2^s*w := by
    have t := Nat.ordProj_mul_ordCompl_eq_self e 2
    change 2^e.factorization 2*(e/2^e.factorization 2)=e at t
    rw [Nat.factorization_def _ Nat.prime_two] at t
    exact t.symm
  have mE : (17^b+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have mF : (29^e+1)%4=2 := OMA.Fresh0510.Binary.mod4 (by decide) _
  have sE : 17^b+1=2*E := by dsimp [E];omega
  have sF : 29^e+1=2*F := by dsimp [F];omega
  have oE : ¬2∣E := by dsimp [E];omega
  have oF : ¬2∣F := by dsimp [F];omega
  have oD : ¬2∣D := by
    have k := dvd_pow_self 2 (by omega : a≠0)
    change ¬2∣2^a+1;omega
  obtain ⟨gA,gB,gC⟩ := OMA.Fresh0510.fixed_from_original hn hs e3 ha phase div29 uniq no5
  have cu : D.Coprime u := by
    apply Nat.coprime_of_dvd
    intro r rp rd ru
    have ua : u∣a := ⟨4,a4.trans (Nat.mul_comm _ _)⟩
    exact rp.not_dvd_one (gA ▸ Nat.dvd_gcd (ru.trans ua) rd)
  have sq := OMA.Fresh0510.squarefree_from_original hn hs e3 ha phase div29 uniq no5
  change Squarefree N ∧ N∣n at sq
  have lower := component_count a4 b2 es ou ov ow rfl sE sF oD oE oF cu
    (half_coprime gB sE oE) (half_coprime gC sF oF) sq.1
  have no2 : 2∉ N.primeFactors := by
    intro m
    rcases Nat.prime_two.dvd_mul.mp (Nat.dvd_of_mem_primeFactors m) with d|ef
    · exact oD d
    · exact (Nat.prime_two.dvd_mul.mp ef).elim oE oF
  have ae : Even a := even_iff_two_dvd.mpr (by omega)
  have be : Even b := even_iff_two_dvd.mpr (by omega)
  have ee : Even e := even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div29)
  have no3 : 3∉N.primeFactors := outside_sources Nat.prime_three (by decide) ae be ee rfl sE sF
  have no7 : 7∉N.primeFactors := outside_sources (by decide : Nat.Prime 7) (by decide) ae be ee rfl sE sF
  have m3 : 3∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e3];decide
  have m7 := OMA.Fixed1729.seven hn hs (by decide) member17 phase (by decide : 5%9=5) uniq ha e3
  have e7 := OMA.Fixed1729.simple hn hs rfl m7 (by decide) (by decide) (by decide)
  have upper := ledger_capacity hn (Nat.primeFactors_mono sq.2 hn.2.ne') no2 no3 no7 m3 m7 e3 e7
  change u.divisors.card+v.divisors.card+w.divisors.card+5≤a
  change u.divisors.card+v.divisors.card+w.divisors.card+1≤N.primeFactors.card at lower
  change N.primeFactors.card+4≤a at upper
  omega

end OMA.Fixed1729Families

#print axioms OMA.Fixed1729Families.three_index_budget
