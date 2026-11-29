import Eleven37PrimeIndices

/-! The exponent and binary-source primes in the 23,31 and 23,47 branches of #50486. -/
namespace OMA.Eleven23Indices

abbrev Scale (G b : ℕ) : Prop := (G = 2136861 ∧ b = 29) ∨ (G = 1079919 ∧ b = 28)

abbrev Balance (a G b : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^(b+1)*(∏ r∈R,(r+1)) = 2^(a+1)*(257*G)*(∏ r∈R,r)

private theorem scale_bounds {G b : ℕ} (s : Scale G b) :
    Odd G ∧ 1 < G ∧ 128*(257*G) ≤ 133*2^b ∧ b ≤ 29 := by
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem normalized {a G b : ℕ} {R : Finset ℕ}
    (s : Scale G b) (h8 : a%16=8) (floor : 262≤a) (bal : Balance a G b R) :
    ∃ u n : ℕ, Odd u ∧ a=8*u ∧ n+b=8*u ∧
      QIndex.part u*(∏p∈R,(p+1)) = 2^n*G*(∏p∈R,p) := by
  have hu : Odd (a/8) := Nat.odd_iff.mpr (by omega)
  have index : a = 8*(a/8) := by omega
  have bound := (scale_bounds s).2.2.2
  have shift : a-b+b=a := by omega
  have full : 2^a+1 = 257*QIndex.part (a/8) := by
    simpa only [←index, QIndex.part] using (QNormalization.part_exact hu).symm
  have powers : (2:ℕ)^(a+1) = 2^(a-b)*2^(b+1) := by rw [←pow_add]; congr 1; omega
  refine ⟨a/8,a-b,hu,index,shift.trans index,?_⟩
  unfold Balance at bal
  rw [full,powers] at bal
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 257*2^(b+1) by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using bal

private theorem scalar_part {S : Finset ℕ} {d i g : ℕ} (odd : Odd d)
    (pos : ∀p∈S, 0<p) (bal : QIndex.part d*(∏p∈S,(p+1)) = 2^i*g*(∏p∈S,p)) :
    ((2:ℚ)^(8*d)+1)*QIndex.mass S = (2:ℚ)^i*(257*(g:ℚ)) := by
  have pn : 0 < ∏p∈S,(p:ℚ) := Finset.prod_pos fun p m => by exact_mod_cast pos p m
  have wt : QIndex.mass S*(∏p∈S,(p:ℚ)) = ∏p∈S,((p:ℚ)+1) := by
    rw [QIndex.mass,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p m
    have : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p m).ne'
    field_simp
  have align : 257*(QIndex.part d : ℚ)=(2:ℚ)^(8*d)+1 := by
    exact_mod_cast QNormalization.part_exact odd
  apply mul_right_cancel₀ pn.ne'
  rw [mul_assoc,wt,←align,mul_assoc]
  have h := congrArg (fun x:ℕ => (x:ℚ)) bal
  push_cast at h
  rw [h]
  ring

/-- All components lie within the narrower window needed for these two balances. -/
theorem phase {u n d i g G b : ℕ} {R S : Finset ℕ}
    (s : Scale G b) (odd : Odd u) (scale : n+b=8*u) (pos : ∀p∈R,0<p)
    (whole : QIndex.part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p))
    (sub : S⊆R) (od : Odd d) (floor : 16≤8*d)
    (component : QIndex.part d*(∏p∈S,(p+1))=2^i*g*(∏p∈S,p)) :
    2^(8*d) < 2^i*(257*g) ∧ 24*(2^i*(257*g)) < 25*2^(8*d) := by
  have one (T : Finset ℕ) : 1≤QIndex.mass T := by
    simpa [QIndex.mass] using QIndex.mass_mono (Finset.empty_subset T)
  have glob := scalar_part odd pos whole
  have loc := scalar_part od (fun p m => pos p (sub m)) component
  have cap : 128*(257*(G:ℚ)) ≤ 133*(2:ℚ)^b := by exact_mod_cast (scale_bounds s).2.2.1
  have split : (2:ℚ)^n*(2:ℚ)^b = (2:ℚ)^(8*u) := by rw [←pow_add,scale]
  have top : (2:ℚ)^n*(257*(G:ℚ)) ≤ (2:ℚ)^(8*u)*(133/128) := by
    rw [←split,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cap]
  have tot : QIndex.mass R ≤ 133/128 := by
    by_contra! large
    have bad := mul_lt_mul_of_pos_left large (show 0 < (2:ℚ)^(8*u) by positivity)
    nlinarith only [one R,glob,top,bad]
  have lo := mul_le_mul_of_nonneg_left (one S) (show 0 ≤ (2:ℚ)^(8*d)+1 by positivity)
  have hi := mul_le_mul_of_nonneg_left ((QIndex.mass_mono sub).trans tot)
    (show 0 ≤ (2:ℚ)^(8*d)+1 by positivity)
  have big : (512:ℚ) ≤ (2:ℚ)^(8*d) := (by norm_num : (512:ℚ) ≤ (2:ℚ)^9).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  constructor
  · have h : (2:ℚ)^(8*d) < 2^i*(257*(g:ℚ)) := by linarith only [lo,loc]
    exact_mod_cast h
  · have h : 24*((2:ℚ)^i*(257*(g:ℚ))) < 25*2^(8*d) := by linarith only [hi,loc,big]
    exact_mod_cast h

private def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p::ps => subproducts ps ++ (subproducts ps).map (p*·)

private theorem supported (ps : List ℕ) {g : ℕ} (pr : ∀p∈ps,p.Prime) (dg : g∣ps.prod) :
    g ∈ subproducts ps := by
  induction ps generalizing g with
  | nil =>
    have e : g=1 := Nat.dvd_one.mp (by simpa using dg)
    simp [subproducts,e]
  | cons p ps ih =>
    obtain ⟨x,y,hx,hy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul (show g∣p*ps.prod by simpa using dg)
    have m := ih (fun t ht => pr t (by simp [ht])) hy
    rcases (Nat.dvd_prime (pr p (by simp))).mp hx with h|h
    · simp [subproducts,eq,h,m]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨y,m,by simp [eq,h]⟩)

private abbrev Endpoints (G b g : ℕ) : Prop :=
  24*(257*g) < 25*2^(Nat.log 2 (257*g)) →
    (g=1 ∧ Nat.log 2 (257*g)=8) ∨ (g=G ∧ Nat.log 2 (257*g)=b)

set_option maxRecDepth 8192 in
private theorem ends {G b g : ℕ} (s : Scale G b) (dg : g∣G) : Endpoints G b g := by
  rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let ps : List ℕ := [3,3,3,3,23,31,37]
    have table : ∀ x∈subproducts ps, Endpoints 2136861 29 x := by unfold Endpoints; decide +kernel
    exact table g (supported ps (by decide) dg)
  · let ps : List ℕ := [3,3,3,23,37,47]
    have table : ∀ x∈subproducts ps, Endpoints 1079919 28 x := by unfold Endpoints; decide +kernel
    exact table g (supported ps (by decide) dg)

/-- Only an empty or a full distribution of the odd coefficient fits the component window. -/
theorem endpoints {G b g t i : ℕ} (s : Scale G b) (dg : g∣G)
    (lo : 2^t<2^i*(257*g)) (hi : 24*(2^i*(257*g))<25*2^t) :
    (g=1 ∧ i+8=t) ∨ (g=G ∧ i+b=t) := by
  let k := Nat.log 2 (257*g)
  have gp : 257*g≠0 := by intro z; simp [z] at lo
  have binary : Nat.log 2 (2^i*(257*g))=t :=
    Nat.log_eq_of_pow_le_of_lt_pow lo.le (by rw [pow_succ]; omega)
  have actual : Nat.log 2 (2^i*(257*g))=i+k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 gp)
    · rw [Nat.add_assoc,pow_add]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
  have eq : t=i+k := binary.symm.trans actual
  rw [eq,pow_add] at hi
  have loc : 24*(257*g)<25*2^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
  rcases ends s dg loc with ⟨e,h⟩|⟨e,h⟩
  · change k=8 at h; exact Or.inl ⟨e,by omega⟩
  · change k=b at h; exact Or.inr ⟨e,by omega⟩

/-- The full odd factor belongs to every nontrivial index divisor. -/
theorem full {u n G b : ℕ} {R : Finset ℕ} (s : Scale G b) (odd : Odd u)
    (shift : n+b=8*u) (pr : ∀p∈R,p.Prime ∧ p≠2)
    (whole : QIndex.part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) : QIndex.Full (u:=u) R G b := by
  intro d i g S d2 du sub dg component
  obtain ⟨v,eq⟩ := du
  have od := (Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))).1
  obtain ⟨lo,hi⟩ := phase s odd shift (fun p m => (pr p m).1.pos) whole sub od (by omega) component
  rcases endpoints s dg lo hi with ⟨rfl,idx⟩ | rem
  · exact (QZero.no_pure_part od d2 idx (fun p m => pr p (sub m))
      (by simpa only [QIndex.part,mul_one] using component)).elim
  · exact rem

private theorem pool_prime {r G b : ℕ} (s : Scale G b) (rp : r.Prime) (d : r∣G) : r≤47 := by
  have all : G∣3^4*23*31*37*47 := by rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have divides := d.trans all
  simp only [Nat.Prime.dvd_mul rp] at divides
  rcases divides with (((h|h)|h)|h)|h
  · exact (Nat.le_of_dvd (by decide : 0<3) (rp.dvd_of_dvd_pow h)).trans (by decide)
  all_goals exact (Nat.le_of_dvd (by decide) h).trans (by decide)

private theorem ordinary_mem {a r G b : ℕ} {R : Finset ℕ} (s : Scale G b)
    (pr : ∀p∈R,p.Prime) (bal : Balance a G b R) (rp : r.Prime)
    (high : 1697≤r) (seed : r∣2^a+1) : r∈R := by
  have divides := (seed.mul_right (2^(b+1))).mul_right (∏p∈R,(p+1))
  rw [bal] at divides
  rcases rp.dvd_mul.mp divides with lhs|right
  · rcases rp.dvd_mul.mp lhs with d|fixed
    · have h := Nat.le_of_dvd (by decide : 0<2) (rp.dvd_of_dvd_pow d); omega
    · rcases rp.dvd_mul.mp fixed with d|d
      · have h := Nat.le_of_dvd (by decide : 0<257) d; omega
      · have h := pool_prime s rp d; omega
  · obtain ⟨p,m,d⟩ := rp.prime.exists_mem_finset_dvd right
    exact (Nat.prime_dvd_prime_iff_eq rp (pr p m)).mp d ▸ m

/-- The allowed exponent shapes, their forced square-case Mersenne prime,
and the support of every ordinary prime dividing the binary source. -/
abbrev Classification (a : ℕ) (R : Finset ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 53≤p ∧ (a=8*p ∨ (a=8*p^2 ∧ 1024≤p ∧ p%3=2 ∧
    (8*p+1).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime)) ∧
    (∀r : ℕ, r.Prime → r∣2^a+1 → r=257 ∨ (r∈R ∧ 32*p∣r-1))

theorem classification {a G b : ℕ} {R : Finset ℕ} (s : Scale G b)
    (h8 : a%16=8) (ha : 262≤a) (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀r∈R, r.Prime ∧ r≠2 ∧ r≠3) (bal : Balance a G b R) : Classification a R := by
  obtain ⟨u,n,odd,au,shift,whole⟩ := normalized s h8 ha bal
  have O := (scale_bounds s).1
  have large := (scale_bounds s).2.1
  have uses : QIndex.Full (u:=u) R G b :=
    full s odd shift (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) whole
  have a8 : a/8=u := by omega
  have cases := QIndex.classify_large_square (G:=G) (b:=b) (n:=n) (by omega) h8
    (sieve 88 (by decide) (by decide) (by decide)) (shift.trans au.symm) O large pr
    (by rwa [a8]) (by rwa [a8])
  have terminal {u p : ℕ} (eq : a=8*u) (shape : u=p ∨ u=p^2) (pp : p.Prime) (op : Odd p) :
      ∀ r : ℕ, r.Prime → r∣2^a+1 → r=257 ∨ (r∈R ∧ 32*p∣r-1) := by
    intro r rp seed
    by_cases singular : r=257
    · exact Or.inl singular
    · have h := Eleven37Terminal.sieved_terminal eq shape pp op sieve rp singular seed
      exact Or.inr ⟨ordinary_mem s (fun p m => (pr p m).1) bal rp h.2.1 seed,h.2.2.1⟩
  rcases cases with ⟨p,pp,eq⟩ | ⟨p,pp,high,eq,res,idx,mem,mers⟩
  · have op : Odd p := pp.odd_of_ne_two (by rintro rfl; norm_num at eq; omega)
    have low := Eleven37Terminal.sieve_prime_floor pp op (show Odd 1 by decide)
      (by simpa only [mul_one] using eq) sieve
    exact ⟨p,pp,low,Or.inl eq,terminal eq (Or.inl rfl) pp op⟩
  · have op : Odd p := pp.odd_of_ne_two (by omega)
    exact ⟨p,pp,by omega,Or.inr ⟨eq,high,res,idx,mem,mers⟩,terminal eq (Or.inr rfl) pp op⟩

theorem h2 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (ha : 262≤a)
    (sieve : Eleven37Terminal.H4Sieve a) (pr : ∀r∈R, 31<r ∧ r.Prime)
    (bal : (2^a+1)*2^30*(∏r∈R,(r+1)) =
      2^(a+1)*(3^4*257*37*23*31)*(∏r∈R,r)) : Classification a R :=
  classification (G:=2136861) (b:=29) (Or.inl ⟨rfl,rfl⟩) h8 ha sieve
    (fun r m => ⟨(pr r m).2,by have := (pr r m).1; omega,by have := (pr r m).1; omega⟩) bal

theorem h3 {a : ℕ} {R : Finset ℕ} (h8 : a%16=8) (ha : 262≤a)
    (sieve : Eleven37Terminal.H4Sieve a) (pr : ∀r∈R, 47<r ∧ r.Prime)
    (bal : (2^a+1)*2^29*(∏r∈R,(r+1)) =
      2^(a+1)*(3^3*257*37*23*47)*(∏r∈R,r)) : Classification a R :=
  classification (G:=1079919) (b:=28) (Or.inr ⟨rfl,rfl⟩) h8 ha sieve
    (fun r m => ⟨(pr r m).2,by have := (pr r m).1; omega,by have := (pr r m).1; omega⟩) bal

end OMA.Eleven23Indices
