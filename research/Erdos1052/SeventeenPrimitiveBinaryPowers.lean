import SeventeenRepeatedIndexConstraints

/-! Every prime power in the odd index forces a separate divisor of the binary source. -/
namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096

private theorem order_class {a q : ℕ} (ha : a%8=4) (hq : q.Prime) (hs : q∣2^a+1) :
    ∃ d, d ∣ a/4 ∧ orderOf (2 : ZMod q) = 8*d ∧ 16*d ∣ q-1 ∧
      (d=1 → q=17) := by
  have apos : 0 < a := by omega
  have nd : ¬q ∣ 2 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hs)
  have : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have nondiv : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    have he := (orderOf_dvd_iff_pow_eq_one.mp h).symm.trans neg
    apply nz
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) he
         _ = 0 := by ring
  have dbl : orderOf (2:ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 a, pow_mul, neg]
    norm_num
  obtain ⟨k,hk⟩ := dbl
  have kpos : 0 < k := by
    by_contra! z
    have zk : k=0 := by omega
    simp [zk] at hk
    omega
  have kodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    have ke : k = 2*(k/2) := by omega
    apply nondiv
    refine ⟨k/2,?_⟩
    have heq : 2*a = 2*(orderOf (2:ZMod q)*(k/2)) := by
      calc 2*a = orderOf (2:ZMod q)*k := hk
           _ = orderOf (2:ZMod q)*(2*(k/2)) := congrArg (_*·) ke
           _ = _ := by ring
    omega
  have cop : k.Coprime 8 := by
    exact kodd.coprime_two_right.pow_right 3
  have decomp : 2*a = 8*(a/4) := by omega
  have kd : k ∣ a/4 := cop.dvd_of_dvd_mul_left (by
    rw [← decomp,hk]
    exact dvd_mul_left _ _)
  obtain ⟨d,dt⟩ := kd
  have ddiv : d ∣ a/4 := ⟨k,dt.trans (Nat.mul_comm _ _)⟩
  have ord : orderOf (2:ZMod q) = 8*d := by
    apply Nat.eq_of_mul_eq_mul_right kpos
    calc orderOf (2:ZMod q)*k = 2*a := hk.symm
         _ = 8*(a/4) := decomp
         _ = (8*d)*k := by rw [dt]; ring
  have gdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at gdvd
  have qpos := hq.pos
  have mod8 : q%8=1 := by
    have dvd8 : 8 ∣ q-1 := (dvd_mul_right _ _).trans gdvd
    omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (fun e => nd (e ▸ dvd_rfl))).mpr
    (Or.inl (by omega : q%8=1))
  have bnz : b ≠ 0 := by rintro rfl; simp at hb; exact nz hb
  have bf := ZMod.pow_card_sub_one_eq_one bnz
  have half : 2*((q-1)/2) = q-1 := by omega
  have hdbl : orderOf (2:ZMod q) ∣ (q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb, ← sq, ← pow_mul, half]
    exact bf
  rw [ord] at hdbl
  refine ⟨d,ddiv,ord,?_,?_⟩
  · obtain ⟨w,hw⟩ := hdbl
    exact ⟨w,by calc q-1 = 2*((q-1)/2) := half.symm
                     _ = 16*d*w := by rw [hw]; ring⟩
  · rintro rfl
    simp only [mul_one] at ord
    have hred := pow_mod_orderOf (2:ZMod q) a
    rw [ord,ha,neg] at hred
    have h17 : q ∣ 17 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc ((17 : ℕ):ZMod q) = 2^4+1 := by norm_num
           _ = -1+1 := congrArg (·+1) hred
           _ = 0 := by ring
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp h17).resolve_left hq.ne_one

private theorem new_layer {p : ℕ} (pp : p.Prime) (po : Odd p) (k : ℕ) :
    ∃r : ℕ,r.Prime ∧ r∣(16^(p^k))^p+1 ∧ ¬r∣16^(p^k)+1 := by
  by_cases p17 : p=17
  · subst p
    have odd : Odd (17^k) := (by decide : Odd (17:ℕ)).pow
    have base : 17∣16^(17^k)+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 16 1
    have x3 : (16^(17^k):ℕ)%3=1 := by
      have h := (show Nat.ModEq 3 16 1 by decide).pow (17^k)
      simpa [Nat.ModEq] using h
    obtain ⟨r,rp,_,rt,fr⟩ := OMA.Fresh0510.Layers.successor_prime pp po (by decide) x3 base
    exact ⟨r,rp,rt,fr⟩
  let x := 16^(p^k)
  let : Fact p.Prime := ⟨pp⟩
  have xn : 1<x := by exact one_lt_pow' (by decide : (1:ℕ)<16) (pow_ne_zero _ pp.ne_zero)
  have small : ¬p∣x+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have same : (↑(x+1):ZMod p)=17 := by
      dsimp [x]
      push_cast
      rw [ZMod.pow_card_pow]
      norm_num
    have dv : p∣17 := (ZMod.natCast_eq_zero_iff _ _).mp (same.symm.trans hz)
    exact p17 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp dv)
  have divides : x+1∣x^p+1 := by simpa only [one_pow] using po.nat_add_dvd_pow_add_pow x 1
  obtain ⟨w,hw⟩ := divides
  have more : x<x^p := by simpa only [pow_one] using (Nat.pow_lt_pow_iff_right xn).mpr pp.one_lt
  have wn : w≠0 := by rintro rfl; simp at hw
  have w1 : w≠1 := by rintro rfl; simp at hw; omega
  obtain ⟨r,rp,rw'⟩ := Nat.exists_prime_and_dvd w1
  have top : r∣x^p+1 := hw ▸ dvd_mul_of_dvd_right rw' (x+1)
  have xd : 2∣x := (by decide : (2:ℕ)∣16).trans (dvd_pow_self 16 (pow_ne_zero _ pp.ne_zero))
  have r2 : r≠2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (xd.trans (dvd_pow_self x pp.ne_zero))).mp top)
  refine ⟨r,rp,top,?_⟩
  intro rb
  let : Fact r.Prime := ⟨rp⟩
  have rn : ¬r∣x := fun t => rp.not_dvd_one ((Nat.dvd_add_right t).mp rb)
  have nd : ¬r∣p := by
    intro h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq rp pp).mp h
    exact small rb
  have leve := padicValNat.pow_add_pow (rp.odd_of_ne_two r2) (y:=1) rb rn po
  rw [one_pow,padicValNat.eq_zero_of_not_dvd nd,add_zero,hw,padicValNat.mul (by omega : x+1≠0) wn] at leve
  change padicValNat r (x+1)+padicValNat r w=padicValNat r (x+1) at leve
  have pos : 1≤padicValNat r w := (Nat.pow_dvd_iff_le_padicValNat rp.ne_one wn).mp (by simpa only [pow_one] using rw')
  omega

/-- The exact order distinguishes witnesses for different prime powers. -/
theorem primitive_binary_power {p : ℕ} (pp : p.Prime) (po : Odd p) (k : ℕ) :
    ∃r : ℕ,r.Prime ∧ r∣2^(4*p^(k+1))+1 ∧
      orderOf (2:ZMod r)=8*p^(k+1) ∧ 16*p^(k+1)∣r-1 := by
  obtain ⟨r,rp,top,fresh⟩ := new_layer pp po k
  let : Fact r.Prime := ⟨rp⟩
  have rt : r∣2^(4*p^(k+1))+1 := by
    simpa only [pow_succ p k,pow_mul,show (2:ℕ)^4=16 by decide] using top
  have odd := Nat.odd_iff.mp (po.pow (n:=k+1))
  have ph : (4*p^(k+1))%8=4 := by omega
  obtain ⟨d,dd,ord,weight,_⟩ := order_class ph rp rt
  rw [show 4*p^(k+1)/4=p^(k+1) by omega] at dd
  obtain ⟨j,jle,dj⟩ := (Nat.dvd_prime_pow pp).mp dd
  have eq : j=k+1 := by
    by_contra h
    have low : j≤k := by omega
    have oi : orderOf (2:ZMod r)∣8*p^k := by
      rw [ord,dj]
      exact Nat.mul_dvd_mul_left 8 (pow_dvd_pow p low)
    let z := (16:ZMod r)^(p^k)
    have zsq : z^2=1 := by
      calc z^2=(((2:ZMod r)^4)^(p^k))^2 := by norm_num [z]
           _=(2:ZMod r)^(8*p^k) := by rw [←pow_mul,←pow_mul]; congr 1; omega
           _=1 := orderOf_dvd_iff_pow_eq_one.mp oi
    have neg : z^p= -1 := by
      have rr := (ZMod.natCast_eq_zero_iff _ _).mpr top
      push_cast at rr
      exact eq_neg_of_add_eq_zero_left rr
    have zneg : z= -1 := by
      rcases sq_eq_one_iff.mp zsq with one|minus
      · rw [one,one_pow] at neg
        exact one.trans neg
      · exact minus
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    change z+1=0
    rw [zneg]
    ring
  rw [dj,eq] at ord weight
  exact ⟨r,rp,rt,ord,weight⟩

/-- Each prime power in the fixed phase is realized by a simple prime of n. -/
theorem fixed_primitive_power {n a p : ℕ} (X : TwoData n a 5 29)
    (pp : p.Prime) (po : Odd p) (k : ℕ) (idx : p^(k+1)∣a/4) :
    ∃r : ℕ,r.Prime ∧ r∣n ∧ n.factorization r=1 ∧ r∣2^a+1 ∧
      orderOf (2:ZMod r)=8*p^(k+1) ∧ 48*p^(k+1)∣r-1 := by
  obtain ⟨r,rp,rt,order,wt⟩ := primitive_binary_power pp po k
  have ex := X.residue
  have da : p^(k+1)∣a := (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right idx 4
  have src := rt.trans (bin_lift X.residue da po.pow)
  have kpos : 0<r-1 := by have h := rp.two_le; omega
  have l0 := Nat.le_of_dvd kpos wt
  have p2 : p≠2 := fun e => (by decide : ¬Odd (2:ℕ)) (e ▸ po)
  have pl : 3≤p := by have z := pp.two_le; omega
  have rd : 3≤p^(k+1) := pl.trans (le_self_pow (by omega : 1≤p) (by omega : k+1≠0))
  have big : 48<r := by omega
  have sig : Signal n 2 r := X.seed da po.pow rt
  have divides := X.actual sig rp (by omega)
  have exp : n.factorization r=1 := by
    have pos := rp.factorization_pos_of_dvd X.perfect.2.ne' divides
    by_contra bad
    exact TwoData.out (by omega : r≠17) (by omega : r≠29)
      ((X.repeated r).mpr ⟨rp,by omega,(rp.pow_dvd_iff_le_factorization X.perfect.2.ne').mpr (by omega)⟩)
  have c3 : ¬3∣r := fun v => (by omega : r≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp v).symm
  have col : r%3≠2 := by
    intro red
    have eq5 := X.colored_q sig rp (by omega) (by omega) (by omega) red
    omega
  have p3 : ¬3∣p := by
    intro d
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    exact (by decide : (29:ℕ)∉([11,241]:List ℕ)) (index3 X ((dvd_pow_self 3 (by omega : k+1≠0)).trans da))
  have cp : Nat.Coprime 3 (16*p^(k+1)) :=
    (show Nat.Coprime 3 16 by decide).mul_right ((Nat.prime_three.coprime_iff_not_dvd.mpr p3).pow_right _)
  have full := cp.mul_dvd_of_dvd_of_dvd (show 3∣r-1 by omega) wt
  rw [←Nat.mul_assoc] at full
  exact ⟨r,rp,divides,exp,src,order,full⟩

/-- The count includes one distinct source prime for every prime-power divisor and 17 itself. -/
theorem count_binary_powers {a : ℕ} (ha : a%8=4) :
    ((a/4).divisors.filter IsPrimePow).card+1 ≤ (2^a+1).primeFactors.card := by
  classical
  let T := (a/4).divisors.filter IsPrimePow
  let R := (2^a+1).primeFactors
  have od : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have rex : a=4*(a/4) := by omega
  have seventeen : 17∈R := by
    apply Nat.mem_primeFactors.mpr
    have base : 17∣16^(a/4)+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 16 1
    exact ⟨by decide,rex ▸ by simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using base,by positivity⟩
  have witness (t : T) : ∃r : ℕ,r∈R.erase 17 ∧ orderOf (2:ZMod r)=8*t.val := by
    have entry := Finset.mem_filter.mp t.property
    have ps : IsPrimePow t.val := entry.2
    have divs : t.val∣a/4 := (Nat.mem_divisors.mp entry.1).1
    obtain ⟨p,k,pp,kpos,val⟩ := (isPrimePow_nat_iff t.val).mp ps
    cases k with
    | zero => omega
    | succ k =>
      have pd : p∣a/4 := (dvd_pow_self p (by omega : k+1≠0)).trans (val ▸ divs)
      have p2 : p≠2 := by rintro rfl; omega
      have po := pp.odd_of_ne_two p2
      obtain ⟨r,rp,rs,o,wt⟩ := primitive_binary_power pp po k
      have da : p^(k+1)∣a := rex ▸ dvd_mul_of_dvd_right (val ▸ divs) 4
      have top := rs.trans (bin_lift ha da po.pow)
      have rm : r∈R := Nat.mem_primeFactors.mpr ⟨rp,top,by positivity⟩
      have bound := Nat.le_of_dvd (by have h := rp.two_le; omega : 0<r-1) wt
      have gt := ps.one_lt
      exact ⟨r,Finset.mem_erase.mpr ⟨by omega,rm⟩,by rwa [val] at o⟩
  choose f hf ho using witness
  let g : T→(R.erase 17) := fun x => ⟨f x,hf x⟩
  have inj : Function.Injective g := by
    intro x y hg
    have e : f x=f y := congrArg Subtype.val hg
    have xi := ho x
    have yi := ho y
    rw [e] at xi
    apply Subtype.ext
    omega
  have size := Finset.card_le_card_of_injective inj
  have full := Finset.card_erase_add_one seventeen
  change T.card+1≤R.card
  omega

#print axioms count_binary_powers
#print axioms primitive_binary_power
#print axioms fixed_primitive_power

end OMA.Fresh0510.FixedCutoff
