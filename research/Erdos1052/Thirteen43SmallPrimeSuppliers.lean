import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
/-!
# Small suppliers in the repeated-three branch with 43 paying eleven

The normalized balance has mass strictly below 282123/262144, so 23 and 31
cannot both occur. Every one of 23, 31 and 47 that occurs needs a unique
larger supplier. A supplier below 16384 cannot divide the dyadic source
and has a unique larger supplier of its own. The complete finite windows,
the exact multiplicative orders, and the additional forbidden residues at
71, 281 and 971 are certified here. The mass table also bounds every
remaining prime for nineteen small subcollections of the support.

The argument uses the normalized balance in the registered reduction #48327.
-/
/- Small suppliers in the branch where 43 supplies eleven.
The identities use only the normalized balance and the support restrictions. -/
namespace OMA.Prefix43
open Finset

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev mass (U : Finset ℕ) : ℚ := ∏p∈U,A p
abbrev c43 : ℚ := 282123/262144
abbrev Balance (a : ℕ) (U : Finset ℕ) :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)
abbrev Banned : Finset ℕ := {2,3,5,7,11,13,17,19,43,103,617,398581}
abbrev PrimeSet (U : Finset ℕ) := ∀ p∈U,p.Prime ∧ p∉Banned
abbrev Ordinary (c : ℕ) := c.Prime ∧ c≠2 ∧ c≠3 ∧ c≠43

theorem valuation {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) (c : ℕ) :
    (2^a+1).factorization c + (if c=2 then 19 else 0) + (∑p∈U,(p+1).factorization c) =
    ((if c=2 then a+1 else 0) + ((if c=3 then 8 else 0) + (if c=43 then 1 else 0))) +
      (if c∈U then 1 else 0) := by
  have den : (∏ p∈U,p) ≠ 0 := (Finset.prod_pos fun p h => (pr p h).1.pos).ne'
  have num : (∏ p∈U,(p+1)) ≠ 0 := (Finset.prod_pos fun p _ => Nat.succ_pos p).ne'
  have F := congrArg Nat.factorization eq
  rw [Nat.factorization_mul (a:=(2^a+1)*2^19) (by positivity) num,
    Nat.factorization_mul (a:=2^a+1) (by positivity) (by positivity),
    Nat.factorization_mul (a:=2^(a+1)*(3^8*43)) (by positivity) den,
    Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by positivity),
    Nat.factorization_mul (a:=3^8) (by positivity) (by decide),
    Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).1.ne_zero),
    Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 43).factorization] at F
  have vals := congrArg (fun g : ℕ →₀ ℕ => g c) F
  have simpU : (∑p∈U,p.factorization c) = if c∈U then 1 else 0 := by
    calc _ = ∑p∈U, (if p=c then 1 else 0) := by
               apply Finset.sum_congr rfl
               intro p hp
               rw [(pr p hp).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simpU,
    eq_comm] using vals

theorem ordinary_total {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    {c : ℕ} (o : Ordinary c) :
    (2^a+1).factorization c + (∑p∈U,(p+1).factorization c) = if c∈U then 1 else 0 := by
  simpa only [if_neg o.2.1,if_neg o.2.2.1,if_neg o.2.2.2,zero_add,add_zero] using valuation pr eq c

theorem term_le {U : Finset ℕ} {p : ℕ} (hp : p∈U) (c : ℕ) :
    (p+1).factorization c≤∑q∈U,(q+1).factorization c :=
  Finset.single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp

theorem child {a p c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) (dv : c∣p+1) : c∈U := by
  have v := ordinary_total pr eq o
  have pos : 0<(p+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  have le := term_le hp c
  by_contra hn
  rw [if_neg hn] at v
  omega

theorem no_square {a p c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) : ¬c*c∣p+1 := by
  intro dv
  have vc := ordinary_total pr eq o
  have le := term_le hp c
  have two : 2≤(p+1).factorization c := (o.1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by simpa [pow_two] using dv)
  split at vc <;> omega

theorem parent_unique {a p q c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hp : p∈U) (hq : q∈U) (dp : c∣p+1) (dq : c∣q+1) : p=q := by
  by_contra ne
  have v := ordinary_total pr eq o
  have s : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r:ℕ => (r+1).factorization c) s
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair ne] at le
  have hpv : 0<(p+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) dp
  have hqv : 0<(q+1).factorization c := o.1.factorization_pos_of_dvd (Nat.succ_ne_zero q) dq
  split at v <;> omega

theorem mass_eq {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) :
    mass U*((2:ℚ)^a+1) = c43*2^a := by
  have pos : (0:ℚ)<∏p∈U,(p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have norm : mass U = (∏p∈U,((p:ℚ)+1))/(∏p∈U,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  rw [norm,div_mul_eq_mul_div,div_eq_iff pos.ne']
  have cast := congrArg (Nat.cast : ℕ→ℚ) eq
  push_cast at cast
  rw [pow_succ] at cast
  unfold c43
  linarith only [cast]

theorem mass_mono {S T : Finset ℕ} (sub : S⊆T) : mass S ≤ mass T := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; unfold A; positivity
  · intro p _ _; unfold A; exact le_add_of_nonneg_right (by positivity)

theorem light {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) (T : Finset ℕ)
    (sub : T⊆U) : mass T<c43 := by
  have exactMass:=mass_eq pr eq
  have pos : 0 < mass U := Finset.prod_pos (fun _ _ => by unfold A; positivity)
  apply lt_of_le_of_lt (mass_mono sub)
  by_contra! large
  have bad := mul_le_mul_of_nonneg_right large (show (0:ℚ)≤2^a by positivity)
  linarith only [exactMass,pos,bad]

theorem no_23_31 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (h23 : 23∈U) : 31∉U := by
  intro h31
  have cap := light pr eq {23,31} (Finset.insert_subset_iff.mpr ⟨h23,Finset.singleton_subset_iff.mpr h31⟩)
  exact (not_le_of_gt cap) (by decide +kernel)

theorem no_seed {c k a : ℕ} (ck : 0<k) (period : 2^k ≡ 1 [MOD c])
    (tests : (List.range k).all (fun b => decide (¬c∣2^b+1))=true) : ¬c∣2^a+1 := by
  intro hd
  have cycle : 2^a ≡ 2^(a%k) [MOD c] := by
    calc 2^a = (2^k)^(a/k)*2^(a%k) := by
                   rw [←pow_mul,←pow_add]
                   congr 1
                   simpa only [Nat.add_comm] using (Nat.mod_add_div a k).symm
         _ ≡ 1^(a/k)*2^(a%k) [MOD c] := (period.pow _).mul_right _
         _ = _ := by simp
  have small := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (of_decide_eq_true (List.all_eq_true.mp tests _ (List.mem_range.mpr (Nat.mod_lt a ck)))) small

theorem forced_parent {a c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (hc : c∈U) (off : ¬c∣2^a+1) :
    ∃! p : ℕ, p∈U ∧ c∣p+1 := by
  have v := ordinary_total pr eq o
  rw [if_pos hc,Nat.factorization_eq_zero_of_not_dvd off,zero_add] at v
  have has : ∃p∈U,c∣p+1 := by
    by_contra! no
    have z : (∑p∈U,(p+1).factorization c)=0 :=
      Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (no p hp))
    omega
  obtain ⟨p,mem,dv⟩ := has
  exact ⟨p,⟨mem,dv⟩,fun q hq => parent_unique pr eq o hq.1 mem hq.2 dv⟩

theorem seed_parents {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    {p : ℕ} (base : p∈([23,31,47]:List ℕ)) (hp : p∈U) : ∃! q : ℕ,q∈U ∧ p∣q+1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at base
  rcases base with rfl|rfl|rfl
  · exact forced_parent pr eq (by decide : Ordinary 23) hp (no_seed (k:=11) (by decide) (by decide) (by decide +kernel))
  · exact forced_parent pr eq (by decide : Ordinary 31) hp (no_seed (k:=5) (by decide) (by decide) (by decide +kernel))
  · exact forced_parent pr eq (by decide : Ordinary 47) hp (no_seed (k:=23) (by decide) (by decide) (by decide +kernel))

end OMA.Prefix43

/- Finite certificates for the smallest possible suppliers of 23, 31 and 47. -/
namespace OMA.Prefix43
open Finset

theorem special_budget {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) :
    (∑p∈U,(p+1).factorization 3)≤8 ∧ (∑p∈U,(p+1).factorization 43)≤1 := by
  have three : 3∉U := fun h => (pr 3 h).2 (by decide)
  have forty : 43∉U := fun h => (pr 43 h).2 (by decide)
  have x := valuation pr eq 3
  have y := valuation pr eq 43
  simp [three,forty] at x y
  omega

theorem weak_budget {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (T : Finset ℕ) (sub : T⊆U) :
    (∑p∈T,(p+1).factorization 3)≤8 ∧ (∑p∈T,(p+1).factorization 43)≤1 :=
  ⟨(Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (special_budget pr eq).1,
   (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans (special_budget pr eq).2⟩

def row (c k hint : ℕ) (known : List ℕ) : Prop :=
  let n := c*k-1
  n≤1 ∨ (1<hint ∧ hint<n ∧ hint∣n) ∨ n∈known
instance (c k hint : ℕ) (known : List ℕ) : Decidable (row c k hint known) := by
  unfold row
  infer_instance

theorem window {c p b : ℕ} (pr : p.Prime) (dv : c∣p+1) (pos : 0<c) (below : p+1<c*b)
    (known hints : List ℕ)
    (ok : (List.range b).all (fun k => decide (row c k (hints[k]?.getD 1) known))=true) : p∈known := by
  obtain ⟨k,hk⟩ := dv
  have kb : k<b := by rwa [hk,Nat.mul_lt_mul_left pos] at below
  have witness := of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr kb))
  have shift : c*k-1=p := by omega
  unfold row at witness
  simp only [shift] at witness
  rcases witness with small|⟨lo,hi,div⟩|mem
  · have := pr.two_le; omega
  · rcases (Nat.dvd_prime pr).mp div with one|self <;> omega
  · exact mem

theorem check_order {q n : ℕ} (pos : 0<n) (cycle : (2:ZMod q)^n=1)
    (checks : ∀p∈n.primeFactors,(2:ZMod q)^(n/p)≠1) : orderOf (2:ZMod q)=n :=
  orderOf_eq_of_pow_and_pow_div_prime pos cycle (fun p hp hd =>
    checks p (Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩))

theorem source_order {a q : ℕ} (two : (2:ZMod q)≠0) (dv : q∣2^a+1) :
    orderOf (2:ZMod q)∣2*a ∧ ¬orderOf (2:ZMod q)∣a := by
  have p : (2:ZMod q)^a+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr dv
  have minus : (2:ZMod q)^a = -1 := by linear_combination p
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 a,pow_mul,minus]
    norm_num
  · intro h
    have one := orderOf_dvd_iff_pow_eq_one.mp h
    exact two (by simpa only [one,one_add_one_eq_two] using p)

end OMA.Prefix43

/- Lucas certificates for the dyadic obstructions at 71, 281 and 971. -/
namespace OMA.Prefix43

theorem prime14713 : Nat.Prime 14713 := by
  apply lucas_primality 14713 (5:ZMod 14713)
  · reduce_mod_char
  · intro q hq hd
    have split : 14713-1=([2^3,3^1,613^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 14713)^((14713-1)/2)=14712 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 14713)^((14713-1)/3)=13955 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 613)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 14713)^((14713-1)/613)=1480 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime56409643 : Nat.Prime 56409643 := by
  apply lucas_primality 56409643 (3:ZMod 56409643)
  · reduce_mod_char
  · intro q hq hd
    have split : 56409643-1=([2^1,3^3,71^1,14713^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (3:ZMod 56409643)^((56409643-1)/2)=56409642 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (3:ZMod 56409643)^((56409643-1)/3)=39676424 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 71)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (3:ZMod 56409643)^((56409643-1)/71)=53765441 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq prime14713).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (3:ZMod 56409643)^((56409643-1)/14713)=53217898 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime6947 : Nat.Prime 6947 := by
  apply lucas_primality 6947 (2:ZMod 6947)
  · reduce_mod_char
  · intro q hq hd
    have split : 6947-1=([2^1,23^1,151^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 6947)^((6947-1)/2)=6946 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 6947)^((6947-1)/23)=1035 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 6947)^((6947-1)/151)=5920 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime14102411 : Nat.Prime 14102411 := by
  apply lucas_primality 14102411 (2:ZMod 14102411)
  · reduce_mod_char
  · intro q hq hd
    have split : 14102411-1=([2^1,5^1,7^1,29^1,6947^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 14102411)^((14102411-1)/2)=14102410 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 14102411)^((14102411-1)/5)=2429995 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 14102411)^((14102411-1)/7)=5985490 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 14102411)^((14102411-1)/29)=9675073 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq prime6947).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 14102411)^((14102411-1)/6947)=6288457 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime495211 : Nat.Prime 495211 := by
  apply lucas_primality 495211 (13:ZMod 495211)
  · reduce_mod_char
  · intro q hq hd
    have split : 495211-1=([2^1,3^1,5^1,17^1,971^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (13:ZMod 495211)^((495211-1)/2)=495210 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (13:ZMod 495211)^((495211-1)/3)=305074 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (13:ZMod 495211)^((495211-1)/5)=84477 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (13:ZMod 495211)^((495211-1)/17)=270213 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 971)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (13:ZMod 495211)^((495211-1)/971)=48136 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime123803 : Nat.Prime 123803 := by
  apply lucas_primality 123803 (5:ZMod 123803)
  · reduce_mod_char
  · intro q hq hd
    have split : 123803-1=([2^1,7^1,37^1,239^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 123803)^((123803-1)/2)=123802 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 123803)^((123803-1)/7)=66059 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 123803)^((123803-1)/37)=120337 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 239)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 123803)^((123803-1)/239)=13008 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime9258961 : Nat.Prime 9258961 := by
  apply lucas_primality 9258961 (14:ZMod 9258961)
  · reduce_mod_char
  · intro q hq hd
    have split : 9258961-1=([2^4,3^1,5^1,173^1,223^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (14:ZMod 9258961)^((9258961-1)/2)=9258960 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (14:ZMod 9258961)^((9258961-1)/3)=5201316 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (14:ZMod 9258961)^((9258961-1)/5)=1284723 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 173)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (14:ZMod 9258961)^((9258961-1)/173)=1258921 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (14:ZMod 9258961)^((9258961-1)/223)=5963553 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime5203536083 : Nat.Prime 5203536083 := by
  apply lucas_primality 5203536083 (5:ZMod 5203536083)
  · reduce_mod_char
  · intro q hq hd
    have split : 5203536083-1=([2^1,281^1,9258961^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 5203536083)^((5203536083-1)/2)=5203536082 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 281)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 5203536083)^((5203536083-1)/281)=624792695 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq prime9258961).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (5:ZMod 5203536083)^((5203536083-1)/9258961)=153330139 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime94349 : Nat.Prime 94349 := by
  apply lucas_primality 94349 (2:ZMod 94349)
  · reduce_mod_char
  · intro q hq hd
    have split : 94349-1=([2^2,103^1,229^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 94349)^((94349-1)/2)=94348 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 103)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 94349)^((94349-1)/103)=28807 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 94349)^((94349-1)/229)=9947 := by reduce_mod_char
      rw [value]
      decide +kernel

theorem prime144542669 : Nat.Prime 144542669 := by
  apply lucas_primality 144542669 (2:ZMod 144542669)
  · reduce_mod_char
  · intro q hq hd
    have split : 144542669-1=([2^2,383^1,94349^1]:List ℕ).prod := by decide
    rw [split] at hd
    obtain ⟨x,mem,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 144542669)^((144542669-1)/2)=144542668 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 383)).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 144542669)^((144542669-1)/383)=126585098 := by reduce_mod_char
      rw [value]
      decide +kernel
    · have same := (Nat.prime_dvd_prime_iff_eq hq prime94349).mp (hq.dvd_of_dvd_pow dv)
      subst q
      have value : (2:ZMod 144542669)^((144542669-1)/94349)=85830596 := by reduce_mod_char
      rw [value]
      decide +kernel

end OMA.Prefix43

/- Natural-number certificates for dyadic orders and three forbidden residues. -/
namespace OMA.Prefix43
open Finset

theorem checked_order {q n : ℕ} (qpos : 1<q) (pos : 0<n) (cycle : 2^n%q=1)
    (checks : ∀p∈n.primeFactors,2^(n/p)%q≠1) : orderOf (2:ZMod q)=n := by
  have conv (k : ℕ) : (2:ZMod q)^k=1 ↔ 2^k%q=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.mod_eq_of_lt qpos]
      using ZMod.natCast_eq_natCast_iff' (2^k) 1 q
  exact check_order pos ((conv n).mpr cycle) (fun p hp h => checks p hp ((conv _).mp h))

theorem phase_mod {a h d : ℕ} (dp : 0<d) (dv : h∣a) (off : ¬(2*h)∣a)
    (decomp : ∃k,h=d*(2*k+1)) : a%(2*d)=d := by
  obtain ⟨n,rfl⟩ := dv
  have nod : ¬2∣n := by
    rintro ⟨t,ht⟩
    apply off
    exact ⟨t,by rw [ht];ring⟩
  let v := n/2
  have nv : n=2*v+1 := by dsimp [v]; omega
  obtain ⟨k,rfl⟩ := decomp
  have form : d*(2*k+1)*n = d + (2*d)*(2*k*v+k+v) := by rw [nv]; ring
  rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
theorem source_mem {a c : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (o : Ordinary c) (dv : c∣2^a+1) : c∈U := by
  by_contra h
  have v := ordinary_total pr eq o
  rw [if_neg h] at v
  have pos : 0<(2^a+1).factorization c := o.1.factorization_pos_of_dvd (by positivity) dv
  omega

theorem odd_lift {a d : ℕ} (h : a%(2*d)=d) : 2^d+1∣2^a+1 := by
  let k := a/(2*d)
  have t : a=d*(2*k+1) := calc
    a = a%(2*d)+(2*d)*k := (Nat.mod_add_div _ _).symm
    _ = d*(2*k+1) := by rw [h]; ring
  rw [t,pow_mul]
  simpa only [one_pow] using
    (show Odd (2*k+1) from ⟨k,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

theorem no71 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : a%142≠71 := by
  intro h
  have root : 56409643∈U := source_mem pr eq (show Ordinary 56409643 from ⟨prime56409643,by decide,by decide,by decide⟩)
    ((by decide +kernel : 56409643∣2^71+1).trans (odd_lift h))
  have next : 14102411∈U := child pr eq (show Ordinary 14102411 from ⟨prime14102411,by decide,by decide,by decide⟩) root (by decide)
  have small : 131∈U := child pr eq (by decide : Ordinary 131) next (by decide)
  have bad : 11∈U := child pr eq (by decide : Ordinary 11) small (by decide)
  exact (pr 11 bad).2 (by decide)

theorem no971 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : a%1942≠971 := by
  intro h
  have root : 495211∈U := source_mem pr eq (show Ordinary 495211 from ⟨prime495211,by decide,by decide,by decide⟩)
    ((by decide +kernel : 495211∣2^971+1).trans (odd_lift h))
  have next : 123803∈U := child pr eq (show Ordinary 123803 from ⟨prime123803,by decide,by decide,by decide⟩) root (by decide)
  have bad : 19∈U := child pr eq (by decide : Ordinary 19) next (by decide)
  exact (pr 19 bad).2 (by decide)

set_option maxRecDepth 196608 in
set_option maxHeartbeats 5000000 in
theorem no281 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : a%562≠281 := by
  intro h
  have root : 5203536083∈U := source_mem pr eq (show Ordinary 5203536083 from ⟨prime5203536083,by decide,by decide,by decide⟩)
    ((by decide +kernel : 5203536083∣2^281+1).trans (odd_lift h))
  have next : 144542669∈U := child pr eq (show Ordinary 144542669 from ⟨prime144542669,by decide,by decide,by decide⟩) root (by decide)
  have bad : 5∈U := child pr eq (by decide : Ordinary 5) next (by decide)
  exact (pr 5 bad).2 (by decide)

end OMA.Prefix43

/- The first possible suppliers and terminal suppliers in the normalized 43 branch. -/
namespace OMA.Prefix43
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem out5 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 5∉U := by
  intro hp
  exact (pr 5 hp).2 (by decide)

private theorem out229 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 229∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out7 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 7∉U := by
  intro hp
  exact (pr 7 hp).2 (by decide)

private theorem out643 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 643∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out919 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 919∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out1609 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1609∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out19 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 19∉U := by
  intro hp
  exact (pr 19 hp).2 (by decide)

private theorem out1747 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1747∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out1931 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1931∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out2069 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2069∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out2621 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2621∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out59 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 59∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out2713 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2713∉U := by
  intro hp
  exact out59 pr eq (child pr eq (by decide : Ordinary 59) hp (by decide))

private theorem out2851 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2851∉U := by
  intro hp
  have h23 : 23∈U := child pr eq (by decide : Ordinary 23) hp (by decide)
  have h31 : 31∈U := child pr eq (by decide : Ordinary 31) hp (by decide)
  exact no_23_31 pr eq h23 h31

private theorem out2897 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2897∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out3449 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3449∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out3541 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3541∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out3863 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3863∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out29 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 29∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4001 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4001∉U := by
  intro hp
  exact out29 pr eq (child pr eq (by decide : Ordinary 29) hp (by decide))

private theorem out89 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 89∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4093 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4093∉U := by
  intro hp
  exact out89 pr eq (child pr eq (by decide : Ordinary 89) hp (by decide))

private theorem out4139 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4139∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4231 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4231∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 23) hp (by decide)

private theorem out4507 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4507∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out17 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 17∉U := by
  intro hp
  exact (pr 17 hp).2 (by decide)

private theorem out4691 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4691∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out13 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 13∉U := by
  intro hp
  exact (pr 13 hp).2 (by decide)

private theorem out4783 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4783∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out5059 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5059∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out113 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 113∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out5197 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5197∉U := by
  intro hp
  exact out113 pr eq (child pr eq (by decide : Ordinary 113) hp (by decide))

private theorem out5381 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5381∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out5519 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5519∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out41 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 41∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out5657 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5657∉U := by
  intro hp
  exact out41 pr eq (child pr eq (by decide : Ordinary 41) hp (by decide))

private theorem out5749 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5749∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out67 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 67∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out6163 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6163∉U := by
  intro hp
  exact out67 pr eq (child pr eq (by decide : Ordinary 67) hp (by decide))

private theorem out6301 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6301∉U := by
  intro hp
  have h137 : 137∈U := child pr eq (by decide : Ordinary 137) hp (by decide)
  have clash := parent_unique pr eq (by decide : Ordinary 23) hp h137 (by decide) (by decide)
  omega

private theorem out11 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (_eq : Balance a U) : 11∉U := by
  intro hp
  exact (pr 11 hp).2 (by decide)

private theorem out6577 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6577∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out6761 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6761∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out6899 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6899∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out6991 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6991∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out7129 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7129∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out7589 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7589∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out167 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 167∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out7681 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7681∉U := by
  intro hp
  exact out167 pr eq (child pr eq (by decide : Ordinary 167) hp (by decide))

private theorem out7727 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7727∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out179 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 179∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out8233 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8233∉U := by
  intro hp
  exact out179 pr eq (child pr eq (by decide : Ordinary 179) hp (by decide))

private theorem out8693 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8693∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out97 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 97∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out8923 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8923∉U := by
  intro hp
  exact out97 pr eq (child pr eq (by decide : Ordinary 97) hp (by decide))

private theorem out8969 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8969∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out9199 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9199∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out9337 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9337∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out9521 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9521∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 23) hp (by decide)

private theorem out9613 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9613∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out37 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 37∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out10211 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10211∉U := by
  intro hp
  exact out37 pr eq (child pr eq (by decide : Ordinary 37) hp (by decide))

private theorem out10303 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10303∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out10487 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10487∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out239 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 239∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out10993 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10993∉U := by
  intro hp
  exact out239 pr eq (child pr eq (by decide : Ordinary 239) hp (by decide))

private theorem out11131 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11131∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 11) hp (by decide)

private theorem out11959 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11959∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out263 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 263∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out12097 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12097∉U := by
  intro hp
  exact out263 pr eq (child pr eq (by decide : Ordinary 263) hp (by decide))

private theorem out12143 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12143∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out12281 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12281∉U := by
  intro hp
  exact out89 pr eq (child pr eq (by decide : Ordinary 89) hp (by decide))

private theorem out269 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 269∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out12373 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12373∉U := by
  intro hp
  exact out269 pr eq (child pr eq (by decide : Ordinary 269) hp (by decide))

private theorem out12511 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12511∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out13109 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13109∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out13339 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13339∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out293 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 293∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out13477 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13477∉U := by
  intro hp
  exact out293 pr eq (child pr eq (by decide : Ordinary 293) hp (by decide))

private theorem out13523 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13523∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out13799 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13799∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out14029 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14029∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out14489 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14489∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out83 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 83∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out15271 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 15271∉U := by
  intro hp
  exact out83 pr eq (child pr eq (by decide : Ordinary 83) hp (by decide))

private theorem out15731 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 15731∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out16007 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 16007∉U := by
  intro hp
  exact out29 pr eq (child pr eq (by decide : Ordinary 29) hp (by decide))

private theorem out433 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 433∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out619 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 619∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out929 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 929∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out1301 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1301∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out1549 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1549∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out2293 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2293∉U := by
  intro hp
  exact out37 pr eq (child pr eq (by decide : Ordinary 37) hp (by decide))

private theorem out2417 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2417∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out2789 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2789∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out3037 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3037∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 7) hp (by decide)

private theorem out3533 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3533∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out3719 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3719∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4091 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4091∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out4153 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4153∉U := by
  intro hp
  exact out67 pr eq (child pr eq (by decide : Ordinary 67) hp (by decide))

private theorem out4339 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4339∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4649 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4649∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out5393 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5393∉U := by
  intro hp
  exact out29 pr eq (child pr eq (by decide : Ordinary 29) hp (by decide))

private theorem out5641 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5641∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out6199 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6199∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 5) hp (by decide)

private theorem out6323 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6323∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out7253 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7253∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out7687 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7687∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 31) hp (by decide)

private theorem out8059 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8059∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out8369 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8369∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out8431 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8431∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out9547 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9547∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out79 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 79∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out157 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 157∉U := by
  intro hp
  exact out79 pr eq (child pr eq (by decide : Ordinary 79) hp (by decide))

private theorem out9733 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9733∉U := by
  intro hp
  exact out157 pr eq (child pr eq (by decide : Ordinary 157) hp (by decide))

private theorem out10477 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10477∉U := by
  intro hp
  exact no_square pr eq (by decide : Ordinary 13) hp (by decide)

private theorem out10601 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10601∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out10973 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10973∉U := by
  intro hp
  exact out59 pr eq (child pr eq (by decide : Ordinary 59) hp (by decide))

private theorem out11159 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11159∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out11593 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11593∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out11717 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11717∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out11779 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11779∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out12647 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12647∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out73 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 73∉U := by
  intro hp
  exact out37 pr eq (child pr eq (by decide : Ordinary 37) hp (by decide))

private theorem out13577 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13577∉U := by
  intro hp
  exact out73 pr eq (child pr eq (by decide : Ordinary 73) hp (by decide))

private theorem out13763 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13763∉U := by
  intro hp
  exact out37 pr eq (child pr eq (by decide : Ordinary 37) hp (by decide))

private theorem out14011 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14011∉U := by
  intro hp
  exact out113 pr eq (child pr eq (by decide : Ordinary 113) hp (by decide))

private theorem out14197 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14197∉U := by
  intro hp
  exact out229 pr eq (child pr eq (by decide : Ordinary 229) hp (by decide))

private theorem out14321 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14321∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out14879 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14879∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out15313 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 15313∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out15809 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 15809∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out16057 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 16057∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out1033 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1033∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out1409 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1409∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out1597 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1597∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out1879 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1879∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out1973 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 1973∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out2819 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 2819∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out3571 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3571∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

private theorem out3853 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3853∉U := by
  intro hp
  exact out41 pr eq (child pr eq (by decide : Ordinary 41) hp (by decide))

private theorem out3947 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 3947∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out4229 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4229∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out4793 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 4793∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out5639 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 5639∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out6203 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 6203∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out7237 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7237∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out7331 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 7331∉U := by
  intro hp
  exact out13 pr eq (child pr eq (by decide : Ordinary 13) hp (by decide))

private theorem out8929 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 8929∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out9587 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 9587∉U := by
  intro hp
  exact out17 pr eq (child pr eq (by decide : Ordinary 17) hp (by decide))

private theorem out10433 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10433∉U := by
  intro hp
  exact out37 pr eq (child pr eq (by decide : Ordinary 37) hp (by decide))

private theorem out10903 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 10903∉U := by
  intro hp
  exact out29 pr eq (child pr eq (by decide : Ordinary 29) hp (by decide))

private theorem out11279 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 11279∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out12689 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 12689∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out13159 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13159∉U := by
  intro hp
  exact out5 pr eq (child pr eq (by decide : Ordinary 5) hp (by decide))

private theorem out13441 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13441∉U := by
  intro hp
  exact out11 pr eq (child pr eq (by decide : Ordinary 11) hp (by decide))

private theorem out13723 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 13723∉U := by
  intro hp
  exact out73 pr eq (child pr eq (by decide : Ordinary 73) hp (by decide))

private theorem out14851 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 14851∉U := by
  intro hp
  exact out79 pr eq (child pr eq (by decide : Ordinary 79) hp (by decide))

private theorem out15791 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 15791∉U := by
  intro hp
  exact out7 pr eq (child pr eq (by decide : Ordinary 7) hp (by decide))

private theorem out16073 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U) : 16073∉U := by
  intro hp
  exact out19 pr eq (child pr eq (by decide : Ordinary 19) hp (by decide))

def list23 : List ℕ := [137,367,827,1103,1471,2161,2207,2437,4967,7451,8647,8831,11177,11821,11867,13063,14627,15823]


theorem below23 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (hq : q∈U) (edge : 23∣q+1) (lo : q<16384) : q∈list23 := by
  let candidates : List ℕ := [137,229,367,643,827,919,1103,1471,1609,1747,1931,2069,2161,2207,2437,2621,2713,2851,2897,3449,3541,3863,4001,4093,4139,4231,4507,4691,4783,4967,5059,5197,5381,5519,5657,5749,6163,6301,6577,6761,6899,6991,7129,7451,7589,7681,7727,8233,8647,8693,8831,8923,8969,9199,9337,9521,9613,10211,10303,10487,10993,11131,11177,11821,11867,11959,12097,12143,12281,12373,12511,13063,13109,13339,13477,13523,13799,14029,14489,14627,15271,15731,15823,16007]
  let hints : List ℕ := [1,2,3,2,7,2,1,2,3,2,1,2,5,2,3,2,1,2,7,2,3,2,5,2,19,2,3,2,1,2,13,2,3,2,11,2,1,2,3,2,1,2,5,2,3,2,7,2,1,2,3,2,5,2,17,2,3,2,31,2,7,2,3,2,1,2,37,2,3,2,1,2,5,2,3,2,1,2,11,2,3,2,5,2,1,2,3,2,7,2,1,2,3,2,1,2,1,2,3,2,11,2,5,2,3,2,1,2,13,2,3,2,5,2,1,2,3,2,1,2,31,2,3,2,1,2,1,2,3,2,7,2,5,2,3,2,53,2,19,2,3,2,5,2,7,2,3,2,41,2,1,2,3,2,1,2,17,2,3,2,13,2,5,2,3,2,11,2,1,2,3,2,5,2,1,2,3,2,1,2,1,2,3,2,1,2,7,2,3,2,17,2,5,2,3,2,1,2,29,2,3,2,5,2,1,2,3,2,1,2,11,2,3,2,7,2,1,2,3,2,1,2,5,2,3,2,1,2,7,2,3,2,5,2,1,2,3,2,13,2,1,2,3,2,31,2,1,2,3,2,1,2,5,2,3,2,7,2,17,2,3,2,5,2,13,2,3,2,1,2,7,2,3,2,1,2,11,2,3,2,47,2,5,2,3,2,1,2,37,2,3,2,5,2,1,2,3,2,7,2,1,2,3,2,1,2,31,2,3,2,1,2,5,2,3,2,13,2,71,2,3,2,5,2,1,2,3,2,19,2,1,2,3,2,1,2,1,2,3,2,7,2,5,2,3,2,73,2,53,2,3,2,5,2,7,2,3,2,1,2,17,2,3,2,11,2,19,2,3,2,67,2,5,2,3,2,1,2,1,2,3,2,5,2,1,2,3,2,1,2,1,2,3,2,13,2,7,2,3,2,1,2,5,2,3,2,1,2,11,2,3,2,5,2,1,2,3,2,1,2,13,2,3,2,7,2,97,2,3,2,11,2,5,2,3,2,37,2,7,2,3,2,5,2,1,2,3,2,1,2,79,2,3,2,53,2,1,2,3,2,71,2,5,2,3,2,7,2,47,2,3,2,5,2,11,2,3,2,1,2,7,2,3,2,1,2,1,2,3,2,59,2,5,2,3,2,11,2,13,2,3,2,5,2,67,2,3,2,7,2,37,2,3,2,1,2,1,2,3,2,1,2,5,2,3,2,1,2,1,2,3,2,5,2,1,2,3,2,1,2,11,2,3,2,1,2,29,2,3,2,7,2,5,2,3,2,19,2,41,2,3,2,5,2,7,2,3,2,1,2,1,2,3,2,43,2,13,2,3,2,1,2,5,2,3,2,1,2,1,2,3,2,5,2,19,2,3,2,17,2,1,2,3,2,29,2,7,2,3,2,1,2,5,2,3,2,31,2,61,2,3,2,5,2,113,2,3,2,11,2,1,2,3,2,7,2,1,2,3,2,41,2,5,2,3,2,83,2,7,2,3,2,5,2,13,2,3,2,37,2,43,2,3,2,1,2,17,2,3,2,19,2,5,2,3,2,7,2,31,2,3,2,5,2,1,2,3,2,1,2,7,2,3,2,11,2,1,2,3,2,17,2,5,2,3,2,13,2,19,2,3,2,5]
  have facts : (List.range 713).all (fun k => decide (row 23 k (hints[k]?.getD 1) candidates))=true := by decide +kernel
  have pick := window (pr q hq).1 edge (by decide) (by omega : q+1<23*713) candidates hints facts
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at pick
  rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · exact ((out229 pr eq) hq).elim
  · decide
  · exact ((out643 pr eq) hq).elim
  · decide
  · exact ((out919 pr eq) hq).elim
  · decide
  · decide
  · exact ((out1609 pr eq) hq).elim
  · exact ((out1747 pr eq) hq).elim
  · exact ((out1931 pr eq) hq).elim
  · exact ((out2069 pr eq) hq).elim
  · decide
  · decide
  · decide
  · exact ((out2621 pr eq) hq).elim
  · exact ((out2713 pr eq) hq).elim
  · exact ((out2851 pr eq) hq).elim
  · exact ((out2897 pr eq) hq).elim
  · exact ((out3449 pr eq) hq).elim
  · exact ((out3541 pr eq) hq).elim
  · exact ((out3863 pr eq) hq).elim
  · exact ((out4001 pr eq) hq).elim
  · exact ((out4093 pr eq) hq).elim
  · exact ((out4139 pr eq) hq).elim
  · exact ((out4231 pr eq) hq).elim
  · exact ((out4507 pr eq) hq).elim
  · exact ((out4691 pr eq) hq).elim
  · exact ((out4783 pr eq) hq).elim
  · decide
  · exact ((out5059 pr eq) hq).elim
  · exact ((out5197 pr eq) hq).elim
  · exact ((out5381 pr eq) hq).elim
  · exact ((out5519 pr eq) hq).elim
  · exact ((out5657 pr eq) hq).elim
  · exact ((out5749 pr eq) hq).elim
  · exact ((out6163 pr eq) hq).elim
  · exact ((out6301 pr eq) hq).elim
  · exact ((out6577 pr eq) hq).elim
  · exact ((out6761 pr eq) hq).elim
  · exact ((out6899 pr eq) hq).elim
  · exact ((out6991 pr eq) hq).elim
  · exact ((out7129 pr eq) hq).elim
  · decide
  · exact ((out7589 pr eq) hq).elim
  · exact ((out7681 pr eq) hq).elim
  · exact ((out7727 pr eq) hq).elim
  · exact ((out8233 pr eq) hq).elim
  · decide
  · exact ((out8693 pr eq) hq).elim
  · decide
  · exact ((out8923 pr eq) hq).elim
  · exact ((out8969 pr eq) hq).elim
  · exact ((out9199 pr eq) hq).elim
  · exact ((out9337 pr eq) hq).elim
  · exact ((out9521 pr eq) hq).elim
  · exact ((out9613 pr eq) hq).elim
  · exact ((out10211 pr eq) hq).elim
  · exact ((out10303 pr eq) hq).elim
  · exact ((out10487 pr eq) hq).elim
  · exact ((out10993 pr eq) hq).elim
  · exact ((out11131 pr eq) hq).elim
  · decide
  · decide
  · decide
  · exact ((out11959 pr eq) hq).elim
  · exact ((out12097 pr eq) hq).elim
  · exact ((out12143 pr eq) hq).elim
  · exact ((out12281 pr eq) hq).elim
  · exact ((out12373 pr eq) hq).elim
  · exact ((out12511 pr eq) hq).elim
  · decide
  · exact ((out13109 pr eq) hq).elim
  · exact ((out13339 pr eq) hq).elim
  · exact ((out13477 pr eq) hq).elim
  · exact ((out13523 pr eq) hq).elim
  · exact ((out13799 pr eq) hq).elim
  · exact ((out14029 pr eq) hq).elim
  · exact ((out14489 pr eq) hq).elim
  · decide
  · exact ((out15271 pr eq) hq).elim
  · exact ((out15731 pr eq) hq).elim
  · decide
  · exact ((out16007 pr eq) hq).elim

def list31 : List ℕ := [61,557,743,991,1487,3347,3967,4463,5021,5827,6571,7873,8741,8803,9857,10663,11903,13267]


theorem below31 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (hq : q∈U) (edge : 31∣q+1) (lo : q<16384) : q∈list31 := by
  let candidates : List ℕ := [61,433,557,619,743,929,991,1301,1487,1549,2293,2417,2789,2851,3037,3347,3533,3719,3967,4091,4153,4339,4463,4649,5021,5393,5641,5827,6199,6323,6571,7129,7253,7687,7873,8059,8369,8431,8741,8803,9547,9733,9857,10477,10601,10663,10973,11159,11593,11717,11779,11903,12647,13267,13577,13763,14011,14197,14321,14879,15313,15809,16057]
  let hints : List ℕ := [1,2,1,2,3,2,5,2,13,2,3,2,7,2,1,2,3,2,1,2,1,2,3,2,1,2,5,2,3,2,1,2,1,2,3,2,5,2,11,2,3,2,1,2,29,2,3,2,1,2,1,2,3,2,7,2,5,2,3,2,11,2,17,2,3,2,5,2,7,2,3,2,23,2,1,2,3,2,1,2,37,2,3,2,19,2,5,2,3,2,1,2,1,2,3,2,5,2,1,2,3,2,29,2,11,2,3,2,1,2,7,2,3,2,1,2,5,2,3,2,1,2,19,2,3,2,5,2,1,2,3,2,1,2,1,2,3,2,7,2,1,2,3,2,1,2,5,2,3,2,1,2,7,2,3,2,5,2,59,2,3,2,1,2,13,2,3,2,41,2,11,2,3,2,1,2,5,2,3,2,7,2,1,2,3,2,5,2,1,2,3,2,11,2,7,2,3,2,17,2,1,2,3,2,1,2,5,2,3,2,23,2,1,2,3,2,5,2,29,2,3,2,7,2,53,2,3,2,37,2,1,2,3,2,1,2,5,2,3,2,43,2,13,2,3,2,5,2,1,2,3,2,73,2,1,2,3,2,11,2,1,2,3,2,7,2,5,2,3,2,1,2,1,2,3,2,5,2,7,2,3,2,1,2,1,2,3,2,79,2,89,2,3,2,13,2,5,2,3,2,17,2,11,2,3,2,5,2,1,2,3,2,19,2,1,2,3,2,1,2,7,2,3,2,11,2,5,2,3,2,53,2,41,2,3,2,5,2,1,2,3,2,1,2,1,2,3,2,7,2,19,2,3,2,1,2,5,2,3,2,1,2,7,2,3,2,5,2,11,2,3,2,13,2,1,2,3,2,1,2,1,2,3,2,1,2,5,2,3,2,7,2,29,2,3,2,5,2,13,2,3,2,17,2,7,2,3,2,1,2,71,2,3,2,41,2,5,2,3,2,47,2,103,2,3,2,5,2,1,2,3,2,7,2,11,2,3,2,1,2,23,2,3,2,1,2,5,2,3,2,13,2,1,2,3,2,5,2,1,2,3,2,1,2,19,2,3,2,89,2,17,2,3,2,7,2,5,2,3,2,1,2,67,2,3,2,5,2,7,2,3,2,101,2,1,2,3,2,43,2,11,2,3,2,17,2,5,2,3,2,1,2,59,2,3,2,5,2,1,2,3,2,11,2,37,2,3,2,13]
  have facts : (List.range 529).all (fun k => decide (row 31 k (hints[k]?.getD 1) candidates))=true := by decide +kernel
  have pick := window (pr q hq).1 edge (by decide) (by omega : q+1<31*529) candidates hints facts
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at pick
  rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · exact ((out433 pr eq) hq).elim
  · decide
  · exact ((out619 pr eq) hq).elim
  · decide
  · exact ((out929 pr eq) hq).elim
  · decide
  · exact ((out1301 pr eq) hq).elim
  · decide
  · exact ((out1549 pr eq) hq).elim
  · exact ((out2293 pr eq) hq).elim
  · exact ((out2417 pr eq) hq).elim
  · exact ((out2789 pr eq) hq).elim
  · exact ((out2851 pr eq) hq).elim
  · exact ((out3037 pr eq) hq).elim
  · decide
  · exact ((out3533 pr eq) hq).elim
  · exact ((out3719 pr eq) hq).elim
  · decide
  · exact ((out4091 pr eq) hq).elim
  · exact ((out4153 pr eq) hq).elim
  · exact ((out4339 pr eq) hq).elim
  · decide
  · exact ((out4649 pr eq) hq).elim
  · decide
  · exact ((out5393 pr eq) hq).elim
  · exact ((out5641 pr eq) hq).elim
  · decide
  · exact ((out6199 pr eq) hq).elim
  · exact ((out6323 pr eq) hq).elim
  · decide
  · exact ((out7129 pr eq) hq).elim
  · exact ((out7253 pr eq) hq).elim
  · exact ((out7687 pr eq) hq).elim
  · decide
  · exact ((out8059 pr eq) hq).elim
  · exact ((out8369 pr eq) hq).elim
  · exact ((out8431 pr eq) hq).elim
  · decide
  · decide
  · exact ((out9547 pr eq) hq).elim
  · exact ((out9733 pr eq) hq).elim
  · decide
  · exact ((out10477 pr eq) hq).elim
  · exact ((out10601 pr eq) hq).elim
  · decide
  · exact ((out10973 pr eq) hq).elim
  · exact ((out11159 pr eq) hq).elim
  · exact ((out11593 pr eq) hq).elim
  · exact ((out11717 pr eq) hq).elim
  · exact ((out11779 pr eq) hq).elim
  · decide
  · exact ((out12647 pr eq) hq).elim
  · decide
  · exact ((out13577 pr eq) hq).elim
  · exact ((out13763 pr eq) hq).elim
  · exact ((out14011 pr eq) hq).elim
  · exact ((out14197 pr eq) hq).elim
  · exact ((out14321 pr eq) hq).elim
  · exact ((out14879 pr eq) hq).elim
  · exact ((out15313 pr eq) hq).elim
  · exact ((out15809 pr eq) hq).elim
  · exact ((out16057 pr eq) hq).elim

def list47 : List ℕ := [281,563,751,2161,5827,6673,8647,8741,10151,11467,15227]


theorem below47 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (hq : q∈U) (edge : 47∣q+1) (lo : q<16384) : q∈list47 := by
  let candidates : List ℕ := [281,563,751,1033,1409,1597,1879,1973,2161,2819,3571,3853,3947,4229,4793,5639,5827,6203,6673,7237,7331,8647,8741,8929,9587,10151,10433,10903,11279,11467,12689,13159,13441,13723,14851,15227,15791,16073]
  let hints : List ℕ := [1,2,3,2,11,2,1,2,3,2,7,2,1,2,3,2,1,2,5,2,3,2,1,2,7,2,3,2,5,2,1,2,3,2,1,2,19,2,3,2,1,2,1,2,3,2,1,2,5,2,3,2,7,2,43,2,3,2,5,2,1,2,3,2,31,2,7,2,3,2,11,2,17,2,3,2,1,2,5,2,3,2,1,2,1,2,3,2,5,2,1,2,3,2,7,2,13,2,3,2,37,2,1,2,3,2,17,2,5,2,3,2,19,2,11,2,3,2,5,2,1,2,3,2,1,2,31,2,3,2,41,2,1,2,3,2,7,2,5,2,3,2,1,2,67,2,3,2,5,2,7,2,3,2,1,2,1,2,3,2,73,2,23,2,3,2,29,2,5,2,3,2,59,2,13,2,3,2,5,2,11,2,3,2,1,2,1,2,3,2,1,2,7,2,3,2,61,2,5,2,3,2,11,2,1,2,3,2,5,2,71,2,3,2,89,2,1,2,3,2,7,2,1,2,3,2,13,2,5,2,3,2,1,2,7,2,3,2,5,2,1,2,3,2,1,2,11,2,3,2,31,2,13,2,3,2,53,2,5,2,3,2,7,2,19,2,3,2,5,2,1,2,3,2,79,2,7,2,3,2,1,2,29,2,3,2,1,2,5,2,3,2,1,2,41,2,3,2,5,2,23,2,3,2,7,2,73,2,3,2,17,2,11,2,3,2,1,2,5,2,3,2,37,2,1,2,3,2,5,2,13,2,3,2,11,2,1,2,3,2,19,2,1,2,3,2,7,2,5]
  have facts : (List.range 349).all (fun k => decide (row 47 k (hints[k]?.getD 1) candidates))=true := by decide +kernel
  have pick := window (pr q hq).1 edge (by decide) (by omega : q+1<47*349) candidates hints facts
  simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at pick
  rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · decide
  · decide
  · exact ((out1033 pr eq) hq).elim
  · exact ((out1409 pr eq) hq).elim
  · exact ((out1597 pr eq) hq).elim
  · exact ((out1879 pr eq) hq).elim
  · exact ((out1973 pr eq) hq).elim
  · decide
  · exact ((out2819 pr eq) hq).elim
  · exact ((out3571 pr eq) hq).elim
  · exact ((out3853 pr eq) hq).elim
  · exact ((out3947 pr eq) hq).elim
  · exact ((out4229 pr eq) hq).elim
  · exact ((out4793 pr eq) hq).elim
  · exact ((out5639 pr eq) hq).elim
  · decide
  · exact ((out6203 pr eq) hq).elim
  · decide
  · exact ((out7237 pr eq) hq).elim
  · exact ((out7331 pr eq) hq).elim
  · decide
  · decide
  · exact ((out8929 pr eq) hq).elim
  · exact ((out9587 pr eq) hq).elim
  · decide
  · exact ((out10433 pr eq) hq).elim
  · exact ((out10903 pr eq) hq).elim
  · exact ((out11279 pr eq) hq).elim
  · decide
  · exact ((out12689 pr eq) hq).elim
  · exact ((out13159 pr eq) hq).elim
  · exact ((out13441 pr eq) hq).elim
  · exact ((out13723 pr eq) hq).elim
  · exact ((out14851 pr eq) hq).elim
  · decide
  · exact ((out15791 pr eq) hq).elim
  · exact ((out16073 pr eq) hq).elim

end OMA.Prefix43

/- Terminal suppliers below 16384. -/
namespace OMA.Prefix43
open Finset
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
def Needed : Finset ℕ := ({2,4,9,11,16,17,25,32,35,59,239,331}:Finset ℕ)

private theorem order61 : orderOf (2:ZMod 61)=60 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source61 {a : ℕ} (dv : 61∣2^a+1) : 30∣a ∧ ¬60∣a := by
  have h := source_order (by decide : (2:ZMod 61)≠0) dv
  rw [order61] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*30=60 by decide] using h.1),h.2⟩
private theorem order137 : orderOf (2:ZMod 137)=68 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source137 {a : ℕ} (dv : 137∣2^a+1) : 34∣a ∧ ¬68∣a := by
  have h := source_order (by decide : (2:ZMod 137)≠0) dv
  rw [order137] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*34=68 by decide] using h.1),h.2⟩
private theorem order281 : orderOf (2:ZMod 281)=70 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source281 {a : ℕ} (dv : 281∣2^a+1) : 35∣a ∧ ¬70∣a := by
  have h := source_order (by decide : (2:ZMod 281)≠0) dv
  rw [order281] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*35=70 by decide] using h.1),h.2⟩
private theorem order367 : orderOf (2:ZMod 367)=183 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source367 {a : ℕ} (dv : 367∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 367)≠0) dv
  rw [order367] at h
  exact h.2 ((by decide : Nat.Coprime 183 2).dvd_of_dvd_mul_left h.1)
private theorem order557 : orderOf (2:ZMod 557)=556 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source557 {a : ℕ} (dv : 557∣2^a+1) : 278∣a ∧ ¬556∣a := by
  have h := source_order (by decide : (2:ZMod 557)≠0) dv
  rw [order557] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*278=556 by decide] using h.1),h.2⟩
private theorem order563 : orderOf (2:ZMod 563)=562 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source563 {a : ℕ} (dv : 563∣2^a+1) : 281∣a ∧ ¬562∣a := by
  have h := source_order (by decide : (2:ZMod 563)≠0) dv
  rw [order563] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*281=562 by decide] using h.1),h.2⟩
private theorem order743 : orderOf (2:ZMod 743)=371 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source743 {a : ℕ} (dv : 743∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 743)≠0) dv
  rw [order743] at h
  exact h.2 ((by decide : Nat.Coprime 371 2).dvd_of_dvd_mul_left h.1)
private theorem order751 : orderOf (2:ZMod 751)=375 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source751 {a : ℕ} (dv : 751∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 751)≠0) dv
  rw [order751] at h
  exact h.2 ((by decide : Nat.Coprime 375 2).dvd_of_dvd_mul_left h.1)
private theorem order827 : orderOf (2:ZMod 827)=826 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source827 {a : ℕ} (dv : 827∣2^a+1) : 413∣a ∧ ¬826∣a := by
  have h := source_order (by decide : (2:ZMod 827)≠0) dv
  rw [order827] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*413=826 by decide] using h.1),h.2⟩
private theorem order991 : orderOf (2:ZMod 991)=495 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source991 {a : ℕ} (dv : 991∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 991)≠0) dv
  rw [order991] at h
  exact h.2 ((by decide : Nat.Coprime 495 2).dvd_of_dvd_mul_left h.1)
private theorem order1103 : orderOf (2:ZMod 1103)=29 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source1103 {a : ℕ} (dv : 1103∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 1103)≠0) dv
  rw [order1103] at h
  exact h.2 ((by decide : Nat.Coprime 29 2).dvd_of_dvd_mul_left h.1)
private theorem order1471 : orderOf (2:ZMod 1471)=245 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source1471 {a : ℕ} (dv : 1471∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 1471)≠0) dv
  rw [order1471] at h
  exact h.2 ((by decide : Nat.Coprime 245 2).dvd_of_dvd_mul_left h.1)
private theorem order1487 : orderOf (2:ZMod 1487)=743 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source1487 {a : ℕ} (dv : 1487∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 1487)≠0) dv
  rw [order1487] at h
  exact h.2 ((by decide : Nat.Coprime 743 2).dvd_of_dvd_mul_left h.1)
private theorem order2161 : orderOf (2:ZMod 2161)=1080 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source2161 {a : ℕ} (dv : 2161∣2^a+1) : 540∣a ∧ ¬1080∣a := by
  have h := source_order (by decide : (2:ZMod 2161)≠0) dv
  rw [order2161] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*540=1080 by decide] using h.1),h.2⟩
private theorem order2207 : orderOf (2:ZMod 2207)=1103 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source2207 {a : ℕ} (dv : 2207∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 2207)≠0) dv
  rw [order2207] at h
  exact h.2 ((by decide : Nat.Coprime 1103 2).dvd_of_dvd_mul_left h.1)
private theorem order2437 : orderOf (2:ZMod 2437)=2436 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source2437 {a : ℕ} (dv : 2437∣2^a+1) : 1218∣a ∧ ¬2436∣a := by
  have h := source_order (by decide : (2:ZMod 2437)≠0) dv
  rw [order2437] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*1218=2436 by decide] using h.1),h.2⟩
private theorem order3347 : orderOf (2:ZMod 3347)=3346 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source3347 {a : ℕ} (dv : 3347∣2^a+1) : 1673∣a ∧ ¬3346∣a := by
  have h := source_order (by decide : (2:ZMod 3347)≠0) dv
  rw [order3347] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*1673=3346 by decide] using h.1),h.2⟩
private theorem order3967 : orderOf (2:ZMod 3967)=1983 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source3967 {a : ℕ} (dv : 3967∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 3967)≠0) dv
  rw [order3967] at h
  exact h.2 ((by decide : Nat.Coprime 1983 2).dvd_of_dvd_mul_left h.1)
private theorem order4463 : orderOf (2:ZMod 4463)=2231 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source4463 {a : ℕ} (dv : 4463∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 4463)≠0) dv
  rw [order4463] at h
  exact h.2 ((by decide : Nat.Coprime 2231 2).dvd_of_dvd_mul_left h.1)
private theorem order4967 : orderOf (2:ZMod 4967)=2483 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source4967 {a : ℕ} (dv : 4967∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 4967)≠0) dv
  rw [order4967] at h
  exact h.2 ((by decide : Nat.Coprime 2483 2).dvd_of_dvd_mul_left h.1)
private theorem order5021 : orderOf (2:ZMod 5021)=1004 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source5021 {a : ℕ} (dv : 5021∣2^a+1) : 502∣a ∧ ¬1004∣a := by
  have h := source_order (by decide : (2:ZMod 5021)≠0) dv
  rw [order5021] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*502=1004 by decide] using h.1),h.2⟩
private theorem order5827 : orderOf (2:ZMod 5827)=5826 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source5827 {a : ℕ} (dv : 5827∣2^a+1) : 2913∣a ∧ ¬5826∣a := by
  have h := source_order (by decide : (2:ZMod 5827)≠0) dv
  rw [order5827] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*2913=5826 by decide] using h.1),h.2⟩
private theorem order6571 : orderOf (2:ZMod 6571)=1314 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source6571 {a : ℕ} (dv : 6571∣2^a+1) : 657∣a ∧ ¬1314∣a := by
  have h := source_order (by decide : (2:ZMod 6571)≠0) dv
  rw [order6571] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*657=1314 by decide] using h.1),h.2⟩
private theorem order6673 : orderOf (2:ZMod 6673)=1112 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source6673 {a : ℕ} (dv : 6673∣2^a+1) : 556∣a ∧ ¬1112∣a := by
  have h := source_order (by decide : (2:ZMod 6673)≠0) dv
  rw [order6673] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*556=1112 by decide] using h.1),h.2⟩
private theorem order7451 : orderOf (2:ZMod 7451)=7450 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source7451 {a : ℕ} (dv : 7451∣2^a+1) : 3725∣a ∧ ¬7450∣a := by
  have h := source_order (by decide : (2:ZMod 7451)≠0) dv
  rw [order7451] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*3725=7450 by decide] using h.1),h.2⟩
private theorem order7873 : orderOf (2:ZMod 7873)=1312 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source7873 {a : ℕ} (dv : 7873∣2^a+1) : 656∣a ∧ ¬1312∣a := by
  have h := source_order (by decide : (2:ZMod 7873)≠0) dv
  rw [order7873] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*656=1312 by decide] using h.1),h.2⟩
private theorem order8647 : orderOf (2:ZMod 8647)=4323 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source8647 {a : ℕ} (dv : 8647∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 8647)≠0) dv
  rw [order8647] at h
  exact h.2 ((by decide : Nat.Coprime 4323 2).dvd_of_dvd_mul_left h.1)
private theorem order8741 : orderOf (2:ZMod 8741)=8740 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source8741 {a : ℕ} (dv : 8741∣2^a+1) : 4370∣a ∧ ¬8740∣a := by
  have h := source_order (by decide : (2:ZMod 8741)≠0) dv
  rw [order8741] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*4370=8740 by decide] using h.1),h.2⟩
private theorem order8803 : orderOf (2:ZMod 8803)=8802 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source8803 {a : ℕ} (dv : 8803∣2^a+1) : 4401∣a ∧ ¬8802∣a := by
  have h := source_order (by decide : (2:ZMod 8803)≠0) dv
  rw [order8803] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*4401=8802 by decide] using h.1),h.2⟩
private theorem order8831 : orderOf (2:ZMod 8831)=883 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source8831 {a : ℕ} (dv : 8831∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 8831)≠0) dv
  rw [order8831] at h
  exact h.2 ((by decide : Nat.Coprime 883 2).dvd_of_dvd_mul_left h.1)
private theorem order9857 : orderOf (2:ZMod 9857)=4928 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source9857 {a : ℕ} (dv : 9857∣2^a+1) : 2464∣a ∧ ¬4928∣a := by
  have h := source_order (by decide : (2:ZMod 9857)≠0) dv
  rw [order9857] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*2464=4928 by decide] using h.1),h.2⟩
private theorem order10151 : orderOf (2:ZMod 10151)=5075 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source10151 {a : ℕ} (dv : 10151∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 10151)≠0) dv
  rw [order10151] at h
  exact h.2 ((by decide : Nat.Coprime 5075 2).dvd_of_dvd_mul_left h.1)
private theorem order10663 : orderOf (2:ZMod 10663)=1777 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source10663 {a : ℕ} (dv : 10663∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 10663)≠0) dv
  rw [order10663] at h
  exact h.2 ((by decide : Nat.Coprime 1777 2).dvd_of_dvd_mul_left h.1)
private theorem order11177 : orderOf (2:ZMod 11177)=1397 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source11177 {a : ℕ} (dv : 11177∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 11177)≠0) dv
  rw [order11177] at h
  exact h.2 ((by decide : Nat.Coprime 1397 2).dvd_of_dvd_mul_left h.1)
private theorem order11467 : orderOf (2:ZMod 11467)=1638 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source11467 {a : ℕ} (dv : 11467∣2^a+1) : 819∣a ∧ ¬1638∣a := by
  have h := source_order (by decide : (2:ZMod 11467)≠0) dv
  rw [order11467] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*819=1638 by decide] using h.1),h.2⟩
private theorem order11821 : orderOf (2:ZMod 11821)=11820 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source11821 {a : ℕ} (dv : 11821∣2^a+1) : 5910∣a ∧ ¬11820∣a := by
  have h := source_order (by decide : (2:ZMod 11821)≠0) dv
  rw [order11821] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*5910=11820 by decide] using h.1),h.2⟩
private theorem order11867 : orderOf (2:ZMod 11867)=11866 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source11867 {a : ℕ} (dv : 11867∣2^a+1) : 5933∣a ∧ ¬11866∣a := by
  have h := source_order (by decide : (2:ZMod 11867)≠0) dv
  rw [order11867] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*5933=11866 by decide] using h.1),h.2⟩
private theorem order11903 : orderOf (2:ZMod 11903)=5951 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source11903 {a : ℕ} (dv : 11903∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 11903)≠0) dv
  rw [order11903] at h
  exact h.2 ((by decide : Nat.Coprime 5951 2).dvd_of_dvd_mul_left h.1)
private theorem order13063 : orderOf (2:ZMod 13063)=2177 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source13063 {a : ℕ} (dv : 13063∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 13063)≠0) dv
  rw [order13063] at h
  exact h.2 ((by decide : Nat.Coprime 2177 2).dvd_of_dvd_mul_left h.1)
private theorem order13267 : orderOf (2:ZMod 13267)=4422 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source13267 {a : ℕ} (dv : 13267∣2^a+1) : 2211∣a ∧ ¬4422∣a := by
  have h := source_order (by decide : (2:ZMod 13267)≠0) dv
  rw [order13267] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*2211=4422 by decide] using h.1),h.2⟩
private theorem order14627 : orderOf (2:ZMod 14627)=14626 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source14627 {a : ℕ} (dv : 14627∣2^a+1) : 7313∣a ∧ ¬14626∣a := by
  have h := source_order (by decide : (2:ZMod 14627)≠0) dv
  rw [order14627] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*7313=14626 by decide] using h.1),h.2⟩
private theorem order15227 : orderOf (2:ZMod 15227)=15226 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source15227 {a : ℕ} (dv : 15227∣2^a+1) : 7613∣a ∧ ¬15226∣a := by
  have h := source_order (by decide : (2:ZMod 15227)≠0) dv
  rw [order15227] at h
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by simpa only [show 2*7613=15226 by decide] using h.1),h.2⟩
private theorem order15823 : orderOf (2:ZMod 15823)=7911 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
private theorem source15823 {a : ℕ} (dv : 15823∣2^a+1) : False := by
  have h := source_order (by decide : (2:ZMod 15823)≠0) dv
  rw [order15823] at h
  exact h.2 ((by decide : Nat.Coprime 7911 2).dvd_of_dvd_mul_left h.1)

/-- The only possible terminal suppliers of 23 below 16384. -/
theorem terminal23 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (hq : q∈U) (edge : 23∣q+1) (small : q<16384)
    (seed : q∣2^a+1) : q∈([14627]:List ℕ) := by
  have h := below23 pr eq hq edge small
  simp only [list23,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have data := source137 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨8,by decide⟩)).elim
  · exact (source367 seed).elim
  · have data := source827 seed
    exact (ban 59 (by decide) (phase_mod (by decide) data.1 data.2 ⟨3,by decide⟩)).elim
  · exact (source1103 seed).elim
  · exact (source1471 seed).elim
  · have data := source2161 seed
    exact (ban 4 (by decide) (phase_mod (by decide) data.1 data.2 ⟨67,by decide⟩)).elim
  · exact (source2207 seed).elim
  · have data := source2437 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨304,by decide⟩)).elim
  · exact (source4967 seed).elim
  · have data := source7451 seed
    exact (ban 25 (by decide) (phase_mod (by decide) data.1 data.2 ⟨74,by decide⟩)).elim
  · exact (source8647 seed).elim
  · exact (source8831 seed).elim
  · exact (source11177 seed).elim
  · have data := source11821 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨1477,by decide⟩)).elim
  · have data := source11867 seed
    exact (ban 17 (by decide) (phase_mod (by decide) data.1 data.2 ⟨174,by decide⟩)).elim
  · exact (source13063 seed).elim
  · decide
  · exact (source15823 seed).elim

/-- The only possible terminal suppliers of 31 below 16384. -/
theorem terminal31 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (hq : q∈U) (edge : 31∣q+1) (small : q<16384)
    (seed : q∣2^a+1) : q∈([5827]:List ℕ) := by
  have h := below31 pr eq hq edge small
  simp only [list31,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have data := source61 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨7,by decide⟩)).elim
  · have data := source557 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨69,by decide⟩)).elim
  · exact (source743 seed).elim
  · exact (source991 seed).elim
  · exact (source1487 seed).elim
  · have data := source3347 seed
    exact (ban 239 (by decide) (phase_mod (by decide) data.1 data.2 ⟨3,by decide⟩)).elim
  · exact (source3967 seed).elim
  · exact (source4463 seed).elim
  · have data := source5021 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨125,by decide⟩)).elim
  · decide
  · have data := source6571 seed
    exact (ban 9 (by decide) (phase_mod (by decide) data.1 data.2 ⟨36,by decide⟩)).elim
  · have data := source7873 seed
    exact (ban 16 (by decide) (phase_mod (by decide) data.1 data.2 ⟨20,by decide⟩)).elim
  · have data := source8741 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨1092,by decide⟩)).elim
  · have data := source8803 seed
    exact (ban 9 (by decide) (phase_mod (by decide) data.1 data.2 ⟨244,by decide⟩)).elim
  · have data := source9857 seed
    exact (ban 32 (by decide) (phase_mod (by decide) data.1 data.2 ⟨38,by decide⟩)).elim
  · exact (source10663 seed).elim
  · exact (source11903 seed).elim
  · have data := source13267 seed
    exact (ban 11 (by decide) (phase_mod (by decide) data.1 data.2 ⟨100,by decide⟩)).elim

/-- The only possible terminal suppliers of 47 below 16384. -/
theorem terminal47 {a q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (hq : q∈U) (edge : 47∣q+1) (small : q<16384)
    (seed : q∣2^a+1) : q∈([563,5827]:List ℕ) := by
  have h := below47 pr eq hq edge small
  simp only [list47,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have data := source281 seed
    exact (ban 35 (by decide) (phase_mod (by decide) data.1 data.2 ⟨0,by decide⟩)).elim
  · decide
  · exact (source751 seed).elim
  · have data := source2161 seed
    exact (ban 4 (by decide) (phase_mod (by decide) data.1 data.2 ⟨67,by decide⟩)).elim
  · decide
  · have data := source6673 seed
    exact (ban 4 (by decide) (phase_mod (by decide) data.1 data.2 ⟨69,by decide⟩)).elim
  · exact (source8647 seed).elim
  · have data := source8741 seed
    exact (ban 2 (by decide) (phase_mod (by decide) data.1 data.2 ⟨1092,by decide⟩)).elim
  · exact (source10151 seed).elim
  · have data := source11467 seed
    exact (ban 9 (by decide) (phase_mod (by decide) data.1 data.2 ⟨45,by decide⟩)).elim
  · have data := source15227 seed
    exact (ban 331 (by decide) (phase_mod (by decide) data.1 data.2 ⟨11,by decide⟩)).elim

end OMA.Prefix43

/- Generated dyadic obstructions for terminal suppliers in the 43 branch. -/
namespace OMA.Prefix43
open Finset

private theorem no14627 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (dv : 14627∣2^a+1) : False := by
  have o : orderOf (2:ZMod 14627)=14626 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t := source_order (by decide : (2:ZMod 14627)≠0) dv
  rw [o] at t
  have half : 7313∣a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) t.1
  exact no71 pr eq (phase_mod (d:=71) (by decide) half t.2 ⟨51,by decide⟩)

private theorem no5827 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (dv : 5827∣2^a+1) : False := by
  have o : orderOf (2:ZMod 5827)=5826 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t := source_order (by decide : (2:ZMod 5827)≠0) dv
  rw [o] at t
  have half : 2913∣a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) t.1
  exact no971 pr eq (phase_mod (d:=971) (by decide) half t.2 ⟨1,by decide⟩)

/-- Among suppliers below 2^14 of 23, 31 or 47, only 563 can belong to
the dyadic source. It must then supply 47. -/
theorem terminal_below {a p q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (base : p∈([23,31,47]:List ℕ))
    (hq : q∈U) (edge : p∣q+1) (small : q<16384) (seed : q∣2^a+1) :
    p=47 ∧ q=563 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at base
  rcases base with rfl|rfl|rfl
  · have h := terminal23 pr eq ban hq edge small seed
    simp only [List.mem_singleton] at h
    exact (no14627 pr eq (h ▸ seed)).elim
  · have h := terminal31 pr eq ban hq edge small seed
    simp only [List.mem_singleton] at h
    exact (no5827 pr eq (h ▸ seed)).elim
  · have h := terminal47 pr eq ban hq edge small seed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    obtain h|h := h
    · exact ⟨rfl,h⟩
    · exact (no5827 pr eq (h ▸ seed)).elim

private theorem no563 {a : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (dv : 563∣2^a+1) : False := by
  have o : orderOf (2:ZMod 563)=562 := checked_order (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t := source_order (by decide : (2:ZMod 563)≠0) dv
  rw [o] at t
  have half : 281∣a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) t.1
  exact no281 pr eq (phase_mod (d:=281) (by decide) half t.2 ⟨0,by decide⟩)

/-- The entire first supplier layer below 2^14 is disjoint from the dyadic source. -/
theorem no_terminal_below {a p q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (base : p∈([23,31,47]:List ℕ))
    (hq : q∈U) (edge : p∣q+1) (small : q<16384) : ¬q∣2^a+1 := by
  intro seed
  have h := terminal_below pr eq ban base hq edge small seed
  exact no563 pr eq (h.2 ▸ seed)

/-- Each possible first supplier below 16384 in turn has a unique strictly larger supplier. -/
theorem next_supplier {a p q : ℕ} {U : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (ban : ∀d∈Needed,a%(2*d)≠d) (base : p∈([23,31,47]:List ℕ))
    (hq : q∈U) (edge : p∣q+1) (small : q<16384) :
    ∃! r : ℕ,r∈U ∧ q<r ∧ q∣r+1 := by
  have ordinary : Ordinary q := ⟨(pr q hq).1,
    fun e => (pr q hq).2 (e ▸ (by decide : 2∈Banned)),
    fun e => (pr q hq).2 (e ▸ (by decide : 3∈Banned)),
    fun e => (pr q hq).2 (e ▸ (by decide : 43∈Banned))⟩
  obtain ⟨r,⟨mem,dv⟩,unique⟩ := forced_parent pr eq ordinary hq
    (no_terminal_below pr eq ban base hq edge small)
  have not2 : r≠2 := fun h => (pr r mem).2 (h ▸ (by decide : 2∈Banned))
  have bound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le ordinary.1 ordinary.2.1
    (pr r mem).1 not2 dv
  have := ordinary.1.two_le
  exact ⟨r,⟨mem,by omega,dv⟩,fun s hs => unique s ⟨hs.1,hs.2.2⟩⟩

end OMA.Prefix43

/- Mass gaps for small partially specified supports in the normalized 43 branch. -/
namespace OMA.Prefix43
open Finset

theorem gap {a p n : ℕ} {U T : Finset ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (sub : T⊆U) (hp : p∈U) (off : p∉T)
    (check : c43≤A n*mass T) : n<p := by
  by_contra! he
  have lb : A n≤A p := by
    unfold A
    apply add_le_add_right
    apply one_div_le_one_div_of_le
    · exact_mod_cast (pr p hp).1.pos
    · exact_mod_cast he
  have le := mul_le_mul_of_nonneg_right lb (show 0 ≤ mass T from Finset.prod_nonneg (fun q _ => by unfold A; positivity))
  have ub := light pr eq (insert p T) (Finset.insert_subset_iff.mpr ⟨hp,sub⟩)
  change (∏q∈insert p T,A q)<c43 at ub
  rw [Finset.prod_insert off] at ub
  exact (not_le_of_gt ub) (check.trans le)

def gapRows : List (List ℕ × ℕ) :=
  [([23,47],101),([23,53],81),([23,47,107],1873),([31,47,53],511),
   ([23,47,127],501),([23,47,137],389),([23,53,107],344),
   ([31,47,53,557],6202),([23,53,107,367],5748),([31,47,53,563],5545),
   ([23,53,137,211],5087),([23,47,127,563],4579),([23,47,137,431],4066),
   ([31,47,61,383,563],229367),([31,47,61,431,487],56287),
   ([23,47,257,281,431],12083),([31,61,71,127,283],12019),
   ([31,61,71,107,487],9995),([23,47,191,367,563],8438)]

set_option maxHeartbeats 6000000 in
/-- Any prime outside one of these sets exceeds its tabulated threshold. -/
theorem gap_rows {a p n : ℕ} {U : Finset ℕ} {xs : List ℕ} (pr : PrimeSet U) (eq : Balance a U)
    (row : (xs,n)∈gapRows) (sub : xs.toFinset⊆U) (hp : p∈U) (off : p∉xs) : n<p := by
  let test (r : List ℕ × ℕ) := decide (c43≤A r.2*mass r.1.toFinset)
  have verified : gapRows.all test=true := by decide +kernel
  apply gap pr eq sub hp (by simpa using off)
  exact of_decide_eq_true ((List.all_eq_true (p:=test) (l:=gapRows)).mp verified (xs,n) row)

end OMA.Prefix43

/- The first two forced supplier layers under the hypotheses of the registered branch. -/
namespace OMA.Prefix43
open Finset

abbrev RegisteredSieve : Finset ℕ := ((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ))

theorem certified_prefix {a : ℕ} {U : Finset ℕ}
    (raw : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (res : ∀d∈RegisteredSieve,a%(2*d)≠d) (bal : Balance a U) :
    (a%142≠71 ∧ a%562≠281 ∧ a%1942≠971) ∧ (23∈U → 31∉U) ∧
    ∀c∈([23,31,47]:List ℕ), c∈U → ∃!q : ℕ,q∈U ∧ c<q ∧ c∣q+1 ∧
      (q<16384 → ¬q∣2^a+1 ∧ ∃!r : ℕ,r∈U ∧ q<r ∧ q∣r+1) := by
  have pr : PrimeSet U := by
    intro p hp
    obtain ⟨pp,n2,n11,n43,others⟩ := raw p hp
    refine ⟨pp,?_⟩
    simp only [Banned,mem_insert,mem_singleton] at others ⊢
    tauto
  have sub : Needed⊆RegisteredSieve := by decide +kernel
  have bans : ∀d∈Needed,a%(2*d)≠d := fun d hd => res d (sub hd)
  refine ⟨⟨no71 pr bal,no281 pr bal,no971 pr bal⟩,no_23_31 pr bal,?_⟩
  intro c h hc
  obtain ⟨q,⟨mem,dv⟩,uniq⟩ := seed_parents pr bal h hc
  have n2 (p : ℕ) (hp : p∈U) : p≠2 := (raw p hp).2.1
  have size := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr c hc).1 (n2 c hc)
    (pr q mem).1 (n2 q mem) dv
  have := (pr c hc).1.two_le
  exact ⟨q,⟨mem,by omega,dv,fun small =>
    ⟨no_terminal_below pr bal bans h mem dv small,next_supplier pr bal bans h mem dv small⟩⟩,
    fun r hr => uniq r ⟨hr.1,hr.2.2.1⟩⟩

end OMA.Prefix43
#print axioms OMA.Prefix43.certified_prefix
#print axioms OMA.Prefix43.gap_rows
