import Mathlib

/-! A repeated residue would force a later prime on a dyadic successor path
to be divisible by its first prime. The auxiliary odd parts are uniformly
bounded when every terminal outside this path is fixed. -/
namespace OMA.Weight257SinglePath

theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {D n : ℕ} {p b k : ℕ→ℕ}
    (first : (p 0).Prime) (oddFirst : 2 < p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬p 0 ∣ p i) :
    n+1 ≤ (D+1)*(p 0) := by
  let : Fact (p 0).Prime := ⟨first⟩
  have nonzero : (2 : ZMod (p 0))≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 (p 0)).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod (p 0))=p (j+1)) :
      b i=b j ∧ (p i : ZMod (p 0))=p j := by
    have f : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 f
    have h1 : (2 : ZMod (p 0))^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod (p 0))) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod (p 0))^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod (p 0))) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod (p 0))=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod (p 0))=0 := by rw [←hc]; exact ZMod.natCast_self (p 0)
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod (p 0) :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod (p 0) => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod (p 0))=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count

end OMA.Weight257SinglePath

/-! A terminal factorization D · p = 2^a + 1 produces an odd remainder
at every vertex of a dyadic prime path. The earlier vertex is uniquely
recoverable modulo the first prime from the two-part of D plus that remainder. -/
namespace OMA.Weight257SinglePath

/-- Recover all odd remainders, including the edge equalities required by
the finite-state argument, directly from the terminal equation. -/
theorem path_remainders {D n : ℕ} {p E k : ℕ→ℕ}
    (od : Odd D) (op : ∀ i ≤ n,Odd (p i)) (ep : ∀ i ≤ n,0 < E i)
    (positive : ∀ i < n,0 < k i)
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (es : ∀ i < n,E (i+1)=E i+k i) (terminal : D*p n=2^(E n)+1) :
    ∃b : ℕ→ℕ,
      (∀ i ≤ n,D*p i=2^(E i)+b i ∧ 0 < b i ∧ b i ≤ D ∧ Odd (b i)) ∧
      (∀ i < n,2^(k i)*b i=D+b (i+1)) := by
  let b := fun i => D*p i-2^(E i)
  let Good := fun i => D*p i=2^(E i)+b i ∧ 0 < b i ∧ b i ≤ D ∧ Odd (b i)
  have dn : 0 < D := by obtain ⟨d,h⟩ := od; omega
  have end_one : b n=1 := by dsimp [b]; omega
  have last : Good n := by
    change D*p n=2^(E n)+b n ∧ _
    rw [end_one]
    exact ⟨terminal,by decide,dn,by decide⟩
  have advance {i : ℕ} (hi : i < n) (next : Good (i+1)) :
      Good i ∧ 2^(k i)*b i=D+b (i+1) := by
    obtain ⟨val,nb,bd,_⟩ := next
    have calc_eq : 2^(k i)*(D*p i)=2^(k i)*(2^(E i))+(D+b (i+1)) := calc
      _ = D*(p (i+1)+1) := by rw [←step i hi]; ring
      _ = D*p (i+1)+D := by ring
      _ = _ := by rw [val,es i hi,pow_add]; ring
    have strict : 2^(k i)*(2^(E i)) < 2^(k i)*(D*p i) := by rw [calc_eq]; omega
    have gt : 2^(E i) < D*p i := Nat.lt_of_mul_lt_mul_left strict
    have val_i : D*p i=2^(E i)+b i := by dsimp [b]; omega
    have pos_i : 0 < b i := by dsimp [b]; omega
    have bin : 2^(k i)*b i=D+b (i+1) := by
      rw [val_i,Nat.mul_add] at calc_eq
      omega
    have k2 : 2 ≤ (2:ℕ)^(k i) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (positive i hi)
    have small : b i ≤ D := by
      have cnt := Nat.mul_le_mul_right (b i) k2
      rw [bin] at cnt
      omega
    have odd_i : Odd (b i) := by
      obtain ⟨u,hu⟩ := od.mul (op i hi.le)
      obtain ⟨v,hv⟩ := dvd_pow_self 2 (ep i hi.le).ne'
      rw [val_i,hv] at hu
      exact ⟨u-v,by omega⟩
    exact ⟨⟨val_i,pos_i,small,odd_i⟩,bin⟩
  have back (t : ℕ) : ∀ i, i+t=n → Good i := by
    induction t with
    | zero =>
      intro i hi
      have eq : i=n := by omega
      simpa only [eq] using last
    | succ t ih =>
      intro i eq
      exact (advance (by omega) (ih (i+1) (by omega))).1
  have all (i : ℕ) (hi : i ≤ n) : Good i := back (n-i) i (by omega)
  exact ⟨b,all,fun i hi => (advance hi (all (i+1) (by omega))).2⟩

/-- Each exponent along a single variable prime path has an explicit
bound in the fixed terminal cofactor and the bottom prime of that path. -/
theorem path_exponent {D n : ℕ} {p E k : ℕ→ℕ}
    (od : Odd D) (op : ∀ i ≤ n,Odd (p i)) (ep : ∀ i ≤ n,0 < E i)
    (primitive : (p 0).Prime) (large : 2 < p 0) (fresh : ∀ i, 0 < i → i ≤ n → ¬p 0 ∣ p i)
    (positive : ∀ i < n,0 < k i)
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (es : ∀ i < n,E (i+1)=E i+k i) (terminal : D*p n=2^(E n)+1) :
    E n ≤ (D*p 0).log2 + ((D+1)*p 0)*(2*D).log2 := by
  obtain ⟨b,inv,edge⟩ := path_remainders od op ep positive step es terminal
  have dn : 0 < D := by obtain ⟨d,h⟩ := od; omega
  have zero := inv 0 (Nat.zero_le _)
  have base : E 0 ≤ (D*p 0).log2 := (Nat.le_log2 (Nat.mul_pos dn primitive.pos).ne').mpr (by omega)
  have each (i : ℕ) (hi : i < n) : k i ≤ (2*D).log2 := by
    have v := inv i hi.le
    have t := inv (i+1) (by omega)
    have power : 2^(k i) ≤ 2^(k i)*b i := Nat.le_mul_of_pos_right _ v.2.1
    rw [edge i hi] at power
    exact (Nat.le_log2 (by positivity : 2*D≠0)).mpr (by omega)
  have level (i : ℕ) (hi : i ≤ n) : E i ≤ E 0+i*(2*D).log2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have now := each i (by omega)
      rw [es i (by omega),Nat.succ_mul]
      omega
  have count := path_length primitive large (fun i hi => ⟨(inv i hi).2.2.2,(inv i hi).2.2.1⟩) edge step fresh
  have size : n ≤ (D+1)*p 0 := by omega
  exact (level n le_rfl).trans (Nat.add_le_add base (Nat.mul_le_mul_right _ size))

end OMA.Weight257SinglePath

namespace OMA.Weight257SinglePath

private theorem log2_mono {x y : ℕ} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases empty : x=0
  · simp [empty]
  · exact (Nat.le_log2 (by omega : y≠0)).mpr ((Nat.log2_self_le empty).trans h)

/-- A lower dyadic leaf of unknown size is bounded by the product of
the two fixed odd factors once its terminal equation is known. -/
theorem root_size {K D C p E h b : ℕ}
    (factors : D*C=K) (root : p+1=2^h*C) (he : h ≤ E)
    (remainder : D*p=2^E+b) (small : b ≤ D) (pos : 0 < D) :
    p+1 ≤ 2*K := by
  have dvd : 2^h ∣ (2:ℕ)^E := pow_dvd_pow 2 he
  have rhs : 2^h* K=2^E+(D+b) := calc
    _ = D*(p+1) := by rw [←factors,root]; ring
    _ = _ := by rw [Nat.mul_add,remainder]; omega
  have both : 2^h ∣ 2^E+(D+b) := ⟨K,rhs.symm⟩
  have part : 2^h ∣ D+b := (Nat.dvd_add_right dvd).mp both
  have size : 2^h ≤ 2*D := (Nat.le_of_dvd (by omega) part).trans (by omega)
  calc
    p+1 = 2^h * C := root
    _ ≤ (2*D)*C := Nat.mul_le_mul_right _ size
    _ = 2*K := by rw [←factors]; ring

/-- An entire ordinary successor path has an exponent bound in the single
fixed source constant K. The bound is independent of the bottom prime,
the odd cofactor allocated to that prime, and the path length. -/
theorem rooted_path_exponent {K D C h n : ℕ} {p E k : ℕ→ℕ}
    (factors : D*C=K) (od : Odd D) (oc : 0<C)
    (root : p 0+1=2^h*C) (he : h ≤ E 0)
    (op : ∀ i ≤ n,Odd (p i)) (ep : ∀ i ≤ n,0 < E i)
    (primitive : (p 0).Prime) (large : 2 < p 0) (fresh : ∀ i, 0 < i → i ≤ n → ¬p 0 ∣ p i)
    (positive : ∀ i < n,0 < k i)
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (es : ∀ i < n,E (i+1)=E i+k i) (terminal : D*p n=2^(E n)+1) :
    E n ≤ (2*K*K).log2 + ((K+1)*(2*K))*(2*K).log2 := by
  have path := path_exponent od op ep primitive large fresh positive step es terminal
  obtain ⟨b,inv,_⟩ := path_remainders od op ep positive step es terminal
  have atzero := inv 0 (Nat.zero_le n)
  have dpos : 0 < D := by obtain ⟨q,h⟩ := od; omega
  have lower := root_size factors root he atzero.1 atzero.2.2.1 dpos
  have bs : p 0 ≤ 2*K := by omega
  have dk : D ≤ K := by rw [←factors]; exact Nat.le_mul_of_pos_right _ oc
  have a1 : D*p 0 ≤ 2*K*K := by
    calc
      _ ≤ K*(2*K) := Nat.mul_le_mul dk bs
      _ = _ := by ring
  have a2 : (D+1)*p 0 ≤ (K+1)*(2*K) := Nat.mul_le_mul (by omega) bs
  have a3 : 2*D ≤ 2*K := by omega
  exact path.trans (Nat.add_le_add (log2_mono a1)
    (Nat.mul_le_mul a2 (log2_mono a3)))

end OMA.Weight257SinglePath

open scoped BigOperators
namespace OMA.Weight257SinglePath

private theorem telescope {p k : ℕ→ℕ} (n : ℕ)
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1) :
    (∏ i ∈ Finset.range (n+1), (p i+1)) * p n =
      (p 0+1) * 2^(∑ i ∈ Finset.range n,k i) * (∏ i ∈ Finset.range (n+1), p i) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    simp only [Finset.prod_range_succ _ (n+1),Finset.sum_range_succ,pow_add]
    calc
      _ = ((∏ i ∈ Finset.range (n+1), (p i+1))*p n)*2^(k n)*p (n+1) := by rw [←last]; ring
      _ = _ := by rw [prev]; ring

/-- When the dyadic residual is a single prime path, its original source
equation already bounds the exponent in terms of its fixed odd constant K.
There is no restriction on the size of the starting prime or on path length. -/
theorem single_path_source {a d u K n : ℕ} {U : Finset ℕ} {p k : ℕ→ℕ}
    (ap : 0 < a) (da : d ≤ a) (Ko : Odd K)
    (pr : ∀r∈U,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏ r∈U,(r+1))=2^(a-d)*K*(∏ r∈U,r))
    (coverage : U=(Finset.range (n+1)).image p) (mono : StrictMono p)
    (edges : ∀ i < n,2^(k i)*p i=p (i+1)+1) :
    a ≤ (2*K*K).log2 + ((K+1)*(2*K))*(2*K).log2 := by
  have member (i : ℕ) (hi : i ≤ n) : p i∈U := by
    rw [coverage]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have primes (i : ℕ) (hi : i ≤ n) := pr (p i) (member i hi)
  have oddp (i : ℕ) (hi : i ≤ n) : Odd (p i) :=
    (primes i hi).1.odd_iff.mpr (primes i hi).2
  have fresh (i : ℕ) (h : 0 < i) (hi : i ≤ n) : ¬p 0 ∣ p i := by
    intro div
    have eq := (Nat.prime_dvd_prime_iff_eq (primes 0 (by omega)).1 (primes i hi).1).mp div
    exact (mono h).ne eq
  have edgePositive (i : ℕ) (hi : i < n) : 0 < k i := by
    by_contra z
    have zero : k i=0 := by omega
    have impossible := edges i hi
    simp [zero] at impossible
    have inc : p i < p (i+1) := mono (Nat.lt_succ_self i)
    omega
  obtain ⟨h,C,Co,root⟩ := Nat.exists_eq_two_pow_mul_odd (show p 0+1≠0 by omega)
  have Cp : 0 < C := by obtain ⟨z,v⟩ := Co; omega
  have hp : 0 < h := by
    by_contra z
    have zero : h=0 := by omega
    simp [zero] at root
    obtain ⟨v,w⟩ := oddp 0 (by omega)
    obtain ⟨q,t⟩ := Co
    omega
  have allpos : 0 < ∏i∈Finset.range (n+1),p i :=
    Finset.prod_pos (fun i hi => (primes i (by simpa using hi)).1.pos)
  have all_eq := source
  rw [coverage,Finset.prod_image mono.injective.injOn,Finset.prod_image mono.injective.injOn] at all_eq
  let s := ∑i∈Finset.range n,k i
  have aggregate : (2^a+1)*2^u*((p 0+1)*2^s)=2^(a-d)*K*p n := by
    apply Nat.eq_of_mul_eq_mul_right allpos
    calc
      _ = (2^a+1)*2^u*(((p 0+1)*2^s)*(∏i∈Finset.range (n+1),p i)) := by ring
      _ = (2^a+1)*2^u*((∏i∈Finset.range (n+1),(p i+1))*p n) := by rw [←telescope n edges]
      _ = _ := by rw [←Nat.mul_assoc,all_eq]; ring
  have split : 2^(u+h+s)*((2^a+1)*C)=2^(a-d)*(K*p n) := calc
    _ = (2^a+1)*2^u*((p 0+1)*2^s) := by rw [root,pow_add,pow_add]; ring
    _ = _ := by rw [aggregate]; ring
  have oddSeed : Odd (2^a+1) := by
    obtain ⟨v,t⟩ := dvd_pow_self 2 ap.ne'
    exact ⟨v,by omega⟩
  obtain ⟨index,balance⟩ := two_part_unique (oddSeed.mul Co) (Ko.mul (oddp n le_rfl)) split
  have tiny : C < p n := by
    have least : p 0 ≤ p n := mono.monotone (Nat.zero_le _)
    have pow_le : 2 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    have cnt := Nat.mul_le_mul_right C pow_le
    have sz := (primes 0 (by omega)).2
    omega
  have cop : Nat.Coprime C (p n) :=
    ((primes n le_rfl).1.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd Cp h).not_gt tiny)).symm
  have divides : C ∣ K*p n := by rw [←balance]; exact dvd_mul_left _ _
  obtain ⟨D,fac⟩ := cop.dvd_of_dvd_mul_right divides
  have factors : D*C=K := by rw [fac,Nat.mul_comm]
  have oddD : Odd D := (Nat.odd_mul.mp (factors ▸ Ko)).1
  have terminal : D*p n=2^a+1 := by
    apply Nat.eq_of_mul_eq_mul_right Cp
    rw [balance,←factors]
    ring
  let E := fun i => d+u+h+∑m∈Finset.range i,k m
  have endE : E n=a := by dsimp [E]; change u+h+(∑ i∈Finset.range n,k i)=a-d at index; omega
  have expStep (i : ℕ) (_ : i < n) : E (i+1)=E i+k i := by simp [E,Finset.sum_range_succ,Nat.add_assoc]
  have positiveE (i : ℕ) (_ : i ≤ n) : 0 < E i := by dsimp [E]; omega
  have he : h ≤ E 0 := by simp [E]
  rw [←endE] at terminal ⊢
  exact rooted_path_exponent factors oddD Cp root he oddp positiveE
    (primes 0 (by omega)).1 (primes 0 (by omega)).2 fresh edgePositive edges expStep terminal

end OMA.Weight257SinglePath

#print axioms OMA.Weight257SinglePath.single_path_source
