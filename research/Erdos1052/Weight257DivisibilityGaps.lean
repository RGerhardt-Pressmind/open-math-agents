import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the dyadic source in the repeated-257 problem.
For arbitrary fixed K and L, a larger exponent forces consecutive odd
support primes x < y above L with x not dividing y+1. -/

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

namespace OMA.Weight257SinglePath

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

end OMA.Weight257SinglePath

namespace OMA.Weight257MixedPath

/-- The largest possible prime after a constant-cofactor block and one
further edge, if the starting prime is at most Q. -/
def blockBound (K Q : ℕ) : ℕ := (2*K*K+1)^((K+1)*Q+1)*Q

/-- Every decrease in the integer terminal cofactor begins another block. -/
def runBound (K : ℕ) : ℕ → ℕ → ℕ
  | 0, Q => blockBound K Q
  | t+1, Q => max (blockBound K Q) (runBound K t (blockBound K Q))

private theorem base_le (K t Q : ℕ) : blockBound K Q ≤ runBound K t Q := by
  cases t with
  | zero => rfl
  | succ t => exact le_max_left _ _

private theorem flat_value {D : ℕ→ℕ} {m : ℕ}
    (flat : ∀i < m,D (i+1)=D i) {i : ℕ} (hi : i ≤ m) : D i=D 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (flat i (by omega)).trans (ih (by omega))

private theorem flat_length {K Q m : ℕ} {p b D k : ℕ→ℕ}
    (pq : p 0 ≤ Q) (dK : D 0 ≤ K) (mono : StrictMono p)
    (prime : ∀ i ≤ m,(p i).Prime ∧ 2 < p i)
    (odd : ∀ i ≤ m,Odd (b i) ∧ b i ≤ D i)
    (rec : ∀ i < m,2^(k i)*b i=D (i+1)+b (i+1))
    (pure : ∀ i < m,D (i+1)=D i → 2^(k i)*p i=p (i+1)+1)
    (flat : ∀i < m,D (i+1)=D i) : m ≤ (K+1)*Q := by
  have first := prime 0 (by omega)
  have size := OMA.Weight257SinglePath.path_length (D:=D 0) first.1 first.2
    (fun i hi => ⟨(odd i hi).1,by simpa only [flat_value flat hi] using (odd i hi).2⟩)
    (fun i hi => by simpa only [flat_value flat (show i+1 ≤ m by omega)] using rec i hi)
    (fun i hi => pure i hi (flat i hi))
    (fun i hi hir hdiv => (mono hi).ne ((Nat.prime_dvd_prime_iff_eq first.1 (prime i hir).1).mp hdiv))
  exact (Nat.le_succ m).trans (size.trans (Nat.mul_le_mul (by omega) pq))

private theorem prefix_size {K Q n : ℕ} {p : ℕ→ℕ} (pq : p 0 ≤ Q)
    (grow : ∀i < n,p (i+1) ≤ (2*K*K+1)*p i) {i : ℕ} (hi : i ≤ n)
    (level : i ≤ (K+1)*Q+1) : p i ≤ blockBound K Q := by
  have geom (i : ℕ) (le : i ≤ n) : p i ≤ (2*K*K+1)^i *Q := by
    induction i with
    | zero => simpa using pq
    | succ i ih =>
      calc
        _ ≤ (2*K*K+1)*p i := grow i (by omega)
        _ ≤ (2*K*K+1)*((2*K*K+1)^i*Q) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  exact (geom i hi).trans (Nat.mul_le_mul_right Q
    (Nat.pow_le_pow_right (by omega : 0 < 2*K*K+1) level))

/-- Bound a path whose odd cofactors can decrease. Within every interval
of equality the prime step is a pure dyadic edge, so the injective
state argument restarts only finitely often. -/
theorem mixed_prime_bound {K t Q n : ℕ} {p b D k : ℕ→ℕ}
    (pq : p 0 ≤ Q) (dK : D 0 ≤ K) (dt : (D 0).log2 ≤ t)
    (mono : StrictMono p) (prime : ∀ i ≤ n,(p i).Prime ∧ 2 < p i)
    (odd : ∀ i ≤ n,Odd (b i) ∧ b i ≤ D i)
    (rec : ∀ i < n,2^(k i)*b i=D (i+1)+b (i+1))
    (down : ∀i < n,D (i+1) ≤ D i)
    (logDrop : ∀i < n,D (i+1) < D i → (D (i+1)).log2 < (D i).log2)
    (pure : ∀ i < n,D (i+1)=D i → 2^(k i)*p i=p (i+1)+1)
    (grow : ∀i < n,p (i+1) ≤ (2*K*K+1)*p i) :
    p n ≤ runBound K t Q := by
  classical
  induction t using Nat.strong_induction_on generalizing Q n p b D k with
  | h t ih =>
    by_cases hasDrop : ∃i,i < n ∧ D (i+1) < D i
    · let m := Nat.find hasDrop
      obtain ⟨mn,drop⟩ : m < n ∧ D (m+1) < D m := Nat.find_spec hasDrop
      have flat (i : ℕ) (hi : i < m) : D (i+1)=D i := by
        have smaller := down i (by omega)
        have no := Nat.find_min hasDrop hi
        by_contra ne
        exact no ⟨by omega,by omega⟩
      have len : m ≤ (K+1)*Q := flat_length pq dK mono
        (fun i hi => prime i (by omega)) (fun i hi => odd i (by omega))
        (fun i hi => rec i (by omega)) (fun i hi => pure i (by omega)) flat
      have d0 := flat_value flat (le_refl m)
      have lh := logDrop m mn drop
      rw [d0] at lh
      have next : p (m+1) ≤ blockBound K Q := prefix_size pq grow (by omega) (by omega)
      cases t with
      | zero => omega
      | succ t =>
        apply le_trans _ (le_max_right _ _ : _ ≤ runBound K (t+1) Q)
        let a := m+1
        have eq : a+(n-a)=n := by dsimp [a]; omega
        have bound := ih t (by omega) (Q:=blockBound K Q) (n:=n-a)
          (p:=fun i => p (a+i)) (b:=fun i => b (a+i)) (D:=fun i => D (a+i)) (k:=fun i => k (a+i))
          next (by change D (m+1) ≤ K; omega) (by change (D (m+1)).log2 ≤ t; omega)
          (fun _ _ lt => mono (Nat.add_lt_add_left lt a))
          (fun i hi => prime (a+i) (by omega)) (fun i hi => odd (a+i) (by omega))
          (fun i hi => rec (a+i) (by omega)) (fun i hi => down (a+i) (by omega))
          (fun i hi => logDrop (a+i) (by omega))
          (fun i hi => pure (a+i) (by omega)) (fun i hi => grow (a+i) (by omega))
        simpa only [eq] using bound
    · have flat (i : ℕ) (hi : i < n) : D (i+1)=D i := by
        have le := down i hi
        by_contra ne
        exact hasDrop ⟨i,hi,by omega⟩
      have len := flat_length pq dK mono prime odd rec pure flat
      exact (prefix_size pq grow le_rfl (by omega)).trans (base_le _ _ _)

end OMA.Weight257MixedPath

namespace OMA.Weight257MixedPath

private theorem mixed_remainders {n : ℕ} {D p E k c : ℕ→ℕ}
    (od : ∀i ≤ n,Odd (D i)) (op : ∀ i ≤ n,Odd (p i)) (ep : ∀ i ≤ n,0 < E i)
    (positive : ∀ i < n,0 < k i) (cp : ∀ i < n,0 < c i)
    (step : ∀ i < n,2^(k i)*c i*p i=p (i+1)+1)
    (co : ∀i < n,D i=D (i+1)*c i)
    (es : ∀ i < n,E (i+1)=E i+k i) (terminal : D n*p n=2^(E n)+1) :
    ∃b : ℕ→ℕ,
      (∀ i ≤ n,D i*p i=2^(E i)+b i ∧ 0 < b i ∧ b i ≤ D i ∧ Odd (b i)) ∧
      (∀ i < n,2^(k i)*b i=D (i+1)+b (i+1)) := by
  let b := fun i => D i*p i-2^(E i)
  let Good := fun i => D i*p i=2^(E i)+b i ∧ 0 < b i ∧ b i ≤ D i ∧ Odd (b i)
  have dpos (i : ℕ) (hi : i ≤ n) : 0 < D i := by obtain ⟨d,h⟩ := od i hi; omega
  have end_one : b n=1 := by dsimp [b]; omega
  have last : Good n := by
    change D n*p n=2^(E n)+b n ∧ _
    rw [end_one]
    exact ⟨terminal,by decide,dpos n le_rfl,by decide⟩
  have advance {i : ℕ} (hi : i < n) (next : Good (i+1)) :
      Good i ∧ 2^(k i)*b i=D (i+1)+b (i+1) := by
    obtain ⟨val,nb,bd,_⟩ := next
    have calc_eq : 2^(k i)*(D i*p i)=2^(k i)*(2^(E i))+(D (i+1)+b (i+1)) := calc
      _ = D (i+1)*(p (i+1)+1) := by rw [←step i hi,co i hi]; ring
      _ = D (i+1)*p (i+1)+D (i+1) := by ring
      _ = _ := by rw [val,es i hi,pow_add]; ring
    have strict : 2^(k i)*(2^(E i)) < 2^(k i)*(D i*p i) := by rw [calc_eq]; omega
    have gt : 2^(E i) < D i*p i := Nat.lt_of_mul_lt_mul_left strict
    have val_i : D i*p i=2^(E i)+b i := by dsimp [b]; omega
    have pos_i : 0 < b i := by dsimp [b]; omega
    have bin : 2^(k i)*b i=D (i+1)+b (i+1) := by
      rw [val_i,Nat.mul_add] at calc_eq
      omega
    have k2 : 2 ≤ (2:ℕ)^(k i) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (positive i hi)
    have small : b i ≤ D i := by
      have cnt := Nat.mul_le_mul_right (b i) k2
      rw [bin] at cnt
      have increase : D (i+1) ≤ D i := by rw [co i hi]; exact Nat.le_mul_of_pos_right _ (cp i hi)
      omega
    have odd_i : Odd (b i) := by
      obtain ⟨u,hu⟩ := (od i hi.le).mul (op i hi.le)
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

theorem mixed_exponent {K n h C : ℕ} {D p E k c : ℕ→ℕ}
    (factors : D 0*C=K) (Cpos : 0 < C)
    (root : p 0+1=2^h*C) (he : h ≤ E 0)
    (od : ∀i ≤ n,Odd (D i)) (prime : ∀i ≤ n,(p i).Prime ∧ 2 < p i) (mono : StrictMono p)
    (ep : ∀ i ≤ n,0 < E i) (positive : ∀ i < n,0 < k i) (cp : ∀ i < n,0 < c i)
    (step : ∀ i < n,2^(k i)*c i*p i=p (i+1)+1) (co : ∀i < n,D i=D (i+1)*c i)
    (es : ∀ i < n,E (i+1)=E i+k i) (terminal : D n*p n=2^(E n)+1) :
    E n ≤ (K*runBound K K.log2 (2*K)).log2 := by
  have op (i : ℕ) (hi : i ≤ n) : Odd (p i) := (prime i hi).1.odd_iff.mpr (prime i hi).2
  have dpos (i : ℕ) (hi : i ≤ n) : 0 < D i := by obtain ⟨v,w⟩ := od i hi; omega
  obtain ⟨b,inv,edge⟩ := mixed_remainders od op ep positive cp step co es terminal
  have down (i : ℕ) (hi : i < n) : D (i+1) ≤ D i := by
    rw [co i hi]
    exact Nat.le_mul_of_pos_right _ (cp i hi)
  have dK (i : ℕ) (hi : i ≤ n) : D i ≤ K := by
    induction i with
    | zero => rw [←factors]; exact Nat.le_mul_of_pos_right _ Cpos
    | succ i ih => exact (down i (by omega)).trans (ih (by omega))
  have atzero := inv 0 (Nat.zero_le n)
  have rootMax := OMA.Weight257SinglePath.root_size factors root he atzero.1 atzero.2.2.1 (dpos 0 (by omega))
  have pure (i : ℕ) (hi : i < n) (eq : D (i+1)=D i) : 2^(k i)*p i=p (i+1)+1 := by
    have fac : D (i+1)*1=D (i+1)*c i := by rw [Nat.mul_one,eq,←eq,←co i hi,eq]
    have one := Nat.eq_of_mul_eq_mul_left (dpos (i+1) (by omega)) fac
    simpa only [←one,Nat.mul_one] using step i hi
  have grow (i : ℕ) (hi : i < n) : p (i+1) ≤ (2*K*K+1)*p i := by
    have prev := inv i hi.le
    have later := inv (i+1) (by omega)
    have power : 2^(k i) ≤ 2^(k i)*b i := Nat.le_mul_of_pos_right _ prev.2.1
    rw [edge i hi] at power
    have d1 := dK (i+1) (by omega)
    have powMax : 2^(k i) ≤ 2*K := by omega
    have cl : c i ≤ D (i+1)*c i := Nat.le_mul_of_pos_left _ (dpos (i+1) (by omega))
    have cMax : c i ≤ K := (co i hi ▸ cl).trans (dK i hi.le)
    have prodMax : 2^(k i)*c i ≤ 2*K*K+1 := Nat.le_succ_of_le (Nat.mul_le_mul powMax cMax)
    have sz := Nat.mul_le_mul_right (p i) prodMax
    rw [step i hi] at sz
    omega
  have logDrop (i : ℕ) (hi : i < n) (lt : D (i+1) < D i) :
      (D (i+1)).log2 < (D i).log2 := by
    have ci : 2 ≤ c i := by
      have positive := cp i hi
      by_contra bad
      have one : c i=1 := by omega
      rw [co i hi,one,Nat.mul_one] at lt
      omega
    have nextpow := Nat.log2_self_le (dpos (i+1) (by omega)).ne'
    apply (Nat.le_log2 (dpos i hi.le).ne').mpr
    rw [pow_succ,co i hi]
    exact Nat.mul_le_mul nextpow ci
  have logMax : (D 0).log2 ≤ K.log2 :=
    (Nat.le_log2 ((dpos 0 (by omega)).trans_le (dK 0 (by omega))).ne').mpr
      ((Nat.log2_self_le (dpos 0 (by omega)).ne').trans (dK 0 (by omega)))
  have maxP := mixed_prime_bound (show p 0 ≤ 2*K by omega) (dK 0 (by omega)) logMax
    mono prime (fun i hi => ⟨(inv i hi).2.2.2,(inv i hi).2.2.1⟩) edge down logDrop pure grow
  have maxSeed := Nat.mul_le_mul (dK n le_rfl) maxP
  rw [terminal] at maxSeed
  have kp := (dpos 0 (by omega)).trans_le (dK 0 (by omega))
  have rp := (prime n le_rfl).1.pos.trans_le maxP
  exact (Nat.le_log2 (Nat.mul_pos kp rp).ne').mpr ((Nat.le_succ _).trans maxSeed)

end OMA.Weight257MixedPath

open scoped BigOperators
namespace OMA.Weight257MixedPath

private theorem telescope {p k c : ℕ→ℕ} (n : ℕ)
    (step : ∀ i < n,2^(k i)*c i*p i=p (i+1)+1) :
    (∏ i ∈ Finset.range (n+1), (p i+1)) * p n =
      ((p 0+1)*2^(∑ i ∈ Finset.range n,k i)*(∏i∈Finset.range n,c i))*
        (∏ i ∈ Finset.range (n+1), p i) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega))
    have last := step n (by omega)
    simp only [Finset.prod_range_succ _ (n+1),Finset.sum_range_succ,pow_add,Finset.prod_range_succ c n]
    calc
      _ = ((∏ i ∈ Finset.range (n+1), (p i+1))*p n)*2^(k n)*c n*p (n+1) := by rw [←last]; ring
      _ = _ := by rw [prev]; ring

/-- For arbitrary finite increasing prime paths, consecutive divisibility
is enough. All odd factors multiplying an edge are recovered from the
equation and their product divides the same fixed K. -/
theorem divisible_path_source {a d u K n : ℕ} {U : Finset ℕ} {p : ℕ→ℕ}
    (ap : 0 < a) (da : d ≤ a) (Ko : Odd K)
    (pr : ∀r∈U,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏ r∈U,(r+1))=2^(a-d)*K*(∏ r∈U,r))
    (coverage : U=(Finset.range (n+1)).image p) (mono : StrictMono p)
    (adj : ∀ i < n,p i ∣ p (i+1)+1) :
    a ≤ (K*runBound K K.log2 (2*K)).log2 := by
  classical
  have member (i : ℕ) (hi : i ≤ n) : p i∈U := by
    rw [coverage]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  have primes (i : ℕ) (hi : i ≤ n) := pr (p i) (member i hi)
  have oddp (i : ℕ) (hi : i ≤ n) : Odd (p i) := (primes i hi).1.odd_iff.mpr (primes i hi).2
  have choice (i : ℕ) : ∃k c : ℕ,Odd c ∧ (i < n →
      0 < k ∧ 2^k*c*p i=p (i+1)+1) := by
    by_cases hi : i < n
    · obtain ⟨m,eq⟩ := adj i hi
      have mp : m≠0 := by intro z; rw [z,Nat.mul_zero] at eq; omega
      obtain ⟨k,c,oc,bits⟩ := Nat.exists_eq_two_pow_mul_odd mp
      have edge : 2^k*c*p i=p (i+1)+1 := by rw [←bits,eq,Nat.mul_comm]
      refine ⟨k,c,oc,fun _ => ⟨?_,edge⟩⟩
      by_contra z
      have zero : k=0 := by omega
      simp only [zero,pow_zero,one_mul] at edge
      have imp := oc.mul (oddp i hi.le)
      rw [edge] at imp
      exact Nat.odd_add_one.mp imp (oddp (i+1) (by omega))
    · exact ⟨1,1,by decide,fun bad => False.elim (hi bad)⟩
  choose k c co using choice
  have steps (i : ℕ) (hi : i < n) := ((co i).2 hi).2
  have kp (i : ℕ) (hi : i < n) := ((co i).2 hi).1
  have cp (i : ℕ) : 0 < c i := by obtain ⟨v,h⟩ := (co i).1; omega
  have oddProd (S : Finset ℕ) : Odd (∏i∈S,c i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S nonmem ih => rw [Finset.prod_insert nonmem]; exact ((co i).1).mul ih
  obtain ⟨h,C,Co,root⟩ := Nat.exists_eq_two_pow_mul_odd (show p 0+1≠0 by omega)
  have Cp : 0 < C := by obtain ⟨z,v⟩ := Co; omega
  have hp : 0 < h := by
    by_contra z
    have zero : h=0 := by omega
    simp [zero] at root
    obtain ⟨v,w⟩ := oddp 0 (by omega)
    obtain ⟨q,t⟩ := Co
    omega
  let s := ∑i∈Finset.range n,k i
  let F := C*(∏i∈Finset.range n,c i)
  have Of : Odd F := Co.mul (oddProd _)
  have Fp : 0 < F := by obtain ⟨v,z⟩ := Of; omega
  have allpos : 0 < ∏i∈Finset.range (n+1),p i :=
    Finset.prod_pos (fun i hi => (primes i (by simpa using hi)).1.pos)
  have all_eq := source
  rw [coverage,Finset.prod_image mono.injective.injOn,Finset.prod_image mono.injective.injOn] at all_eq
  have aggregate : (2^a+1)*2^u*((p 0+1)*2^s*(∏i∈Finset.range n,c i))=2^(a-d)*K*p n := by
    apply Nat.eq_of_mul_eq_mul_right allpos
    calc
      _ = (2^a+1)*2^u*(((p 0+1)*2^s*(∏i∈Finset.range n,c i))*(∏i∈Finset.range (n+1),p i)) := by ring
      _ = (2^a+1)*2^u*((∏i∈Finset.range (n+1),(p i+1))*p n) := by rw [←telescope n steps]
      _ = _ := by rw [←Nat.mul_assoc,all_eq]; ring
  have split : 2^(u+h+s)*((2^a+1)*F)=2^(a-d)*(K*p n) := calc
    _ = (2^a+1)*2^u*((p 0+1)*2^s*(∏i∈Finset.range n,c i)) := by dsimp [F]; rw [root,pow_add,pow_add]; ring
    _ = _ := by rw [aggregate]; ring
  have oddSeed : Odd (2^a+1) := by
    obtain ⟨v,t⟩ := dvd_pow_self 2 ap.ne'
    exact ⟨v,by omega⟩
  obtain ⟨index,balance⟩ := OMA.Weight257SinglePath.two_part_unique (oddSeed.mul Of) (Ko.mul (oddp n le_rfl)) split
  have tiny : C < p n := by
    have least : p 0 ≤ p n := mono.monotone (Nat.zero_le _)
    have pow_le : 2 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    have cnt := Nat.mul_le_mul_right C pow_le
    have sz := (primes 0 (by omega)).2
    omega
  have small (i : ℕ) (hi : i < n) : c i < p n := by
    have l : 2 ≤ (2:ℕ)^(k i) := Nat.pow_le_pow_right (by decide : 0 < 2) (kp i hi)
    have prpos := (primes i hi.le).1.pos
    have next := (primes (i+1) (by omega)).2
    have first := Nat.mul_le_mul_right (c i) l
    have second := Nat.le_mul_of_pos_right (2^(k i)*c i) prpos
    rw [steps i hi] at second
    have largest : p (i+1) ≤ p n := mono.monotone (by omega)
    omega
  have rel {v : ℕ} (vpos : 0 < v) (bound : v < p n) : Nat.Coprime v (p n) :=
    ((primes n le_rfl).1.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd vpos h).not_gt bound)).symm
  have cop : Nat.Coprime F (p n) := by
    dsimp [F]
    rw [Nat.coprime_mul_iff_left]
    exact ⟨rel Cp tiny,Nat.coprime_prod_left_iff.mpr (fun i hi => rel (cp i) (small i (Finset.mem_range.mp hi)))⟩
  have divides : F ∣ K*p n := by rw [←balance]; exact dvd_mul_left _ _
  obtain ⟨m,fac⟩ := cop.dvd_of_dvd_mul_right divides
  have fm : m*F=K := by rw [fac,Nat.mul_comm]
  have mo : Odd m := (Nat.odd_mul.mp (fm ▸ Ko)).1
  have endT : m*p n=2^a+1 := by
    apply Nat.eq_of_mul_eq_mul_right Fp
    rw [balance,←fm]
    ring
  let D := fun i => m*(∏t∈Finset.Ico i n,c t)
  have firstD : D 0*C=K := by
    dsimp [D]
    rw [Nat.Ico_zero_eq_range,←fm]
    dsimp [F]
    ring
  have lastD : D n=m := by simp [D]
  have edgeD (i : ℕ) (hi : i < n) : D i=D (i+1)*c i := by
    dsimp [D]
    rw [Finset.prod_eq_prod_Ico_succ_bot hi c]
    ring
  have oddD (i : ℕ) (_ : i ≤ n) : Odd (D i) := mo.mul (oddProd _)
  let E := fun i => d+u+h+∑t∈Finset.range i,k t
  have endE : E n=a := by dsimp [E]; change u+h+(∑ i∈Finset.range n,k i)=a-d at index; omega
  have expStep (i : ℕ) (_ : i < n) : E (i+1)=E i+k i := by simp [E,Finset.sum_range_succ,Nat.add_assoc]
  have positiveE (i : ℕ) (_ : i ≤ n) : 0 < E i := by dsimp [E]; omega
  have he : h ≤ E 0 := by simp [E]
  have terminal : D n*p n=2^(E n)+1 := by rw [lastD,endE,endT]
  rw [←endE]
  exact mixed_exponent firstD Cp root he oddD primes mono positiveE kp (fun i _ => cp i)
    steps edgeD expStep terminal

end OMA.Weight257MixedPath

open scoped BigOperators
namespace OMA.Weight257MixedPath

private theorem support_odd (S : Finset ℕ) (odd : ∀r∈S,Odd r) : Odd (∏r∈S,r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S h ih =>
    rw [Finset.prod_insert h]
    exact (odd r (Finset.mem_insert_self ..)).mul (ih (fun q hq => odd q (Finset.mem_insert_of_mem hq)))

/-- Remove arbitrary smaller support primes. The odd part of the removed
successor product is coprime to every remaining prime and hence divides
the new fixed numerator. -/
theorem absorb_prefix {a d u K : ℕ} {F T : Finset ℕ}
    (Ko : Odd K) (sep : ∀ r∈F,∀ q∈T,r < q)
    (pr : ∀r∈F∪T,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏ r∈F∪T,(r+1))=2^(a-d)*K*(∏ r∈F∪T,r)) :
    ∃ v K' : ℕ, Odd K' ∧ K' ≤ K*(∏r∈F,r) ∧
      (2^a+1)*2^(u+v)*(∏r∈T,(r+1))=2^(a-d)*K'*(∏r∈T,r) := by
  classical
  have dis : Disjoint F T := Finset.disjoint_left.mpr (fun {r} hF hT => (sep r hF r hT).false)
  have prF (r : ℕ) (hr : r∈F) := pr r (Finset.mem_union_left _ hr)
  have prT (r : ℕ) (hr : r∈T) := pr r (Finset.mem_union_right _ hr)
  have evenRoot : 0 < (∏r∈F,(r+1)) := Finset.prod_pos (fun _ _ => Nat.zero_lt_succ _)
  obtain ⟨v,A,Ao,fac⟩ := Nat.exists_eq_two_pow_mul_odd evenRoot.ne'
  have Apos : 0 < A := by obtain ⟨c,h⟩ := Ao; omega
  have Ad : A ∣ ∏r∈F,(r+1) := by rw [fac]; exact dvd_mul_left _ _
  have copT : Nat.Coprime A (∏r∈T,r) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.Coprime.of_dvd_left Ad
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    have lt := sep r hr q hq
    obtain ⟨x,hx⟩ := (prF r hr).1.odd_iff.mpr (prF r hr).2
    obtain ⟨y,hy⟩ := (prT q hq).1.odd_iff.mpr (prT q hq).2
    apply Nat.Coprime.symm
    apply (prT q hq).1.coprime_iff_not_dvd.mpr
    intro div
    have := Nat.le_of_dvd (Nat.zero_lt_succ r) div
    omega
  have cop2 : Nat.Coprime A 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    obtain ⟨v,h⟩ := Ao
    omega
  let B := ∏r∈F,r
  have arb := source
  rw [Finset.prod_union dis,Finset.prod_union dis,fac] at arb
  have eq : ((2^a+1)*2^(u+v)*(∏r∈T,(r+1)))*A =
      (2^(a-d)*(K*B))*(∏r∈T,r) := calc
    _ = (2^a+1)*2^u*((2^v*A)*(∏r∈T,(r+1))) := by rw [pow_add]; ring
    _ = _ := by rw [arb]; dsimp [B]; ring
  have allDiv : A ∣ (2^(a-d)*(K*B))*(∏r∈T,r) := by rw [←eq]; exact dvd_mul_left _ _
  obtain ⟨N,nfac⟩ := (cop2.pow_right (a-d)).dvd_of_dvd_mul_left (copT.dvd_of_dvd_mul_right allDiv)
  have oddB : Odd B := support_odd F (fun r hr => (prF r hr).1.odd_iff.mpr (prF r hr).2)
  have constantOdd : Odd (A*N) := nfac ▸ Ko.mul oddB
  have Nbound : N ≤ K*B := by rw [nfac]; exact Nat.le_mul_of_pos_left _ Apos
  refine ⟨v,N,(Nat.odd_mul.mp constantOdd).2,Nbound,?_⟩
  apply Nat.eq_of_mul_eq_mul_right Apos
  calc
    _ = (2^(a-d)*(K*B))*(∏r∈T,r) := eq
    _ = _ := by rw [nfac]; ring

/-- An explicit uniform horizon for solutions whose support above L is
a single divisibility path. The lower support may vary with the solution. -/
def tailHorizon (K L : ℕ) : ℕ :=
  let M := K*(L+1)^(L+1)
  max M ((Finset.range (M+1)).sup (fun t => (t*runBound t t.log2 (2*t)).log2))

theorem divisible_tail_source {a d u K L : ℕ} {F T : Finset ℕ}
    (ap : 0 < a) (da : d ≤ a) (Ko : Odd K)
    (lo : ∀r∈F,r ≤ L) (hi : ∀r∈T,L < r)
    (pr : ∀r∈F∪T,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏ r∈F∪T,(r+1))=2^(a-d)*K*(∏ r∈F∪T,r))
    (tail : T=∅ ∨ ∃ (n : ℕ) (p : ℕ→ℕ),T=(Finset.range (n+1)).image p ∧
      StrictMono p ∧ ∀i < n,p i ∣ p (i+1)+1) : a ≤ tailHorizon K L := by
  classical
  let M := K*(L+1)^(L+1)
  obtain ⟨v,N,No,nb,bal⟩ := absorb_prefix Ko (fun r hr q hq => (lo r hr).trans_lt (hi q hq)) pr source
  have sub : F⊆Finset.range (L+1) := fun r hr => Finset.mem_range.mpr (Nat.lt_succ_of_le (lo r hr))
  have count : F.card ≤ L+1 := by simpa using Finset.card_le_card sub
  have limit : N ≤ M := nb.trans (Nat.mul_le_mul_left K (calc
    (∏r∈F,r) ≤ ∏_∈F,(L+1) := Finset.prod_le_prod' (fun r hr => Nat.le_succ_of_le (lo r hr))
    _ = (L+1)^F.card := by simp
    _ ≤ (L+1)^(L+1) := Nat.pow_le_pow_right (Nat.zero_lt_succ _) count))
  rcases tail with rfl|⟨n,p,cov,mono,step⟩
  · simp only [Finset.prod_empty,Nat.mul_one] at bal
    have o : Odd (2^a+1) := by obtain ⟨m,h⟩ := dvd_pow_self 2 ap.ne'; exact ⟨m,by omega⟩
    have eq : 2^(u+v)*(2^a+1)=2^(a-d)*N := (Nat.mul_comm ..).trans bal
    have val := (OMA.Weight257SinglePath.two_part_unique o No eq).2
    have aMax : a ≤ N := by
      have pos : N≠0 := by obtain ⟨b,h⟩ := No; omega
      exact ((Nat.le_log2 pos).mpr (by rw [←val]; exact Nat.le_succ _)).trans (Nat.log2_le_self _)
    exact (aMax.trans limit).trans (le_max_left _ _)
  · have check := divisible_path_source ap da No (fun r hr => pr r (Finset.mem_union_right _ hr))
      bal cov mono step
    have member := Finset.mem_range.mpr (Nat.lt_succ_of_le limit)
    exact check.trans ((Finset.le_sup (f:=fun t => (t*runBound t t.log2 (2*t)).log2) member).trans (le_max_right _ _))

end OMA.Weight257MixedPath

namespace OMA.Weight257MixedPath

private theorem ordered_path (T : Finset ℕ)
    (adj : ∀x∈T,∀y∈T,x < y → (∀z∈T,x < z → y ≤ z) → x∣y+1) :
    T=∅ ∨ ∃ (n : ℕ) (p : ℕ→ℕ),T=(Finset.range (n+1)).image p ∧
      StrictMono p ∧ ∀i < n,p i ∣ p (i+1)+1 := by
  classical
  by_cases empty : T=∅
  · exact Or.inl empty
  right
  have size : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  let f := T.orderEmbOfFin rfl
  let p := fun i : ℕ => if h : i < T.card then f ⟨i,h⟩ else T.sup id+i+1
  have element {i : ℕ} (h : i < T.card) : p i∈T := by
    simp only [p,dif_pos h]
    exact T.orderEmbOfFin_mem rfl _
  have onto (x : ℕ) (hx : x∈T) : ∃(i : Fin T.card),p i=x := by
    have s : x∈Set.range f := by
      rw [show Set.range f=(↑T : Set ℕ) from T.range_orderEmbOfFin rfl]
      exact hx
    obtain ⟨i,eq⟩ := s
    exact ⟨i,by simpa [p,i.isLt] using eq⟩
  have inc : StrictMono p := by
    intro i j lt
    by_cases e1 : i < T.card
    · by_cases e2 : j < T.card
      · simp only [p,dif_pos e1,dif_pos e2]
        exact f.strictMono lt
      · simp only [p,dif_pos e1,dif_neg e2]
        have b : f ⟨i,e1⟩ ≤ T.sup id := Finset.le_sup (f:=id) (T.orderEmbOfFin_mem rfl _)
        omega
    · have e2 : ¬j < T.card := by omega
      simp only [p,dif_neg e1,dif_neg e2]
      omega
  refine ⟨T.card-1,p,?_,inc,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,eq⟩ := onto x hx
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have := i.isLt; omega),eq⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact element (by have := Finset.mem_range.mp hi; omega)
  · intro i hi
    apply adj _ (element (by omega)) _ (element (by omega)) (inc (Nat.lt_succ_self i))
    intro z hz bigger
    obtain ⟨j,rfl⟩ := onto z hz
    exact inc.monotone (by have := inc.lt_iff_lt.mp bigger; omega)

open scoped BigOperators

/-- Without any graph restriction, an exponent above the uniform bound
forces two consecutive residual primes above the prescribed threshold for
which the smaller prime fails to divide the successor of the larger. -/
theorem bounded_or_gap {a d u K L : ℕ} {U : Finset ℕ}
    (ap : 0 < a) (da : d ≤ a) (Ko : Odd K) (pr : ∀r∈U,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏ r∈U,(r+1))=2^(a-d)*K*(∏ r∈U,r)) :
    a ≤ tailHorizon K L ∨
    ∃ x∈U,∃ y∈U,L < x ∧ x < y ∧ ¬x∣y+1 ∧ ∀z∈U,x < z → y ≤ z := by
  classical
  by_cases small : a ≤ tailHorizon K L
  · exact Or.inl small
  right
  by_contra missing
  apply small
  let F := U.filter (fun t => t≤L)
  let T := U.filter (fun t => L < t)
  have union : F∪T=U := by
    ext r
    by_cases h : r ≤ L
    · simp [F,T,h,not_lt.mpr h]
    · simp [F,T,h,lt_of_not_ge h]
  apply divisible_tail_source (F:=F) (T:=T) ap da Ko
    (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
    (union ▸ pr) (union ▸ source)
  apply ordered_path
  intro x hx y hy lt close
  by_contra bad
  have x1 := Finset.mem_filter.mp hx
  have y1 := Finset.mem_filter.mp hy
  apply missing
  refine ⟨x,x1.1,y,y1.1,x1.2,lt,bad,?_⟩
  intro z hz xz
  exact close z (Finset.mem_filter.mpr ⟨hz,by omega⟩) xz

end OMA.Weight257MixedPath

open scoped BigOperators
namespace OMA.Weight257MixedPath

private theorem support_bound {a d u K : ℕ} {U : Finset ℕ}
    (pr : ∀r∈U,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r))
    {r : ℕ} (hr : r∈U) : r ≤ 2^a+1 := by
  let m := U.max' ⟨r,hr⟩
  have hm : m∈U := U.max'_mem _
  have pc := pr m hm
  have top (q : ℕ) (hq : q∈U) : q ≤ m := U.le_max' _ hq
  have cp : Nat.Coprime m (∏q∈U,(q+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply pc.1.coprime_iff_not_dvd.mpr
    intro hd
    by_cases eq : q=m
    · rw [eq] at hd
      exact pc.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl m)).mp hd)
    · have l := top q hq
      obtain ⟨x,hx⟩ := pc.1.odd_iff.mpr pc.2
      obtain ⟨y,hy⟩ := (pr q hq).1.odd_iff.mpr (pr q hq).2
      have h := Nat.le_of_dvd (Nat.zero_lt_succ q) hd
      omega
  have c2 : Nat.Coprime m 2 := pc.1.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.le_of_dvd (by decide : 0 < 2) h).not_gt pc.2)
  have product : m ∣ ∏q∈U,q := Finset.dvd_prod_of_mem (fun q => q) hm
  have div : m∣2^(a-d)*K*(∏q∈U,q) := dvd_mul_of_dvd_right product _
  rw [←source] at div
  have seed := (c2.pow_right u).dvd_of_dvd_mul_right (cp.dvd_of_dvd_mul_right div)
  exact (top r hr).trans (Nat.le_of_dvd (Nat.zero_lt_succ _) seed)

/-- In any fixed source family, bounded exponents are equivalent to the
existence of a uniform height beyond which successive support primes
always satisfy the edge divisibility condition. -/
theorem bounded_iff_eventual_divisibility {K : ℕ} (Ko : Odd K)
    (S : ℕ → Finset ℕ → Prop)
    (records : ∀a U,S a U → 0 < a ∧ (∀r∈U,r.Prime ∧ 2 < r) ∧
      ∃d u,d ≤ a ∧ (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r)) :
    (∃A,∀a U,S a U → a ≤ A) ↔ (∃L,∀a U,S a U →
      ∀x∈U,∀y∈U,L < x → x < y → (∀z∈U,x < z → y ≤ z) → x∣y+1) := by
  constructor
  · rintro ⟨A,ceiling⟩
    refine ⟨2^A+1,?_⟩
    intro a U h x hx y _ lim _ _
    obtain ⟨_,pr,d,u,_,eq⟩ := records a U h
    have top := support_bound pr eq hx
    have max := Nat.pow_le_pow_right (by decide : 0 < 2) (ceiling a U h)
    omega
  · rintro ⟨L,eventually⟩
    refine ⟨tailHorizon K L,?_⟩
    intro a U h
    obtain ⟨ap,pr,d,u,da,eq⟩ := records a U h
    rcases bounded_or_gap (L:=L) ap da Ko pr eq with ok|⟨x,hx,y,hy,lim,lt,nd,adj⟩
    · exact ok
    · exact False.elim (nd (eventually a U h x hx y hy lim lt adj))

/-- The raw dyadic equation of either 257 child at a fixed (j,w). -/
theorem residual_257_gap {a j u h L : ℕ} {U : Finset ℕ} (ap : 0 < a)
    (da : (257^j).log2 ≤ a) (oh : Odd h) (pr : ∀r∈U,r.Prime ∧ 2 < r)
    (source : (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-(257^j).log2)*257^j*h*(∏r∈U,r)) :
    a ≤ tailHorizon (257^j*h) L ∨
    ∃ x∈U,∃ y∈U,L < x ∧ x < y ∧ ¬x∣y+1 ∧ ∀z∈U,x < z → y ≤ z := by
  apply bounded_or_gap ap da (((by decide : Odd (257:ℕ)).pow (n:=j)).mul oh) pr
  simpa only [Nat.mul_assoc] using source

end OMA.Weight257MixedPath

#print axioms OMA.Weight257MixedPath.divisible_path_source
#print axioms OMA.Weight257MixedPath.divisible_tail_source
#print axioms OMA.Weight257MixedPath.bounded_or_gap
#print axioms OMA.Weight257MixedPath.bounded_iff_eventual_divisibility
#print axioms OMA.Weight257MixedPath.residual_257_gap
