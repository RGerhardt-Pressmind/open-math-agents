import PurePrimeRayEuler

/-! A denominator- and initial-prime bound for detecting a missed dyadic interval. -/
namespace OMA.PrimeRayEuler
open Finset Function
set_option maxHeartbeats 2300000

def gapHorizon (q B : ℕ) : ℕ:=B+(q*(2*B)^B)*B

private theorem single_power {B r d e : ℕ} (d1 : B<2^d*r) (d2 : 2^d*r≤2*B)
    (e1 : B<2^e*r) (e2 : 2^e*r≤2*B) : d=e:=by
  have stop {i j : ℕ} (low : B<2^i*r) (high : 2^j*r≤2*B) : ¬i<j:=by
    intro lt
    have raise:=Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from lt))
    rw [pow_succ] at raise
    have ex : (2^i*2)*r=2*(2^i*r):=by ring
    omega
  exact Nat.le_antisymm (Nat.le_of_not_gt (stop e1 d2)) (Nat.le_of_not_gt (stop d1 e2))

/-- A finite segment suffices to contradict any proposed A/B. Its required
length is uniform in A and in the entire exponent sequence. -/
theorem finite_ray_gap (v t : ℕ→ℕ) (A B : ℕ) (big : 2<v 0)
    (prime : ∀i≤gapHorizon (v 0) B,(v i).Prime)
    (rise : ∀i j,i<j → j≤gapHorizon (v 0) B → v i<v j)
    (edge : ∀i<gapHorizon (v 0) B,v (i+1)+1=2^(t i)*v i) :
    ∃n≤gapHorizon (v 0) B,B*v n≤A*rayScale t n ∨ A*rayScale t n+B<B*v n:=by
  let H:=gapHorizon (v 0) B
  by_contra! windows
  have bp : 0<B:=by
    have w:=windows 0 (Nat.zero_le _)
    by_contra! zero
    simp [show B=0 by omega] at w
  have BH : B≤H:=Nat.le_add_right _ _
  let r (n : ℕ):=B*v n-A*rayScale t n
  have inside (n : ℕ) (hn : n≤H) : 0<r n ∧ r n≤B:=by
    have w:=windows n hn
    dsimp [r];omega
  have restore (n : ℕ) (hn : n≤H) : A*rayScale t n+r n=B*v n:=by
    have w:=windows n hn
    dsimp [r];omega
  have advance (n : ℕ) (hn : n<H) : r (n+1)+B=2^(t n)*r n:=by
    have eq : B*v (n+1)+B=2^(t n)*(B*v n):=by
      calc _=B*(v (n+1)+1):=by ring
           _=B*(2^(t n)*v n):=by rw [edge n hn]
           _=_:=by ring
    have prev:=congrArg (fun z=>2^(t n)*z) (restore n hn.le)
    rw [Nat.mul_add] at prev
    have cur:=restore (n+1) hn
    have fac : A*rayScale t (n+1)=2^(t n)*(A*rayScale t n):=by simp only [rayScale];ring
    omega
  have price (n : ℕ) (hn : n<H) : B<2^(t n)*r n ∧ 2^(t n)*r n≤2*B:=by
    rw [←advance n hn]
    have:=inside (n+1) hn
    omega
  have deterministic {i j : ℕ} (hi : i<H) (hj : j<H) (same : r i=r j) :
      t i=t j ∧ r (i+1)=r (j+1):=by
    have wi:=price i hi
    rw [same] at wi
    have eq:=single_power wi.1 wi.2 (price j hj).1 (price j hj).2
    exact ⟨eq,by have h:=advance i hi;rw [eq,same,←advance j hj] at h;omega⟩
  have highPrime (n : ℕ) (hn : n≤B) : v n≤v 0*(2*B)^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have lo : n<H:=by omega
      have powLe := (Nat.le_mul_of_pos_right (2^(t n)) (inside n lo.le).1).trans (price n lo).2
      have step:=edge n lo
      calc v (n+1) ≤ 2^(t n)*v n:=by omega
           _ ≤ (2*B)*(v 0*(2*B)^n):=Nat.mul_le_mul powLe (ih (by omega))
           _ = _:=by rw [pow_succ];ring
  let state (i : Fin (B+1)) : Fin B:=⟨r i-1,by
    have low : (i:ℕ)≤B:=Nat.le_of_lt_succ i.isLt
    have:=inside i (low.trans BH)
    omega⟩
  obtain ⟨i,j,ne,same⟩:=Fintype.exists_ne_map_eq_of_card_lt state (by simp)
  have il : (i:ℕ)≤B:=Nat.le_of_lt_succ i.isLt
  have jl : (j:ℕ)≤B:=Nat.le_of_lt_succ j.isLt
  have vals : r i=r j:=by
    have eq : r i-1=r j-1:=congrArg Fin.val same
    have ri:=inside i (il.trans BH)
    have rj:=inside j (jl.trans BH)
    omega
  have different : (i:ℕ)≠(j:ℕ):=fun h=>ne (Fin.ext h)
  have times : ∃N k,0<k ∧ N+k≤B ∧ r (N+k)=r N:=by
    rcases lt_or_gt_of_ne different with lt|lt
    · exact ⟨i,(j:ℕ)-i,by omega,by omega,by rw [show (i:ℕ)+((j:ℕ)-i)=(j:ℕ) by omega,vals]⟩
    · exact ⟨j,(i:ℕ)-j,by omega,by omega,by rw [show (j:ℕ)+((i:ℕ)-j)=(i:ℕ) by omega,vals]⟩
  obtain ⟨N,k,kp,last,found⟩:=times
  let q:=v N
  have smallN : N≤B:=by omega
  have smallQ : q≤v 0*(2*B)^B:=(highPrime N smallN).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) smallN))
  have accessible : N+q*k≤H:=Nat.add_le_add smallN (Nat.mul_le_mul smallQ (by omega))
  have equalR (z : ℕ) (hz : N+k+z≤H) : r (N+k+z)=r (N+z):=by
    induction z with
    | zero=>exact found
    | succ z ih=>exact (deterministic (by omega) (by omega) (ih (by omega))).2
  have equalT (z : ℕ) (hz : N+k+z<H) : t (N+k+z)=t (N+z):=
    (deterministic hz (by omega) (equalR z hz.le)).1
  have repeatT (b i : ℕ) (hb : b<q) (hI : i<k) : t (N+b*k+i)=t (N+i):=by
    induction b with
    | zero=>simp
    | succ b ih=>
      have ends : (b+1)*k+i<q*k:=by
        calc _ < (b+1)*k+k:=Nat.add_lt_add_left hI _
             _ = (b+1+1)*k:=by rw [Nat.add_mul (b+1) 1,one_mul]
             _ ≤ _:=Nat.mul_le_mul_right _ hb
      have algebra : N+(b+1)*k+i=N+k+(b*k+i):=by ring
      have bound : N+k+(b*k+i)<H:=by omega
      rw [algebra,equalT _ bound]
      simpa only [Nat.add_assoc] using ih (by omega)
  let w (j : ℕ):=v (N+j)
  let exp (j : ℕ):=t (N+j)
  have head : 2<w 0:=by
    by_cases zero:N=0
    · simpa [w,zero] using big
    · have nH:=smallN.trans BH
      exact big.trans (by simpa only [w,Nat.add_zero] using rise 0 N (by omega) nH)
  have eq0 : w 0=q:=by simp [w,q]
  have absurd:=varying_block w exp k kp head (fun j hj=>prime (N+j) (by rw [eq0] at hj;omega))
    (fun j hj bound=>by dsimp [w];apply rise <;> (try rw [eq0] at bound) <;> omega)
    (fun j hj=>edge (N+j) (by rw [eq0] at hj;omega))
  obtain ⟨b,hb,i,hi,bad⟩:=absurd
  rw [eq0] at hb
  apply bad
  have sameB:=repeatT b i hb hi
  simpa only [exp,Nat.add_assoc] using congrArg (fun z=>z%(w 0-1)) sameB

end OMA.PrimeRayEuler
#print axioms OMA.PrimeRayEuler.finite_ray_gap
