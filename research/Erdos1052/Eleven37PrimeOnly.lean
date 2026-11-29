import Eleven37SquareForest

/-! Exclusion of the square-index branch in all three original balances from #50486.H4. -/

/- Possible edge heights in the zero-odd-multiplier complement. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

theorem one_mod_three {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (no3 : ∀p∈S,¬3∣p+1) {p : ℕ} (m : p∈S) : p%3=1 := by
  have a : ¬3∣p := fun d => (pr p m).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p m).1).mp d).symm
  have b := no3 p m
  omega

theorem heights {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1) (pq : q.Prime)
    (q2 : q≠2) (qc : q%3=1) (edge : q∣p+1) :
    p+1=2*q ∨ p+1=8*q ∨ 14*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have even : Even (q*s) := by rw [←e];exact (pp.odd_of_ne_two p2).add_one
  have odd := pq.odd_of_ne_two q2
  have esm := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩;obtain ⟨w,hw⟩ := odd;omega)
  have eq3 := congrArg (fun v : ℕ => v%3) e
  change (p+1)%3=(q*s)%3 at eq3
  rw [Nat.add_mod,Nat.mul_mod,pc,qc] at eq3
  have smod : s%3=2 := by simpa using eq3.symm
  obtain ⟨k,ek⟩ := esm
  rcases (show s=2 ∨ s=8 ∨ 14 ≤ s by omega) with e2|e8|eh
  · left;rw [e,e2,mul_comm]
  · right;left;rw [e,e8,mul_comm]
  · right;right;rw [e,mul_comm 14 q];exact Nat.mul_le_mul_left q eh

theorem no_large_doubling {t : ℕ} (low : 16≤t) (residue : t%12=4) :
    ¬(64*2^t-51 : ℕ).Prime ∧ ¬(128*2^t-25 : ℕ).Prime := by
  have split : t=3*(t/3)+1 := by omega
  have value : 2^t ≡ 2 [MOD 7] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,pow_one] using ((show 2^3 ≡ 1 [MOD 7] by decide).pow (t/3)).mul_right 2
  have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lb
  have reject {n m : ℕ} (num : m≡n*2 [MOD 7]) (nn : m≤n*2^t) (large : 7<n*2^t-m) :
      ¬(n*2^t-m).Prime := by
    have d := (Nat.modEq_iff_dvd' nn).mp (num.trans (value.symm.mul_left n))
    intro prime
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) prime).mp d
    omega
  exact ⟨reject (by decide) (by omega) (by omega),reject (by decide) (by omega) (by omega)⟩

theorem height_room {p q k : ℕ} (pq : 2≤q) (pp : 2≤p) (kk : 2≤k) (high : k*q≤p+1) :
    (1+1/(q:ℚ))*B p + ((k:ℚ)-2)/(k*q) ≤ B q := by
  have qr : (2:ℚ)≤q := by exact_mod_cast pq
  have pr : (2:ℚ)≤p := by exact_mod_cast pp
  have kr : (2:ℚ)≤k := by exact_mod_cast kk
  have hr : (k:ℚ)*q≤p+1 := by exact_mod_cast high
  have qpos : (0:ℚ)<q := by linarith
  have kpos : (0:ℚ)<k := by linarith
  have qd : (0:ℚ)<q-1 := by linarith
  have pd : (0:ℚ)<p-1 := by linarith
  have ident : 1+1/(q:ℚ)=(q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) qd]
  let x : ℚ := (p:ℚ)+1-k*q
  let y : ℚ := (q:ℚ)-2
  let z : ℚ := (k:ℚ)-2
  have xn : 0≤x := by dsimp [x];linarith
  have yn : 0≤y := by dsimp [y];linarith
  have zn : 0≤z := by dsimp [z];linarith
  have px : (p:ℚ)=k*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have kz : (k:ℚ)=z+2 := by dsimp [z];ring
  apply sub_nonneg.mp
  rw [px,qy,kz]
  ring_nf
  positivity

theorem stop_room {q : ℕ} (pq : 2≤q) : 1+1/(q:ℚ)+1/q ≤ B q := by
  have h : (2:ℚ)≤q := by exact_mod_cast pq
  have p : (0:ℚ)<q := by linarith
  have d : (0:ℚ)<q-1 := by linarith
  unfold B
  field_simp
  nlinarith

end OMA.QSquare.OddSteps

/- A path estimate for the two smallest leaves; weights are expressed as
multiples of the common reciprocal source height. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

def deduction (T r : ℕ) : ℚ :=
  if r=2*T-1 ∨ r=4*T-3 then 27/128
  else if r=8*T-1 ∨ r=16*T-3 then 3/56
  else if r=32*T-25 then 3/128 else 0

def reduced (T r : ℕ) : ℚ := B r-deduction T r/T

theorem rows {T : ℕ} (big : 16≤T) :
    deduction T (2*T-1)=27/128 ∧ deduction T (4*T-3)=27/128 ∧
    deduction T (8*T-1)=3/56 ∧ deduction T (16*T-3)=3/56 ∧
    deduction T (32*T-25)=3/128 := by
  refine ⟨by simp [deduction],by simp [deduction],?_,?_,?_⟩ <;>
    unfold deduction <;> split_ifs <;> first | rfl | omega

private theorem deduction_pos (T r : ℕ) : 0≤deduction T r := by
  unfold deduction
  split_ifs <;> norm_num

theorem reduced_le (T r : ℕ) : reduced T r≤B r := sub_le_self _ (div_nonneg (deduction_pos T r) (by positivity))

private theorem rate {T q : ℕ} {c l h : ℚ} (hT : 0<(T:ℚ)) (hq : 0<(q:ℚ)) (positive : 0≤c)
    (bound : (q:ℚ)≤l*T) (enough : c*l≤h) : c/T≤h/q := by
  rw [div_le_div_iff₀ hT hq]
  have cost := mul_le_mul_of_nonneg_left bound positive
  have allowed := mul_le_mul_of_nonneg_right enough hT.le
  linarith only [cost,allowed,mul_assoc c l (T:ℚ)]

theorem terminal {T r : ℕ} (big : 16≤T) (p : 2≤r) : 1+1/(r:ℚ) ≤ reduced T r := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have hr : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have height (k : ℕ) (h : r≤k*T) : (r:ℚ)≤k*T := by exact_mod_cast h
  have h : deduction T r/T ≤ (1:ℚ)/r := by
    unfold deduction
    split
    · exact rate ht hr (by norm_num) (height 4 (by omega)) (by norm_num)
    · split
      · exact rate ht hr (by norm_num) (height 16 (by omega)) (by norm_num)
      · split
        · exact rate ht hr (by norm_num) (height 32 (by omega)) (by norm_num)
        · rw [zero_div];positivity
  unfold reduced
  linarith [stop_room p]

theorem edge {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (p2 : p≠2) (pc : p%3=1)
    (pq : q.Prime) (q2 : q≠2) (qc : q%3=1) (dv : q∣p+1) (off : p≠8*T-7)
    (stopE : ¬(64*T-51).Prime) (stopD2 : ¬(32*T-7).Prime) (stopD8 : ¬(128*T-25).Prime) :
    (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have qr : (0:ℚ)<q := by exact_mod_cast pq.pos
  have non := deduction_pos T p
  have n : 0≤deduction T p/(T:ℚ) := div_nonneg non ht.le
  have one : 1≤1+1/(q:ℚ) := by linarith [show (0:ℚ)≤1/q by positivity]
  have propagate : deduction T p/T ≤ (1+1/(q:ℚ))*(deduction T p/T) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one n
  have pay {h : ℚ} (gain : (1+1/(q:ℚ))*B p+h/q ≤ B q)
      (bill : (deduction T q-deduction T p)/T ≤ h/q) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    unfold reduced
    rw [mul_sub]
    rw [sub_div] at bill
    linarith only [gain,bill,propagate]
  have base := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step pq.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at base
  have carry (go : deduction T q≤deduction T p) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    apply pay (h:=0) (by simpa only [zero_div,add_zero] using base)
    rw [zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr go) ht.le
  have g8 (height : 8*q≤p+1) : (1+1/(q:ℚ))*B p+(3/4:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤8) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((8:ℚ)-2)/(8*q)=(3/4)/q by field_simp;ring] at z
  have g14 (height : 14*q≤p+1) : (1+1/(q:ℚ))*B p+(6/7:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤14) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((14:ℚ)-2)/(14*q)=(6/7)/q by field_simp;ring] at z
  have height (k : ℕ) (h : q≤k*T) : (q:ℚ)≤k*T := by exact_mod_cast h
  have spend {c l h : ℚ} (row : deduction T q=c) (cn : 0≤c) (size : (q:ℚ)≤l*T) (cost : c*l≤h)
      (gain : (1+1/(q:ℚ))*B p+h/q≤B q) : (1+1/(q:ℚ))*reduced T p≤reduced T q := by
    apply pay gain
    apply le_trans _ (rate ht qr cn size cost)
    rw [row]
    exact div_le_div_of_nonneg_right (sub_le_self _ non) ht.le
  obtain ⟨ra,rb,rc,rd,re⟩ := rows big
  have cases := heights pp p2 pc pq q2 qc dv
  by_cases a : q=2*T-1
  · rw [←a] at ra
    rcases cases with twice|eight|fourteen
    · have ep : p=4*T-3 := by omega
      exact carry (by rw [ra,ep,rb])
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g14 fourteen)
  by_cases b : q=4*T-3
  · rw [←b] at rb
    rcases cases with twice|eight|fourteen
    · exact (off (by omega)).elim
    · have ep : p=32*T-25 := by omega
      apply pay (g8 (by omega))
      rw [rb,ep,re]
      exact rate ht qr (by norm_num) (height 4 (by omega)) (by norm_num)
    · exact spend rb (by norm_num) (height 4 (by omega)) (by norm_num) (g14 fourteen)
  by_cases c : q=8*T-1
  · rw [←c] at rc
    rcases cases with twice|eight|fourteen
    · have ep : p=16*T-3 := by omega
      exact carry (by rw [rc,ep,rd])
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g14 fourteen)
  by_cases d : q=16*T-3
  · rw [←d] at rd
    rcases cases with twice|eight|fourteen
    · exact (stopD2 ((show p=32*T-7 by omega) ▸ pp)).elim
    · exact (stopD8 ((show p=128*T-25 by omega) ▸ pp)).elim
    · exact spend rd (by norm_num) (height 16 (by omega)) (by norm_num) (g14 fourteen)
  by_cases e : q=32*T-25
  · rw [←e] at re
    rcases cases with twice|eight|fourteen
    · exact (stopE ((show p=64*T-51 by omega) ▸ pp)).elim
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g14 fourteen)
  apply carry
  simpa [deduction,a,b,c,d,e] using non

end OMA.QSquare.OddSteps

/- All Mersenne roots after the two forced ones have exponent at least t+9.
In particular the potential root at t+7 is eliminated modulo five. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem roots_from_nine {t : ℕ} {L : Finset ℕ} (ht : 16≤t) (r12 : t%12=4) (r5 : t%5=3)
    (pr : ∀q∈L,q.Prime) (shapes : ∀q∈L,∃k : ℕ,q+1=2^k) (min : ∀q∈L,2^t<q)
    (off1 : 2^(t+1)-1∉L) (off3 : 2^(t+3)-1∉L) :
    (∏q∈L,B q)≤512*(2:ℚ)^t/(512*2^t-4) := by
  let N := 2^(t+9)-1
  have bigN : 4≤N := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at v
    dsimp [N];omega
  have index {q : ℕ} (m : q∈L) : N≤q := by
    obtain ⟨k,eq⟩ := shapes q m
    have range : t<k := by
      by_contra! n
      have v := Nat.pow_le_pow_right (by decide : 0<2) n
      have w := min q m
      omega
    have kp : k.Prime := by
      apply Nat.Prime.of_mersenne
      change (2^k-1).Prime
      rw [show 2^k-1=q by omega]
      exact pr q m
    have ko := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp d
      omega
    have k5 : ¬5∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) kp).mp d
      omega
    have one : k≠t+1 := fun e => off1 ((show 2^(t+1)-1=q by rw [e] at eq;omega) ▸ m)
    have three : k≠t+3 := fun e => off3 ((show 2^(t+3)-1=q by rw [e] at eq;omega) ▸ m)
    have seven : k≠t+7 := fun e => k5 (by omega)
    have kk : t+9≤k := by omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have sep (q : ℕ) (mq : q∈L) (p : ℕ) (mp : p∈L) (lt : q<p) : 2*q+1≤p := by
    obtain ⟨k,eq⟩ := shapes q mq
    obtain ⟨j,ep⟩ := shapes p mp
    have kj : k<j := by
      by_contra! no
      have v := Nat.pow_le_pow_right (by decide : 0<2) no
      omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    rw [pow_succ] at v;omega
  have ub := tail_bound L.card L N rfl bigN (fun _ m => index m) sep
  change (∏q∈L,B q)≤((N:ℚ)+1)/(N-3) at ub
  have nc : (N:ℚ)=512*2^t-1 := by
    dsimp [N]
    have pos : 0 < (2:ℕ)^(t+9) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add];norm_num;ring
  rwa [nc,show 512*(2:ℚ)^t-1+1=512*2^t by ring,show 512*(2:ℚ)^t-1-3=512*2^t-4 by ring] at ub

end OMA.QSquare.OddSteps

/- Rational comparison for the two forced Mersenne paths and all remaining roots. -/

namespace OMA.QSquare.OddSteps

theorem final_mass_bound {T K : ℚ} (ht : 1024 ≤ T) (hk : 1024 ≤ K) :
    (2*T/(2*T-2) - 27/(128*T)) * (8*T/(8*T-2) - 3/(56*T)) *
      (512*T/(512*T-4)) < K*(T+1)/(K*T+1) := by
  have d1 : 0 < 2*T-2 := by linarith
  have d2 : 0 < 8*T-2 := by linarith
  have d3 : 0 < 512*T-4 := by linarith
  have t0 : 0 < T := by linarith
  have k0 : 0 < K := by linarith
  rw [div_sub_div _ _ d1.ne' (by positivity : 128*T ≠ 0),
      div_sub_div _ _ d2.ne' (by positivity : 56*T ≠ 0),
      div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hk
  ring_nf
  positivity

end OMA.QSquare.OddSteps

/- The pure complementary forest has insufficient mass for a square index. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem no_square_forest {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (r12 : t%12=4)
    (r5 : t%5=3) (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : False := by
  obtain ⟨ma,_,mc,_⟩ := twin_leaves ht r12 far pr child unique no3 bulk
  obtain ⟨mb,_⟩ := first_parent ht r12 far pr child unique no3 bulk
  let T : ℕ := 2^t
  let A := 2^(t+1)-1
  let C := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ea : A=2*T-1 := by dsimp [A,T];rw [pow_add];norm_num;omega
  have ec : C=8*T-1 := by dsimp [C,T];rw [pow_add];norm_num;omega
  have ne : A≠C := by omega
  have off : 8*T-7∉S := missing_second_parent ht far ma mb mc bulk
  have d2 := blocked_next ht r12
  obtain ⟨e2,d8⟩ := no_large_doubling ht r12
  have step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*reduced T p ≤ reduced T q :=
    fun p m q v d => OddSteps.edge big (pr p m).1 (pr p m).2.1 (one_mod_three pr no3 m)
      (pr q v).1 (pr q v).2.1 (one_mod_three pr no3 v) d (fun e => off (e ▸ m)) e2 d2 d8
  obtain ⟨L,ls,shape,root,up⟩ := root_function pr child unique no3 (reduced T)
    (fun q m => OddSteps.terminal big (pr q m).1.two_le) step
  have ar : A∈L := root _ ma
  have cr : C∈L := root _ mc
  have aa : A∈L.erase C := mem_erase.mpr ⟨ne,ar⟩
  rw [←mul_prod_erase L (reduced T) cr,←mul_prod_erase (L.erase C) (reduced T) aa] at up
  let Y := (L.erase C).erase A
  have ysub : Y⊆L := (erase_subset ..).trans (erase_subset ..)
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  have old := roots_from_nine (L:=Y) ht r12 r5 (fun q m => (pr q (ls (ysub m))).1)
    (fun q m => shape q (ysub m)) (fun q m => min q (ls (ysub m)))
    (fun m => (mem_erase.mp m).1 rfl) (fun m => (mem_erase.mp (mem_of_mem_erase m)).1 rfl)
  have pos {q : ℕ} (m : q∈L) : 0≤reduced T q := by
    have w := OddSteps.terminal big (pr q (ls m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=Y) (fun q m => pos (ysub m)) (fun q _ => reduced_le T q)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans old) (pos ar)) (pos cr))
  obtain ⟨rowA,_,rowC,_,_⟩ := rows big
  have av : (A:ℚ)=2*T-1 := by rw [ea,Nat.cast_sub (by omega)];push_cast;ring
  have cv : (C:ℚ)=8*T-1 := by rw [ec,Nat.cast_sub (by omega)];push_cast;ring
  have valueA : reduced T A=2*(T:ℚ)/(2*T-2)-27/(128*T) := by
    rw [reduced,B,av,show deduction T A=27/128 by rwa [ea],div_div];ring
  have valueC : reduced T C=8*(T:ℚ)/(8*T-2)-3/(56*T) := by
    rw [reduced,B,cv,show deduction T C=3/56 by rwa [ec],div_div];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [valueA,valueC,TK] at all
  have re : ∀x y w : ℚ,y*(x*w)=x*y*w := by intros;ring
  rw [re] at all
  have tb : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (final_mass_bound tb far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare.OddSteps

/- An index whose nontrivial divisors consume the entire odd coefficient
is a prime. This result is independent of the three specific coefficients. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem normalized_square_impossible {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p)
    (residue : p%30=11) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    False := by
  have p2 : 2≤p := by omega
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  let S := R\X
  have sp : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠3 := fun q m => pr q (mem_sdiff.mp m).1
  obtain ⟨child,unique,no3,bulk⟩ := pure_data proper sp seed cy
  have largeD : 16≤8*d := by omega
  have modD : (8*d)%12=4 := by dsimp [d];omega
  have five : (8*d)%5=3 := by dsimp [d];omega
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  exact no_square_forest largeD modD five far sp child unique no3 bulk

theorem prime_index {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) : u.Prime := by
  rcases classify odd two scale oddG large pr eq full with prime|⟨p,pp,sq,rem,_,_,mers⟩
  · exact prime
  · subst u
    have min : 5<p := by
      by_contra! small
      rcases Thirteen43SmallSource.MersenneSieve.small_mersenne pp (by omega) mers with two|eleven
      · subst p
        exact (by decide : ¬Odd (2^2 : ℕ)) odd
      · omega
    obtain ⟨mod30,_⟩ := square_path odd min pp rem scale oddG large pr eq full
    exact (normalized_square_impossible odd min mod30 scale oddG large pr eq full).elim

end OMA.QSquare.OddSteps

/- The three original balances admit only a prime dyadic index. -/
namespace OMA.ElevenQIndices
open Finset

theorem prime_quotient {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    (a/8).Prime := by
  obtain ⟨u,n,hu,au,shift,whole⟩ := QNormalization.raw_h4 hq h8 ha bal
  have small : ∀q∈R,q.Prime ∧ q≠2 := fun q m => ⟨(pr q m).1,(pr q m).2.1⟩
  have pools : Odd (QNormalization.pool q) ∧ 1<QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have allocation : QIndex.Full (u:=u) R (QNormalization.pool q) (QNormalization.shift q) :=
    full hq hu shift small whole
  rw [show a/8=u by omega]
  exact QSquare.OddSteps.prime_index hu (by omega) shift pools.1 pools.2 pr whole allocation

theorem prime_only_classification {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    ∃p : ℕ,p.Prime ∧ 53≤p ∧ a=8*p ∧
      (∀r : ℕ,r.Prime → r∣2^a+1 → r=257 ∨ 32*p∣r-1) := by
  let p := a/8
  have pp : p.Prime := prime_quotient hq h8 ha pr bal
  have au : a=8*p := by dsimp [p];omega
  have odd : Odd p := ⟨a/16,by dsimp [p];omega⟩
  have floor := Eleven37Terminal.sieve_prime_floor pp odd (show Odd 1 by decide)
    (by simpa only [mul_one] using au) sieve
  refine ⟨p,pp,floor,au,?_⟩
  intro r rp dv
  by_cases eq : r=257
  · exact Or.inl eq
  · exact Or.inr (Eleven37Terminal.raw_terminal au (Or.inl rfl) pp odd rp eq dv).1

end OMA.ElevenQIndices
#print axioms OMA.QSquare.OddSteps.prime_index
#print axioms OMA.ElevenQIndices.prime_quotient
#print axioms OMA.ElevenQIndices.prime_only_classification
