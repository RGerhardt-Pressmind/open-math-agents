import Eleven37PrimeIndices

/-! The two smallest Mersenne leaves and the first non-doubling step
in the square-index branch of the three balances from #50486.H4. -/

/- A forced break in the first four possible doubling steps decreases the
standard path upper bound by 1/(32T), with T=2^t. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def B (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

def initialNodes (T : ℕ) : Finset ℕ := {2*T-1,4*T-3,8*T-7,16*T-15}

def discount (T : ℕ) : ℚ := 1/(32*(T:ℚ))

def modified (T q : ℕ) : ℚ := B q - if q∈initialNodes T then discount T else 0

theorem composite_fourth {t : ℕ} (floor : 16≤t) (residue : t%12=4) :
    ¬(32*2^t-31 : ℕ).Prime := by
  have split : t=12*(t/12)+4 := by omega
  have modT : 2^t ≡ 16 [MOD 13] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,show (2:ℕ)^4=16 by decide] using ((show 2^12 ≡ 1 [MOD 13] by decide).pow (t/12)).mul_right 16
  have modN := (show 31 ≡ 32*16 [MOD 13] by decide).trans (modT.symm.mul_left 32)
  have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at low
  have d := (Nat.modEq_iff_dvd' (show 31≤32*2^t by omega)).mp modN
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) h).mp d
  omega

private theorem two_or_four {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have odd := pq.odd_of_ne_two q2
  have even : Even (q*s) := by
    rw [←e]
    exact (pp.odd_of_ne_two p2).add_one
  have ev := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩; obtain ⟨w,hw⟩ := odd; omega)
  by_cases two : s=2
  · left; rw [e,two,mul_comm]
  · right
    have positive : 0<s := by
      by_contra! no
      have zero : s=0 := by omega
      simp [zero] at e
    obtain ⟨k,ek⟩ := ev
    have four : 4 ≤ s := by omega
    rw [e,mul_comm 4 q]
    exact Nat.mul_le_mul_left q four

private theorem initialNodes_size {T q : ℕ} (m : q∈initialNodes T) : q≤16*T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m
  omega

private theorem next_initialNodes {T q p : ℕ} (lo : 16≤T) (m : q∈initialNodes T)
    (twice : p+1=2*q) (blocked : ¬(32*T-31).Prime) (prime : p.Prime) : p∈initialNodes T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m ⊢
  by_contra no
  have : p=32*T-31 := by omega
  exact blocked (this ▸ prime)

private theorem small_delta {T q : ℕ} (pos : 2≤q) (m : q∈initialNodes T) :
    discount T ≤ 1/(2*(q:ℚ)) := by
  have le : (q:ℚ) ≤ 16*T := by exact_mod_cast initialNodes_size m
  have hi : (2:ℚ) ≤ q := by exact_mod_cast pos
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem terminal_room {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have hd : (0:ℚ)<q-1 := by linarith
  have hp : (0:ℚ)<q := by linarith
  unfold B
  field_simp
  nlinarith

private theorem step_room {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have h : 4*(q:ℚ)≤p+1 := by exact_mod_cast four
  have hd : (0:ℚ)<q-1 := by linarith
  have hn : (0:ℚ)<4*q-2 := by linarith
  have hp : (0:ℚ)<p-1 := by linarith
  have qpos : (0:ℚ)<q := by linarith
  let x : ℚ := p+1-4*(q:ℚ)
  let y : ℚ := q-2
  have x0 : 0≤x := by dsimp [x];linarith
  have y0 : 0≤y := by dsimp [y];linarith
  have px : (p:ℚ)=4*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have ident : 1+1/(q:ℚ) = (q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hd]
  apply sub_nonneg.mp
  rw [px,qy]
  ring_nf
  positivity

theorem mod_le (T q : ℕ) : modified T q ≤ B q := by
  unfold modified discount
  have nn : (0:ℚ) ≤ 1/(32*T) := by positivity
  split <;> linarith

theorem terminal {T q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ) ≤ modified T q := by
  unfold modified
  split
  · have d := small_delta pos ‹_›
    linarith [terminal_room pos]
  · simpa [B] using one_add_le_B pos

theorem edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-31).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) :
    (1+1/(q:ℚ))*modified T p ≤ modified T q := by
  have scalar : 0≤1+1/(q:ℚ) := by positivity
  have original := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at original
  by_cases mq : q∈initialNodes T
  · rcases two_or_four pp p2 pq q2 dv with eq|height
    · have mp := next_initialNodes big mq eq block pp
      rw [modified,if_pos mp,modified,if_pos mq,mul_sub]
      have extra : discount T≤(1+1/(q:ℚ))*discount T := by
        calc discount T = 1*discount T := (one_mul _).symm
             _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (by unfold discount; positivity)
      linarith
    · have saved := step_room pq.two_le height
      have ds := small_delta pq.two_le mq
      have small := mul_le_mul_of_nonneg_left (mod_le T p) scalar
      rw [show modified T q=B q-discount T by simp [modified,mq]]
      linarith
  · rw [show modified T q=B q by simp [modified,mq]]
    exact (mul_le_mul_of_nonneg_left (mod_le T p) scalar).trans original

theorem height_options {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := two_or_four pp p2 pq q2 edge
theorem room_at_leaf {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := terminal_room pos
theorem room_on_edge {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := step_room pos four

end OMA.QSquare

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem final_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (32*T:ℚ)≠0 by positivity),div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- A path-product bound with the four-node saving. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Roots of the chosen forest are Mersenne primes. The discount is valid for
the whole forest even when different branches meet at a vertex. -/
theorem root_bound {t : ℕ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (first : 2^(t+1)-1∈S) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ 2^(t+1)-1∈R ∧
         mass S ≤ ∏q∈R,modified (2^t) q := by
  classical
  let T := 2^t
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have block := composite_fourth ht residue
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,modified T q :=  by
    apply path_bound g (modified T) S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact terminal (pr _ m).1.two_le
    · intro p m im; exact edge big block (pr p m).1 (pr p m).2.1 (pr (g p) im).1 (pr (g p) im).2.1 (hg p).1
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩

  refine ⟨R,rs,fun q m => shape m,mem_filter.mpr ⟨first,?_⟩,bound⟩
  intro m
  let v := 2^(t+1)-1
  have vp : 0 < (2:ℕ)^(t+1) := by positivity
  have e : v+1=2^(t+1) := by dsimp [v];omega
  have dvd : g v∣2^(t+1) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- All other Mersenne roots have prime exponents in a sparse high tail. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem sep {R : Finset ℕ} (shape : ∀q∈R,∃k : ℕ,q+1=2^k)
    {p q : ℕ} (mp : p∈R) (mq : q∈R) (lt : p<q) : 2*p+1≤q := by
  obtain ⟨k,ek⟩ := shape p mp
  obtain ⟨j,ej⟩ := shape q mq
  have small : k<j := by
    by_contra! n
    have := Nat.pow_le_pow_right (by decide : 0<2) n
    omega
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at le
  omega

private theorem prime_index {q k : ℕ} (shape : q+1=2^k) (pr : q.Prime) : k.Prime := by
  have eq : 2^k-1=q := by omega
  apply Nat.Prime.of_mersenne
  change (2^k-1).Prime
  rwa [eq]

theorem rest_bound {t : ℕ} {R S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (rs : R⊆S) (pr : ∀q∈S,q.Prime) (shapes : ∀q∈R,∃k : ℕ,q+1=2^k)
    (min : ∀q∈S,2^t<q) (off : 2^(t+3)-1∉S) :
    (∏q∈R.erase (2^(t+1)-1), B q) ≤
      (128*(2:ℚ)^t/(128*2^t-2))*(512*2^t/(512*2^t-4)) := by
  let U := R.erase (2^(t+1)-1)
  let tail := U.erase (2^(t+7)-1)
  let N := 2^(t+9)-1
  have hs : tail⊆R := (erase_subset ..).trans (erase_subset ..)
  have bigN : 4≤N := by
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at pw
    dsimp [N];omega
  have index {q : ℕ} (m : q∈tail) : N≤q := by
    obtain ⟨other,inU⟩ := mem_erase.mp m
    obtain ⟨first,inR⟩ := mem_erase.mp inU
    obtain ⟨k,eq⟩ := shapes q inR
    have range : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := min q (rs inR)
      omega
    have kp := prime_index eq (pr q (rs inR))
    have kodd := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun dv => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp dv
      omega
    have one : k≠t+1 := fun id => first (by rw [id] at eq;omega)
    have three : k≠t+3 := fun id => off ((show 2^(t+3)-1=q by rw [id] at eq;omega) ▸ rs inR)
    have seven : k≠t+7 := fun id => other (by rw [id] at eq;omega)
    have kk : t+9≤k := by omega
    have := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have small := tail_bound tail.card tail N rfl bigN (fun _ h => index h)
    (fun _ m _ n lt => sep shapes (hs m) (hs n) lt)
  change (∏q∈tail,B q)≤((N:ℚ)+1)/(N-3) at small
  have nc (b : ℕ) : ((2^(t+b)-1 : ℕ):ℚ)=(2:ℚ)^t*2^b-1 := by
    have hk : 0<(2:ℕ)^(t+b) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add]
  have sc : (N:ℚ)=512*2^t-1 := by dsimp [N];rw [nc];norm_num;ring
  rw [sc] at small
  have sn : 512*(2:ℚ)^t-1+1=512*2^t := by ring
  have sd : 512*(2:ℚ)^t-1-3=512*2^t-4 := by ring
  rw [sn,sd] at small
  have h7 : B (2^(t+7)-1)=128*(2:ℚ)^t/(128*2^t-2) := by
    rw [B,nc];norm_num;ring
  have hh : 1≤B (2^(t+7)-1) := by
    apply le_trans _ (one_add_le_B _)
    · have v : 0≤1/((2^(t+7)-1:ℕ):ℚ) := by positivity
      linarith
    · have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+7 by omega)
      norm_num at pw
      omega
  have nonneg : 0≤∏q∈tail,B q := by
    apply prod_nonneg
    intro p m
    have := index m
    have : (2:ℚ)≤p := by exact_mod_cast (show 2≤p by omega)
    unfold B
    apply div_nonneg <;> linarith
  have cut : (∏p∈U,B p)≤B (2^(t+7)-1)*(∏p∈tail,B p) := by
    by_cases m : 2^(t+7)-1∈U
    · exact le_of_eq (mul_prod_erase U B m).symm
    · dsimp [tail];rw [erase_eq_of_notMem m]
      change 0≤∏p∈U.erase (2^(t+7)-1),B p at nonneg
      rw [erase_eq_of_notMem m] at nonneg
      calc (∏p∈U,B p) = 1*(∏p∈U,B p) := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right hh nonneg
  apply cut.trans
  rw [←h7]
  exact mul_le_mul_of_nonneg_left small (by linarith)

end OMA.QSquare

/- The second Mersenne leaf of a square-index complement. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem large_vertices {t : ℕ} {K : ℚ} {S : Finset ℕ} (far : 1024≤K)
    (pr : ∀p∈S,p.Prime)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : ∀p∈S,2^t<p := by
  let T : ℚ := 2^t
  have tp : 0<T := by dsimp [T];positivity
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0≤K*T+1 := by nlinarith only [mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  intro p m
  by_contra! no
  have small : (p:ℚ) ≤ T := by dsimp [T];exact_mod_cast no
  have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).pos
  have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
  simp only [mass,prod_singleton] at low
  have inv := one_div_le_one_div_of_le pp small
  have id : (T+1)/T=1+1/T := by field_simp
  linarith

theorem twin_leaves {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime ∧ 2^(t+3)-1∈S ∧ (2^(t+3)-1).Prime := by
  have even : Even t := ⟨t/2,by omega⟩
  obtain ⟨first,mp⟩ := tail_forces_leaf ht even (by linarith : 4≤K) pr child unique no3 bulk
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  suffices second : 2^(t+3)-1∈S from ⟨first,mp,second,(pr _ second).1⟩
  by_contra none
  obtain ⟨R,sub,shape,mem,upper⟩ := root_bound ht residue pr child unique no3 first
  let T : ℕ := 2^t
  let M : ℕ := 2^(t+1)-1
  have massM : modified T M = 2*(T:ℚ)/(2*T-2)-1/(32*T) := by
    have largeT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
    have natM : M=2*T-1 := by dsimp [M,T];rw [pow_succ,mul_comm]
    have on : M∈initialNodes T := by simp [initialNodes,natM]
    have ratM : (M:ℚ)=2*T-1 := by rw [natM,Nat.cast_sub (by omega)];push_cast;ring
    rw [modified,if_pos on,B,ratM,discount]
    ring
  change mass S ≤ ∏q∈R,modified T q at upper
  have weigh := (mul_prod_erase R (modified T) mem).symm
  rw [weigh] at upper
  have posM : 0≤ modified T M := by
    have two : 2≤M := (pr M first).1.two_le
    have w := terminal (T:=T) two
    have v : 0≤1/(M:ℚ) := by positivity
    linarith
  have pos {q : ℕ} (m : q∈R.erase M) : 0≤ modified T q := by
    have w := terminal (T:=T) (pr q (sub (mem_of_mem_erase m))).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have basic := prod_le_prod (fun q h => pos h) (fun q _ => mod_le T q)
  have rest := rest_bound ht residue sub (fun p m => (pr p m).1) shape min none
  have up := upper.trans (mul_le_mul_of_nonneg_left (basic.trans rest) posM)
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at up
  change mass S≤ modified T M*(128*(T:ℚ)/(128*T-2)*(512*T/(512*T-4))) at up
  rw [massM,←mul_assoc] at up
  have tbound : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := up.trans_lt (final_window tbound far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- A root estimate for any potential satisfying the path inequalities. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem root_function {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (f : ℕ→ℚ) (stop : ∀p∈S,1+1/(p:ℚ)≤f p)
    (step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*f p≤f q) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ (∀j,2^j-1∈S → 2^j-1∈R) ∧
      mass S ≤ ∏q∈R,f q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,f q :=  by
    apply path_bound g f S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact stop p m
    · intro p m im; exact step p m (g p) im (hg p).1
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩

  refine ⟨R,rs,fun q m => shape m,?_,bound⟩
  intro j first
  refine mem_filter.mpr ⟨first,?_⟩
  intro m
  let v := 2^(j)-1
  have vp : 0 < (2:ℕ)^(j) := by positivity
  have e : v+1=2^(j) := by dsimp [v];omega
  have dvd : g v∣2^(j) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- Joint savings at the two forced roots when 4T-3 is absent. -/
namespace OMA.QSquare
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def saving (T q : ℕ) : ℚ :=
  if q=2*T-1 then 1/(4*(T:ℚ)) else if q=8*T-1 ∨ q=16*T-3 then 1/(32*(T:ℚ)) else 0

def adjusted (T q : ℕ) : ℚ := B q-saving T q

theorem blocked_next {t : ℕ} (ht : 16≤t) (residue : t%12=4) : ¬(32*2^t-7:ℕ).Prime := by
  have split : t=4*(t/4) := by omega
  have pc : 2^t ≡ 1 [MOD 5] := by
    conv_lhs => rw [split,pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have eq := (show 7 ≡ 32*1 [MOD 5] by decide).trans (pc.symm.mul_left 32)
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lo
  have d := (Nat.modEq_iff_dvd' (show 7≤32*2^t by omega)).mp eq
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) h).mp d
  omega

private theorem save_nonneg (T q : ℕ) : 0 ≤ saving T q := by
  unfold saving
  split <;> positivity

private theorem save_room {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : saving T q ≤ 1/(2*(q:ℚ)) := by
  have pos : (0:ℚ)<2*q := by exact_mod_cast (show 0<2*q by omega)
  unfold saving
  split
  · rename_i eq
    apply one_div_le_one_div_of_le pos
    exact_mod_cast (show 2*q≤4*T by omega)
  · split
    · rename_i eq
      apply one_div_le_one_div_of_le pos
      exact_mod_cast (show 2*q≤32*T by omega)
    · positivity

private theorem save_step {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (miss : p≠4*T-3)
    (block : ¬(32*T-7).Prime) (eq : p+1=2*q) : saving T q≤ saving T p := by
  by_cases one : q=2*T-1
  · exact (miss (by omega)).elim
  by_cases two : q=8*T-1
  · have poff : p≠2*T-1 := by omega
    have next : p=16*T-3 := by omega
    rw [saving,if_neg one,if_pos (Or.inl two),saving,if_neg poff,if_pos (Or.inr next)]
  by_cases three : q=16*T-3
  · have e : p=32*T-7 := by omega
    exact (block (e ▸ pp)).elim
  · have zero : saving T q=0 := by simp [saving,one,two,three]
    rw [zero]; exact save_nonneg T p

theorem adjusted_le (T q : ℕ) : adjusted T q≤B q := sub_le_self _ (save_nonneg T q)

theorem adjusted_terminal {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : 1+1/(q:ℚ)≤adjusted T q := by
  unfold adjusted
  linarith [save_room big q2,room_at_leaf q2]

theorem adjusted_edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-7).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) (miss : p≠4*T-3) :
    (1+1/(q:ℚ))*adjusted T p ≤ adjusted T q := by
  have lo : 0≤1+1/(q:ℚ) := by positivity
  rcases height_options pp p2 pq q2 dv with minimal|height
  · have old := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
    change (1+1/(q:ℚ))*B p≤B q at old
    have rule := save_step big pp miss block minimal
    have rest : saving T p ≤ (1+1/(q:ℚ))*saving T p := by
      calc saving T p = 1*saving T p := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (save_nonneg T p)
    unfold adjusted
    rw [mul_sub];linarith
  · have orig := room_on_edge pq.two_le height
    have d := save_room big pq.two_le
    have small := mul_le_mul_of_nonneg_left (adjusted_le T p) lo
    rw [show adjusted T q=B q-saving T q from rfl]
    linarith

end OMA.QSquare

/- Quantitative deficit when the parent 4T-3 is absent. -/

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem missing_parent_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(4*T))*(8*T/(8*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos8 : 0<8*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (4*T:ℚ)≠0 by positivity),
    div_sub_div (8*T) 1 pos8.ne' (show (32*T:ℚ)≠0 by positivity),
    div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- The first larger prime linked to M=2^(t+1)-1 must be 2M-1. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem first_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    4*2^t-3∈S ∧ (4*2^t-3).Prime := by
  obtain ⟨mf,_,ms,_⟩ := twin_leaves ht residue far pr child unique no3 bulk
  suffices m : 4*2^t-3∈S from ⟨m,(pr _ m).1⟩
  by_contra absent
  let T := (2:ℕ)^t
  let M := 2^(t+1)-1
  let P := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have em : M=2*T-1 := by dsimp [M,T]; rw [pow_add];norm_num;omega
  have ep : P=8*T-1 := by dsimp [P,T]; rw [pow_add];norm_num;omega
  have neq : M≠P := by omega
  have block := blocked_next ht residue
  obtain ⟨R,rs,shape,root,up⟩ := root_function pr child unique no3 (adjusted T)
    (fun q m => adjusted_terminal big (pr q m).1.two_le)
    (fun p m q v d => adjusted_edge big block (pr p m).1 (pr p m).2.1 (pr q v).1 (pr q v).2.1 d
      (fun e => absent (e ▸ m)))
  have mh : M∈R := root (t+1) mf
  have ph : P∈R := root (t+3) ms
  have mr : M∈R.erase P := mem_erase.mpr ⟨neq,mh⟩
  rw [←mul_prod_erase R (adjusted T) ph,←mul_prod_erase (R.erase P) (adjusted T) mr] at up
  have positive {q : ℕ} (m : q∈R) : 0≤adjusted T q := by
    have w := adjusted_terminal big (pr q (rs m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=(R.erase P).erase M)
    (fun q h => positive (mem_of_mem_erase (mem_of_mem_erase h))) (fun q _ => adjusted_le T q)
  have es : R.erase P⊆S.erase P := fun q h => mem_erase.mpr ⟨(mem_erase.mp h).1,rs (mem_of_mem_erase h)⟩
  have min := large_vertices far (fun q m => (pr q m).1) bulk
  have tail := rest_bound ht residue es (fun q m => (pr q (mem_of_mem_erase m)).1)
    (fun q m => shape q (mem_of_mem_erase m)) (fun q m => min q (mem_of_mem_erase m)) (notMem_erase _ _)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans tail) (positive mh)) (positive ph))
  have ratM : (M:ℚ)=2*T-1 := by rw [em,Nat.cast_sub (by omega)];push_cast;ring
  have ratP : (P:ℚ)=8*T-1 := by rw [ep,Nat.cast_sub (by omega)];push_cast;ring
  have am : adjusted T M=2*(T:ℚ)/(2*T-2)-1/(4*T) := by
    rw [adjusted,saving,if_pos em,B,ratM]
    ring
  have ap : adjusted T P=8*(T:ℚ)/(8*T-2)-1/(32*T) := by
    rw [adjusted,saving,if_neg (show P≠2*T-1 by omega),if_pos (Or.inl ep),B,ratP];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [ap,am,TK] at all
  have re : ∀x y z w : ℚ,y*(x*(z*w))=x*y*z*w := by intros;ring
  rw [re] at all
  have largeT : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (missing_parent_window largeT far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- The four smallest candidate terms already exceed the exact mass. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private lemma sum_below (S : Finset ℕ) :
    1+(∑p∈S,1/(p:ℚ))≤ mass S := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert p S off ih =>
    rw [sum_insert off]
    have cur : 0≤1/(p:ℚ) := by positivity
    have sumpos : 0≤∑q∈S,1/(q:ℚ) := sum_nonneg fun _ _ => by positivity
    have prod := mul_le_mul_of_nonneg_left ih (by linarith : 0≤1+1/(p:ℚ))
    change _ ≤ (∏q∈insert p S,(1+1/(q:ℚ)))
    rw [prod_insert off]
    nlinarith only [prod,mul_nonneg cur sumpos]

theorem missing_second_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (far : 1024≤K)
    (first : 2^(t+1)-1∈S) (par : 4*2^t-3∈S) (twin : 2^(t+3)-1∈S)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : 8*2^t-7∉S := by
  intro next
  let T := 2^t
  let a := 2*T-1
  let b := 4*T-3
  let c := 8*T-7
  let d := 8*T-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ma : a∈S := by dsimp [a,T];simpa only [pow_add,show (2:ℕ)^1=2 by decide,mul_comm 2] using first
  have md : d∈S := by dsimp [d,T];simpa only [pow_add,show (2:ℕ)^3=8 by decide,mul_comm 8] using twin
  let C : Finset ℕ := {a,b,c,d}
  have sub : C⊆S := by
    intro p pm
    simp only [C,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl <;> assumption
  have low := (sum_below C).trans (mass_mono sub)
  have ab : a<b := by dsimp [a,b];omega
  have bc : b<c := by dsimp [b,c];omega
  have cd : c<d := by dsimp [c,d];omega
  have ha : a∉({b,c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hb : b∉({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hc : c∉({d} : Finset ℕ) := by simp only [mem_singleton];omega
  simp only [C,sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton] at low
  have posA : (0:ℚ)<a := by exact_mod_cast (show 0<a by dsimp[a];omega)
  have posB : (0:ℚ)<b := by exact_mod_cast (show 0<b by dsimp[b];omega)
  have posC : (0:ℚ)<c := by exact_mod_cast (show 0<c by dsimp[c];omega)
  have posD : (0:ℚ)<d := by exact_mod_cast (show 0<d by dsimp[d];omega)
  have ua : (1:ℚ)/(2*T)≤1/a := one_div_le_one_div_of_le posA (by exact_mod_cast (show a≤2*T by dsimp[a];omega))
  have ub : (1:ℚ)/(4*T)≤1/b := one_div_le_one_div_of_le posB (by exact_mod_cast (show b≤4*T by dsimp[b];omega))
  have uc : (1:ℚ)/(8*T)≤1/c := one_div_le_one_div_of_le posC (by exact_mod_cast (show c≤8*T by dsimp[c];omega))
  have ud : (1:ℚ)/(8*T)≤1/d := one_div_le_one_div_of_le posD (by exact_mod_cast (show d≤8*T by dsimp[d];omega))
  have posT : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have sum : 1/(2*(T:ℚ))+1/(4*T)+1/(8*T)+1/(8*T)=1/T := by field_simp;ring
  have wide : 1+1/(T:ℚ)≤ mass S := by linarith only [low,ua,ub,uc,ud,sum]
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) posT.le) (by norm_num)
  have bad := mul_le_mul_of_nonneg_left wide scale.le
  have one : (K*(T:ℚ)+1)*(1+1/T)=K*(T+1)+(1+1/T) := by field_simp
  rw [one,bulk] at bad
  nlinarith only [bad,one_div_pos.mpr posT]

end OMA.QSquare

/- Consequences of simultaneous primality for the square index modulo thirty. -/
namespace OMA.QSquare

theorem mod_thirty {p : ℕ} (min : 5<p) (prime : p.Prime) (rem3 : p%3=2)
    (first : (8*p+1).Prime) (third : (8*p+3).Prime) (parent : (4*2^(8*p)-3 : ℕ).Prime) :
    p%30=11 := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have five {n : ℕ} (pr : n.Prime) (less : 5<n) : ¬5∣n := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dv
    omega
  have a := five prime min
  have c := five first (by omega)
  have d := five third (by omega)
  have two : p%5≠2 := by
    intro mod5
    have split : 8*p=10*((8*p)/10)+6 := by omega
    have power : 2^(8*p) ≡ 9 [MOD 11] := by
      conv_lhs => rw [split,pow_add,pow_mul]
      have step := ((show 2^10 ≡ 1 [MOD 11] by decide).pow ((8*p)/10)).mul_right (2^6)
      simpa only [one_pow,one_mul] using step.trans (by simpa only [one_pow,one_mul] using (show 2^6 ≡ 9 [MOD 11] by decide))
    have cong := (show 3≡4*9 [MOD 11] by decide).trans (power.symm.mul_left 4)
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*p by omega)
    norm_num at low
    have dv := (Nat.modEq_iff_dvd' (show 3≤4*2^(8*p) by omega)).mp cong
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) parent).mp dv
    omega
  have z : p%5≠0 := fun m => a (Nat.dvd_of_mod_eq_zero m)
  have three : p%5≠3 := fun m => c ⟨8*(p/5)+5,by omega⟩
  have four : p%5≠4 := fun m => d ⟨8*(p/5)+7,by omega⟩
  have rem5 : p%5=1 := by omega
  have table : ∀r : Fin 30,r.val%2=1 → r.val%3=2 → r.val%5=1 → r.val=11 := by decide +kernel
  let r : Fin 30 := ⟨p%30,Nat.mod_lt _ (by decide)⟩
  apply table r
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 2∣30)] using odd
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 3∣30)] using rem3
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 5∣30)] using rem5

end OMA.QSquare

/- Lift the twin Mersenne leaves from a dyadic forest to the normalized
source of a prime-square index. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

theorem pure_twins {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (residue : (8*d)%12=4) (gap : 10≤8*u-8*d)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime ∧ 2^(8*d+3)-1∈S ∧ (2^(8*d+3)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have far : (1024:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) gap
  apply twin_leaves (by omega : 16≤8*d) residue far pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

theorem square_twins {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (p2 : 2≤p)
    (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    (8*p+1).Prime ∧ (8*p+3).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧
      2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime := by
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
  obtain ⟨ma,pa,mb,pb⟩ := pure_twins d2 proper (show (8*d)%12=4 by dsimp [d];omega) gap
    (fun r m => pr r (mem_sdiff.mp m).1) seed cy
  exact ⟨Nat.Prime.of_mersenne pa,Nat.Prime.of_mersenne pb,(mem_sdiff.mp ma).1,pa,(mem_sdiff.mp mb).1,pb⟩

theorem pure_data {u d F : ℕ} {S : Finset ℕ} (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) ∧
    ((2:ℚ)^(8*u-8*d)*2^(8*d)+1)*mass S=2^(8*u-8*d)*(2^(8*d)+1) := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  refine ⟨child,unique,no3,?_⟩
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QSquare

/- The forced prime vertices and the missing second parent in the whole
denominator of the square-index source. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem source_cap {X : Finset ℕ} {D N : ℕ} (pr : ∀q∈X,q.Prime ∧ q≠2)
    (positive : 0<D) (bal : D*(∏q∈X,(q+1))=N*(∏q∈X,q)) {p : ℕ} (m : p∈X) : p≤D := by
  let x := X.max' ⟨p,m⟩
  have mx : x∈X := max'_mem _ _
  have xp := (pr x mx).1
  have hit : x∣D*(∏q∈X,(q+1)) := by
    rw [bal]
    exact (dvd_prod_of_mem (fun a : ℕ => a) mx).mul_left N
  rcases xp.dvd_mul.mp hit with seed|link
  · exact (le_max' _ p m).trans (Nat.le_of_dvd positive seed)
  · obtain ⟨q,mq,dv⟩ := xp.prime.exists_mem_finset_dvd link
    have large := two_mul_le xp (pr x mx).2 (pr q mq).1 (pr q mq).2 dv
    have small : q≤x := le_max' _ q mq
    have xpos := xp.two_le
    omega

theorem square_path {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p) (prime : p.Prime)
    (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    p%30=11 ∧ (8*p+1).Prime ∧ (8*p+3).Prime ∧
    2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧ 2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime ∧
    4*2^(8*p)-3∈R ∧ (4*2^(8*p)-3).Prime ∧ 8*2^(8*p)-7∉R := by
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
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  obtain ⟨ma,pa,mb,pb⟩ := twin_leaves largeD modD far sp child unique no3 bulk
  obtain ⟨mh,ph⟩ := first_parent largeD modD far sp child unique no3 bulk
  have noC := missing_second_parent largeD far ma mh mb bulk
  have ia := Nat.Prime.of_mersenne pa
  have ib := Nat.Prime.of_mersenne pb
  have modp := mod_thirty min prime residue ia ib ph
  refine ⟨modp,ia,ib,(mem_sdiff.mp ma).1,pa,(mem_sdiff.mp mb).1,pb,(mem_sdiff.mp mh).1,ph,?_⟩
  intro bad
  change 8*2^(8*d)-7∈R at bad
  by_cases before : 8*2^(8*d)-7∈X
  · have seedD : 257*part d=2^(8*d)+1 := by rw [pw];exact part_eq od
    have width := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*d by omega)
    norm_num at width
    have cap := source_cap (fun q m => ⟨(pr q (sub m)).1,(pr q (sub m)).2.1⟩)
      (show 0<part d by omega) bx before
    omega
  · exact noC (mem_sdiff.mpr ⟨bad,before⟩)

end OMA.QSquare

/- A bounded coefficient in c*256^p ≡ h modulo a vertex precludes
that vertex from dividing the square-index seed. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem no_seed_shift {p r c h : ℕ} (co : c*256^p ≡ h [MOD r]) (cp : 0<c)
    (cmax : c≤256) (hmax : h≤256) (high : 2*256^p<r) : ¬r∣(256^p)^p+1 := by
  intro div
  have multi : r ∣ c^p*((256^p)^p+1) := div.mul_left _
  have idem : (c*256^p)^p+c^p=c^p*((256^p)^p+1) := by rw [mul_pow];ring
  rw [←idem] at multi
  have cong := (co.pow p).add_right (c^p)
  have hit := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr multi))
  have hc := Nat.pow_le_pow_left cmax p
  have hh := Nat.pow_le_pow_left hmax p
  have pos : 0<h^p+c^p := by have hp := Nat.pow_pos cp (n:=p);omega
  have lower := Nat.le_of_dvd pos hit
  omega

theorem large_parents {p G n : ℕ} {R : Finset ℕ} (p2 : 2≤p) (odd : Odd (p^2))
    (pr : ∀q∈R,q.Prime ∧ q≠2) (bal : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q))
    (first : 4*2^(8*p)-3∈R) (second : 2^(8*p+3)-1∈R) (missing : 8*2^(8*p)-7∉R) :
    (∃q∈R,(4*2^(8*p)-3)∣q+1 ∧ 16*2^(8*p)-13≤q) ∧
    (∃q∈R,(2^(8*p+3)-1)∣q+1 ∧ 16*2^(8*p)-3≤q) := by
  let T := 256^p
  have td : 2^(8*p)=T := by dsimp [T];rw [pow_mul];rfl
  have largeT : 16≤T := by
    rw [←td]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*p by omega)
  have sd : 2^(8*p+3)=8*T := by rw [pow_add,td];norm_num;ring
  rw [td] at first missing ⊢
  rw [sd] at second ⊢
  have carrier : ∀r∈R,¬r∣T^p+1 → ∃q∈R,r∣q+1 := by
    intro r mr no
    have off : ¬r∣part (p^2) := by
      intro d
      apply no
      have full := d.mul_left 257
      rw [part_eq odd] at full
      simpa [T,pow_two,pow_mul] using full
    have hit : r∣part (p^2)*(∏q∈R,(q+1)) := by
      rw [bal]
      exact (dvd_prod_of_mem (fun x : ℕ => x) mr).mul_left _
    exact (pr r mr).1.prime.exists_mem_finset_dvd (((pr r mr).1.dvd_mul.mp hit).resolve_left off)
  have mod1 : 4*T ≡ 3 [MOD 4*T-3] := ((Nat.modEq_iff_dvd' (show 3≤4*T by omega)).mpr (dvd_refl _)).symm
  have mod2 : 8*T ≡ 1 [MOD 8*T-1] := ((Nat.modEq_iff_dvd' (show 1≤8*T by omega)).mpr (dvd_refl _)).symm
  have off1 := no_seed_shift (p:=p) mod1 (by decide) (by decide) (by decide) (by change 2*T<4*T-3;omega)
  have off2 := no_seed_shift (p:=p) mod2 (by decide) (by decide) (by decide) (by change 2*T<8*T-1;omega)
  obtain ⟨a,ma,ea⟩ := carrier _ first off1
  obtain ⟨b,mb,eb⟩ := carrier _ second off2
  refine ⟨⟨a,ma,ea,?_⟩,⟨b,mb,eb,?_⟩⟩
  · rcases height_options (pr a ma).1 (pr a ma).2 (pr _ first).1 (pr _ first).2 ea with equal|four
    · exact (missing ((show a=8*T-7 by omega) ▸ ma)).elim
    · omega
  · have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ second).1 (pr _ second).2
      (pr b mb).1 (pr b mb).2 eb
    omega

end OMA.QSquare

/- Restrictions on the prime-square branch of the three original product
equations involving 37 and 31. -/
namespace OMA.ElevenQIndices
open Finset

theorem square_forest_classification {a q : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a % 16 = 8) (ha : 262 ≤ a)
    (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ r ≠ 3)
    (bal : (2^a+1)*2^27*(q+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*q)*(∏ r ∈ R,r)) :
    ∃ p : ℕ, p.Prime ∧ 53 ≤ p ∧
      (a=8*p ∨ (a=8*p^2 ∧ 1024≤p ∧ p%3=2 ∧ p%30=11 ∧
        (8*p+1).Prime ∧ (8*p+3).Prime ∧
        2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧
        2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime ∧
        4*2^(8*p)-3∈R ∧ (4*2^(8*p)-3).Prime ∧ 8*2^(8*p)-7∉R ∧
        (∃r∈R,(4*2^(8*p)-3)∣r+1 ∧ 16*2^(8*p)-13≤r) ∧
        (∃r∈R,(2^(8*p+3)-1)∣r+1 ∧ 16*2^(8*p)-3≤r))) ∧
      (∀r : ℕ,r.Prime → r∣2^a+1 → r=257 ∨ 32*p∣r-1) := by
  obtain ⟨p,pp,floor,shape,divisors⟩ := classification hq h8 ha sieve pr bal
  refine ⟨p,pp,floor,?_,divisors⟩
  rcases shape with base|⟨sq,high,res,_,_,_⟩
  · exact Or.inl base
  · obtain ⟨u,n,hu,au,shift,whole⟩ := QNormalization.raw_h4 hq h8 ha bal
    have same : u=p^2 := by omega
    subst u
    have small : ∀q∈R,q.Prime ∧ q≠2 := fun q m => ⟨(pr q m).1,(pr q m).2.1⟩
    have pools : Odd (QNormalization.pool q) ∧ 1<QNormalization.pool q := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> decide
    have allocation : QIndex.Full (u:=p^2) R (QNormalization.pool q) (QNormalization.shift q) :=
      full hq hu shift small whole
    obtain ⟨rem30,i1,i3,m1,b1,m3,b3,near,nearprime,off⟩ :=
      QSquare.square_path hu (by omega) pp res shift pools.1 pools.2 pr whole allocation
    obtain ⟨up1,up3⟩ := QSquare.large_parents (by omega : 2≤p) hu small whole near m3 off
    exact Or.inr ⟨sq,high,res,rem30,i1,i3,m1,b1,m3,b3,near,nearprime,off,up1,up3⟩

end OMA.ElevenQIndices
#print axioms OMA.ElevenQIndices.square_forest_classification
