import Eleven37SquareForest

/-! Two distinct higher prime suppliers in the square-index branches of #50486.H4. -/

/- A common parent for both known branches would give too little mass. -/
namespace OMA.QSquare

theorem merged_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-1))*((4*T-2)/(4*T-3))*(8*T/(8*T-1))*(32*T/(32*T-2))*
      (128*T/(128*T-2))*(512*T/(512*T-4)) < K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have a : 0<2*T-1 := by linarith
  have b : 0<4*T-3 := by linarith
  have c : 0<8*T-1 := by linarith
  have d : 0<32*T-2 := by linarith
  have e : 0<128*T-2 := by linarith
  have f : 0<512*T-4 := by linarith
  have scale : 0<K*T+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) scale]
  apply sub_pos.mp
  rw [tx,ky];ring_nf;positivity

end OMA.QSquare

/- Removing the three known vertices creates at most one further root
when both odd edges enter the same parent. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem cut_roots {S : Finset ℕ} {A B' C z : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bmem : B'∈S) (zm : z∈S)
    (ab : A∣B'+1) (bz : B'∣z+1) (cz : C∣z+1) :
    ∃L⊆S\{A,B',C}, (∀r∈L.erase z,∃k : ℕ,r+1=2^k) ∧
      mass (S\{A,B',C}) ≤ ∏r∈L,B r := by
  classical
  let U := S\{A,B',C}
  have us : U⊆S := sdiff_subset
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := U.filter (fun r => g r∉U)
  have ls : L⊆U := fun _ m => (mem_filter.mp m).1
  have cp {p : ℕ} (m : p∈U) (im : g p∈U) : 2*g p≤p+1 :=
    two_mul_le (pr _ (us im)).1 (pr _ (us im)).2.1 (pr _ (us m)).1 (pr _ (us m)).2.1 (hg p).1
  have bound : mass U ≤ ∏q∈L,B q := by
    apply path_bound g B U.card U rfl (fun p m => (pr p (us m)).1.pos)
    · intro p m im;have := (pr _ (us im)).1.two_le;have := cp m im;omega
    · intro p m q n gp eq
      exact unique _ (pr _ (us gp)).1 (pr _ (us gp)).2.1 (pr _ (us gp)).2.2 p (us m) q (us n)
        (hg p).1 (eq ▸ (hg q).1)
    · intro p m;exact one_add_le_B (pr p (us m)).1.two_le
    · intro p m im;exact B_step (pr _ (us im)).1.two_le (cp m im)
  refine ⟨L,ls,?_,bound⟩
  intro p mp
  obtain ⟨nz,ml⟩ := mem_erase.mp mp
  have mu := ls ml
  have out := (mem_filter.mp ml).2
  have stop : g p=1 := by
    by_contra ne
    obtain ⟨gp,g2,_⟩ := (hg p).2.2.1 ne
    have g3 : g p≠3 := fun e => no3 p (us mu) (e ▸ (hg p).1)
    have gs := child _ gp g2 g3 p (us mu) (hg p).1
    have removed : g p∈({A,B',C} : Finset ℕ) := by
      by_contra no
      exact out (mem_sdiff.mpr ⟨gs,no⟩)
    have same {v : ℕ} (mv : v∈S) (ed : g p∣v+1) : p=v :=
      unique _ gp g2 g3 p (us mu) v mv (hg p).1 ed
    simp only [mem_insert,mem_singleton] at removed
    rcases removed with ga|gb|gc
    · have b := same bmem (ga ▸ ab)
      have : p∈({A,B',C} : Finset ℕ) := by simp [b]
      exact (mem_sdiff.mp mu).2 this
    · exact nz (same zm (gb ▸ bz))
    · exact nz (same zm (gc ▸ cz))
  obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
  have one : d=1 := by
    by_contra ne
    have prime := Nat.minFac_prime ne
    have div := Nat.minFac_dvd d
    have n2 : d.minFac≠2 := fun h => nd (h ▸ div)
    have bad := (hg p).2.1 stop _ prime n2 (id ▸ div.mul_left _)
    simp at bad
  exact ⟨k,by simpa [one] using id⟩

end OMA.QSquare

/- The two larger suppliers forced by the square-index forest are distinct. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem b_at_height {T z : ℕ} (big : 16≤T) (high : 32*T≤z) :
    B z ≤ 32*(T:ℚ)/(32*T-2) := by
  have lo : (16:ℚ)≤T := by exact_mod_cast big
  have hi : 32*(T:ℚ)≤z := by exact_mod_cast high
  have zs : (0:ℚ)<z-1 := by linarith
  have ts : (0:ℚ)<32*T-2 := by linarith
  have e1 : B z=1+2/((z:ℚ)-1) := by unfold B;field_simp;ring
  have e2 : 32*(T:ℚ)/(32*T-2)=1+2/(32*T-2) := by field_simp;ring
  have dif : (2:ℚ)/(z-1)≤2/(32*T-2) := div_le_div_of_nonneg_left (by norm_num) ts (by linarith)
  rw [e1,e2];linarith

theorem suppliers_distinct {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1))
    (ma : 2^(t+1)-1∈S) (mb : 4*2^t-3∈S) (mc : 2^(t+3)-1∈S) {z : ℕ} (mz : z∈S)
    (bz : (4*2^t-3)∣z+1) (cz : (2^(t+3)-1)∣z+1) : False := by
  let T : ℕ := 2^t
  let a := 2*T-1
  let b := 4*T-3
  let c := 8*T-1
  let F : Finset ℕ := {a,b,c}
  let U := S\F
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ea : 2^(t+1)-1=a := by dsimp [a,T];rw [pow_add];norm_num;omega
  have ec : 2^(t+3)-1=c := by dsimp [c,T];rw [pow_add];norm_num;omega
  rw [ea] at ma
  rw [ec] at mc cz
  change b∈S at mb
  change b∣z+1 at bz
  have ab : a<b := by dsimp [a,b];omega
  have bc : b<c := by dsimp [b,c];omega
  have subF : F⊆S := by
    intro x m
    simp only [F,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl <;>assumption
  have excludes_a : a∉U := fun m => (mem_sdiff.mp m).2 (by simp [F])
  have excludes_c : c∉U := fun m => (mem_sdiff.mp m).2 (by simp [F])
  have cop := (pr b mb).1.coprime_iff_not_dvd.mpr (fun dl => bc.ne ((Nat.prime_dvd_prime_iff_eq
    (pr b mb).1 (pr c mc).1).mp dl))
  have hit := cop.mul_dvd_of_dvd_of_dvd bz cz
  have mulb := Nat.le_of_dvd (Nat.succ_pos z) hit
  have bzlarge : 8≤b := by dsimp [b];omega
  have high : 32*T≤z := by have v := Nat.mul_le_mul_right c bzlarge; dsimp [c] at *;omega
  have abedge : a∣b+1 := ⟨2,by dsimp [a,b];omega⟩
  obtain ⟨L,ls,shape,lbound⟩ := cut_roots pr child unique no3 mb mz abedge bz cz
  change mass U≤∏p∈L,B p at lbound
  have prime {x : ℕ} (m : x∈U) : x.Prime := (pr x (mem_sdiff.mp m).1).1
  have mn := large_vertices far (fun x m => (pr x m).1) bulk
  have tail := rest_bound ht residue (R:=L.erase z) (S:=U) ((erase_subset ..).trans ls)
    (fun _ m => prime m) shape (fun _ m => mn _ (mem_sdiff.mp m).1) (ec ▸ excludes_c)
  rw [ea,erase_eq_of_notMem (show a∉L.erase z from fun h => excludes_a (ls (mem_of_mem_erase h)))] at tail
  have qpos {q : ℕ} (m : q∈L) : 0≤B q := by
    have q2 : (2:ℚ)≤q := by exact_mod_cast (prime (ls m)).two_le
    unfold B
    apply div_nonneg <;>linarith
  have bn : 1≤B z := by
    have w := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (pr z mz).1.two_le
    change 1+1/(z:ℚ)≤B z at w
    linarith [show (0:ℚ)≤1/z by positivity]
  have cut : (∏q∈L,B q)≤B z*(∏q∈L.erase z,B q) := by
    by_cases m : z∈L
    · exact le_of_eq (mul_prod_erase L B m).symm
    · rw [erase_eq_of_notMem m]
      calc (∏q∈L,B q) = 1*(∏q∈L,B q) := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right bn (prod_nonneg fun _ m => qpos m)
  have maxB := b_at_height big high
  have restNN : 0≤∏q∈L.erase z,B q := prod_nonneg (fun _ m => qpos (mem_of_mem_erase m))
  have allU := lbound.trans (cut.trans (mul_le_mul maxB tail restNN (by linarith)))
  have tk : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [tk] at allU
  have form : mass S=mass F*mass U := by
    unfold mass;rw [mul_comm];exact (prod_sdiff subF).symm
  have fac := mul_le_mul_of_nonneg_left allU (show 0≤ mass F from prod_nonneg (fun _ _ => by positivity))
  rw [←form] at fac
  have argA : (a:ℚ)=2*T-1 := by dsimp [a];rw [Nat.cast_sub (by omega)];push_cast;ring
  have argB : (b:ℚ)=4*T-3 := by dsimp [b];rw [Nat.cast_sub (by omega)];push_cast;ring
  have argC : (c:ℚ)=8*T-1 := by dsimp [c];rw [Nat.cast_sub (by omega)];push_cast;ring
  have bign : (16:ℚ)≤T := by exact_mod_cast big
  have positiveA : 0<2*(T:ℚ)-1 := by linarith
  have positiveB : 0<4*(T:ℚ)-3 := by linarith
  have positiveC : 0<8*(T:ℚ)-1 := by linarith
  have ha : a∉({b,c} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hb : b∉({c} : Finset ℕ) := by simp only [mem_singleton];omega
  have wa : 1+1/(a:ℚ)=2*T/(2*T-1) := by rw [argA];field_simp;ring
  have wb : 1+1/(b:ℚ)=(4*T-2)/(4*T-3) := by rw [argB];field_simp;ring
  have wc : 1+1/(c:ℚ)=8*T/(8*T-1) := by rw [argC];field_simp;ring
  have ff : mass F=(2*(T:ℚ)/(2*T-1))*((4*T-2)/(4*T-3))*(8*T/(8*T-1)) := by
    simp only [mass,F,prod_insert ha,prod_insert hb,prod_singleton,wa,wb,wc,mul_assoc]
  rw [ff] at fac
  rw [←mul_assoc,←mul_assoc] at fac
  have tb : (1024:ℚ)≤T := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := fac.trans_lt (merged_window tb far)
  rw [tk] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- The exclusion of a common supplier applies to the whole normalized
source, including the complementary allocation. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem small_source_cap {X : Finset ℕ} {D N : ℕ} (pr : ∀q∈X,q.Prime ∧ q≠2)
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

theorem no_shared_parent {R : Finset ℕ} {p n G b z : ℕ} (odd : Odd (p^2))
    (min : 5<p) (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b)
    (zm : z∈R) (za : (4*2^(8*p)-3)∣z+1) (zc : (2^(8*p+3)-1)∣z+1) : False := by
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
  have inside : z∈S := by
    by_contra no
    have zx : z∈X := by
      by_contra missing
      exact no (mem_sdiff.mpr ⟨zm,missing⟩)
    have seedD : 257*part d=2^(8*d)+1 := by rw [pw];exact part_eq od
    have width := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*d by omega)
    norm_num at width
    have upper := small_source_cap (fun q m => ⟨(pr q (sub m)).1,(pr q (sub m)).2.1⟩)
      (show 0<part d by omega) bx zx
    have lower := Nat.le_of_dvd (Nat.succ_pos z) za
    change 4*2^(8*d)-3≤z+1 at lower
    omega
  exact suppliers_distinct largeD modD far sp child unique no3 bulk ma mh mb inside za zc

end OMA.QSquare

/- The two higher suppliers are distinct in every original prime-square branch. -/
namespace OMA.ElevenQIndices
open Finset

theorem square_suppliers_distinct {a q p : ℕ} {R : Finset ℕ}
    (hq : q ∈ ({47,53,61} : Finset ℕ)) (h8 : a%16=8) (ha : 262≤a)
    (sieve : Eleven37Terminal.H4Sieve a)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r))
    (pp : p.Prime) (sq : a=8*p^2) :
    (∀r∈R,¬((4*2^(8*p)-3)∣r+1 ∧ (2^(8*p+3)-1)∣r+1)) ∧
    ∃r∈R,∃s∈R,r≠s ∧ (4*2^(8*p)-3)∣r+1 ∧ 16*2^(8*p)-13≤r ∧
      (2^(8*p+3)-1)∣s+1 ∧ 16*2^(8*p)-3 ≤ s := by
  obtain ⟨k,kp,_,shape,_⟩ := square_forest_classification hq h8 ha sieve pr bal
  rcases shape with first|⟨sk,high,rem,_,_,_,_,_,_,_,_,_,_,up1,up3⟩
  · have eq : k=p^2 := by omega
    have dv : p∣k := eq ▸ dvd_pow_self _ (by decide : 2≠0)
    have same := (Nat.prime_dvd_prime_iff_eq pp kp).mp dv
    have low : p<p^2 := by simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (by decide : 1<2)
    omega
  · have same : k=p := Nat.pow_left_injective (by decide : (2:ℕ)≠0) (show k^2=p^2 by omega)
    subst k
    obtain ⟨u,n,hu,au,shift,whole⟩ := QNormalization.raw_h4 hq h8 ha bal
    have uq : u=p^2 := by omega
    subst u
    have small : ∀q∈R,q.Prime ∧ q≠2 := fun q m => ⟨(pr q m).1,(pr q m).2.1⟩
    have pools : Odd (QNormalization.pool q) ∧ 1<QNormalization.pool q := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> decide
    have allocation : QIndex.Full (u:=p^2) R (QNormalization.pool q) (QNormalization.shift q) :=
      full hq hu shift small whole
    have nonmerge : ∀r∈R,¬((4*2^(8*p)-3)∣r+1 ∧ (2^(8*p+3)-1)∣r+1) :=
      fun r m h => QSquare.no_shared_parent hu (by omega) rem shift pools.1 pools.2 pr whole allocation m h.1 h.2
    obtain ⟨r,mr,er,lr⟩ := up1
    obtain ⟨s,ms,es,ls⟩ := up3
    exact ⟨nonmerge,r,mr,s,ms,fun same => nonmerge r mr ⟨er,same ▸ es⟩,er,lr,es,ls⟩

end OMA.ElevenQIndices
#print axioms OMA.ElevenQIndices.square_suppliers_distinct
