import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Small successors of the first supplier of 127 in the three q = 47 residual balances. -/
namespace OMA.FortySevenChain
open Finset

def smallSources : Finset ℕ := {761,1523,7873,9397,15493,18287,18541}
def smallSeconds : Finset ℕ := {13697,6091,9137,18793}
def smallLinks : Finset (ℕ × ℕ) := {(761,13697),(1523,6091),(1523,9137),(9397,18793)}
private def allSmall : List ℕ := [761,1523,7873,9397,15493,18287,18541,13697,6091,9137,18793]
private def banned : List ℕ := [5,7,11,13,17,19]

private theorem stats {t : ℕ} (ht : t∈allSmall) :
    761≤t ∧ t≠257 ∧ (32∣t-1 → t=7873 ∨ t=13697) := by
  simp only [allSmall,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem first_known : smallSources ⊆ allSmall.toFinset := by decide
private theorem second_known : smallSeconds ⊆ allSmall.toFinset := by decide
private theorem link_target {t z : ℕ} (m : (t,z)∈smallLinks) : z∈smallSeconds := by
  simp only [smallLinks,mem_insert,mem_singleton,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

private theorem no_second_link {t z : ℕ} (m : t∈smallSeconds) : (t,z)∉smallLinks := by
  simp only [smallSeconds,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp [smallLinks]

private theorem no_seed {p t : ℕ} (prime : p.Prime) (floor : 53≤p) (ht : t∈allSmall)
    (pt : t.Prime) (ord : ∀r : ℕ, r.Prime → r∣(2^(8*p)+1)/257 → r=257 ∨ 32*p∣r-1) :
    ¬ t∣(2^(8*p)+1)/257 := by
  intro d
  obtain ⟨_,off,possible⟩ := stats ht
  have step := (ord t pt d).resolve_left off
  have div32 : 32∣t-1 := dvd_trans (dvd_mul_right 32 p) step
  rcases possible div32 with rfl|rfl
  · have pp : p∣246 := (Nat.mul_dvd_mul_iff_left (by decide : 0<32)).mp step
    have m := Nat.mem_primeFactors.mpr ⟨prime,pp,(by decide : 246≠0)⟩
    rw [show (246:ℕ).primeFactors=({2,3,41}:Finset ℕ) by decide +kernel] at m
    simp only [mem_insert,mem_singleton] at m
    omega
  · have pp : p∣428 := (Nat.mul_dvd_mul_iff_left (by decide : 0<32)).mp step
    have m := Nat.mem_primeFactors.mpr ⟨prime,pp,(by decide : 428≠0)⟩
    rw [show (428:ℕ).primeFactors=({2,107}:Finset ℕ) by decide +kernel] at m
    simp only [mem_insert,mem_singleton] at m
    have fixed : p=107 := by omega
    subst p
    exact (by decide +kernel : ¬13697∣(2^(8*107)+1)/257) d

private theorem no_banned {K n a g : ℕ} {S : Finset ℕ}
    (pr : ∀r∈S,127<r ∧ r.Prime)
    (good : (banned.all fun d => decide (¬d∣g))=true)
    (bal : K*2^n*(∏r∈S,(r+1))=2^a*g*(∏r∈S,r))
    {z : ℕ} (hz : z∈S) {d : ℕ} (hd : d∈banned) : ¬d∣z+1 := by
  have info : d.Prime ∧ 2<d ∧ d≤19 := by
    simp only [banned,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  intro dz
  have lhs := dvd_mul_of_dvd_right (dz.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hz)) (K*2^n)
  rw [bal] at lhs
  rcases info.1.dvd_mul.mp lhs with left|prod
  · rcases info.1.dvd_mul.mp left with two|factor
    · have := Nat.le_of_dvd (by decide : 0<2) (info.1.dvd_of_dvd_pow two)
      omega
    · exact (of_decide_eq_true (List.all_eq_true.mp good d hd)) factor
  · obtain ⟨x,hx,dx⟩ := (info.1.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp prod
    obtain ⟨large,px⟩ := pr x hx
    rcases (Nat.dvd_prime px).mp dx with one|same <;> omega

private theorem provider {p n g t : ℕ} {S : Finset ℕ} (prime : p.Prime) (floor : 53≤p)
    (ord : ∀r : ℕ,r.Prime → r∣(2^(8*p)+1)/257 → r=257 ∨ 32*p∣r-1)
    (pr : ∀r∈S,127<r ∧ r.Prime)
    (bal : ((2^(8*p)+1)/257)*2^n*(∏r∈S,(r+1))=2^(8*p+1)*g*(∏r∈S,r))
    (tm : t∈S) (known : t∈allSmall) : ∃z∈S,t<z ∧ t∣z+1 := by
  obtain ⟨big,pt⟩ := pr t tm
  have d := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x) tm) (2^(8*p+1)*g)
  rw [←bal] at d
  have free : ¬t∣((2^(8*p)+1)/257)*2^n := by
    intro h
    rcases pt.dvd_mul.mp h with seed|two
    · exact no_seed prime floor known pt ord seed
    · have := Nat.le_of_dvd (by decide : 0<2) (pt.dvd_of_dvd_pow two)
      omega
  have prod := (pt.dvd_mul.mp d).resolve_left free
  obtain ⟨z,hz,dz⟩ := (pt.prime.dvd_finsetProd_iff (fun x : ℕ => x+1)).mp prod
  obtain ⟨zbig,zp⟩ := pr z hz
  have odd : z%2=1 := Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  have even : 2∣z+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have cop : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two pt).mpr (by omega)
  have mul := Nat.le_of_dvd (Nat.succ_pos z) (cop.mul_dvd_of_dvd_of_dvd even dz)
  exact ⟨z,hz,by omega,dz⟩

private theorem sum_blocks_761 {S : Finset ℕ} (total : (∑r∈S,(r+1).factorization 3)=2)
    (hq : 761∈S) (hz : 13697∈S) : False := by
  let A : Finset ℕ := {761,13697}
  have sub : A⊆S := by
    intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r : ℕ => (r+1).factorization 3)
    sub (by intros; exact Nat.zero_le _)
  have value : (∑r∈A,(r+1).factorization 3)=3 := by decide +kernel
  rw [value,total] at small
  omega


private def row (t k w : ℕ) :=
  let z := t*k-1
  decide (30000≤z ∨ (t,z)∈smallLinks ∨ z=0 ∨ (1<w ∧ w<z ∧ w∣z) ∨ (w∈banned ∧ w∣z+1))

private def evidence : ℕ → Array ℕ
  | 761 => #[0,2,3,2,17,5,5,7,3,2,5,11,23,13,7,5,5,17,0,19,5,7,11,2,7,5,13,2,7,2,5,2,3,11,17,5,5,2,19,13]
  | 1523 => #[0,2,3,2,0,5,0,7,3,2,5,11,5,13,7,5,7,17,79,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 7873 => #[0,2,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 9397 => #[0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 15493 => #[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 18287 => #[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 18541 => #[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 13697 => #[0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 6091 => #[0,2,13,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 9137 => #[0,2,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 18793 => #[0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => #[]

private theorem certified {t : ℕ} (known : t∈allSmall) :
    (List.range 40).all (fun k => row t k ((evidence t)[k]?.getD 0))=true := by
  simp only [allSmall,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem small_link {t z : ℕ} (known : t∈allSmall) (zp : z.Prime)
    (dvd : t∣z+1) (small : z<30000) (free : ∀d∈banned,¬d∣z+1) : (t,z)∈smallLinks := by
  have lower := (stats known).1
  obtain ⟨k,hk⟩ := dvd
  have bound : k∈List.range 40 := by
    have := Nat.mul_le_mul_right k lower
    exact List.mem_range.mpr (by omega)
  have entry := List.all_eq_true.mp (certified known) k bound
  unfold row at entry
  dsimp only at entry
  rw [show t*k-1=z by omega] at entry
  rcases of_decide_eq_true entry with far|hit|zero|⟨one,lt,d⟩|⟨ban,d⟩
  · omega
  · exact hit
  · exact (zp.ne_zero zero).elim
  · rcases (Nat.dvd_prime zp).mp d with h|h <;> omega
  · exact (free _ ban d).elim

/-- Every small second supplier belongs to the four-pair table, and every
supplier of such a second prime belongs to the range starting at 30000. -/
def Chain (S : Finset ℕ) (b : ℕ) (options : Finset ℕ) : Prop :=
  (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
    (30000≤q ∨ q∈options ∧ (∃z∈S,q<z ∧ q∣z+1) ∧
      ∀z∈S,q∣z+1 → 30000≤z ∨
        (q,z)∈smallLinks ∧ (b=2 → (q,z)≠(761,13697)) ∧
        (∃w∈S,z<w ∧ z∣w+1) ∧ (∀w∈S,z∣w+1 → 30000≤w))) ∧
  ∃w∈S,30000≤w

private theorem chains {p n g b : ℕ} {S options : Finset ℕ}
    (prime : p.Prime) (floor : 53≤p)
    (ord : ∀r : ℕ,r.Prime → r∣(2^(8*p)+1)/257 → r=257 ∨ 32*p∣r-1)
    (pr : ∀r∈S,127<r ∧ r.Prime)
    (bal : ((2^(8*p)+1)/257)*2^n*(∏r∈S,(r+1))=2^(8*p+1)*g*(∏r∈S,r))
    (good : (banned.all fun d => decide (¬d∣g))=true)
    (total : (∑r∈S,(r+1).factorization 3)=b) (opts : options⊆smallSources)
    (supply : ∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧ (30000≤q ∨ q∈options)) :
    Chain S b options := by
  obtain ⟨q,hq,dq,unique,far|hit⟩ := supply
  · exact ⟨⟨q,hq,dq,unique,Or.inl far⟩,q,hq,far⟩
  have known := List.mem_toFinset.mp (first_known (opts hit))
  have existsZ := provider prime floor ord pr bal hq known
  have step {z : ℕ} (hz : z∈S) (dv : q∣z+1) (notfar : z<30000) :=
    small_link known (pr z hz).2 dv notfar (fun _ hm => no_banned pr good bal hz hm)
  have next {z : ℕ} (hz : z∈S) (pair : (q,z)∈smallLinks) :
      (b=2 → (q,z)≠(761,13697)) ∧ (∃w∈S,z<w ∧ z∣w+1) ∧ (∀w∈S,z∣w+1 → 30000≤w) := by
    have zlist := link_target pair
    have zknown := List.mem_toFinset.mp (second_known zlist)
    refine ⟨?_,provider prime floor ord pr bal hz zknown,?_⟩
    · intro b2 same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact sum_blocks_761 (total.trans b2) hq hz
    · intro w hw d
      by_contra! short
      have imp := small_link zknown (pr w hw).2 d short (fun _ hm => no_banned pr good bal hw hm)
      exact no_second_link zlist imp
  refine ⟨⟨q,hq,dq,unique,Or.inr ⟨hit,existsZ,?_⟩⟩,?_⟩
  · intro z hz dvd
    by_cases large : 30000≤z
    · exact Or.inl large
    · have pair := step hz dvd (Nat.lt_of_not_ge large)
      exact Or.inr ⟨pair,next hz pair⟩
  · obtain ⟨z,hz,_,dvd⟩ := existsZ
    by_cases large : 30000≤z
    · exact ⟨z,hz,large⟩
    · have result := next hz (step hz dvd (Nat.lt_of_not_ge large))
      obtain ⟨w,hw,_,div⟩ := result.2.1
      exact ⟨w,hw,result.2.2 w hw div⟩

theorem h2_chain (p : ℕ) (S : Finset ℕ) :
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ))) → Chain S 2 ({761,1523,9397,15493} : Finset ℕ) := by
  dsimp only
  intro prime floor ord pr bal _ total supply
  exact chains prime floor ord (fun x hx => ⟨(pr x hx).1,(pr x hx).2.1⟩) bal
    (by decide +kernel) total (by decide) supply


theorem h3_chain (p : ℕ) (S : Finset ℕ) :
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=4 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) → Chain S 4 ({761,1523,15493,18287,18541} : Finset ℕ) := by
  dsimp only
  intro prime floor ord pr bal _ total supply
  exact chains prime floor ord (fun x hx => ⟨(pr x hx).1,(pr x hx).2.1⟩) bal
    (by decide +kernel) total (by decide) supply


theorem h4_chain (p : ℕ) (S : Finset ℕ) :
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) → Chain S 2 ({761,1523,7873,18541} : Finset ℕ) := by
  dsimp only
  intro prime floor ord pr bal _ total supply
  exact chains prime floor ord (fun x hx => ⟨(pr x hx).1,(pr x hx).2.1⟩) bal
    (by decide +kernel) total (by decide) supply

end OMA.FortySevenChain
#print axioms OMA.FortySevenChain.h2_chain
#print axioms OMA.FortySevenChain.h3_chain
#print axioms OMA.FortySevenChain.h4_chain
