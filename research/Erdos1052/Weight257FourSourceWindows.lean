import Weight257No186

/-! Four single-source obstructions for the 607 branch of Erdős 1052, H3 of #53043.
The certificate method uses the public Weight257Window checker. The Y source at
1075 and 1201 requires 13 and 368 states. The X source at 1280 and 1778 requires
72 and 99. Numeric bounds are rounded outwards at 24 decimal places. Small
composite witnesses and all four exact raw-source reconstructions are checked by Lean.
-/
/- A common raw source adapter for the four 607 indices above 1000. The restored
fixed factors control the initial spent children. The single-source estimate is
the argument from OMA.Weight257Raw577, applied to either dyadic or odd source. -/
namespace OMA.Weight257FiniteSource
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 20000

private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0<T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
    mass Y * (((T:ℚ)+1)/(T:ℚ)) = (K:ℚ)/(T:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eqn
  push_cast at numer
  have pos : 0<∏p∈Y,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have nz : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have split : mass Y=(∏p∈Y,((p:ℚ)+1))/(∏p∈Y,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
    unfold A
    field_simp
  rw [split]
  field_simp [pos.ne',nz]
  linarith

private theorem window64 {Y : Finset ℕ} {T i k : ℕ} {g : ℚ}
    (pr : ∀p∈Y,p.Prime) (odd : ∀p∈Y,p≠2) (off : 257∉Y)
    (three : ∀p∈Y,¬3∣p+1 ∨ p=5)
    (large : 2^64≤T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0<T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤T := by exact_mod_cast large
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have factor := (factor_ratio pr tp eqn).trans scale
  have fLo : (1:ℚ)<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ tpos]; linarith
  have fHi : ((T:ℚ)+1)/(T:ℚ)≤(18446744073709551617/18446744073709551616:ℚ) := by
    rw [div_le_iff₀ tpos]
    linarith
  have pos : 0 < mass Y := prod_pos fun _ _ => by unfold A; positivity
  have low : g*((2:ℚ)^64/(2^64+1))≤ mass Y := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<18446744073709551617/18446744073709551616)).mp
    rw [mul_assoc, show (2:ℚ)^64/(2^64+1)*(18446744073709551617/18446744073709551616)=1 by norm_num,
      mul_one, ←factor]
    exact mul_le_mul_of_nonneg_left fHi pos.le
  have high : ∀S⊆Y,mass S<g := by
    intro S sub
    have mono : mass S≤ mass Y := prod_le_prod_of_subset_of_one_le sub
      (fun _ _ => by unfold A; positivity)
      (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine mono.trans_lt ?_
    rw [←factor]
    simpa using mul_lt_mul_of_pos_left fLo pos
  have only : ∀c : ℕ, c.Prime → c∣2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have eq2 : (2^0+1)*(T+1)*(∏p∈Y,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈Y,p) := by
    calc _ = 2*((T+1)*(∏p∈Y,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,odd p hp⟩) only eq2
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (high S hS).trans_le g2⟩,odd,low,high⟩

theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

theorem dyadic_scale {a d j : ℕ} (da : d≤a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

/-- Reinsert the exact fixed prime rows of one source. For an unknown prime,
the only usable fixed children are in O, since all the others already divide
some restored row. Any admissible mass-window certificate can then be used. -/
theorem exclude {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤p) → False)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1) (off : 607∉P)
    (core : ∀p∈F,p≤607 ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False := by
  let Y := P ∪ F
  have dis : Disjoint P F := disjoint_left.mpr (by
    intro p px pf
    have same := le_antisymm (core p pf).1 (pr p px).1
    exact off (same ▸ px))
  have eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_union dis,prod_union dis,shift,bare]
    calc _ = ((T+1)*2^u*(∏r∈P,(r+1)))*b := by ring
         _ = _ := (congrArg (fun n : ℕ => n*b) raw).trans (by ring)
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by
    rcases mem_union.mp hp with old|f
    · obtain ⟨n,prime,three⟩ := pr p old
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact (core p f).2
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p hp => (allp p hp).1) (fun p hp => (allp p hp).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p hp => (allp p hp).2.2.2)
      large eqn scale g2
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  apply cert model
  · refine ⟨sub,?_⟩
    intro p c hp hc dv
    rcases used c hc with done | ⟨q,hq,edge⟩
    · exact done
    · have cdata := (core c hc).2
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub hq) cdata.1 cdata.2.1 cdata.2.2.1 dv edge
      exact ((mem_sdiff.mp hp).2 (same ▸ hq)).elim
  · intro p hp
    obtain ⟨py,pf⟩ := mem_sdiff.mp hp
    have pp : p∈P := (mem_union.mp py).resolve_right pf
    have n := (pr p pp).1
    have ne : p≠607 := fun same => off (same ▸ pp)
    omega

end OMA.Weight257FiniteSource

/- The Y source at index 1075 has no support in its allowed mass interval.
The 13 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1075
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^1075:ℕ).log2+1)/257^1075
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1936712246444413621507739/1000000000000000000000000
private def ceilMass : ℚ := 193671224644441362161273/100000000000000000000000




private def total : Tree := (Tree.step 23186 440540 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,3,7,3,5,3,11,3,11] [(131071,(Tree.step 131072 591553 2 [3,0,3,0,3,7,3,0,3,13,7,3,3,11,3,11,3,11,3] [(263167,(Tree.step 263168 725552 2 [0,3,3,0,13,3,11,3,3,5,11,3,3,107] [(524287,(Tree.step 524288 839131 2 [3,0,3,5,3,107] [(528391,(Tree.step 528392 967734 2 [3,5,3,5,3] []))])),(528391,(Tree.step 528392 838714 2 [3,5,3] []))])),(524287,(Tree.step 524288 684677 2 [3,0,3,5,3] [(528391,(Tree.step 528392 788643 2 [3,5,3] []))])),(528391,(Tree.step 528392 684375 2 [3,5,3] []))])),(263167,(Tree.step 263168 533954 2 [0,3,3,0,13,3,11,3,11,107] [(524287,(Tree.step 524288 614612 2 [3,0,3,107] [(528391,(Tree.step 528392 703640 2 [3,5,3] []))])),(528391,(Tree.step 528392 614369 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 6 [607,223,19,7,5,3] [607,223] 608 total = true := by decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {607,223,19,7,5,3} {607,223}) (after : ∀p∈Y\{607,223,19,7,5,3},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 6 [607,223,19,7,5,3] [607,223] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1075

/- The Y source at index 1201 has no support in its allowed mass interval.
The 368 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1201
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^1201:ℕ).log2+1)/257^1201
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 592512057573572215058447/500000000000000000000000
private def ceilMass : ℚ := 237004823029428886036227/200000000000000000000000


private theorem step_result {lo hi : ℚ} {f m h l n : ℕ} {S O ws : List ℕ} {kids : List (ℕ×Tree)}
    (numeric : decide (Bounds lo hi S O f m h l) = true)
    (catalogue : (decide (h ≤ m) || rows (kids.map Prod.fst) (catalog O m h) ws) = true)
    (next : kids.all (fun z => validate lo hi n (z.1::S) (z.1::O.filter (fun q => ¬q∣z.1+1))
      (z.1+1) z.2) = true) : validate lo hi (n+1) S O f (.step m h l ws kids) = true := by
  simp only [validate,Bool.and_eq_true]
  exact ⟨⟨numeric,catalogue⟩,next⟩

private theorem all_step {α : Type} {f : α→Bool} {p : α} {l : List α}
    (hp : f p = true) (hl : l.all f = true) : (p::l).all f = true := by
  simp [hp,hl]

set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

private def node367 : Tree := (Tree.step 2113568 2536162 2 [] [])

private theorem checked367 : validate floorMass ceilMass 14 [2113567,223,31,7] [2113567,223,31] 2113568 node367 = true := by decide +kernel

private def node365 : Tree := (Tree.step 528392 3060853 2 [3,7,29,3,3,0,13,3,3,37,3,5,5,3,7,3,11,3] [(2113567,(Tree.step 2113568 3600669 2 [5,3] []))])

private theorem checked365 : validate floorMass ceilMass 14 [528391,223,31,7] [528391,223,31] 528392 node365 = true := by decide +kernel

private def node352 : Tree := (Tree.step 524288 3067477 2 [3,7,3,29,3,0,3,0,13,3,3,37,3,5,5,3,7,3,0,3] [(528391,(Tree.step 528392 4643192 2 [3,7,3,29,3,13,3,0,3,13,3,1567,3,37,3,0,3,5,3,5,3,17,7,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 5750267 2 [3,7,3,29,3,13,3,0,3,3,1567,37,3,0,5,3,3,17,3,5,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 7088816 2 [3,13,3,1567,3,0,3,17,5,3,3,29,3,47] [(4095037,(Tree.step 4095038 7616183 2 [3,13,3,17,3,29,3,47] []))])),(4095037,(Tree.step 4095038 6124161 2 [3,13,3,29,3] []))])),(2113567,(Tree.step 2113568 5579913 2 [3,13,3,1567,3,0,3,17,5,3,5,29,47] [(4095037,(Tree.step 4095038 5901572 2 [3,13,3,5,29,47] []))])),(4095037,(Tree.step 4095038 4883962 2 [3,13,3,5,29] []))])),(1048573,(Tree.step 1048574 3563946 2 [3,7,29,3,3,0,3,37,5,3,3,5,3,5] [(2113567,(Tree.step 2113568 4244158 2 [3,13,3,1567,3,0,3,17,5,3,3,47] [(4095037,(Tree.step 4095038 4444431 2 [3,13,3,3,47] []))]))])),(2113567,(Tree.step 2113568 3609039 2 [5,3] []))])

private theorem checked352 : validate floorMass ceilMass 14 [524287,223,31,7] [524287,223,31] 524288 node352 = true := by decide +kernel

private def node351 : Tree := (Tree.step 4095038 4459247 2 [3,13,3,3] [])

private theorem checked351 : validate floorMass ceilMass 13 [4095037,263167,223,31,7] [4095037,263167,223] 4095038 node351 = true := by decide +kernel

private def node349 : Tree := (Tree.step 2113568 5133491 2 [3,13,3,1567,3,0,3,17,5,3,3,47] [(4095037,(Tree.step 4095038 5429415 2 [3,13,3,3,47] []))])

private theorem checked349 : validate floorMass ceilMass 13 [2113567,263167,223,31,7] [2113567,263167,223,31] 2113568 node349 = true := by decide +kernel

private def node345 : Tree := (Tree.step 528392 7513930 2 [3,7,3,29,3,13,3,0,3,13,3,1567,3,37,3,0,3,5,3,17,5,3,17,3,7,3,5,3,3,23,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 9660534 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,17,3,5,3,3,23,3,7,29,3,47,3] [(4095037,(Tree.step 4095038 10667118 2 [3,47,13,3,3,7,17,3,3,7,29,3,47,3,17] []))])),(4095037,(Tree.step 4095038 8165341 2 [3,13,3,17,3,3,29] []))])

private theorem checked345 : validate floorMass ceilMass 13 [528391,263167,223,31,7] [528391,263167,223,31] 528392 node345 = true := by decide +kernel

private def node344 : Tree := (Tree.step 4095038 8208512 2 [3,13,3,17,3,3,5,17] [])

private theorem checked344 : validate floorMass ceilMass 12 [4095037,524287,263167,223,31,7] [4095037,524287,263167,223] 4095038 node344 = true := by decide +kernel

private def node342 : Tree := (Tree.step 2113568 9716155 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,17,3,5,3,3,23,3,7,5,3,47,3] [(4095037,(Tree.step 4095038 10734974 2 [3,47,13,3,3,7,17,3,3,7,5,3,47,3,17] []))])

private theorem checked342 : validate floorMass ceilMass 12 [2113567,524287,263167,223,31,7] [2113567,524287,263167,223,31] 2113568 node342 = true := by decide +kernel

private def node336 : Tree := (Tree.step 1048574 10991680 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,1567,3,37,3,1777,0,3,5,3,17,3,17,3,3,5,3,3,23,3,5,3,7,5,3,7] [(2113567,(Tree.step 2113568 15438211 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,3,17,3,5,5,3,0,3,23,3,3,7,3,7,47,3] [(4095037,(Tree.step 4095038 21088445 3 [3,47,3,13,3,0,3,7,3,17,3,3,5,3,7,3,3,7,3,47,3,5,17,3] [(16842751,(Tree.step 16842752 23560026 3 [3,5] []))])),(14157823,(Tree.step 14157824 14850914 2 [] []))])),(4095037,(Tree.step 4095038 12443908 2 [3,47,13,3,3,7,17,3,3,7,3,7,17] []))])

private theorem checked336 : validate floorMass ceilMass 12 [1048573,524287,263167,223,31,7] [1048573,263167,223,31] 1048574 node336 = true := by decide +kernel

private def node335 : Tree := (Tree.step 16842752 28329640 3 [3,3,83] [])

private theorem checked335 : validate floorMass ceilMass 11 [16842751,528391,524287,263167,223,31,7] [16842751,528391,524287,263167,223,31] 16842752 node335 = true := by decide +kernel

private def node333 : Tree := (Tree.step 16777184 26507543 3 [3,0,3,3,83] [(16842751,(Tree.step 16842752 29961662 3 [3,5,3,139,3,5,83] []))])

private theorem checked333 : validate floorMass ceilMass 11 [16777183,528391,524287,263167,223,31,7] [16777183,528391,263167,223,31] 16777184 node333 = true := by decide +kernel

private def node329 : Tree := (Tree.step 16316354 24717471 3 [3,0,3,0,83] [(16777183,(Tree.step 16777184 26144043 3 [3,0,3,83] [(16842751,(Tree.step 16842752 29793479 3 [3,5,3,139,83] []))])),(16842751,(Tree.step 16842752 28074330 3 [3,83] []))])

private theorem checked329 : validate floorMass ceilMass 11 [16316353,528391,524287,263167,223,31,7] [16316353,528391,524287,223] 16316354 node329 = true := by decide +kernel

private def node325 : Tree := (Tree.step 14157824 24930733 3 [3,0,3,3,0,83] [(16777183,(Tree.step 16777184 26382752 3 [3,0,3,3,83] [(16842751,(Tree.step 16842752 30082262 3 [3,83,5] []))])),(16842751,(Tree.step 16842752 28330605 3 [3,83,5] []))])

private theorem checked325 : validate floorMass ceilMass 11 [14157823,528391,524287,263167,223,31,7] [14157823,528391,524287,263167] 14157824 node325 = true := by decide +kernel

private def node321 : Tree := (Tree.step 4095038 31887928 3 [3,47,3,13,3,0,3,7,3,17,3,5,3,5,3,139,3,7,3,5,3,0,29,3,83,17,3] [(16777183,(Tree.step 16777184 34124459 3 [3,31,0,3,3,41,3,5,3,139,3,5,83,3,5,5] [(16842751,(Tree.step 16842752 39217787 3 [31,3,3,41,3,5,3,139,5,83,3,5,5,23] []))])),(16842751,(Tree.step 16842752 36467911 3 [31,3,3,41,3,5,3,139,5,3,83,3,5,23] []))])

private theorem checked321 : validate floorMass ceilMass 11 [4095037,528391,524287,263167,223,31,7] [4095037,528391,524287,263167,223] 4095038 node321 = true := by decide +kernel

private def node303 : Tree := (Tree.step 2113568 45554774 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,1567,3,23,3,3,1777,3,7,0,3,1607,3,3,17,3,5,17,3,5,3,139,5,3,0,3,3,23,3,5,3,7,3,5,0,3,5,3,0,3,0,29,3,83,3,17,47,3,5,3] [(4095037,(Tree.step 4095038 71051779 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,17,3,5,3,3,5,3,11,139,3,3,7,3,5,3,5,3,0,3,5,29,3,83,3,13,47,3,5,3,17,17,3,5,3] [(16777183,(Tree.step 16777184 82294306 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,3,83,3,13,5,3,17,5,3,5,3] [(16842751,(Tree.step 16842752 103994633 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,83,3,13,5,3,17,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 87549686 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,3,5,83,3,13,5,3,17,5,3,23,3] []))])),(14157823,(Tree.step 14157824 47551339 3 [3,31,0,3,3,41,3,3,5,0,3,83,3,5,3,5] [(16777183,(Tree.step 16777184 52702127 3 [3,31,0,3,3,41,3,3,5,83,3,5,3,5,5] [(16842751,(Tree.step 16842752 63150640 3 [31,3,3,41,3,5,83,3,5,3,5,3,5,23] []))])),(16842751,(Tree.step 16842752 56313009 3 [31,3,3,41,3,5,3,83,3,5,3,5,23] []))])),(16316353,(Tree.step 16316354 46833772 3 [3,31,0,3,3,41,3,5,3,139,0,3,83,3,5,3,5] [(16777183,(Tree.step 16777184 51822125 3 [3,31,0,3,3,41,3,5,3,139,83,3,5,3,5,5] [(16842751,(Tree.step 16842752 61971018 3 [31,3,3,41,3,5,3,3,11,139,3,83,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 55373104 3 [31,3,3,41,3,5,3,139,3,83,3,5,3,5,23] []))])),(16777183,(Tree.step 16777184 49927948 3 [3,31,0,3,3,41,3,3,7,3,5,3,139,3,5,3,5,3,83,3,17,5,3,5] [(16842751,(Tree.step 16842752 58768842 3 [31,3,3,41,3,3,7,3,5,3,3,11,139,3,5,5,3,5,3,83,3,17,5,3,5,23] []))])),(16842751,(Tree.step 16842752 53129250 3 [31,3,3,41,3,3,7,3,5,3,139,3,5,5,3,3,0,83,3,17,5,3,23] [(32505793,(Tree.step 32505794 52510063 3 [31,3,41,3,5,3,3,23] []))])),(32505793,(Tree.step 32505794 44633531 3 [31,3,41,3,5,3,3] []))])

private theorem checked303 : validate floorMass ceilMass 11 [2113567,528391,524287,263167,223,31,7] [2113567,528391,524287,263167,223,31] 2113568 node303 = true := by decide +kernel

private def node302 : Tree := (Tree.step 116916224 151512351 3 [7,3,743,3,3,8837,3,13,3,3,3,19,13,3] [])

private theorem checked302 : validate floorMass ceilMass 10 [116916223,1048573,528391,524287,263167,223,31,7] [116916223,1048573,528391,263167,31] 116916224 node302 = true := by decide +kernel

private def node298 : Tree := (Tree.step 16842752 220508807 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,3,19,3,7,3,8837,3,19,3,5,3,0,3,11,3,139,3,5,3,5,3,5,3,1787,5,3,13,3,3,5,3,19,83,3,13,3,17,3,19,5,3,13,5,3,23,3,0] [(116916223,(Tree.step 116916224 234793662 3 [7,3,743,3,3,8837,3,13,3,3,3,19,13,3,0,5] [(134742007,(Tree.step 134742008 248777716 3 [3,743,3,3,3,5] []))])),(134742007,(Tree.step 134742008 232798511 3 [3,743,3,23,3,3,3] []))])

private theorem checked298 : validate floorMass ceilMass 10 [16842751,1048573,528391,524287,263167,223,31,7] [16842751,1048573,528391,263167,223,31] 16842752 node298 = true := by decide +kernel

private def node282 : Tree := (Tree.step 16316354 194709005 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,5,3,0,3,11,3,139,3,5,83,3,13,3,3,5,3,13,5,3,0] [(16842751,(Tree.step 16842752 365719462 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,0,3,3,11,3,5,139,3,5,3,83,3,13,3,3257,3,5,5,3,13,3,5,3,0,3,23,3,0,3] [(116916223,(Tree.step 116916224 409936754 3 [7,3,3,23,743,3,3,11,3,3257,3,13,3,0,3,0,3,5] [(130530823,(Tree.step 130530824 459722051 3 [7,3,3,23,743,3,3,11,3,3257,3,13,3,0,3,5,5] [(134742007,(Tree.step 134742008 521020442 3 [3,3,23,743,3,3,11,3,3257,3,3,5,3,5,0] [(269484013,(Tree.step 269484014 558237566 3 [233,23,3,3,7,11,3,3257,3,3,83,5,3,3,3,5] []))]))])),(134742007,(Tree.step 134742008 457983708 3 [3,3,23,743,3,3,11,3,3257,3,3,3,5,0] [(269484013,(Tree.step 269484014 486493640 3 [23,3,11,3257,3,3] []))]))])),(130530823,(Tree.step 130530824 404831583 3 [7,3,3,23,743,3,3,11,3,5,3,3,3257,3,5,13,3,0,3,5] [(134742007,(Tree.step 134742008 451620983 3 [3,3,23,743,3,3,11,3,5,3,3,3257,3,5,3,5,0] [(269484013,(Tree.step 269484014 479320291 3 [23,3,11,5,3,17,3257,3,3,17] []))]))])),(134742007,(Tree.step 134742008 403482963 3 [3,3,23,743,3,3,11,3,5,3,3,3257,3,5,3,3,0] [(269484013,(Tree.step 269484014 425448466 3 [23,3,11,3257,3] []))]))])),(116916223,(Tree.step 116916224 207508202 3 [7,3,743,3,3,13,0] [(130530823,(Tree.step 130530824 220490396 3 [7,3,743,3,3,13] []))])),(130530823,(Tree.step 130530824 206095157 3 [7,3,743,3,3,13] []))])

private theorem checked282 : validate floorMass ceilMass 10 [16316353,1048573,528391,524287,263167,223,31,7] [16316353,1048573,528391,223] 16316354 node282 = true := by decide +kernel

private def node278 : Tree := (Tree.step 14157824 208777389 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,3,5,3,13,3,83,3,13,3,3,5,3,13,5,3,7] [(16842751,(Tree.step 16842752 414572177 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,13,3,3,5,83,3,13,3,3257,3,5,3,13,3,5,3,7,3,23,3,0,3] [(134742007,(Tree.step 134742008 463777084 3 [3,3,23,743,3,3,11,3,3,5,3,3257,3,3,3,5,0] [(269484013,(Tree.step 269484014 493035904 3 [23,3,11,5,3257,3,5] []))]))]))])

private theorem checked278 : validate floorMass ceilMass 10 [14157823,1048573,528391,524287,263167,223,31,7] [14157823,1048573,528391,263167] 14157824 node278 = true := by decide +kernel

private def node277 : Tree := (Tree.step 5001083 145031421 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,3,23,3,19,3,1777,3,7,3,8837,3,1607,3,19,3,17,3,5,3,0,3,5,3,11,3,139,3,5,3,0,3,5,3,23,3,5,3,1787,7,3,5,3,13,3,0,3,5,3,19,3,83,3,13,3,17,3,19,7,3,5,3,13,5,3] [(14157823,node278),(16316353,node282),(16842751,node298),(116916223,node302)])

private theorem checked277 : validate floorMass ceilMass 11 [1048573,528391,524287,263167,223,31,7] [1048573,528391,263167,223,31] 1048574 node277 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[1048573,528391,524287,263167,223,31,7]) (O:=[1048573,528391,263167,223,31]) (f:=1048574) (n:=10) (m:=5001083) (h:=145031421) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked278 (all_step checked282 (all_step checked298 (all_step checked302 rfl))))

private def node276 : Tree := (Tree.step 866827 25137978 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,3,5,3,17,3,5,3,17,3,5,7,3,5,3,0,3,23,3,3,5,3,7,3,0,0,3,5,3,0,11,3,29,3,83] [(1048573,node277),(2113567,node303),(4095037,node321),(14157823,node325),(16316353,node329),(16777183,node333),(16842751,node335)])

private theorem checked276 : validate floorMass ceilMass 12 [528391,524287,263167,223,31,7] [528391,524287,263167,223,31] 528392 node276 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[528391,524287,263167,223,31,7]) (O:=[528391,524287,263167,223,31]) (f:=528392) (n:=11) (m:=866827) (h:=25137978) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked277 (all_step checked303 (all_step checked321 (all_step checked325 (all_step checked329 (all_step checked333 (all_step checked335 rfl)))))))

private def node275 : Tree := (Tree.step 524288 7550472 2 [3,7,3,3,29,3,13,0,3,0,3,13,3,1567,3,37,3,0,3,5,3,17,5,3,17,3,7,3,5,3,3,23,107,3,5,3,0,3,5] [(528391,node276),(1048573,node336),(2113567,node342),(4095037,node344)])

private theorem checked275 : validate floorMass ceilMass 13 [524287,263167,223,31,7] [524287,263167,223,31] 524288 node275 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[524287,263167,223,31,7]) (O:=[524287,263167,223,31]) (f:=524288) (n:=12) (m:=524288) (h:=7550472) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked276 (all_step checked336 (all_step checked342 (all_step checked344 rfl))))

private def node274 : Tree := (Tree.step 263168 4239416 2 [0,3,7,3,3,29,3,13,3,0,3,0,3,3,13,3,1567,7,3,37,3,0,13,3,5,3,3,5,3,17,3,7,3,5,3,107,3,5,3] [(524287,node275),(528391,node345),(2113567,node349),(4095037,node351)])

private theorem checked274 : validate floorMass ceilMass 14 [263167,223,31,7] [263167,223,31] 263168 node274 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[263167,223,31,7]) (O:=[263167,223,31]) (f:=263168) (n:=13) (m:=263168) (h:=4239416) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked275 (all_step checked345 (all_step checked349 (all_step checked351 rfl))))

private def node273 : Tree := (Tree.step 2113568 4835944 2 [3,13,3,3,17,3,47] [])

private theorem checked273 : validate floorMass ceilMass 13 [2113567,253951,223,31,7] [2113567,253951,223] 2113568 node273 = true := by decide +kernel

private def node270 : Tree := (Tree.step 528392 7184196 2 [3,7,3,29,3,13,3,0,3,3,5,3,5,3,17,3,587,3,11,3,29] [(2113567,(Tree.step 2113568 9387946 2 [3,47,13,3,3,7,3,17,17,3,3,0,29,3,47,3] [(8126431,(Tree.step 8126432 9884417 2 [47,3,7,3,3] []))]))])

private theorem checked270 : validate floorMass ceilMass 13 [528391,253951,223,31,7] [528391,253951,223] 528392 node270 = true := by decide +kernel

private def node268 : Tree := (Tree.step 2113568 9445058 2 [3,47,13,3,3,7,3,17,17,3,3,0,5,3,47,3] [(8126431,(Tree.step 8126432 9947750 2 [47,3,7,3,3] []))])

private theorem checked268 : validate floorMass ceilMass 12 [2113567,524287,253951,223,31,7] [2113567,524287,253951,223] 2113568 node268 = true := by decide +kernel

private def node261 : Tree := (Tree.step 1048574 10743923 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,17,3,17,3,587,3,0,5,3,7] [(2113567,(Tree.step 2113568 15525224 2 [3,47,13,3,3,7,3,17,3,17,3,5,3,0,3,7,47,3] [(8126431,(Tree.step 8126432 19876253 3 [47,3,3,0,7,3,3,5,7,3,3,5,0] [(16252861,(Tree.step 16252862 20819240 3 [3,0,3,3,5] [(16842751,(Tree.step 16842752 23434255 3 [3,5] []))])),(16842751,(Tree.step 16842752 22324310 3 [3,5] []))]))])),(8126431,(Tree.step 8126432 11465773 2 [47,3,7,7] []))])

private theorem checked261 : validate floorMass ceilMass 12 [1048573,524287,253951,223,31,7] [1048573,253951,223] 1048574 node261 = true := by decide +kernel

private def node260 : Tree := (Tree.step 16842752 30323250 3 [3,5,3,139,83] [])

private theorem checked260 : validate floorMass ceilMass 11 [16842751,528391,524287,253951,223,31,7] [16842751,528391,524287,253951,223] 16842752 node260 = true := by decide +kernel

private def node258 : Tree := (Tree.step 16777184 28238844 3 [3,0,3,83] [(16842751,(Tree.step 16842752 32338745 3 [3,5,3,139,83] []))])

private theorem checked258 : validate floorMass ceilMass 11 [16777183,528391,524287,253951,223,31,7] [16777183,528391,253951,223] 16777184 node258 = true := by decide +kernel

private def node250 : Tree := (Tree.step 8126432 30246023 3 [47,3,3,0,7,3,3,5,5,3,139,3,0,3,83,0] [(16252861,(Tree.step 16252862 32485042 3 [3,0,3,5,3,139,0,83] [(16777183,(Tree.step 16777184 34994627 3 [3,31,0,3,3,41,3,5,3,139,83,3,37,5] [(16842751,(Tree.step 16842752 40720367 3 [31,3,3,41,3,5,3,139,83,3,37,5,23] []))])),(16842751,(Tree.step 16842752 37575520 3 [31,3,3,41,3,5,3,139,3,83,3,37,23] []))])),(16777183,(Tree.step 16777184 32410062 3 [3,0,3,5,3,139,83] [(16842751,(Tree.step 16842752 37482134 3 [31,3,3,41,3,5,3,139,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 34801113 3 [31,3,3,41,3,5,3,139,3,83,3,3,23] []))])

private theorem checked250 : validate floorMass ceilMass 11 [8126431,528391,524287,253951,223,31,7] [8126431,528391,524287,223] 8126432 node250 = true := by decide +kernel

private def node229 : Tree := (Tree.step 2113568 53446267 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,3,0,3,0,5,3,0,3,29,3,83,3,47,3,5,3] [(8126431,(Tree.step 8126432 69122365 3 [47,3,31,3,3,0,3,11,7,3,41,3,3,223,3,5,3,5,3,11,139,3,3,0,3,5,3,83,3,13,3,5,3,17,0,3,0] [(16252861,(Tree.step 16252862 81001466 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,0,3,5,83,3,13,5,3,17,37,3] [(16777183,(Tree.step 16777184 97180603 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,37,3,5,3] [(16842751,(Tree.step 16842752 129685003 3 [31,3,3,11,3,41,3,3,223,5,3,0,3,11,3,139,3,5,83,3,13,5,3,17,37,3,5,3,23,3] [(116916223,(Tree.step 116916224 134497465 3 [7,23,19] []))]))])),(16842751,(Tree.step 16842752 103801999 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,83,3,13,5,3,17,37,3,23,3] []))])),(16777183,(Tree.step 16777184 80568742 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,3,0,5,3] [(16842751,(Tree.step 16842752 103137932 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,3,0,5,3,23,3] [(65011447,(Tree.step 65011448 108700811 3 [3,11,3,223,13,17,3,3] []))])),(65011447,(Tree.step 65011448 84165514 3 [3,11,3,223,13,17,3] []))])),(16842751,(Tree.step 16842752 86069721 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,83,3,13,5,3,17,3,0,23,3] [(65011447,(Tree.step 65011448 89909483 3 [3,11,3,223,5,13,17,3] []))])),(65011447,(Tree.step 65011448 71753064 3 [3,11,3,223,5,13,17] []))])),(16777183,(Tree.step 16777184 60041868 3 [3,31,0,3,3,41,3,5,3,3,11,139,3,0,83,3,5,3,5] [(16842751,(Tree.step 16842752 73178172 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,0,3,83,3,13,5,3,17,5,3,23,3] [(32505727,(Tree.step 32505728 78908560 3 [31,3,3,11,41,3,3,223,3,11,3,3,13,3,17,5,3,23,3,13] []))])),(32505727,(Tree.step 32505728 64126308 3 [31,3,41,3,3,11,3,3,3,5] []))])),(16842751,(Tree.step 16842752 64151866 3 [31,3,3,41,3,5,3,3,11,139,3,0,3,83,3,5,3,23] [(32505727,(Tree.step 32505728 68513657 3 [31,3,3,11,41,3,3,223,3,11,3,3,5,3,13,3,17,23,3,13] []))])),(32505727,(Tree.step 32505728 56658636 3 [31,3,41,3,3,3,3] []))])

private theorem checked229 : validate floorMass ceilMass 11 [2113567,528391,524287,253951,223,31,7] [2113567,528391,524287,253951,223] 2113568 node229 = true := by decide +kernel

private def node228 : Tree := (Tree.step 261061628 463696818 3 [3,23,3,11,3257,3,3] [])

private theorem checked228 : validate floorMass ceilMass 10 [261061627,1048573,528391,524287,253951,223,31,7] [261061627,1048573,528391,223] 261061628 node228 = true := by decide +kernel

private def node226 : Tree := (Tree.step 116916224 504624962 3 [7,3,3,23,743,3,3,11,577,3,3,0,3,3257,3,13,3,5,3] [(261061627,(Tree.step 261061628 543537680 3 [3,233,23,3,3,7,11,3,3257,3,3,83,3,5,3,3,23] []))])

private theorem checked226 : validate floorMass ceilMass 10 [116916223,1048573,528391,524287,253951,223,31,7] [116916223,1048573,528391,253951] 116916224 node226 = true := by decide +kernel

private def node224 : Tree := (Tree.step 32505728 862773998 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,0,3,5,11,3,5,3,3,5,3,17,3,13,3,3257,3,3,83,5,3,5,3,13,3,5,3,17,13,3,5,3] [(116916223,(Tree.step 116916224 1187268605 3 [7,3,233,3,3,23,3,239,743,3,7,3,3,11,3,13,3,3257,3,11,3,83,3,13,3,5,3,3,11,3,5,3,7,5,3,17] []))])

private theorem checked224 : validate floorMass ceilMass 10 [32505727,1048573,528391,524287,253951,223,31,7] [32505727,1048573,528391,223] 32505728 node224 = true := by decide +kernel

private def node223 : Tree := (Tree.step 7541210624 12926530523 4 [7,3,102679,3,73,3089,3,3,7,5,3,11,3] [])

private theorem checked223 : validate floorMass ceilMass 9 [7541210623,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,16842751,1048573,528391,253951] 7541210624 node223 = true := by decide +kernel

private def node222 : Tree := (Tree.step 7482616928 12148045613 4 [7,3,102679,3,73,3089,3,3,7,11,3] [])

private theorem checked222 : validate floorMass ceilMass 9 [7482616927,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,16842751,528391,253951] 7482616928 node222 = true := by decide +kernel

private def node219 : Tree := (Tree.step 4311744512 14264932880 4 [7,3,3,102679,29,3,73,5,3,0,3,3089,3,19,439,3,3,7,3,5,3,0,11,3,5,7] [(7482616927,(Tree.step 7482616928 14224590913 4 [7,3,102679,3,73,3089,3,3,7,11,3,7] [])),(7541210623,(Tree.step 7541210624 15079937674 4 [7,3,102679,3,73,3089,3,3,7,5,3,11,3,7] []))])

private theorem checked219 : validate floorMass ceilMass 9 [4311744511,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,16842751,1048573,528391,253951,223] 4311744512 node219 = true := by decide +kernel

private def node198 : Tree := (Tree.step 2164293632 15741307341 4 [3,7,0,3,3,102679,3,29,3,73,3,5,3,5,3,43,3,0,3,3,5,3,3089,13,3,3,19,3,439,3,41,3,7,5,3,7,3,5,5,3,3,0,3,3,11,3,5,3,0,3] [(4311744511,(Tree.step 4311744512 18578730255 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 21016727567 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,7,3,54151,3] [(7482616927,(Tree.step 7482616928 21513845084 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,7,3,54151,3,19] [(17314316287,(Tree.step 17314316288 22305728140 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 22728700549 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,7,3,54151,3,5] [(17314316287,(Tree.step 17314316288 23564746819 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 21729596495 4 [3,8353,3,105337,3] []))])),(7482616927,(Tree.step 7482616928 18838660059 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,181,7,3,19] [(17314316287,(Tree.step 17314316288 19443084161 4 [3,8353,3,105337,181] []))])),(7541210623,(Tree.step 7541210624 19904030449 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 20542267992 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 19133619216 4 [3,8353,3,105337,181] []))])),(4328587261,(Tree.step 4328587262 17566514554 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,54151,3] [(7482616927,(Tree.step 7482616928 17753541754 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,54151,3,19] [(17314316287,(Tree.step 17314316288 18322865249 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 18819001047 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,54151,3,5] [(17314316287,(Tree.step 17314316288 19422144124 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 18090927049 4 [3,8353,3,105337,3] []))])),(7482616927,(Tree.step 7482616928 15790937230 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,19] [])),(7541210623,(Tree.step 7541210624 16739646156 4 [7,3,102679,3,73,3089,3,3,2213,3,7,5,3,11,3,3,5] []))])

private theorem checked198 : validate floorMass ceilMass 9 [2164293631,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,16842751,1048573,528391,253951,223] 2164293632 node198 = true := by decide +kernel

private def node197 : Tree := (Tree.step 7541210624 16768652811 4 [7,3,102679,3,73,3089,3,3,2213,3,7,5,3,11,3,3,5] [])

private theorem checked197 : validate floorMass ceilMass 8 [7541210623,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147483647,16842751,1048573,528391,253951] 7541210624 node197 = true := by decide +kernel

private def node196 : Tree := (Tree.step 7482616928 15818313571 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,19] [])

private theorem checked196 : validate floorMass ceilMass 8 [7482616927,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,2147483647,16842751,528391,253951] 7482616928 node196 = true := by decide +kernel

private def node190 : Tree := (Tree.step 4311744512 18612532148 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,7,3] [(7482616927,(Tree.step 7482616928 18875405164 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,7,3,19] [(17314316287,(Tree.step 17314316288 19482227419 4 [3,8353,3,105337] []))])),(7541210623,(Tree.step 7541210624 19942831848 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,7,3,5] [(17314316287,(Tree.step 17314316288 20583600262 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 19169472324 4 [3,8353,3,105337] []))])

private theorem checked190 : validate floorMass ceilMass 8 [4311744511,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147483647,16842751,1048573,528391,253951,223] 4311744512 node190 = true := by decide +kernel

private def node189 : Tree := (Tree.step 17314316288 21764290870 4 [3,8353,3,105337,181] [])

private theorem checked189 : validate floorMass ceilMass 7 [17314316287,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2164293631,2147483647,16842751,1048573,253951,223] 17314316288 node189 = true := by decide +kernel

private def node187 : Tree := (Tree.step 7541210624 22766661479 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,3,181,5] [(17314316287,(Tree.step 17314316288 23605554308 4 [3,8353,3,105337,181] []))])

private theorem checked187 : validate floorMass ceilMass 7 [7541210623,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2164293631,2147483647,16842751,1048573,528391,253951] 7541210624 node187 = true := by decide +kernel

private def node185 : Tree := (Tree.step 7482616928 21549799964 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,3,181,19] [(17314316287,(Tree.step 17314316288 22344380970 4 [3,8353,3,105337,181] []))])

private theorem checked185 : validate floorMass ceilMass 7 [7482616927,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,2164293631,2147483647,16842751,528391,253951] 7482616928 node185 = true := by decide +kernel

private def node179 : Tree := (Tree.step 4328587262 24234233700 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,54151,3] [(7482616927,(Tree.step 7482616928 25123414300 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,54151,3,19] [(17314316287,(Tree.step 17314316288 26210021676 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 26539256634 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,54151,3,5] [(17314316287,(Tree.step 17314316288 27686208434 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 25187027990 4 [3,8353,3,105337,3] []))])

private theorem checked179 : validate floorMass ceilMass 7 [4328587261,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4328587261,2147483647,16842751,1048573,528391,253951,223] 4328587262 node179 = true := by decide +kernel

private def node162 : Tree := (Tree.step 4311744512 25559299699 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 30119524812 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,439,3,43,3,0,3,3,5,3089,3,3,2213,19,3,5,3,3,0,3,7,3,3,7,5,3,3,179,0,3,73,11,3,3,105337,5,3,0,3,5,7,3,54151,3] [(7482616927,(Tree.step 7482616928 31863642581 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,7,3,54151,3,19,3] [(17314316287,(Tree.step 17314316288 33531428919 4 [3,8353,3,0,3,105337,3,3] [(33285865471,(Tree.step 33285865472 34469921353 4 [31,3] []))]))])),(7541210623,(Tree.step 7541210624 33555994808 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,0,3,2213,3,73,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,7,3,54151,3,5,3] [(17314316287,(Tree.step 17314316288 35310709909 4 [31,3,3,7,8353,3,3,23,0,3,73,7,3,7,105337,3,3,19,3,23,3,1109] [(33285865471,(Tree.step 33285865472 36298046520 4 [31,3,7,3,23,7,3,7,3,3,19,23,1109] []))])),(33285865471,(Tree.step 33285865472 34446403819 4 [31,7,3] []))])),(17314316287,(Tree.step 17314316288 31525711759 4 [3,8353,3,439,3,5,3,5,3,73,105337,0,3] [(30047467783,(Tree.step 30047467784 30735880181 4 [] []))])),(30047467783,(Tree.step 30047467784 30047467784 4 [] []))])),(7482616927,(Tree.step 7482616928 26576253415 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,3,181,7,3,19] [(17314316287,(Tree.step 17314316288 27726474533 4 [3,8353,3,105337,181] []))])),(7541210623,(Tree.step 7541210624 27991930023 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 29202479713 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 26564808042 4 [3,8353,3,105337,181] []))])

private theorem checked162 : validate floorMass ceilMass 7 [4311744511,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2164293631,2147483647,16842751,1048573,528391,253951,223] 4311744512 node162 = true := by decide +kernel

private def node161 : Tree := (Tree.step 2164293632 21049181190 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,5,3,5,3,179,3,0,3,3,11,3,3,105337,5,3,9241,3,5,0,3,181] [(4311744511,node162),(4328587261,node179),(7482616927,node185),(7541210623,node187),(17314316287,node189)])

private theorem checked161 : validate floorMass ceilMass 8 [2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147483647,16842751,1048573,528391,253951,223] 2164293632 node161 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2164293631,2147483647,16842751,1048573,528391,253951,223]) (f:=2164293632) (n:=7) (m:=2164293632) (h:=21049181190) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked162 (all_step checked179 (all_step checked185 (all_step checked187 (all_step checked189 rfl)))))

private def node160 : Tree := (Tree.step 2147483648 15766954651 4 [3,7,3,0,3,0,3,102679,3,29,3,73,3,5,3,5,3,43,3,0,3,3,5,3,3089,13,3,3,19,3,3,439,3,41,3,7,5,3,7,3,5,3,5,3,3,0,3,41,3,11,3,5,3,9241,3] [(2164293631,node161),(4311744511,node190),(7482616927,node196),(7541210623,node197)])

private theorem checked160 : validate floorMass ceilMass 9 [2147483647,16842751,1048573,528391,524287,253951,223,31,7] [2147483647,16842751,1048573,528391,253951,223] 2147483648 node160 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147483647,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147483647,16842751,1048573,528391,253951,223]) (f:=2147483648) (n:=8) (m:=2147483648) (h:=15766954651) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked161 (all_step checked190 (all_step checked196 (all_step checked197 rfl))))

private def node159 : Tree := (Tree.step 7541210624 15810454172 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,5] [])

private theorem checked159 : validate floorMass ceilMass 8 [7541210623,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147477503,16842751,528391,253951] 7541210624 node159 = true := by decide +kernel

private def node155 : Tree := (Tree.step 4311744512 17606461129 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,7,3] [(7541210623,(Tree.step 7541210624 18864854485 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,7,3,5] [(17314316287,(Tree.step 17314316288 19470987653 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 18133297148 4 [3,8353,3,105337] []))])

private theorem checked155 : validate floorMass ceilMass 8 [4311744511,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147477503,16842751,528391,253951,223] 4311744512 node155 = true := by decide +kernel

private def node138 : Tree := (Tree.step 2164293632 19911402704 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,11,3,3,105337,5,3,5,3,29,0,3,181] [(4311744511,(Tree.step 4311744512 24248587554 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 28574963198 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,7,3,54151,3] [(7541210623,(Tree.step 7541210624 31835211055 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,7,3,54151,3,5,3] [(17314316287,(Tree.step 17314316288 33499944683 4 [3,8353,3,0,3,105337,3,3] [(33285865471,(Tree.step 33285865472 34436650938 4 [31,3] []))]))])),(17314316287,(Tree.step 17314316288 29909040803 4 [3,8353,3,5,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 26556471827 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 27704944289 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 25202533065 4 [3,8353,3,105337,181] []))])),(4328587261,(Tree.step 4328587262 22924295127 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,54151,3] [(7541210623,(Tree.step 7541210624 25104726213 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,54151,3,5] [(17314316287,(Tree.step 17314316288 26189682736 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 23825588626 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 21536048784 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,181,5] [(17314316287,(Tree.step 17314316288 22329597380 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 20587858850 4 [3,8353,3,105337,181] []))])

private theorem checked138 : validate floorMass ceilMass 8 [2164293631,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147477503,16842751,528391,253951,223] 2164293632 node138 = true := by decide +kernel

private def node137 : Tree := (Tree.step 17314316288 20631752379 4 [3,8353,3,105337] [])

private theorem checked137 : validate floorMass ceilMass 7 [17314316287,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2147483647,2147477503,16842751,253951,223] 17314316288 node137 = true := by decide +kernel

private def node135 : Tree := (Tree.step 7541210624 21584083236 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,5] [(17314316287,(Tree.step 17314316288 22381241189 4 [3,8353,3,105337] []))])

private theorem checked135 : validate floorMass ceilMass 7 [7541210623,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147483647,2147477503,16842751,528391,253951] 7541210624 node135 = true := by decide +kernel

private def node131 : Tree := (Tree.step 4311744512 24306200894 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,3,5,7,3] [(7541210623,(Tree.step 7541210624 26625589505 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,7,3,5] [(17314316287,(Tree.step 17314316288 27780177888 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 25264774435 4 [3,8353,3,105337] []))])

private theorem checked131 : validate floorMass ceilMass 7 [4311744511,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147483647,2147477503,16842751,528391,253951,223] 4311744512 node131 = true := by decide +kernel

private def node130 : Tree := (Tree.step 17314316288 29974809889 4 [3,8353,3,439,5,3,105337,181] [])

private theorem checked130 : validate floorMass ceilMass 6 [17314316287,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2164293631,2147483647,2147477503,16842751,253951,223] 17314316288 node130 = true := by decide +kernel

private def node127 : Tree := (Tree.step 7541210624 31909734653 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,3,181,5,3] [(17314316287,(Tree.step 17314316288 33582476174 4 [3,8353,3,0,3,73,105337,181,3] [(33285865471,(Tree.step 33285865472 34523868360 4 [31,3,7,3,3] []))]))])

private theorem checked127 : validate floorMass ceilMass 6 [7541210623,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2164293631,2147483647,2147477503,16842751,528391,253951] 7541210624 node127 = true := by decide +kernel

private def node115 : Tree := (Tree.step 4328587262 34869369474 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,54151,3,23] [(7541210623,(Tree.step 7541210624 39849283125 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,54151,3,23,5,3] [(17314316287,(Tree.step 17314316288 42492454096 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,3,23,3,1109] [(33285865471,(Tree.step 33285865472 44010940420 4 [31,3,7,3,23,7,3,3,3,23,1109] []))])),(33285865471,(Tree.step 33285865472 41181773184 4 [31,3,7,3,23,3,37,7,3,3,3,23] []))])),(17314316287,(Tree.step 17314316288 36876554264 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,3,23,1109] [(30047467783,(Tree.step 30047467784 36079987118 4 [31,3,7,3,23,0,3,73,3,3,23,1109] [(33285865471,(Tree.step 33285865472 37233088625 4 [31,3,7,3,23,3,3,23,1109] []))])),(33285865471,(Tree.step 33285865472 38014814681 4 [31,3,7,3,23,7,3,3,3,23,1109] []))])),(30047467783,(Tree.step 30047467784 34052571023 4 [0,3,73] [(33285865471,(Tree.step 33285865472 35077881428 4 [31,3,7,3,23,3,37,3,3,23] []))])),(33285865471,(Tree.step 33285865472 35885384475 4 [31,3,7,3,23,3,37,7,3,3,3,23] []))])

private theorem checked115 : validate floorMass ceilMass 6 [4328587261,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4328587261,2147483647,2147477503,16842751,528391,253951,223] 4328587262 node115 = true := by decide +kernel

private def node91 : Tree := (Tree.step 4311744512 36785485004 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,439,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 47034503176 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,7,3,19,54151,3,23] [(7541210623,(Tree.step 7541210624 55988322795 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,7,3,19,54151,3,23,5,3] [(17314316287,(Tree.step 17314316288 61050237995 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,19,3,23,3,17,1109] [(33285865471,(Tree.step 33285865472 64063038925 4 [31,3,7,3,23,7,3,3,3,19,23,17,1109] []))])),(33285865471,(Tree.step 33285865472 58511903656 4 [31,3,7,3,23,3,37,7,3,3,3,19,23] []))])),(17314316287,(Tree.step 17314316288 50555930374 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,19,3,23,1109] [(30047467783,(Tree.step 30047467784 50125844493 4 [31,3,7,3,23,0,3,73,3,3,19,23,1109] [(33285865471,(Tree.step 33285865472 52252551320 4 [31,3,7,3,23,3,3,19,23,1109] []))])),(33285865471,(Tree.step 33285865472 52604597253 4 [31,3,7,3,23,7,3,3,3,19,23,1109] []))])),(30047467783,(Tree.step 30047467784 46488377815 4 [31,3,7,3,23,0,3,73,3,37,3,3,19,23] [(33285865471,(Tree.step 33285865472 48312012934 4 [31,3,7,3,23,3,37,3,3,19,23] []))])),(33285865471,(Tree.step 33285865472 48802722576 4 [31,3,7,3,23,3,37,7,3,3,3,19,23] []))])),(7541210623,(Tree.step 7541210624 42044162186 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,3,181,3,7,3,19,5,3] [(17314316287,(Tree.step 17314316288 44835810965 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,181,3,19,3,1109] [(33285865471,(Tree.step 33285865472 46439759888 4 [31,3,7,3,23,7,3,3,3,3,19,1109] []))])),(33285865471,(Tree.step 33285865472 43451458669 4 [31,3,7,3,23,3,37,7,3,3,3,3,19] []))])),(17314316287,(Tree.step 17314316288 38904873332 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,181,3,19,1109] [(30047467783,(Tree.step 30047467784 38177216040 4 [31,3,7,3,23,0,3,73,3,3,3,19,1109] [(33285865471,(Tree.step 33285865472 39398516577 4 [31,3,7,3,23,3,3,3,19,1109] []))])),(33285865471,(Tree.step 33285865472 40106855880 4 [31,3,7,3,23,7,3,3,3,3,19,1109] []))])),(30047467783,(Tree.step 30047467784 36030066705 4 [31,3,7,3,23,0,3,73,3,37,3,3,3,19] [(33285865471,(Tree.step 33285865472 37115900850 4 [31,3,7,3,23,3,37,3,3,3,19] []))])),(33285865471,(Tree.step 33285865472 37858270252 4 [31,3,7,3,23,3,37,7,3,3,3,3,19] []))])

private theorem checked91 : validate floorMass ceilMass 6 [4311744511,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2164293631,2147483647,2147477503,16842751,528391,253951,223] 4311744512 node91 = true := by decide +kernel

private def node90 : Tree := (Tree.step 2164293632 28634990054 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,11,3,3,105337,5,3,5,3,29,9241,3,5,0,3,181] [(4311744511,node91),(4328587261,node115),(7541210623,node127),(17314316287,node130)])

private theorem checked90 : validate floorMass ceilMass 7 [2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147483647,2147477503,16842751,528391,253951,223] 2164293632 node90 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2164293631,2147483647,2147477503,16842751,528391,253951,223]) (f:=2164293632) (n:=6) (m:=2164293632) (h:=28634990054) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked91 (all_step checked115 (all_step checked127 (all_step checked130 rfl))))

private def node89 : Tree := (Tree.step 2147483648 19952456322 4 [3,7,3,3,0,3,13,0,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,3,439,3,0,41,3,7,3,5,3,7,41,3,11,3,3,105337,5,3,5,3,29,9241,3,5] [(2164293631,node90),(4311744511,node131),(7541210623,node135),(17314316287,node137)])

private theorem checked89 : validate floorMass ceilMass 8 [2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2147483647,2147477503,16842751,528391,253951,223] 2147483648 node89 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147483647,2147477503,16842751,528391,253951,223]) (f:=2147483648) (n:=7) (m:=2147483648) (h:=19952456322) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked90 (all_step checked131 (all_step checked135 (all_step checked137 rfl))))

private def node88 : Tree := (Tree.step 2147477504 14865994737 4 [0,3,7,3,0,3,0,3,102679,3,29,3,73,3,5,5,3,3,0,3,3,3089,13,3,3,19,3,3,439,3,41,3,7,5,3,41,3,11,3,5,5,3] [(2147483647,node89),(2164293631,node138),(4311744511,node155),(7541210623,node159)])

private theorem checked88 : validate floorMass ceilMass 9 [2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2147477503,16842751,528391,253951,223] 2147477504 node88 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147477503,16842751,528391,253951,223]) (f:=2147477504) (n:=8) (m:=2147477504) (h:=14865994737) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked89 (all_step checked138 (all_step checked155 (all_step checked159 rfl))))

private def node87 : Tree := (Tree.step 372370983 12288242440 4 [233,3,0,3,7,3,239,3,0,3,7,3,0,3,102679,3,13,3,29,3,73,5,3,13,3,5,3,7,3,5,3,17,3,5,3,0,3,37,3,29,3,3089,3,7,3,13,3,13,3,5,3,19,3,11,3,439,3,83,3,41,3,7,3,11,3,5,3,5,3,0,3,5,3,11,3,5,3,17,3,6917,3,0,7,3,41,3,11,3,5] [(2147477503,node88),(2147483647,node160),(2164293631,node198),(4311744511,node219),(7482616927,node222),(7541210623,node223)])

private theorem checked87 : validate floorMass ceilMass 10 [16842751,1048573,528391,524287,253951,223,31,7] [16842751,1048573,528391,253951,223] 16842752 node87 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[16842751,1048573,528391,524287,253951,223,31,7]) (O:=[16842751,1048573,528391,253951,223]) (f:=16842752) (n:=9) (m:=372370983) (h:=12288242440) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked88 (all_step checked160 (all_step checked198 (all_step checked219 (all_step checked222 (all_step checked223 rfl))))))

private def node86 : Tree := (Tree.step 16113902 435075358 3 [3,31,3,7,3,0,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,0,3,3,11,3,5,139,3,5,3,3,0,3,577,3,3,0,5,3,83,3,13,3,3257,3,5,3,5,3,13,3] [(16842751,node87),(32505727,node224),(116916223,node226),(261061627,node228)])

private theorem checked86 : validate floorMass ceilMass 11 [1048573,528391,524287,253951,223,31,7] [1048573,528391,253951,223] 1048574 node86 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[1048573,528391,524287,253951,223,31,7]) (O:=[1048573,528391,253951,223]) (f:=1048574) (n:=10) (m:=16113902) (h:=435075358) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked87 (all_step checked224 (all_step checked226 (all_step checked228 rfl))))

private def node85 : Tree := (Tree.step 984509 26581749 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,587,3,0,3,0,3,5,3,0,11,3,29,3,83] [(1048573,node86),(2113567,node229),(8126431,node250),(16777183,node258),(16842751,node260)])

private theorem checked85 : validate floorMass ceilMass 12 [528391,524287,253951,223,31,7] [528391,524287,253951,223] 528392 node85 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[528391,524287,253951,223,31,7]) (O:=[528391,524287,253951,223]) (f:=528392) (n:=11) (m:=984509) (h:=26581749) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked86 (all_step checked229 (all_step checked250 (all_step checked258 (all_step checked260 rfl)))))

private def node84 : Tree := (Tree.step 524288 7220791 2 [3,7,3,3,29,3,13,0,3,0,3,3,5,3,5,3,17,3,587,3,0,3,5] [(528391,node85),(1048573,node261),(2113567,node268)])

private theorem checked84 : validate floorMass ceilMass 13 [524287,253951,223,31,7] [524287,253951,223] 524288 node84 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[524287,253951,223,31,7]) (O:=[524287,253951,223]) (f:=524288) (n:=12) (m:=524288) (h:=7220791) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked85 (all_step checked261 (all_step checked268 rfl)))

private def node70 : Tree := (Tree.step 507902 6674318 2 [0,3,7,3,3,29,3,13,0,3,0,3,3,5,3,5,3,17,17,3,19] [(524287,(Tree.step 1064526 26613158 3 [7,3,47,3,3,13,3,0,0,3,7,3,5,3,17,3,3,17,3,5,3,19,3,7,3,5,3,0] [(2113567,(Tree.step 2144765 57908664 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,19,3,7,3,5,3,0,3,47,3,5,3] [(16777183,(Tree.step 16777184 66396698 3 [3,31,0,3,3,41,3,5,3,3,11,139,3,3,83,5,3,5] [(16842751,(Tree.step 16842752 83507542 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,5,3,17,5,3,23,3] []))])),(16842751,(Tree.step 16842752 71274301 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,3,5,5,3,17,23,3] []))])),(16777183,(Tree.step 16777184 28416188 3 [3,0,3] [(16842751,(Tree.step 16842752 32910472 3 [3,5,3,139,3] []))])),(16842751,(Tree.step 16842752 30681389 3 [3,5,3,139] []))])),(528391,(Tree.step 1047999 26199978 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,19,3,7,11,3,29,3,83] [(2113567,(Tree.step 2113568 56125378 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,19,3,7,3,29,3,83,3,47,3,5,3] [(16842751,(Tree.step 16842752 68770392 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,83,3,13,5,3,17,23,3] []))])),(16842751,(Tree.step 16842752 30173443 3 [3,5,3,139,83] []))])),(2113567,(Tree.step 2113568 8847319 2 [3,47,13,3,3,7,3,17,17,3,19,3,47,3] []))])

private theorem checked70 : validate floorMass ceilMass 13 [507901,253951,223,31,7] [507901,223] 507902 node70 = true := by decide +kernel

private def node55 : Tree := (Tree.step 984484 24612119 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,587,3,0,3,3,5,3,7,3] [(2113567,(Tree.step 2113568 49758001 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,3,0,3,0,3,7,3,5,47,3,5,3] [(8126431,(Tree.step 8126432 64351431 3 [47,3,31,3,0,3,7,3,41,3,3,5,3,5,3,11,139,3,7,3,5,3,5,3,0,3] [(16252861,(Tree.step 16252862 75409837 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,3,5,3,17,37,3] [(16842751,(Tree.step 16842752 97096881 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,5,3,17,37,3,23,3] []))])),(16842751,(Tree.step 16842752 80511188 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,5,3,17,3,0,23,3] [(65011447,(Tree.step 65011448 84102709 3 [3,11,3,223,3,17,3] []))]))])),(16842751,(Tree.step 16842752 60009899 3 [31,3,3,41,3,5,3,3,11,139,3,0,5,5,3,23] [(32505727,(Tree.step 32505728 64089842 3 [31,3,41,3,3,11,3,5,3,23] []))])),(32505727,(Tree.step 32505728 52748541 3 [31,3,41,3,5,3] []))])),(8126431,(Tree.step 8126432 28004785 3 [47,3,3,0,7,3,3,5,7,3,0] [(16252861,(Tree.step 16252862 30077830 3 [3,0,3,5,3,139,3] [(16842751,(Tree.step 16842752 34982960 3 [31,3,3,41,3,5,3,139,5,37,23] []))])),(16842751,(Tree.step 16842752 32400055 3 [3,5,3,139] []))])),(16842751,(Tree.step 16842752 28231246 3 [3] []))])

private theorem checked55 : validate floorMass ceilMass 13 [263167,253951,223,31,7] [263167,253951,223] 263168 node55 = true := by decide +kernel

private def node54 : Tree := (Tree.step 253952 3945499 2 [3,0,3,7,0,3,29,3,3,0,3,0,13,3,5,3,3,5,3,17,0,3,587] [(263167,node55),(507901,node70),(524287,node84),(528391,node270),(2113567,node273)])

private theorem checked54 : validate floorMass ceilMass 14 [253951,223,31,7] [253951,223] 253952 node54 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[253951,223,31,7]) (O:=[253951,223]) (f:=253952) (n:=13) (m:=253952) (h:=3945499) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked55 (all_step checked70 (all_step checked84 (all_step checked270 (all_step checked273 rfl)))))

private def node53 : Tree := (Tree.step 16842752 25362008 3 [3] [])

private theorem checked53 : validate floorMass ceilMass 13 [16842751,131071,223,31,7] [16842751,131071,223,31] 16842752 node53 = true := by decide +kernel

private def node51 : Tree := (Tree.step 14157824 21835620 3 [3,0,3,71] [(16842751,(Tree.step 16842752 25152116 3 [3] []))])

private theorem checked51 : validate floorMass ceilMass 13 [14157823,131071,223,31,7] [14157823,131071] 14157824 node51 = true := by decide +kernel

private def node47 : Tree := (Tree.step 8126402 22979285 3 [47,3,3,0,7,3,3,5,0] [(16252801,(Tree.step 16252802 24484400 3 [3,0,3] [(16842751,(Tree.step 16842752 28409059 3 [3] []))])),(16842751,(Tree.step 16842752 26552559 3 [3] []))])

private theorem checked47 : validate floorMass ceilMass 13 [8126401,131071,223,31,7] [8126401,223] 8126402 node47 = true := by decide +kernel

private def node43 : Tree := (Tree.step 4194272 28231462 3 [3,47,3,13,3,0,3,7,3,3,23,1777,3,3,1607,17,3,3,5,3,0,23,3,7,3] [(14157823,(Tree.step 14157824 28224165 3 [3,0,3,3] [(16842751,(Tree.step 16842752 33089273 3 [3,5] []))])),(16842751,(Tree.step 16842752 32681155 3 [3,3,7,5,3,139,3,5] []))])

private theorem checked43 : validate floorMass ceilMass 13 [4194271,131071,223,31,7] [4194271,223,31] 4194272 node43 = true := by decide +kernel

private def node37 : Tree := (Tree.step 4095038 28416865 3 [3,47,3,13,3,0,3,7,3,17,3,3,5,0,3,71,17,3] [(4194271,(Tree.step 4194272 38980948 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,17,3,5,3,5,3,139,17,3,5,7,3,0] [(16842751,(Tree.step 16842752 46394442 3 [31,3,3,41,3,5,3,139,5,0,23] [(33554167,(Tree.step 33554168 48898541 3 [31,3,41,3,23] []))])),(33554167,(Tree.step 33554168 40880641 3 [31,3,41,3] []))])),(16842751,(Tree.step 16842752 32911313 3 [3,5,3,139,5] []))])

private theorem checked37 : validate floorMass ceilMass 13 [4095037,131071,223,31,7] [4095037,131071,223] 4095038 node37 = true := by decide +kernel

private def node36 : Tree := (Tree.step 16842752 49031956 3 [31,3,3,41,3,3,7,3,5,3,139,3,5,3,29,5,3,23] [])

private theorem checked36 : validate floorMass ceilMass 12 [16842751,2113567,131071,223,31,7] [16842751,2113567,131071,223,31] 16842752 node36 = true := by decide +kernel

private def node34 : Tree := (Tree.step 14157824 43089230 3 [3,31,0,3,3,41,3,71,3,5,3,5] [(16842751,(Tree.step 16842752 51841457 3 [31,3,3,41,3,3,5,3,5,23] []))])

private theorem checked34 : validate floorMass ceilMass 12 [14157823,2113567,131071,223,31,7] [14157823,2113567,131071] 14157824 node34 = true := by decide +kernel

private def node30 : Tree := (Tree.step 8126402 47369295 3 [47,3,31,3,0,3,7,3,41,3,3,5,5,3,139,3,5,3,0,3] [(16252801,(Tree.step 16252802 53620430 3 [3,31,0,3,3,41,3,5,3,139,5,3,23] [(16842751,(Tree.step 16842752 66360670 3 [31,3,3,41,3,5,3,3,11,139,3,5,3,23,3,23] []))])),(16842751,(Tree.step 16842752 57643613 3 [31,3,3,41,3,5,3,139,5,3,3,23] []))])

private theorem checked30 : validate floorMass ceilMass 12 [8126401,2113567,131071,223,31,7] [8126401,2113567,223] 8126402 node30 = true := by decide +kernel

private def node22 : Tree := (Tree.step 4194272 65469886 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,23,3,19,1777,3,7,3,3,1607,3,17,3,5,3,3,5,3,11,139,3,3,0,3,5,23,3,5,3,47,3,5,3,7,3,0] [(14157823,(Tree.step 14157824 73148388 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,17,3,0,3,5,3] [(16842751,(Tree.step 16842752 95609633 3 [31,3,3,11,3,41,3,3,223,5,3,17,0,3,5,3,23,3] [(33554167,(Tree.step 33554168 106890151 3 [31,3,3,11,41,3,3,223,3,17,3,23,3,17] []))])),(33554167,(Tree.step 33554168 80136301 3 [31,3,3,11,41,3,3,223,3,17,3,17] []))])),(16842751,(Tree.step 16842752 82145844 3 [31,3,3,11,3,41,3,3,223,3,19,7,3,3,19,5,3,3,11,139,3,3,5,5,3,5,3,17,0,3,23,3] [(33554167,(Tree.step 33554168 89719925 3 [31,3,3,11,41,3,3,223,19,3,19,3,11,3,5,3,3,17,23,3,17] []))])),(33554167,(Tree.step 33554168 70569639 3 [31,3,3,11,41,3,3,223,19,3,19,3,11,3,5,3,3,17,17] []))])

private theorem checked22 : validate floorMass ceilMass 12 [4194271,2113567,131071,223,31,7] [4194271,2113567,223,31] 4194272 node22 = true := by decide +kernel

private def node3 : Tree := (Tree.step 4095038 66400121 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,17,3,5,3,3,5,3,11,139,3,0,3,71,3,5,47,3,5,3,17,3,5,3] [(4194271,(Tree.step 5945113 160518056 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,17,3,5,3,0,3,5,3,11,3,139,3,5,3,5,3,17,3,17,3,5,3,7,7,3,0,3,229] [(16842751,(Tree.step 16842752 266464131 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,0,3,3,11,3,5,139,3,5,3,5,3,17,3,5,3,7,3,0,3,229,23,3,0] [(33554167,(Tree.step 33554168 366948780 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,3,0,3,11,3,5,3,5,3,3,17,3,5,3,7,3,23,3,0,3,17,3,5] [(116916223,(Tree.step 116916224 411481931 3 [7,3,3,23,743,3,3,11,3,5,7,3,0,3,3,5,5] [(134742007,(Tree.step 134742008 459913171 3 [3,3,23,743,3,3,11,3,5,3,5,5,0] [(269484013,(Tree.step 269484014 488671373 3 [23,3,11,5,3] []))]))])),(134742007,(Tree.step 134742008 404979782 3 [3,3,23,743,3,3,11,3,5,3,3,5,3,5,0] [(269484013,(Tree.step 269484014 427113029 3 [23,3,11,5] []))]))])),(116916223,(Tree.step 116916224 289191632 3 [7,3,3,23,743,3,3,11,3,5,7,3,229,3,0,3,5] [(134742007,(Tree.step 134742008 312305022 3 [3,3,23,743,3,3,11,3,5,3,3,5,0] [(269484013,(Tree.step 269484014 325304878 3 [23,3,11,5] []))]))])),(134742007,(Tree.step 134742008 285964838 3 [3,3,23,743,3,3,11,3,5,3,3,5,3,3,0] [(269484013,(Tree.step 269484014 296826189 3 [23,3,11,5] []))]))])),(33554167,(Tree.step 33554168 195082728 3 [31,3,7,3,11,3,41,3,743,3,223,3,3,0,11,3,3,5,3,17,3,3,7,17,3] [(116916223,(Tree.step 116916224 207932727 3 [7,3,743,3,3,7,3] []))])),(116916223,(Tree.step 116916224 169117573 3 [7,3,743,3,3,7,229] []))])),(16842751,(Tree.step 16842752 83512583 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,0,3,5,5,3,17,5,3,23,3] [(67108351,(Tree.step 67108352 87256940 3 [3,11,3,223,17,3] []))]))])

private theorem checked3 : validate floorMass ceilMass 12 [4095037,2113567,131071,223,31,7] [4095037,2113567,131071,223] 4095038 node3 = true := by decide +kernel

private def node2 : Tree := (Tree.step 2113568 41485889 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,1567,3,23,3,3,1777,3,7,0,3,1607,3,3,17,3,5,17,3,5,3,139,5,3,0,3,3,23,3,5,0,3,71,3,0,3,29,47,3,5,3] [(4095037,node3),(4194271,node22),(8126401,node30),(14157823,node34),(16842751,node36)])

private theorem checked2 : validate floorMass ceilMass 13 [2113567,131071,223,31,7] [2113567,131071,223,31] 2113568 node2 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2113567,131071,223,31,7]) (O:=[2113567,131071,223,31]) (f:=2113568) (n:=12) (m:=2113568) (h:=41485889) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked3 (all_step checked22 (all_step checked30 (all_step checked34 (all_step checked36 rfl)))))

private def node1 : Tree := (Tree.step 889713 22242841 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,3,5,3,17,3,5,3,17,3,5,3,5,3,0,3,23,3,13,3,0,3,71,0,3] [(2113567,node2),(4095037,node37),(4194271,node43),(8126401,node47),(14157823,node51),(16842751,node53)])

private theorem checked1 : validate floorMass ceilMass 14 [131071,223,31,7] [131071,223,31] 131072 node1 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[131071,223,31,7]) (O:=[131071,223,31]) (f:=131072) (n:=13) (m:=889713) (h:=22242841) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked2 (all_step checked37 (all_step checked43 (all_step checked47 (all_step checked51 (all_step checked53 rfl))))))

private def node0 : Tree := (Tree.step 114242 2170596 2 [0,3,0,3,7,3,0,3,29,3,7,3,0,3,0,3,0,3,13,3,19,3,7,3,37,3,13,3,5,3,7,3,5,3,5,3,7,3] [(131071,node1),(253951,node54),(263167,node274),(524287,node352),(528391,node365),(2113567,node367)])

private theorem checked0 : validate floorMass ceilMass 15 [223,31,7] [223,31] 608 node0 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[223,31,7]) (O:=[223,31]) (f:=608) (n:=14) (m:=114242) (h:=2170596) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked1 (all_step checked54 (all_step checked274 (all_step checked352 (all_step checked365 (all_step checked367 rfl))))))

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {223,31,7} {223,31}) (after : ∀p∈Y\{223,31,7},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 15 [223,31,7] [223,31] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257Check1201

/- The X source at index 1280 has no support in its allowed mass interval.
The 72 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1280
open Finset Weight257Window

def target : ℚ := (257:ℚ)^1280/2^((257^1280:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1148239004293515698849519/1000000000000000000000000
private def ceilMass : ℚ := 574119502146757849455883/500000000000000000000000


private def node2 : Tree := (Tree.step 24586 467148 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,13,3,7,3,181,3,7,3] [(131071,(Tree.step 131072 635533 2 [3,0,3,0,3,7,3,0,3,13,7,3,3,19,11,3] [(263167,(Tree.step 263168 786503 2 [0,3,3,0,13,3,19,3,107] [(524287,(Tree.step 524288 914542 2 [3,0,3,107] [(528391,(Tree.step 528392 1061171 2 [3,29,3,3,5,3,13,3,0,11] [(1048573,(Tree.step 1048574 1102495 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 914047 2 [3] []))])),(524287,(Tree.step 524288 738698 2 [3,0] [(528391,(Tree.step 528392 854894 2 [] []))])),(528391,(Tree.step 528392 738347 2 [] []))])),(263167,(Tree.step 263168 569528 2 [0,3,3,0,13,3,19,107] [(524287,(Tree.step 524288 657794 2 [3,0,107] [(528391,(Tree.step 528392 755906 2 [] []))])),(528391,(Tree.step 528392 657515 2 [] []))]))])

private def node19 : Tree := (Tree.step 263168 973777 2 [0,3,3,0,13,3,3,5,17,3,0,107] [(524221,(Tree.step 524222 1051938 2 [0,3,3,0,3,5,17,3,13,107,17] [(524287,(Tree.step 524288 1235226 2 [3,3,29,0,3,3,5,17,3,13,107,3,17,0] [(528391,(Tree.step 528392 1452481 2 [3,29,3,3,5,3,13,3,17,0,11] [(1048573,(Tree.step 1048574 1525339 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1291577 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1234390 2 [3,29,3,3,5,3,13,3,17,11] []))])),(524287,(Tree.step 524288 1136080 2 [3,3,29,0,3,3,5,17,3,13,3,107,3,0] [(528391,(Tree.step 528392 1325811 2 [3,29,3,3,5,3,13,3,3,0,11] [(1048573,(Tree.step 1048574 1386250 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1183574 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1135373 2 [3,29,3,3,5,3,13,3,3,11] []))])

private def node17 : Tree := (Tree.step 131072 690937 2 [3,0,3,0,3,7,3,0,3,13,7,3,0,3,5,3,17,11,3] [(262111,(Tree.step 262112 780375 2 [3,0,0,3,3,0,13,3,3,17,11,3,0] [(263167,node19),(524221,(Tree.step 524222 834377 2 [0,3,0,17,3] [(524287,(Tree.step 524288 974349 2 [3,0,3,5,17] [(528391,(Tree.step 528392 1136093 2 [3,29,3,3,5,3,13,17,0,11] [(1048573,(Tree.step 1048574 1183588 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 973787 2 [3,5] []))])),(524287,(Tree.step 524288 906923 2 [3,0,17] [(528391,(Tree.step 528392 1051679 2 [3,3,5,13,3,0] [(1048573,(Tree.step 1048574 1092252 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 906436 2 [] []))])),(263167,(Tree.step 263168 847792 2 [0,3,3,0,13,3,3,17,3,107] [(524287,(Tree.step 524288 978933 2 [3,0,3,5,17,107] [(528391,(Tree.step 528392 1128907 2 [3,29,3,3,5,0,3,13,3,0,11] [(1048447,(Tree.step 1048448 1172439 2 [3,29,3,3,13,3,0,11] [(1048573,(Tree.step 1048574 1219456 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1172433 2 [3,29,3,3,3,11] []))]))])),(528391,(Tree.step 528392 978407 2 [3,5] []))])),(524287,(Tree.step 524288 796664 2 [3,0,17] [(528391,(Tree.step 528392 915615 2 [3] []))])),(528391,(Tree.step 528392 796288 2 [] []))])

private def node50 : Tree := (Tree.step 262112 566003 2 [3,0,0,3,3,0,13,3,3,17,0] [(263167,(Tree.step 263168 690638 2 [0,3,3,0,13,3,17,0,107] [(524221,(Tree.step 524222 732601 2 [0,3,0,17,107] [(524287,(Tree.step 524288 847812 2 [3,0,17,107] [(528391,(Tree.step 528392 978432 2 [3,5] []))])),(528391,(Tree.step 528392 847386 2 [] []))])),(524287,(Tree.step 524288 796299 2 [3,0,17,107] [(528391,(Tree.step 528392 915169 2 [3] []))])),(528391,(Tree.step 528392 795923 2 [] []))])),(524221,(Tree.step 524222 596680 2 [0,3,0,17] [(524287,(Tree.step 524288 690951 2 [3,0,17] [(528391,(Tree.step 528392 796306 2 [] []))])),(528391,(Tree.step 528392 690644 2 [] []))])),(524287,(Tree.step 524288 653502 2 [3,0,17] [(528391,(Tree.step 528392 750693 2 [] []))])),(528391,(Tree.step 528392 653227 2 [] []))])



private def total : Tree := (Tree.step 4468 58094 1 [0,3,7,3,0,3,5,3,17,3] [(8191,(Tree.step 9831 186799 2 [3,7,3,0,0,3,11,3,7,3,17,3,5,3,0,3,7,3] [(16381,node2),(16447,(Tree.step 24439 513230 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,13,3,7,3,3,7,3,0,7,3,5,3] [(131071,node17),(262111,node50),(263167,(Tree.step 263168 619651 2 [0,3,3,0,13,3,3,17,107] [(524287,(Tree.step 524288 710018 2 [3,0,17,107] [(528391,(Tree.step 528392 810376 2 [] []))])),(528391,(Tree.step 528392 709720 2 [] []))]))])),(131071,(Tree.step 131072 223201 2 [3,7] []))])),(16447,(Tree.step 16448 116574 2 [7,3,3,11,17,3,5,3,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 11 [223,7] [223] 608 total = true := by decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {223,7} {223}) (after : ∀p∈Y\{223,7},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [223,7] [223] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1280

/- The X source at index 1778 has no support in its allowed mass interval.
The 99 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1778
open Finset Weight257Window

def target : ℚ := (257:ℚ)^1778/2^((257^1778:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 50015545087960212659367/50000000000000000000000
private def ceilMass : ℚ := 31259715679975132913799/31250000000000000000000


private def node13 : Tree := (Tree.step 2113568 44387100 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,5,3,0,3,47,3,5,3] [(4226107,(Tree.step 4226108 69591315 3 [47,3,31,3,3,0,3,11,3,7,3,41,3,3,223,11,3,5,3,3,5,3,17,7,3,5,3,3,0,3,5,47,3,5,3,17,7,3,5,3] [(16777183,(Tree.step 16777184 81206580 3 [3,31,3,0,3,11,3,41,3,3,223,3,5,3,5,3,17,3,5,3,5,3,17,3,5,3,5,3] [(16842751,(Tree.step 16842752 104117265 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,5,3,17,3,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 86750666 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,3,5,5,3,17,3,5,3,23,3] []))])),(16777183,(Tree.step 16777184 48843074 3 [3,31,0,3,3,41,3,3,191,0,3,3,5,5,3,3,5,5,3,5] [(16842751,(Tree.step 16842752 58012724 3 [31,3,3,41,3,191,0,3,5,5,3,5,5,3,5,23] [(16904431,(Tree.step 16904432 65234392 3 [31,3,3,41,3,5,5,3,5,5,3,5,23,37] []))])),(16904431,(Tree.step 16904432 54247976 3 [31,3,3,41,3,5,5,3,5,5,3,5,37] []))])),(16842751,(Tree.step 16842752 52191164 3 [31,3,3,41,3,191,0,3,5,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 57964055 3 [31,3,3,41,3,5,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 48806192 3 [31,3,3,41,3,5,5,3,5,3,5,3,37] []))])

private def node4 : Tree := (Tree.step 887724 23968544 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,0,3,5,3,0] [(1048573,(Tree.step 5787031 156249849 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,11,3,5,3,7,3,5,3,17,3,59,7,3,5,3,13,3,7,3,5,3,13] [(16842751,(Tree.step 16842752 255670034 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,5,3,7,5,3,17,3,59,5,3,13,3,5,3,13,23,3,0] [(16904431,(Tree.step 18425922 534351755 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,5,3,7,3,3,17,3,5,5,3,13,3,3,5,5,3,13,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 618999753 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,3,5,3,3,5,3,5,3,3,5,3,1489,3,13,0,3] [(269484013,(Tree.step 269484014 672245826 3 [233,23,3,3,7,11,3,5,5,3,5,5,3,5,3,3,13,5] []))]))])),(134742007,(Tree.step 134742008 273569782 3 [3,3,23,743,3,3,11,3,3,89,3,3,5,59,3,3,3,5,3,0] [(269484013,(Tree.step 269484014 283493637 3 [23,3,11,89,5,3,5] []))]))])),(16904431,(Tree.step 16904432 237583855 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,7,5,3,17,3,5,3,13,3,5,3,13,37,3,1489] []))])),(2113567,node13),(4226107,(Tree.step 4226108 30342118 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,3,0,7,3] [(16777183,(Tree.step 16777184 32520425 3 [3,0,3,3,5,3,3] [(16842751,(Tree.step 16842752 37619599 3 [31,3,3,41,3,5,5,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 34919585 3 [31,3,3,41,3,5,5,3,5,3,3,5,23] []))])),(16777183,(Tree.step 16777184 25307635 3 [3,0,3,3,0,3,5,3] [(16842751,(Tree.step 16842752 28784146 3 [3,0,5] [(16904431,(Tree.step 16904432 30579654 3 [3,5] []))])),(16904431,(Tree.step 16904432 26793273 3 [3,5] []))])),(16842751,(Tree.step 16842752 27176363 3 [3,0,5] [(16904431,(Tree.step 16904432 28771333 3 [3,5] []))])),(16904431,(Tree.step 16904432 25296997 3 [3,5] []))])

private def node36 : Tree := (Tree.step 876201 23657425 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,11,3,29,3,83] [(2113567,(Tree.step 2113568 43402953 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,29,3,83,3,47,3,5,3] [(4226107,(Tree.step 4226108 67202278 3 [47,3,31,3,3,0,3,3,7,3,41,3,11,3,5,3,5,3,7,3,5,29,3,83,3,47,3,5,3,7,3,5] [(16842751,(Tree.step 16842752 83297442 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,83,3,13,5,3,17,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 50921130 3 [31,3,3,41,3,191,0,3,5,5,3,5,83,3,5,3,23] [(16904431,(Tree.step 16904432 56401730 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 47618952 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,37] []))])),(4226107,(Tree.step 4226108 29845252 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,29,3,83,7,3] [(16842751,(Tree.step 16842752 34307596 3 [31,3,3,41,3,5,5,3,5,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 26804247 3 [3,0,5,83] [(16904431,(Tree.step 16904432 28354592 3 [3,5,83] []))])),(16904431,(Tree.step 16904432 24950683 3 [3,5,83] []))])

private def node51 : Tree := (Tree.step 524288 4262807 2 [3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,0,3,5] [(528391,(Tree.step 528392 7581252 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 11057031 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,3,5,3,11,3,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 15557024 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,29,3,3,7,47,3] [(4226107,(Tree.step 4226108 21162216 3 [47,3,3,0,3,7,3,11,3,3,5,29,3,83,7,3,47,3,5,7,3] [(16842751,(Tree.step 16842752 23646176 3 [3,5,83,5,3] []))]))])),(4226107,(Tree.step 4226108 12476267 2 [47,3,3,7,11,3,29,3,7,7] []))])),(2113567,(Tree.step 2113568 9763081 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,5,3,29,3,47,3] [(4226107,(Tree.step 4226108 10757117 2 [47,3,3,7,11,3,3,29,3,47,3,7] []))])),(4226107,(Tree.step 4226108 8222580 2 [3,29] []))])),(1048573,(Tree.step 1048574 5286135 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 6572321 2 [3,13,3,3,0,3,3,47] [(4226107,(Tree.step 4226108 7048942 2 [3,47] []))])),(4226107,(Tree.step 4226108 5620935 2 [3] []))])),(2113567,(Tree.step 2113568 5164826 2 [3,13,3,3,0,3,5,47] [(4226107,(Tree.step 4226108 5454663 2 [3,47] []))])),(4226107,(Tree.step 4226108 4477891 2 [3] []))])

private def node2 : Tree := (Tree.step 146334 2780350 2 [3,0,3,7,0,3,29,3,3,0,3,0,3,11,3,829,3,3,17,3,5] [(263167,(Tree.step 329617 6921956 2 [0,3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,107,3,5,3] [(524287,node4),(528391,node36),(2113567,(Tree.step 2113568 8981947 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,3,7,47,3] [(4226107,(Tree.step 4226108 9896441 2 [47,3,3,7,11,3,7,47,3,7] []))])),(4226107,(Tree.step 4226108 7507506 2 [3] []))])),(524287,node51),(528391,(Tree.step 528392 4250027 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 5147701 2 [3,13,3,3,0,3,29,47] [(4226107,(Tree.step 4226108 5435566 2 [3,29,47] []))])),(4226107,(Tree.step 4226108 4463790 2 [3,29] []))])),(2113567,(Tree.step 2113568 3301605 2 [] []))])

private def node73 : Tree := (Tree.step 32888 456671 2 [3,0,3,3,11,3,0,7,3,17,3,5] [(131071,(Tree.step 131072 641961 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 814047 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 962756 2 [3,0,3,107] [(528391,(Tree.step 528392 1136506 2 [3,29,3,59,13,3,0,11] [(1048573,(Tree.step 1048574 1188011 2 [3,29,3,59,3,11] []))]))])),(528391,(Tree.step 528392 962160 2 [] []))])),(524287,(Tree.step 524288 758410 2 [3,0,3] [(528391,(Tree.step 528392 891575 2 [] []))])),(528391,(Tree.step 528392 758004 2 [] []))])),(263167,(Tree.step 263168 568415 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 666264 2 [3,0,3,107] [(528391,(Tree.step 528392 776330 2 [] []))])),(528391,(Tree.step 528392 665951 2 [] []))]))])



private def total : Tree := (Tree.step 3217 35392 1 [3,0,3,7,0,3,0,3] [(4111,(Tree.step 14786 251363 2 [3,7,3,0,0,3,11,3,7,3,0,3,7] [(16447,node2),(32887,node73),(131071,(Tree.step 131072 316653 2 [3,3,0,7,3,7,3,11] [(263167,(Tree.step 263168 373645 2 [3] []))]))])),(8191,(Tree.step 8192 90061 2 [3,7,3,3,0,3,11,0,3,7] [(16381,(Tree.step 16382 133099 2 [3,7,3,0,0,3,11,3,7,181,3,7] [(16447,(Tree.step 16448 283878 2 [7,3,0,3,3,11,3,0,7,3,181,3,7,3,7,3,5,3] [(131071,(Tree.step 131072 354124 2 [3,3,0,7,3,3,5,3,11] [(263167,(Tree.step 263168 414402 2 [3] []))])),(263167,(Tree.step 263168 332643 2 [3] []))])),(131071,(Tree.step 131072 158206 2 [3,7] []))])),(16447,(Tree.step 16448 148472 2 [7,3,0,3,11,3,7,3,7,3,7,3,5] [(131071,(Tree.step 131072 174502 2 [3,7,5] []))]))])),(16447,(Tree.step 16448 51994 1 [7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 11 [] [] 608 total = true := by decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1778

/- Four raw H3 companion or dyadic balances are incompatible with their mass
intervals. The final theorem accepts both literal equations in the 607 branch. -/
namespace OMA.Weight257After1000
open Finset OMA.Weight257FiniteSource

set_option exponentiation.threshold 20000

/-- The Y balance alone excludes the chosen record at 1075. -/
theorem no1075 {e : ℕ} (je : 1075≤e) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-5)*(∏r∈P,(r+1))=
      2^(((257^1075:ℕ).log2)+1)*257^(e-1075)*(4196191/31)*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={607,223,19,7,5,3}) (O:={607,223}) (T:=257^e) (i:=((257^1075:ℕ).log2)+1) (k:=e-1075)
    (u:=(23-5)) (v:=(4196191/31)) (b:=1995) (g:=Weight257Check1075.target)
    (@Weight257Check1075.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (show 8≤e by omega))) (odd_scale (d:=((257^1075:ℕ).log2)) je) (by decide +kernel) bal

/-- The Y balance alone excludes the chosen record at 1201. -/
theorem no1201 {e : ℕ} (je : 1201≤e) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-10)*(∏r∈P,(r+1))=
      2^(((257^1201:ℕ).log2)+1)*257^(e-1201)*(4196191/607)*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={223,31,7}) (O:={223,31}) (T:=257^e) (i:=((257^1201:ℕ).log2)+1) (k:=e-1201)
    (u:=(23-10)) (v:=(4196191/607)) (b:=7) (g:=Weight257Check1201.target)
    (@Weight257Check1201.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (show 8≤e by omega))) (odd_scale (d:=((257^1201:ℕ).log2)) je) (by decide +kernel) bal

/-- The X balance alone excludes the chosen record at 1280. -/
theorem no1280 {a : ℕ} (ha : 64≤a) (da : ((257^1280:ℕ).log2)≤a) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (2^a+1)*2^8*(∏r∈P,(r+1))=
      2^(a-((257^1280:ℕ).log2))*257^(1280)*223*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={223,7}) (O:={223}) (T:=2^a) (i:=a-((257^1280:ℕ).log2)) (k:=1280)
    (u:=8) (v:=223) (b:=7) (g:=Weight257Check1280.target)
    (@Weight257Check1280.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1280) da) (by decide +kernel) bal

/-- The X balance alone excludes the chosen record at 1778. -/
theorem no1778 {a : ℕ} (ha : 64≤a) (da : ((257^1778:ℕ).log2)≤a) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=
      2^(a-((257^1778:ℕ).log2))*257^(1778)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-((257^1778:ℕ).log2)) (k:=1778)
    (u:=0) (v:=1) (b:=1) (g:=Weight257Check1778.target)
    (@Weight257Check1778.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1778) da) (by decide +kernel) bal

/-- Every one of the four quotient-band possibilities between 1001 and 2000
is incompatible with the original balance pair. -/
theorem exclude_four {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (records : (j=1075 ∧ w=(5,31)) ∨ (j=1201 ∧ w=(10,607)) ∨
      (j=1280 ∧ w=(8,223)) ∨ (j=1778 ∧ w=(0,1)))
    (da : (257^j:ℕ).log2≤a) (ha : 64≤a) (je : j≤e) (no607 : 607∉U∪V)
    (prime : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (left : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (right : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  have xu (p : ℕ) (h : p∈U) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨big,pp,nt,_,_⟩ := prime p (mem_union_left _ h)
    exact ⟨big,pp,nt⟩
  have yv (p : ℕ) (h : p∈V) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨big,pp,nt,_,_⟩ := prime p (mem_union_right _ h)
    exact ⟨big,pp,nt⟩
  have x607 : 607∉U := fun h => no607 (mem_union_left _ h)
  have y607 : 607∉V := fun h => no607 (mem_union_right _ h)
  rcases records with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no1075 je y607 yv right
  · exact no1201 je y607 yv right
  · exact no1280 ha da x607 xu left
  · exact no1778 ha da x607 xu left

end OMA.Weight257After1000

#print axioms OMA.Weight257After1000.exclude_four
