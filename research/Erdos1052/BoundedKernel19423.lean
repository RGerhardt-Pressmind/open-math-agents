import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-! A bounded third repeated prime in the 19423 alternative.

If the repeated-prime product is at most 1+1/10^11, the ordinary prime support up to one trillion
is closed under the odd prime divisors of p+1. The finite product certificate and the seven
possible crossings of that threshold bound the full product strictly below two.
Admissibility then forces a third repeated prime between 25000 and 5*10^20.
-/

/- Weighted kernel-leaf and Mersenne path bounds for the H3 hypotheses of reduction 44122.

The dyadic exponent, the repeated-prime product, the finite Mersenne weights,
the Mersenne tail, and the kernel-leaf weights enter independently.
The coefficient of the modular fiber table is a free rational parameter.
-/


/- Weighted kernel leaves and independent Mersenne weights for the 128-modulo-256 branch. -/

namespace OMA.WeightedLeaf128

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11

abbrev oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

abbrev FiberData (N : Finset ℕ) (u : ℕ) :=
  u≠0 ∧ u≠1 ∧ ∀r : ℕ, r.Prime → r∣u → r∈N

abbrev KernelLeaf (N : Finset ℕ) (q : ℕ) :=
  2∣q+1 ∧ (q+1)%3=2 ∧ oddPart q≠1 ∧ ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N

abbrev KernelBound (N P : Finset ℕ) (β : ℕ → ℚ) (F : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) → ∏q∈L, β q ≤ F

abbrev MersenneBound (P : Finset ℕ) (β : ℕ → ℚ) (M : ℚ) :=
  ∀L : Finset ℕ, L⊆P → (∀q∈L, ∃k : ℕ, q+1=2^k) → ∏q∈L, β q ≤ M

abbrev FiberPoints (u : ℕ) (A : Finset ℕ) :=
  ∀q∈A, (q+1)%3=2 ∧ ∃k : ℕ, 1≤k ∧ q+1=2^k*u

abbrev FiberBound (N P : Finset ℕ) (β x : ℕ → ℚ) :=
  ∀u : ℕ, FiberData N u → 3≤u → u%3≠0 → ∀A : Finset ℕ, A⊆P →
    FiberPoints u A → ∏q∈A, β q ≤ 1+x u

abbrev EdgeBound (N P : Finset ℕ) (β : ℕ → ℚ) :=
  ∀p∈P, ∀c∈P, c∣p+1 →
    (∀d : ℕ, d.Prime → d≠2 → d∉N → d∣p+1 → c≤d) →
    β c≠((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c

abbrev Balance (m K K' : ℕ) (P : Finset ℕ) :=
  (2^m+1)*K'*(∏p∈P, (p+1))=2^(m+1)*K*(∏p∈P, p)

theorem fiber_inputs {N : Finset ℕ} (floor : ∀z∈N, 25000≤z) {u : ℕ} (hu : FiberData N u) :
    25001≤u ∧ ¬3∣u ∧ ¬5∣u ∧ ¬7∣u := by
  have le := floor _ (hu.2.2 _ (Nat.minFac_prime hu.2.1) (Nat.minFac_dvd u))
  have upper := Nat.minFac_le (Nat.pos_of_ne_zero hu.1)
  have off {r : ℕ} (rp : r.Prime) (rl : r<25000) : ¬r∣u :=
    fun rd => (not_le_of_gt rl) (floor r (hu.2.2 r rp rd))
  have n2 := off Nat.prime_two (by decide)
  exact ⟨by omega,off Nat.prime_three (by decide),off (by norm_num) (by decide),off (by norm_num) (by decide)⟩

theorem fiber_floor {A : Finset ℕ} {u : ℕ} (ul : 25001≤u) (pts : FiberPoints u A) :
    ∀q∈A,50000≤q := by
  intro q hq
  obtain ⟨_,k,hk,eq⟩ := pts q hq
  have ge : 2^1≤2^k := Nat.pow_le_pow_right (by decide) hk
  have big := Nat.mul_le_mul_right u ge
  omega

theorem product_from_sum {ι : Type*} [DecidableEq ι] (U : Finset ι) (x : ι → ℚ) {D : ℚ}
    (nn : ∀u∈U, 0≤x u) (lt1 : D<1) (mass : ∑u∈U,x u ≤ D) :
    ∏u∈U,(1+x u) ≤ 1/(1-D) := by
  have crude := one_sub_sum_mul_prod_le U x nn
  have pos : 0 ≤ ∏u∈U,(1+x u) := Finset.prod_nonneg fun u hu => by linarith [nn u hu]
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1-D≤1-∑u∈U,x u) pos]

/-- An additive bound on the excess of the actual leaf weights gives a direct product bound. -/
theorem nleaf_additive {N P : Finset ℕ} {β : ℕ → ℚ} {D : ℚ} (lt1 : D<1)
    (one : ∀q∈P,1≤β q) (mass : ∀L : Finset ℕ, L⊆P → (∀q∈L, KernelLeaf N q) →
      ∑q∈L,(β q-1) ≤ D) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  have h := product_from_sum L (fun q => β q-1)
    (fun q hq => by linarith [one q (sub hq)]) lt1 (mass L sub leaf)
  simpa only [add_sub_cancel] using h

/-- Group the original weights by odd part. A caller may provide a different product
estimate on every fiber or restrict it to the actual simple primes in P. -/
theorem nleaf3 {N P : Finset ℕ} {β x : ℕ → ℚ} {D : ℚ}
    (no3 : 3∉N) (positive : ∀q∈P, 0≤β q) (nn : ∀u, FiberData N u → 0≤x u)
    (lt1 : D<1) (mass : ∀U : Finset ℕ, (∀u∈U, FiberData N u) → ∑u∈U, x u ≤ D)
    (fiber : FiberBound N P β x) : KernelBound N P β (1/(1-D)) := by
  intro L sub leaf
  let U := L.image oddPart
  have data : ∀q∈L, oddPart q≠0 ∧ ¬2∣oddPart q ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*oddPart q := by
    intro q hq
    have nz : q+1≠0 := by omega
    exact ⟨(Nat.ordCompl_pos 2 nz).ne',Nat.not_dvd_ordCompl Nat.prime_two nz,
      Nat.prime_two.factorization_pos_of_dvd nz (leaf q hq).1,(Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have actual : ∀u∈U, FiberData N u ∧ 3≤u ∧ u%3≠0 := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨nz,odd,_,_⟩ := data q hq
    obtain ⟨_,_,ne,smooth⟩ := leaf q hq
    have factors : ∀r : ℕ, r.Prime → r∣oddPart q → r∈N := fun r rp rd =>
      smooth r rp (fun e => odd (e ▸ rd)) (rd.trans (Nat.ordCompl_dvd (q+1) 2))
    exact ⟨⟨nz,ne,factors⟩,by omega,fun d => no3 (factors 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero d))⟩
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q hq => Finset.mem_image_of_mem _ hq)]
  refine (Finset.prod_le_prod (g:=fun u : ℕ => 1+x u)
    (fun u _ => Finset.prod_nonneg fun q hq => positive q (sub (Finset.mem_filter.mp hq).1)) ?_).trans
    (product_from_sum U x (fun u hu => nn u (actual u hu).1) lt1 (mass U fun u hu => (actual u hu).1))
  intro u hu
  obtain ⟨du,ul,u3⟩ := actual u hu
  apply fiber u du ul u3 _ (fun q hq => sub (Finset.mem_filter.mp hq).1)
  intro q hq
  obtain ⟨hqL,hqu⟩ := Finset.mem_filter.mp hq
  obtain ⟨_,_,hk,eq⟩ := data q hqL
  exact ⟨(leaf q hqL).2.1,_,hk,by simpa only [hqu] using eq⟩

end OMA.WeightedLeaf128

/- # Products of the simple prime factors in the eightfold dyadic branch -/

open scoped BigOperators
open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

namespace OMA.Large128.Mass

def fixed : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}

def weight (p : ℕ) : ℚ := (1 + (p : ℚ)) / p

theorem product_simple_le_two {n : ℕ} (hn : IsUnitaryPerfect n) {X : Finset ℕ}
    (hx : ∀ p ∈ X, p.Prime ∧ p ∣ n ∧ n.factorization p = 1) :
    ∏ p ∈ X, weight p ≤ 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  let W : ℕ → ℚ := fun p => (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  have hW (p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ W p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    apply (le_div_iff₀ (pow_pos hp0 _)).2
    simp
  have num : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have den : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn0
  have bal : ∏ p ∈ n.primeFactors, W p = 2 := by
    dsimp [W]
    rw [Finset.prod_div_distrib, num, den]
    exact mul_div_cancel_right₀ 2 (by exact_mod_cast hn0)
  have sub : X ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hx p hp).1, (hx p hp).2.1, hn0⟩
  calc
    ∏ p ∈ X, weight p = ∏ p ∈ X, W p := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [W, weight, (hx p hp).2.2]
    _ ≤ ∏ p ∈ n.primeFactors, W p := Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => le_trans zero_le_one (hW p (sub hp))) (fun p hp _ => hW p hp)
    _ = 2 := bal

end OMA.Large128.Mass

/- Finite sets used to test the ordinary support below one trillion. -/
namespace OMA.Large128.Kernel19423
abbrev T : ℕ := 1000000000000
abbrev w (p : ℕ) : ℚ := 1+1/(p:ℚ)
def fixed : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
def spent : Finset ℕ := {3,5,7,19,31,607}
def free : Finset ℕ := {223,3967,8191,19423}
def candidates : Finset ℕ := [
  126943,131071,155383,262111,524221,524287,1048447,
  1048573,1769281,2031103,2096893,4194271,7077127,8662657,
  14154247,16248703,16248823,16777183,17325313,28308493,33554167,
  56616991,67108351,116916223,233803903,259979263,277205023,452936191,
  519962623,536866807,554410111,616408327,636452863,1039917313,1073733343,
  1108813087,1272750343,2079833983,2147205121,2147477503,2147483647,3156397303,
  4159668223,4159700983,5091590143,7246974463,7482616927,8588877823,15454180087,
  16636749061,16636772863,25251176647,25251178423,33277345663,39449568337,57975799807,
  57975824383,59860992511,61816720351,68718952447,70955831677,115951599613,119721977887,
  133110050911,137422045183,137437872127,141911646973,141928988671,231874874353,266186015041,
  266187984991,266218004677,274810540063,274842255487,274842779647,274842779713,274918075441,
  325863244831,449199206593,478830393343,515668616257,532372030081,549686607871,567646652977,
  567712300543,808037652703,834314167327,927606013951,927613313281,957659420671
].toFinset
def smallUniverse := fixed ∪ candidates
def supportPool := free ∪ candidates
end OMA.Large128.Kernel19423

/- Exact closure of the allowed squarefree odd cofactors below half the cutoff. -/
namespace OMA.Large128.Kernel19423

private def co0 : Finset ℕ := [1,223,3967,8191,19423,126943,131071,155383,262111,524221].toFinset
private def co1 : Finset ℕ := [524287,884641,1048447,1048573,1769281,1826593,2031103,2096893,4194271,4331329].toFinset
private def co2 : Finset ℕ := [7077127,8662657,14154247,16248703,16248823,16777183,17325313,28308289,28308493,29228833].toFinset
private def co3 : Finset ℕ := [32493697,33554167,34650409,56616991,58450753,67108351,77051041,116901283,116916001,116916223].toFinset
private def co4 : Finset ℕ := [159093793,233803681,233803903,233831779,259979263,277205023,394549663,452935969,452936191,467607139].toFinset
private def co5 : Finset ℕ := [503582881,519958657,519962623,536866807,554410111,616404361,616408327,636452863,935322433,1039790113].toFinset
private def co6 : Finset ℕ := [1039794337,1039917313,1073602561,1073733343,1108813087,1272742153,1272750343,1578199321,1931772511,2079584707].toFinset
private def co7 : Finset ℕ := [2079833983,2079846529,2146951201,2147205121,2147477503,2147483647,2465613889,2545792033,3018004009,3156397081].toFinset
private def co8 : Finset ℕ := [3156397303,3623460769,3623487529,3741311809,3863544799,4159189249,4159668223,4159689091,4159700983,4293894211].toFinset
private def co9 : Finset ℕ := [4294434817,5090981953,5091590143,6312793939,7018737727,7246094431,7246974463,7482579241,7482616927,8057385601].toFinset
private def co10 : Finset ℕ := [8318374531,8587829377,8588861443,8588877823,10181944483,10183226401,12625588993,14492180671,14965162273,15454180087].toFinset
private def co11 : Finset ℕ := [16636749061,16636764673,16636772863,16638545953,16638673057,17175650563,17182382143,19724784169,20363986081,20366205193].toFinset
private def co12 : Finset ℕ := [20366433379,25251176647,25251178423,26072317729,28074962809,33273156673,33277345663,34355150881,34355273761,34364744863].toFinset
private def co13 : Finset ℕ := [34364760319,35477915839,39449568337,39450113569,40727593513,40727952739,52138270369,56149897849,57968747257,57975375649].toFinset
private def co14 : Finset ℕ := [57975799807,57975824383,59860992511,61816720129,61816720351,64458604801,64459080841,66546186403,66554564641,66555084961].toFinset
private def co15 : Finset ℕ := [68710170691,68718821377,68718952447,68729516671,70955823487,70955831677,81455031643,81465286921,81465325633,101004770593].toFinset
private def co16 : Finset ℕ := [112298982463,112299791731,115937437177,115950780511,115951599613,115951664929,119721297961,119721977887,123633454753,133093007521].toFinset
private def co17 : Finset ℕ := [133093126273,133094109193,133109002339,133109380489,133110050911,137404090531,137420996737,137421389857,137421905953,137422045183].toFinset
private def co18 : Finset ℕ := [137437511683,137437872127,137458172503,137459037721,137459056921,141911638783,141911646973,141928988449,141928988671,162910840201].toFinset
private def co19 : Finset ℕ := [162930418459,168254786911,224597837983,224599603297,231873195199,231874137151,231874866163,231874874353,231901429951,231901560799].toFinset
private def co20 : Finset ℕ := [239413371103,239442535489,247265318401,257834308129,266185888099,266186015041,266187984991,266218004677,266218701313,266218828417].toFinset
private def co21 : Finset ℕ := [274809491617,274810540063,274841862403,274842181897,274842255427,274842255487,274842517603,274842779647,274842779713,274916189623].toFinset
private def co22 : Finset ℕ := [274917939481,274918075441,283821500119,283823326489,315598558369,315598877449,315600889129,325821525019,325863225409,325863244831].toFinset
private def co23 : Finset ℕ := [336509554399,449199206593,463747389661,463748012191,463749773281,463802978209,463805775967,463806656641,478770117823,478826741983].toFinset
private def co24 : Finset ℕ := [478830393343,478887483169,478888853281].toFinset
def cofactors : Finset ℕ := co0 ∪ (co1 ∪ (co2 ∪ (co3 ∪ (co4 ∪ (co5 ∪ (co6 ∪ (co7 ∪ (co8 ∪ (co9 ∪ (co10 ∪ (co11 ∪ (co12 ∪ (co13 ∪ (co14 ∪ (co15 ∪ (co16 ∪ (co17 ∪ (co18 ∪ (co19 ∪ (co20 ∪ (co21 ∪ (co22 ∪ (co23 ∪ (co24))))))))))))))))))))))))
private def witnesses : Finset ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,107,109,113,127,131,137,139,149,151,163,173,181,191,197,199,211,223,227,229,233,239,251,269,271,277,281,283,317,331,347,353,373,379,383,421,431,439,449,461,563,619,643,673,701,761,827,839,883,907,1009,1091,1109,1433,1439,1447,1451,1453,1511,1531,1601,1847,1889,2089,2239,2251,2297,2411,2693,2797,2927,3041,3347,3623,3697,4021,4507,4903,5197,5783,5813,6373,6917,7649,7817,8941,9241,9439,11083,11467,11903,13997,15101,16553,18583,19379,20479,20897,21407,22441,23057,23593,24733,25463,26591,26597,26833,27823,28201,28627,30241,33601,33773,51361,55381,68699,83903,127481,133447,172199,175211,220543,240997,274223,440717,516793,822587,1161757,2377769].toFinset

private abbrev Grow (v : ℕ) := ∀c∈supportPool, ¬c∣v → v*c≤T/2 → v*c∈cofactors
private abbrev Row (v : ℕ) := ∀k : Fin 40, let p := 2^k.val*v-1
  50000≤p → p≤T → p%3=1 → p∈candidates ∨ ∃s∈witnesses,1<s ∧ s<p ∧ s∣p

set_option maxRecDepth 8192

private theorem partGrow0 : ∀v∈co0, Grow v := by decide +kernel
private theorem partRow0 : ∀v∈co0, Row v := by decide +kernel
private theorem partGrow1 : ∀v∈co1, Grow v := by decide +kernel
private theorem partRow1 : ∀v∈co1, Row v := by decide +kernel
private theorem partGrow2 : ∀v∈co2, Grow v := by decide +kernel
private theorem partRow2 : ∀v∈co2, Row v := by decide +kernel
private theorem partGrow3 : ∀v∈co3, Grow v := by decide +kernel
private theorem partRow3 : ∀v∈co3, Row v := by decide +kernel
private theorem partGrow4 : ∀v∈co4, Grow v := by decide +kernel
private theorem partRow4 : ∀v∈co4, Row v := by decide +kernel
private theorem partGrow5 : ∀v∈co5, Grow v := by decide +kernel
private theorem partRow5 : ∀v∈co5, Row v := by decide +kernel
private theorem partGrow6 : ∀v∈co6, Grow v := by decide +kernel
private theorem partRow6 : ∀v∈co6, Row v := by decide +kernel
private theorem partGrow7 : ∀v∈co7, Grow v := by decide +kernel
private theorem partRow7 : ∀v∈co7, Row v := by decide +kernel
private theorem partGrow8 : ∀v∈co8, Grow v := by decide +kernel
private theorem partRow8 : ∀v∈co8, Row v := by decide +kernel
private theorem partGrow9 : ∀v∈co9, Grow v := by decide +kernel
private theorem partRow9 : ∀v∈co9, Row v := by decide +kernel
private theorem partGrow10 : ∀v∈co10, Grow v := by decide +kernel
private theorem partRow10 : ∀v∈co10, Row v := by decide +kernel
private theorem partGrow11 : ∀v∈co11, Grow v := by decide +kernel
private theorem partRow11 : ∀v∈co11, Row v := by decide +kernel
private theorem partGrow12 : ∀v∈co12, Grow v := by decide +kernel
private theorem partRow12 : ∀v∈co12, Row v := by decide +kernel
private theorem partGrow13 : ∀v∈co13, Grow v := by decide +kernel
private theorem partRow13 : ∀v∈co13, Row v := by decide +kernel
private theorem partGrow14 : ∀v∈co14, Grow v := by decide +kernel
private theorem partRow14 : ∀v∈co14, Row v := by decide +kernel
private theorem partGrow15 : ∀v∈co15, Grow v := by decide +kernel
private theorem partRow15 : ∀v∈co15, Row v := by decide +kernel
private theorem partGrow16 : ∀v∈co16, Grow v := by decide +kernel
private theorem partRow16 : ∀v∈co16, Row v := by decide +kernel
private theorem partGrow17 : ∀v∈co17, Grow v := by decide +kernel
private theorem partRow17 : ∀v∈co17, Row v := by decide +kernel
private theorem partGrow18 : ∀v∈co18, Grow v := by decide +kernel
private theorem partRow18 : ∀v∈co18, Row v := by decide +kernel
private theorem partGrow19 : ∀v∈co19, Grow v := by decide +kernel
private theorem partRow19 : ∀v∈co19, Row v := by decide +kernel
private theorem partGrow20 : ∀v∈co20, Grow v := by decide +kernel
private theorem partRow20 : ∀v∈co20, Row v := by decide +kernel
private theorem partGrow21 : ∀v∈co21, Grow v := by decide +kernel
private theorem partRow21 : ∀v∈co21, Row v := by decide +kernel
private theorem partGrow22 : ∀v∈co22, Grow v := by decide +kernel
private theorem partRow22 : ∀v∈co22, Row v := by decide +kernel
private theorem partGrow23 : ∀v∈co23, Grow v := by decide +kernel
private theorem partRow23 : ∀v∈co23, Row v := by decide +kernel
private theorem partGrow24 : ∀v∈co24, Grow v := by decide +kernel
private theorem partRow24 : ∀v∈co24, Row v := by decide +kernel

theorem grow {v : ℕ} (m : v∈cofactors) : Grow v := by
  simp only [cofactors,Finset.mem_union] at m
  rcases m with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · exact partGrow0 v m
  · exact partGrow1 v m
  · exact partGrow2 v m
  · exact partGrow3 v m
  · exact partGrow4 v m
  · exact partGrow5 v m
  · exact partGrow6 v m
  · exact partGrow7 v m
  · exact partGrow8 v m
  · exact partGrow9 v m
  · exact partGrow10 v m
  · exact partGrow11 v m
  · exact partGrow12 v m
  · exact partGrow13 v m
  · exact partGrow14 v m
  · exact partGrow15 v m
  · exact partGrow16 v m
  · exact partGrow17 v m
  · exact partGrow18 v m
  · exact partGrow19 v m
  · exact partGrow20 v m
  · exact partGrow21 v m
  · exact partGrow22 v m
  · exact partGrow23 v m
  · exact partGrow24 v m

theorem rows {v : ℕ} (m : v∈cofactors) : Row v := by
  simp only [cofactors,Finset.mem_union] at m
  rcases m with m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m|m
  · exact partRow0 v m
  · exact partRow1 v m
  · exact partRow2 v m
  · exact partRow3 v m
  · exact partRow4 v m
  · exact partRow5 v m
  · exact partRow6 v m
  · exact partRow7 v m
  · exact partRow8 v m
  · exact partRow9 v m
  · exact partRow10 v m
  · exact partRow11 v m
  · exact partRow12 v m
  · exact partRow13 v m
  · exact partRow14 v m
  · exact partRow15 v m
  · exact partRow16 v m
  · exact partRow17 v m
  · exact partRow18 v m
  · exact partRow19 v m
  · exact partRow20 v m
  · exact partRow21 v m
  · exact partRow22 v m
  · exact partRow23 v m
  · exact partRow24 v m

theorem co_one : 1∈cofactors := by decide +kernel
end OMA.Large128.Kernel19423

/- All ordinary primes up to the cutoff belong to the finite support table. -/
namespace OMA.Large128.Kernel19423

structure Forest (N P : Finset ℕ) : Prop where
  primes : ∀p∈P,p.Prime ∧ p≠2
  inside : fixed⊆P
  small : ∀p∈P,p<50000 → p∈fixed
  floor : ∀z∈N, 500000000000≤z
  child : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,c∣p+1 → c∈P
  unique : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,∀q∈P,c∣p+1 → c∣q+1 → p=q
  square : ∀c : ℕ,c.Prime → c≠2 → c∉N → ∀p∈P,¬c*c∣p+1

private theorem smooth_cofactor {u : ℕ} (pos : 0<u) (bound : u≤T/2)
    (allowed : ∀r : ℕ,r.Prime → r∣u → r∈supportPool ∧ ¬r*r∣u) : u∈cofactors := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases one : u=1
    · exact one ▸ co_one
    obtain ⟨p,pp,k,eq⟩ := Nat.exists_prime_and_dvd one
    have kpos : 0<k := by
      by_contra! nz
      have zero : k=0 := by omega
      simp only [zero,Nat.mul_zero] at eq
      omega
    have kl : k<u := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt kpos
    have pk : p∣u := ⟨k,eq⟩
    have ku : k∣u := ⟨p,by rw [eq,mul_comm]⟩
    have permitted := allowed p pp pk
    have nor : ¬p∣k := fun d => permitted.2 (eq ▸ Nat.mul_dvd_mul_left p d)
    have m := ih k kl kpos (by omega) (fun r rp rd =>
      ⟨(allowed r rp (rd.trans ku)).1,fun rr => (allowed r rp (rd.trans ku)).2 (rr.trans ku)⟩)
    have e : k*p=u := by rw [eq,mul_comm]
    simpa only [e] using (grow m p permitted.1 nor (e ▸ bound))

private theorem unspent {N P : Finset ℕ} (F : Forest N P) {p c : ℕ}
    (pm : p∈P) (above : 50000≤p) (pr : c.Prime) (odd : c≠2) (off : c∉N) (dvd : c∣p+1) :
    c∉spent := by
  intro cm
  have cert : ∀r∈spent,∃s∈fixed,r∣s+1 ∧ s<50000 := by decide +kernel
  obtain ⟨s,sm,sd,sl⟩ := cert c cm
  have eq := F.unique c pr odd off p pm s (F.inside sm) dvd sd
  omega

theorem small_covered {N P : Finset ℕ} (F : Forest N P) (p : ℕ) (pm : p∈P) (cap : p≤T) :
    p∈smallUniverse := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases low : p<50000
    · exact Finset.mem_union_left _ (F.small p pm low)
    have above : 50000≤p := by omega
    obtain ⟨pp,p2⟩ := F.primes p pm
    obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
    have up : 0<u := by
      have parity := Nat.odd_iff.mp odd
      omega
    have kp : 0<k := by
      by_contra! bad
      have zero : k=0 := by omega
      rw [zero,pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp odd
      have := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
      omega
    have le2 : 2≤2^k := (by decide : 2≤2^1).trans (Nat.pow_le_pow_right (by decide) kp)
    have doubled := Nat.mul_le_mul_right u le2
    have ul : u≤T/2 := by change p≤1000000000000 at cap; change u≤500000000000; omega
    have du : u∣p+1 := ⟨2^k,by rw [eq,mul_comm]⟩
    have ordfac (r : ℕ) (pr : r.Prime) (rd : r∣u) :
        r∈supportPool ∧ ¬r*r∣u := by
      have r2 : r≠2 := fun h => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (h ▸ rd))
      have rl := Nat.le_of_dvd up rd
      have exclude : r∉N := by
        intro rm
        have hi := F.floor r rm
        change u≤500000000000 at ul
        have e : r=500000000000 := by omega
        have parity := Nat.odd_iff.mp (pr.odd_of_ne_two r2)
        omega
      have step := rd.trans du
      have mem := F.child r pr r2 exclude p pm step
      have small := ih r (by omega) mem (by omega)
      have spentOut := unspent F pm above pr r2 exclude step
      have supp : r∈supportPool := by
        rcases Finset.mem_union.mp small with base|more
        · exact Finset.mem_union_left _ ((by decide : ∀q∈fixed,q∉spent → q∈free) r base spentOut)
        · exact Finset.mem_union_right _ more
      exact ⟨supp, fun rr => F.square r pr r2 exclude p pm (rr.trans du)⟩
    have uok := smooth_cofactor up ul ordfac
    have ksmall : k<40 := by
      by_contra! high
      have hpow := Nat.pow_le_pow_right (n:=2) (by decide) high
      have hmul := Nat.mul_le_mul_left (2^k) (by omega : 1≤u)
      norm_num at hpow
      change p≤1000000000000 at cap
      omega
    have res : p%3=1 := by
      have notplus : ¬3∣p+1 := fun d => unspent F pm above Nat.prime_three (by decide) (by
        intro yes; have := F.floor 3 yes; omega) d (by decide)
      have notp : ¬3∣p := fun d => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
        omega
      omega
    have row := rows uok ⟨k,ksmall⟩
    have back : 2^k*u-1=p := by omega
    change 50000≤2^k*u-1 → 2^k*u-1≤T → (2^k*u-1)%3=1 →
      2^k*u-1∈candidates ∨ _ at row
    rw [back] at row
    rcases row above cap res with mem|⟨r,_,gt,lt,dv⟩
    · exact Finset.mem_union_right _ mem
    · rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

end OMA.Large128.Kernel19423

/- An injective ordinary parent map has at most one escaping path per finite root. -/
namespace OMA.Large128.Kernel19423

theorem crossing_card (A C : Finset ℕ) (g : ℕ → ℕ) (separate : Disjoint C A)
    (cross : ∀p∈C,g p∈A)
    (unique : ∀p∈C∪A,∀q∈C∪A,g p∈A → g p=g q → p=q) :
    C.card ≤ (A.filter (fun p => g p∉A)).card := by
  let I := A.filter fun p => g p∈A
  have maps : Set.MapsTo g (C∪I : Finset ℕ) A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact cross p c
    · exact (Finset.mem_filter.mp i).2
  have sub : C∪I⊆C∪A := by
    intro p hp
    rcases Finset.mem_union.mp hp with c|i
    · exact Finset.mem_union_left _ c
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp i).1
  have inj : ((C∪I : Finset ℕ) : Set ℕ).InjOn g := fun p hp q hq e =>
    unique p (sub hp) q (sub hq) (maps hp) e
  have bound := Finset.card_le_card_of_injOn g maps inj
  have dj : Disjoint C I := separate.mono_right (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint dj] at bound
  have split := Finset.card_filter_add_card_filter_not (s:=A) (fun p => g p∈A)
  change I.card+(A.filter (fun p => g p∉A)).card=A.card at split
  omega

def mersenneRoots : Finset ℕ := {3,7,31,8191,131071,524287,2147483647}

private def obstacle (k : ℕ) : ℕ :=
  if 2∣k then 3 else if 3∣k then 7 else if 5∣k then 31 else if 7∣k then 127
  else if k=11 then 23 else if k=23 then 47 else if k=29 then 233 else 223

private theorem finite : ∀k : Fin 40, 2^(k:ℕ)-1∈insert 127 mersenneRoots ∨ 2^(k:ℕ)-1<2 ∨
    (1<obstacle k ∧ obstacle k<2^(k:ℕ)-1 ∧ obstacle k∣2^(k:ℕ)-1) := by decide +kernel

theorem small_mersenne {p k : ℕ} (pp : p.Prime) (cut : p≤T) (off : p≠127) (eq : p+1=2^k) :
    p∈mersenneRoots := by
  have kl : k<40 := by
    by_contra! high
    have big := Nat.pow_le_pow_right (n:=2) (by decide) high
    norm_num at big
    change p≤1000000000000 at cut
    omega
  have e : 2^k-1=p := by omega
  have row := finite ⟨k,kl⟩
  change 2^k-1∈insert 127 mersenneRoots ∨ 2^k-1<2 ∨ (1<obstacle k ∧ obstacle k<2^k-1 ∧ obstacle k∣2^k-1) at row
  rw [e] at row
  rcases row with mem|lo|⟨lb,ub,dv⟩
  · exact (Finset.mem_insert.mp mem).resolve_left off
  · exact (not_lt_of_ge pp.two_le lo).elim
  · rcases (Nat.dvd_prime pp).mp dv with one|self <;> omega

end OMA.Large128.Kernel19423

/- The selected ordinary child map and the seven roots below the cutoff. -/
namespace OMA.Large128.Kernel19423
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le)

abbrev Chosen (N : Finset ℕ) (g : ℕ → ℕ) :=
  ∀p : ℕ, g p∣p+1 ∧
    (g p=1 → ∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈N) ∧
    (g p≠1 → (g p).Prime ∧ g p≠2 ∧ g p∉N) ∧
    (∀c : ℕ,c.Prime → c≠2 → c∉N → c∣p+1 → g p≤c)

abbrev smallPart (P : Finset ℕ) := P.filter (fun p => p≤T)
abbrev largePart (P : Finset ℕ) := P.filter (fun p => ¬p≤T)

theorem off_small_factor {N P : Finset ℕ} (F : Forest N P) {p r : ℕ} (pm : p∈P) (cut : p≤T)
    (rp : r.Prime) (r2 : r≠2) (step : r∣p+1) : r∉N := by
  have lim := two_mul_le rp r2 (F.primes p pm).1 (F.primes p pm).2 step
  intro rm
  have big := F.floor r rm
  change p≤1000000000000 at cut
  have er : r=500000000000 := by omega
  have parity := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
  omega

theorem chosen_ne_one {N P : Finset ℕ} (F : Forest N P) {u : ℕ} (m : u∈P) : u≠1 := by
  rintro rfl
  exact Nat.not_prime_one (F.primes _ m).1

theorem cap_child {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (cp : g p∈P) : g p<p := by
  obtain ⟨pr,odd,_⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  have le := two_mul_le pr odd (F.primes p pm).1 (F.primes p pm).2 (hg p).1
  have pos := pr.two_le
  omega

theorem distinct_children {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {p q : ℕ} (pm : p∈P) (qm : q∈P) (cp : g p∈P) (eq : g p=g q) : p=q := by
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 (chosen_ne_one F cp)
  exact F.unique _ pr odd out p pm q qm (hg p).1 (eq ▸ (hg q).1)

theorem kernel_factors {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (pm : p∈P) (root : g p∉P) : ∀r : ℕ,r.Prime → r≠2 → r∣p+1 → r∈N := by
  by_cases one : g p=1
  · exact (hg p).2.1 one
  obtain ⟨pr,odd,out⟩ := (hg p).2.2.1 one
  exact (root (F.child _ pr odd out p pm (hg p).1)).elim

theorem root_below {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g) {p : ℕ}
    (m : p∈smallPart P) (stop : g p∉smallPart P) : p∈mersenneRoots := by
  obtain ⟨pm,cut⟩ := Finset.mem_filter.mp m
  have no : g p∉P := fun cp => stop (Finset.mem_filter.mpr ⟨cp,(cap_child F hg pm cp).le.trans cut⟩)
  have only := kernel_factors F hg pm no
  obtain ⟨k,u,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1≠0)
  have one : u=1 := by
    by_contra ne
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd ne
    have r2 : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (e ▸ rd))
    have step : r∣p+1 := rd.trans ⟨2^k,by rw [eq,mul_comm]⟩
    exact off_small_factor F pm cut rp r2 step (only r rp r2 step)
  have np : p≠127 := fun eq => (by decide : 127∉fixed) (eq ▸ F.small p pm (by omega))
  apply small_mersenne (F.primes p pm).1 cut np (k:=k)
  simpa only [one,mul_one] using eq

theorem at_most_seven_crossings {N P : Finset ℕ} (F : Forest N P) {g : ℕ → ℕ} (hg : Chosen N g)
    {C : Finset ℕ} (large : C⊆largePart P) (touch : ∀p∈C,g p∈smallPart P) : C.card≤7 := by
  have outside : Disjoint C (smallPart P) := Finset.disjoint_left.mpr (fun _ hC hs =>
    (Finset.mem_filter.mp (large hC)).2 (Finset.mem_filter.mp hs).2)
  have inP : C∪smallPart P⊆P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact (Finset.mem_filter.mp (large h)).1
    · exact (Finset.mem_filter.mp h).1
  have bound := crossing_card (smallPart P) C g outside touch
    (fun _ hp _ hq cp eq => distinct_children F hg (inP hp) (inP hq) (Finset.mem_filter.mp cp).1 eq)
  have span : (smallPart P).filter (fun q => g q∉smallPart P) ⊆ mersenneRoots := fun p hp =>
    root_below F hg (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  exact bound.trans ((Finset.card_le_card span).trans (by decide : mersenneRoots.card≤7))

end OMA.Large128.Kernel19423

/- Quantitative effects of a kernel product at most one plus one hundred-billionth. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem ratio_tiny {N Z : Finset ℕ} (hZ : Z⊆N) (hNb : ∀z∈N, 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) :
    ∏z∈Z,(1+1/(z:ℚ)^2) ≤ 1+1/12500000000000000 := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (25000 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 25000 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 125000 * (5 / (z : ℚ)) = 1 / 25000 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 125000 * (5 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 125000 * (5 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

theorem smooth_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY5 : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,1/(u:ℚ) ≤ 1/5*(25000/24999)*(1/100000000000) := by
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 U) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le
          omega)⟩
      · obtain ⟨h0, _, hr⟩ := hU u hu'
        exact ⟨h0, hr⟩)
  rw [Finset.sum_insert h1U] at hs
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤
      ∏ z ∈ N, (1 + 1 / 5 * (25000 / 24999) * (5 / (z : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      exact div_nonneg (by linarith) (by linarith)
    · have h : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      have e : (1 : ℚ) / 5 * (25000 / 24999) * (5 / (z : ℚ)) = 25000 / (24999 * (z : ℚ)) := by
        field_simp
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + 25000 / (24999 * (z : ℚ))) * ((z : ℚ) - 1) = (z : ℚ) - 1 + 25000 / 24999 -
          25000 / (24999 * (z : ℚ)) := by
        field_simp
        ring
      rw [this]
      have : 25000 / (24999 * (z : ℚ)) ≤ 1 / 24999 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  have hL2 := prod_one_add_mul_le N (fun z => 5 / (z : ℚ)) (1 / 5 * (25000 / 24999))
    (by norm_num) (by norm_num)
    (fun z hz => by
      have : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
      positivity)
  simp only [Nat.cast_one, div_one] at hs
  have hfin := hs.trans (hprod.trans hL2)
  have h0 : (0 : ℚ) ≤ 1 / 5 * (25000 / 24999) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left (show ∏ z ∈ N, (1 + 5 / (z : ℚ)) - 1 ≤ 100000000001 / 100000000000 - 1 by
    linarith) h0]

/-- The constant C is free, so a new modular fiber table can be substituted directly. -/
theorem weighted_tiny {N : Finset ℕ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) {C : ℚ} (C0 : 0≤C)
    (U : Finset ℕ) (hU : ∀u∈U,FiberData N u) :
    ∑u∈U,C/((u:ℚ)-1) ≤ C*(25000/24999)^2/500000000000 := by
  calc
    ∑u∈U,C/((u:ℚ)-1) ≤ ∑u∈U,(C*(25000/24999))*(1/(u:ℚ)) := by
      apply Finset.sum_le_sum
      intro u hu
      have floor := (fiber_inputs (fun z hz => (hN z hz).2) (hU u hu)).1
      have uq : (25001:ℚ)≤u := by exact_mod_cast floor
      have frac : 1/((u:ℚ)-1) ≤ 25000/(24999*(u:ℚ)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      calc C/((u:ℚ)-1) = C*(1/((u:ℚ)-1)) := by ring
           _ ≤ C*(25000/(24999*(u:ℚ))) := mul_le_mul_of_nonneg_left frac C0
           _ = (C*(25000/24999))*(1/(u:ℚ)) := by ring
    _ = (C*(25000/24999))*(∑u∈U,1/(u:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(25000/24999))*(1/5*(25000/24999)*(1/100000000000)) :=
      mul_le_mul_of_nonneg_left (smooth_tiny hN hY U hU) (by positivity)
    _ = C*(25000/24999)^2/500000000000 := by ring

/-- Assemble the table and the thin-kernel hypothesis into one leaf certificate. -/
theorem nleaf_tiny {N P : Finset ℕ} {β : ℕ → ℚ} (hN : ∀z∈N,z.Prime ∧ 25000≤z)
    (hY : ∏z∈N,(1+5/(z:ℚ)) ≤ 100000000001/100000000000) (positive : ∀q∈P, 0≤β q)
    {C : ℚ} (C0 : 0≤C) (lt1 : C*(25000/24999)^2/500000000000<1)
    (fiber : FiberBound N P β (fun u => C/((u:ℚ)-1))) :
    KernelBound N P β (1/(1-C*(25000/24999)^2/500000000000)) := by
  apply nleaf3 (fun h => by have := (hN 3 h).2; omega) positive _ lt1 (weighted_tiny hN hY C0) fiber
  intro u hu
  have u0 : (25001:ℚ)≤u := by exact_mod_cast (fiber_inputs (fun z hz => (hN z hz).2) hu).1
  exact div_nonneg C0 (by linarith)




abbrev epsBound : ℚ := 100000000001/100000000000
abbrev leafCap : ℚ := 1/(1-2*(25000/24999)^2/500000000000)
abbrev kernelCap : ℚ := 1+1/12500000000000000
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem kernel_leaf_bound {N P : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 25000≤z)
    (pp : ∀p∈P,2≤p) (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) :
    KernelBound N P B leafCap := by
  apply nleaf_tiny pr thin (fun p hp => by
    have lb : (2:ℚ)≤p := by exact_mod_cast pp p hp
    exact div_nonneg (by linarith) (by linarith)) (by norm_num : (0:ℚ)≤2) (by norm_num)
  intro u _ ul u3 Q _ pts
  have upper := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11.fiber3 ul u3 Q pts
  refine upper.trans ?_
  have uq : (3:ℚ)≤u := by exact_mod_cast ul
  split_ifs
  · have h : 4/(3*(u:ℚ)-4)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith
  · have h : 2/(3*(u:ℚ)-2)≤2/((u:ℚ)-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith

theorem very_large {N : Finset ℕ} (positive : ∀z∈N,0<z)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : ∀z∈N, 500000000000≤z := by
  intro z hz
  have qz : (0:ℚ)<z := by exact_mod_cast positive z hz
  have cmp := Finset.prod_le_prod_of_subset_of_one_le (f:=fun t : ℕ => 1+5/(t:ℚ))
    (Finset.singleton_subset_iff.mpr hz) (fun t _ => by positivity)
    (fun t _ _ => by
      have : (0:ℚ)≤5/(t:ℚ) := by positivity
      linarith)
  rw [Finset.prod_singleton] at cmp
  change _≤100000000001/100000000000 at thin
  have frac : 5/(z:ℚ)≤1/100000000000 := by linarith [cmp.trans thin]
  rw [div_le_iff₀ qz] at frac
  exact_mod_cast (by linarith : (500000000000:ℚ)≤z)

end OMA.Large128.Kernel19423

/- The full tail beyond one trillion, including paths crossing from the ordinary small set. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128 (oddPart)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_child path_bound tail_bound B_step B_anti two_mul_le one_add_le_B)

abbrev mersenneCap : ℚ := ((T:ℚ)+1)/((T:ℚ)-3)
abbrev tailCap : ℚ := B T^7*(leafCap*mersenneCap)

theorem large_product {N P : Finset ℕ} (F : Forest N P) (pr : ∀z∈N,z.Prime)
    (thin : ∏z∈N,(1+5/(z:ℚ)) ≤ epsBound) : ∏p∈largePart P,w p ≤ tailCap := by
  obtain ⟨g,hg⟩ := exists_child N
  change Chosen N g at hg
  let R := largePart P
  let Z := R.filter fun q => g q∉R
  let C := Z.filter fun q => g q∈P
  let L := Z.filter fun q => g q∉P
  have rp : R⊆P := Finset.filter_subset _ _
  have zr : Z⊆R := Finset.filter_subset _ _
  have zl : L⊆Z := Finset.filter_subset _ _
  have zc : C⊆Z := Finset.filter_subset _ _
  have nn : ∀p∈P,0≤B p := by
    intro p hp
    have p2 : (2:ℚ)≤p := by exact_mod_cast (F.primes p hp).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have path : ∏p∈R,w p ≤ ∏q∈Z,B q := path_bound g B R.card R rfl
    (fun p hp => (F.primes p (rp hp)).1.pos)
    (fun _ hp cp => cap_child F hg (rp hp) (rp cp))
    (fun _ hp _ hq cp eq => distinct_children F hg (rp hp) (rp hq) (rp cp) eq)
    (fun p hp => one_add_le_B (F.primes p (rp hp)).1.two_le)
    (fun p hp cp => B_step (F.primes (g p) (rp cp)).1.two_le
      (two_mul_le (F.primes _ (rp cp)).1 (F.primes _ (rp cp)).2 (F.primes _ (rp hp)).1
        (F.primes _ (rp hp)).2 (hg p).1))
  have seven : C.card≤7 := at_most_seven_crossings F hg (Finset.Subset.trans zc zr) (fun p hp => by
    have cm := (Finset.mem_filter.mp hp).2
    have outside := (Finset.mem_filter.mp (zc hp)).2
    exact Finset.mem_filter.mpr ⟨cm,by
      by_contra cut
      exact outside (Finset.mem_filter.mpr ⟨cm,cut⟩)⟩)
  have cross : ∏p∈C,B p ≤ B T^7 := by
    calc ∏p∈C,B p ≤ ∏_p∈C,B T :=
           Finset.prod_le_prod (fun p hp => nn p (rp (zr (zc hp)))) (fun p hp => by
             have no := (Finset.mem_filter.mp (zr (zc hp))).2
             exact B_anti (by decide : 2≤T) (by omega))
         _ = B T^C.card := Finset.prod_const _
         _ ≤ B T^7 := pow_le_pow_right₀ (by norm_num [B,T]) seven
  have kernel := kernel_leaf_bound (fun z hz => ⟨pr z hz, by have := F.floor z hz; omega⟩)
    (fun p hp => (F.primes p hp).1.two_le) thin
  let H := L.filter fun q => oddPart q≠1
  let M := L.filter fun q => ¬oddPart q≠1
  have hr : ∏q∈H,B q ≤ leafCap := by
    apply kernel _ (fun q hq => rp (zr (zl (Finset.mem_filter.mp hq).1)))
    intro q hq
    obtain ⟨lq,ne⟩ := Finset.mem_filter.mp hq
    have qm := rp (zr (zl lq))
    have only := kernel_factors F hg qm (Finset.mem_filter.mp lq).2
    obtain ⟨qpr,q2⟩ := F.primes q qm
    have even : 2∣q+1 := by have := Nat.odd_iff.mp (qpr.odd_of_ne_two q2); omega
    have div : ¬3∣q+1 := fun d => by have := F.floor 3 (only 3 Nat.prime_three (by decide) d); omega
    have no : ¬3∣q := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qpr).mp dv
      have limit := (Finset.mem_filter.mp (zr (zl lq))).2
      change ¬q≤1000000000000 at limit
      omega
    exact ⟨even,by omega,ne,only⟩
  have mrep : ∀q∈M,∃k : ℕ,q+1=2^k := by
    intro q hq
    have one : oddPart q=1 := not_not.mp (Finset.mem_filter.mp hq).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2*oddPart q=q+1 at eq
    exact ⟨_,by simpa only [one,mul_one] using eq.symm⟩
  have mr : ∏q∈M,B q ≤ mersenneCap := by
    apply tail_bound M.card M T rfl (by decide)
    · intro q hq
      have no := (Finset.mem_filter.mp (zr (zl (Finset.mem_filter.mp hq).1))).2
      omega
    · intro q hq p hp lt
      obtain ⟨k,e⟩ := mrep q hq
      obtain ⟨j,d⟩ := mrep p hp
      have step : k<j := by
        by_contra! no
        have := Nat.pow_le_pow_right (n:=2) (by decide) no
        omega
      have powlim := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1≤j by omega)
      rw [pow_succ] at powlim
      omega
  have lprod : ∏q∈L,B q ≤ leafCap*mersenneCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun q => oddPart q≠1) B]
    exact mul_le_mul hr mr
      (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl (Finset.mem_filter.mp hq).1))))
      (by norm_num [leafCap])
  apply path.trans
  rw [←Finset.prod_filter_mul_prod_filter_not Z (fun q => g q∈P) B]
  exact mul_le_mul cross lprod (Finset.prod_nonneg fun q hq => nn q (rp (zr (zl hq))))
    (by norm_num [B,T])

end OMA.Large128.Kernel19423

/- Quantitative cardinality and third-prime consequences of admissibility. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem bounded_third {N : Finset ℕ} (gap : ∀z∈N,N.card+3≤z)
    (admissible : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (mass : epsBound < ∏z∈N,(1+5/(z:ℚ))) (first : 59649589127497217∈N) :
    N.card≤954000000 ∧ ∃z∈N,z≠59649589127497217 ∧ z<500000000000000000000 := by
  change (100000000001:ℚ)/100000000000 < _ at mass
  let g := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))-1
  have identity : ∀z∈N, g z=((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ)) := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    have nonzero : (z:ℚ)-2-(N.card:ℚ)≠0 := by linarith
    dsimp [g]
    field_simp
    ring
  have nn : ∀z∈N,0≤g z := by
    intro z hz
    have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
    rw [identity z hz]
    exact div_nonneg (by positivity) (by linarith)
  have card : N.card≤954000000 := by
    by_contra! many
    have big : (954000001:ℚ)≤N.card := by exact_mod_cast many
    have cmp : ∏z∈N,(1+5/(z:ℚ)) ≤ ∏z∈N,(1+(5/954000004)*g z) := by
      apply Finset.prod_le_prod (fun z _ => by positivity)
      intro z hz
      have order : (N.card:ℚ)+3≤z := by exact_mod_cast gap z hz
      rw [identity z hz]
      have fac : 1≤(5/954000004:ℚ)*((N.card:ℚ)+3)/5 := by linarith
      have den : 0<(z:ℚ)-2-(N.card:ℚ) := by linarith
      have z0 : 0<(z:ℚ) := by linarith
      have lo : 5/(z:ℚ) ≤ 5/((z:ℚ)-2-(N.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) den (by linarith)
      have prod := mul_le_mul_of_nonneg_right fac (div_nonneg (by norm_num : (0:ℚ)≤5) den.le)
      rw [one_mul] at prod
      calc 1+5/(z:ℚ) ≤ 1+(5/954000004)*((N.card:ℚ)+3)/5*(5/((z:ℚ)-2-(N.card:ℚ))) := by linarith
           _ = 1+5/954000004*(((N.card:ℚ)+3)/((z:ℚ)-2-(N.card:ℚ))) := by ring
    have limit := cmp.trans (prod_one_add_mul_le N g (5/954000004) (by norm_num) (by norm_num) nn)
    have raw : ∏z∈N,(1+g z) = ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) :=
      Finset.prod_congr rfl fun z _ => by dsimp [g]; ring
    rw [raw] at limit
    linarith
  refine ⟨card,?_⟩
  by_contra! high
  let E := N.erase 59649589127497217
  have remain : ∑z∈E,5/(z:ℚ) ≤ 954000000*(5/500000000000000000000) := by
    calc ∑z∈E,5/(z:ℚ) ≤ ∑_z∈E,(5/500000000000000000000 : ℚ) := by
           apply Finset.sum_le_sum
           intro z hz
           obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
           exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast high z mem ne)
         _ = (E.card:ℚ)*(5/500000000000000000000) := by simp
         _ ≤ 954000000*(5/500000000000000000000) :=
           mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le.trans card) (by norm_num)
  have sum : ∑z∈N,5/(z:ℚ) ≤ 5/(59649589127497217:ℚ) + 954000000*(5/500000000000000000000) := by
    rw [←Finset.add_sum_erase N (fun z => 5/(z:ℚ)) first]
    exact add_le_add le_rfl remain
  have up := product_from_sum N (fun z => 5/(z:ℚ)) (fun _ _ => by positivity) (by norm_num) sum
  exact (not_lt_of_ge (up.trans (by norm_num))) mass

end OMA.Large128.Kernel19423

/- Finite ordinary-support bound in the 19423 branch.
The search uses the increasing list in Candidates19423.lean. At each row,
a missing odd prime divisor of p+1 forbids p. Two rows may not use the same
divisor. Retained rows increase the two rational enclosures of the product;
all 20-place roundings and all numerical leaf bounds are checked by the kernel.
-/
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000


namespace OMA.Large128.Kernel19423
open Finset

private abbrev scale (n : ℕ) : ℚ := n / 100000000000000000000
private abbrev cap : ℚ := 2 / (1 + 28 / 1000000000000)
private abbrev total (A : Finset ℕ) : ℚ := ∏ p ∈ A, w p
private def picked (A : Finset ℕ) (xs : List ℕ) : ℚ :=
  (xs.map fun p => if p ∈ A then w p else 1).prod

private theorem picked_step (A : Finset ℕ) (p : ℕ) (xs : List ℕ) :
    picked A (p :: xs) = (if p ∈ A then w p else 1) * picked A xs := by
  simp [picked]

private theorem one_w (p : ℕ) : 1 ≤ w p := by
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  dsimp [w]
  linarith

private theorem one_picked (A : Finset ℕ) (xs : List ℕ) : 1 ≤ picked A xs := by
  induction xs with
  | nil => simp [picked]
  | cons p xs ih =>
    rw [picked_step]
    apply one_le_mul_of_one_le_of_one_le _ ih
    split <;> first | exact one_w _ | rfl

private theorem picked_upper {A : Finset ℕ} {p H H' : ℕ} {xs : List ℕ}
    (tail : picked A xs ≤ scale H) (rounded : w p * scale H ≤ scale H') :
    picked A (p :: xs) ≤ scale H' := by
  rw [picked_step]
  refine (mul_le_mul ?_ tail (by linarith [one_picked A xs]) (by linarith [one_w p])).trans rounded
  split <;> first | rfl | exact one_w p

private def box (A : Finset ℕ) (xs : List ℕ) (lo hi : ℕ) : Prop :=
  scale lo * picked A xs ≤ total A ∧ total A ≤ scale hi * picked A xs

private theorem drop_row {A : Finset ℕ} {p lo hi : ℕ} {xs : List ℕ}
    (h : box A (p :: xs) lo hi) (hm : p ∉ A) : box A xs lo hi := by
  simpa only [box, picked_step, if_neg hm, one_mul] using h

private theorem take_row {A : Finset ℕ} {p lo hi lo' hi' : ℕ} {xs : List ℕ}
    (h : box A (p :: xs) lo hi) (hm : p ∈ A)
    (low : scale lo' ≤ scale lo * w p) (high : scale hi * w p ≤ scale hi') :
    box A xs lo' hi' := by
  have ht : 0 ≤ picked A xs := le_trans (by decide : (0:ℚ) ≤ 1) (one_picked A xs)
  simp only [box, picked_step, if_pos hm, ← mul_assoc] at h
  exact ⟨(mul_le_mul_of_nonneg_right low ht).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right high ht)⟩

private theorem below_cap {A : Finset ℕ} {lo hi H : ℕ} {xs : List ℕ}
    (h : box A xs lo hi) (tail : picked A xs ≤ scale H)
    (bound : scale hi * scale H ≤ cap) : total A ≤ cap :=
  h.2.trans ((mul_le_mul_of_nonneg_left tail (by dsimp [scale]; positivity)).trans bound)

private theorem over_budget {A : Finset ℕ} {lo hi : ℕ} {xs : List ℕ}
    (h : box A xs lo hi) (budget : total A ≤ 2) (excess : 2 < scale lo) : total A ≤ cap := by
  have hmin := le_mul_of_one_le_right (show 0 ≤ scale lo by dsimp [scale]; positivity) (one_picked A xs)
  exact (not_lt_of_ge budget (excess.trans_le (hmin.trans h.1))).elim

private structure Input (A : Finset ℕ) : Prop where
  base : fixed ⊆ A
  inside : A ⊆ smallUniverse
  budget : total A ≤ 2
  closure : ∀p∈A, ∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈A
  unique : ∀c∈A, ∀p∈A, ∀q∈A, c∣p+1 → c∣q+1 → p=q

private theorem absent_parent {A : Finset ℕ} (h : Input A) {p c : ℕ}
    (hm : c ∉ A) (pr : c.Prime) (odd : c ≠ 2) (dv : c ∣ p+1) : p ∉ A :=
  fun hp => hm (h.closure p hp c pr odd dv)

private theorem double_supply {A : Finset ℕ} (h : Input A) {p c q : ℕ}
    (hc : c∈A) (hq : q∈A) (ne : p≠q) (dp : c∣p+1) (dq : c∣q+1) : p∉A :=
  fun hp => ne (h.unique c hc p hp q hq dp dq)


/- Binary exponentiation and Lucas certificates adapted from the Erdős 1052
   prime-index certificates OMA.Eleven47Pow and OMA.Eleven47Pratt. -/
namespace FiniteCapPratt
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h






theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)



end FiniteCapPratt


private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime23 : Nat.Prime 23 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime37 : Nat.Prime 37 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime59 : Nat.Prime 59 := by decide +kernel

private theorem prime67 : Nat.Prime 67 := by decide +kernel

private theorem prime73 : Nat.Prime 73 := by decide +kernel

private theorem prime89 : Nat.Prime 89 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime103 : Nat.Prime 103 := by decide +kernel

private theorem prime137 : Nat.Prime 137 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime167 : Nat.Prime 167 := by decide +kernel

private theorem prime179 : Nat.Prime 179 := by decide +kernel

private theorem prime191 : Nat.Prime 191 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime239 : Nat.Prime 239 := by decide +kernel

private theorem prime241 : Nat.Prime 241 := by decide +kernel

private theorem prime269 : Nat.Prime 269 := by decide +kernel

private theorem prime337 : Nat.Prime 337 := by decide +kernel

private theorem prime419 : Nat.Prime 419 := by decide +kernel

private theorem prime433 : Nat.Prime 433 := by decide +kernel

private theorem prime643 : Nat.Prime 643 := by decide +kernel

private theorem prime653 : Nat.Prime 653 := by decide +kernel

private theorem prime661 : Nat.Prime 661 := by decide +kernel

private theorem prime743 : Nat.Prime 743 := by decide +kernel

private theorem prime823 : Nat.Prime 823 := by decide +kernel

private theorem prime1009 : Nat.Prime 1009 := by decide +kernel

private theorem prime1103 : Nat.Prime 1103 := by decide +kernel

private theorem prime1217 : Nat.Prime 1217 := by decide +kernel

private theorem prime1297 : Nat.Prime 1297 := by decide +kernel

private theorem prime1327 : Nat.Prime 1327 := by decide +kernel

private theorem prime1567 : Nat.Prime 1567 := by decide +kernel

private theorem prime1607 : Nat.Prime 1607 := by decide +kernel

private theorem prime3499 : Nat.Prime 3499 := by
  apply FiniteCapPratt.certify 3499 2 12 [2,3,11,53]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,11,53] : List ℕ), r = 2 ∨ r = 3 ∨ r = 11 ∨ r = 53 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime11
    · exact prime53
  · decide +kernel

private theorem prime3761 : Nat.Prime 3761 := by
  apply FiniteCapPratt.certify 3761 3 12 [2,2,2,2,5,47]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,5,47] : List ℕ), r = 2 ∨ r = 5 ∨ r = 47 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime47
  · decide +kernel

private theorem prime3919 : Nat.Prime 3919 := by
  apply FiniteCapPratt.certify 3919 3 12 [2,3,653]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,653] : List ℕ), r = 2 ∨ r = 3 ∨ r = 653 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime653
  · decide +kernel

private theorem prime5849 : Nat.Prime 5849 := by
  apply FiniteCapPratt.certify 5849 3 13 [2,2,2,17,43]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,17,43] : List ℕ), r = 2 ∨ r = 17 ∨ r = 43 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime17
    · exact prime43
  · decide +kernel

private theorem prime6269 : Nat.Prime 6269 := by
  apply FiniteCapPratt.certify 6269 2 13 [2,2,1567]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,1567] : List ℕ), r = 2 ∨ r = 1567 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime1567
  · decide +kernel

private theorem prime8737 : Nat.Prime 8737 := by
  apply FiniteCapPratt.certify 8737 5 14 [2,2,2,2,2,3,7,13]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,3,7,13] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime13
  · decide +kernel

private theorem prime11699 : Nat.Prime 11699 := by
  apply FiniteCapPratt.certify 11699 2 14 [2,5849]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5849] : List ℕ), r = 2 ∨ r = 5849 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime5849
  · decide +kernel

private theorem prime12539 : Nat.Prime 12539 := by
  apply FiniteCapPratt.certify 12539 2 14 [2,6269]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,6269] : List ℕ), r = 2 ∨ r = 6269 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime6269
  · decide +kernel

private theorem prime13997 : Nat.Prime 13997 := by
  apply FiniteCapPratt.certify 13997 2 14 [2,2,3499]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3499] : List ℕ), r = 2 ∨ r = 3499 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime3499
  · decide +kernel

private theorem prime23399 : Nat.Prime 23399 := by
  apply FiniteCapPratt.certify 23399 17 15 [2,11699]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,11699] : List ℕ), r = 2 ∨ r = 11699 := by decide +kernel
    rcases hs r hr with rfl | rfl
    · exact prime2
    · exact prime11699
  · decide +kernel

private theorem prime26317 : Nat.Prime 26317 := by
  apply FiniteCapPratt.certify 26317 6 15 [2,2,3,3,17,43]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,17,43] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 43 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime43
  · decide +kernel

private theorem prime54983 : Nat.Prime 54983 := by
  apply FiniteCapPratt.certify 54983 5 16 [2,37,743]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,37,743] : List ℕ), r = 2 ∨ r = 37 ∨ r = 743 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime37
    · exact prime743
  · decide +kernel

private theorem prime85331 : Nat.Prime 85331 := by
  apply FiniteCapPratt.certify 85331 2 17 [2,5,7,23,53]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5,7,23,53] : List ℕ), r = 2 ∨ r = 5 ∨ r = 7 ∨ r = 23 ∨ r = 53 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime7
    · exact prime23
    · exact prime53
  · decide +kernel

private theorem prime100069 : Nat.Prime 100069 := by
  apply FiniteCapPratt.certify 100069 10 17 [2,2,3,31,269]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,31,269] : List ℕ), r = 2 ∨ r = 3 ∨ r = 31 ∨ r = 269 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime31
    · exact prime269
  · decide +kernel

private theorem prime262111 : Nat.Prime 262111 := by
  apply FiniteCapPratt.certify 262111 13 18 [2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

private theorem prime329899 : Nat.Prime 329899 := by
  apply FiniteCapPratt.certify 329899 2 19 [2,3,54983]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,54983] : List ℕ), r = 2 ∨ r = 3 ∨ r = 54983 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime54983
  · decide +kernel

private theorem prime335893 : Nat.Prime 335893 := by
  apply FiniteCapPratt.certify 335893 2 19 [2,2,3,23,1217]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,23,1217] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 1217 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime1217
  · decide +kernel

private theorem prime524221 : Nat.Prime 524221 := by
  apply FiniteCapPratt.certify 524221 2 19 [2,2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

private theorem prime524287 : Nat.Prime 524287 := by
  apply FiniteCapPratt.certify 524287 3 19 [2,3,3,3,7,19,73]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3,7,19,73] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 19 ∨ r = 73 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime73
  · decide +kernel

private theorem prime847219 : Nat.Prime 847219 := by
  apply FiniteCapPratt.certify 847219 2 20 [2,3,337,419]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,337,419] : List ℕ), r = 2 ∨ r = 3 ∨ r = 337 ∨ r = 419 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime337
    · exact prime419
  · decide +kernel

private theorem prime1023973 : Nat.Prime 1023973 := by
  apply FiniteCapPratt.certify 1023973 6 20 [2,2,3,85331]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,85331] : List ℕ), r = 2 ∨ r = 3 ∨ r = 85331 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime85331
  · decide +kernel

private theorem prime1048447 : Nat.Prime 1048447 := by
  apply FiniteCapPratt.certify 1048447 5 20 [2,3,3,7,53,157]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,7,53,157] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 53 ∨ r = 157 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
    · exact prime157
  · decide +kernel

private theorem prime1048573 : Nat.Prime 1048573 := by
  apply FiniteCapPratt.certify 1048573 2 20 [2,2,3,3,3,7,19,73]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,3,7,19,73] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 19 ∨ r = 73 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime19
    · exact prime73
  · decide +kernel

private theorem prime1769281 : Nat.Prime 1769281 := by
  apply FiniteCapPratt.certify 1769281 7 21 [2,2,2,2,2,2,3,5,19,97]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,3,5,19,97] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 19 ∨ r = 97 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime19
    · exact prime97
  · decide +kernel

private theorem prime2015359 : Nat.Prime 2015359 := by
  apply FiniteCapPratt.certify 2015359 3 21 [2,3,335893]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,335893] : List ℕ), r = 2 ∨ r = 3 ∨ r = 335893 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime335893
  · decide +kernel

private theorem prime2031103 : Nat.Prime 2031103 := by
  apply FiniteCapPratt.certify 2031103 3 21 [2,3,3,3,29,1297]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3,29,1297] : List ℕ), r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 1297 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime1297
  · decide +kernel

private theorem prime2096893 : Nat.Prime 2096893 := by
  apply FiniteCapPratt.certify 2096893 2 21 [2,2,3,3,7,53,157]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,3,3,7,53,157] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 53 ∨ r = 157 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime53
    · exact prime157
  · decide +kernel

private theorem prime4194271 : Nat.Prime 4194271 := by
  apply FiniteCapPratt.certify 4194271 6 22 [2,3,3,5,29,1607]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,5,29,1607] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 ∨ r = 1607 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime1607
  · decide +kernel

private theorem prime5107439 : Nat.Prime 5107439 := by
  apply FiniteCapPratt.certify 5107439 14 23 [2,7,97,3761]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,7,97,3761] : List ℕ), r = 2 ∨ r = 7 ∨ r = 97 ∨ r = 3761 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime7
    · exact prime97
    · exact prime3761
  · decide +kernel

private theorem prime7077127 : Nat.Prime 7077127 := by
  apply FiniteCapPratt.certify 7077127 3 23 [2,3,7,167,1009]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,7,167,1009] : List ℕ), r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 167 ∨ r = 1009 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime7
    · exact prime167
    · exact prime1009
  · decide +kernel

private theorem prime8662657 : Nat.Prime 8662657 := by
  apply FiniteCapPratt.certify 8662657 7 24 [2,2,2,2,2,2,2,3,17,1327]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,2,3,17,1327] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 1327 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime1327
  · decide +kernel

private theorem prime10239731 : Nat.Prime 10239731 := by
  apply FiniteCapPratt.certify 10239731 2 24 [2,5,1023973]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,5,1023973] : List ℕ), r = 2 ∨ r = 5 ∨ r = 1023973 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime5
    · exact prime1023973
  · decide +kernel

private theorem prime14154247 : Nat.Prime 14154247 := by
  apply FiniteCapPratt.certify 14154247 3 24 [2,3,3,23,179,191]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,23,179,191] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 179 ∨ r = 191 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime179
    · exact prime191
  · decide +kernel

private theorem prime16248703 : Nat.Prime 16248703 := by
  apply FiniteCapPratt.certify 16248703 3 24 [2,3,17,241,661]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,17,241,661] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 241 ∨ r = 661 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime241
    · exact prime661
  · decide +kernel

private theorem prime16777183 : Nat.Prime 16777183 := by
  apply FiniteCapPratt.certify 16777183 3 24 [2,3,223,12539]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,223,12539] : List ℕ), r = 2 ∨ r = 3 ∨ r = 223 ∨ r = 12539 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime223
    · exact prime12539
  · decide +kernel

private theorem prime25207009 : Nat.Prime 25207009 := by
  apply FiniteCapPratt.certify 25207009 19 25 [2,2,2,2,2,3,67,3919]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,3,67,3919] : List ℕ), r = 2 ∨ r = 3 ∨ r = 67 ∨ r = 3919 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime67
    · exact prime3919
  · decide +kernel

private theorem prime31577233 : Nat.Prime 31577233 := by
  apply FiniteCapPratt.certify 31577233 11 25 [2,2,2,2,3,47,13997]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,3,47,13997] : List ℕ), r = 2 ∨ r = 3 ∨ r = 47 ∨ r = 13997 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime47
    · exact prime13997
  · decide +kernel

private theorem prime33554167 : Nat.Prime 33554167 := by
  apply FiniteCapPratt.certify 33554167 3 25 [2,3,239,23399]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,239,23399] : List ℕ), r = 2 ∨ r = 3 ∨ r = 239 ∨ r = 23399 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime239
    · exact prime23399
  · decide +kernel

private theorem prime56616991 : Nat.Prime 56616991 := by
  apply FiniteCapPratt.certify 56616991 3 26 [2,3,5,29,59,1103]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,29,59,1103] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 29 ∨ r = 59 ∨ r = 1103 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime29
    · exact prime59
    · exact prime1103
  · decide +kernel

private theorem prime67108351 : Nat.Prime 67108351 := by
  apply FiniteCapPratt.certify 67108351 6 26 [2,3,5,5,17,26317]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,5,5,17,26317] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 26317 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime17
    · exact prime26317
  · decide +kernel

private theorem prime116916223 : Nat.Prime 116916223 := by
  apply FiniteCapPratt.certify 116916223 6 27 [2,3,23,847219]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,23,847219] : List ℕ), r = 2 ∨ r = 3 ∨ r = 23 ∨ r = 847219 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime23
    · exact prime847219
  · decide +kernel

private theorem prime259979263 : Nat.Prime 259979263 := by
  apply FiniteCapPratt.certify 259979263 3 28 [2,3,433,100069]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,433,100069] : List ℕ), r = 2 ∨ r = 3 ∨ r = 433 ∨ r = 100069 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime433
    · exact prime100069
  · decide +kernel

private theorem prime519962623 : Nat.Prime 519962623 := by
  apply FiniteCapPratt.certify 519962623 3 29 [2,3,43,2015359]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,43,2015359] : List ℕ), r = 2 ∨ r = 3 ∨ r = 43 ∨ r = 2015359 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime43
    · exact prime2015359
  · decide +kernel

private theorem prime1108813087 : Nat.Prime 1108813087 := by
  apply FiniteCapPratt.certify 1108813087 3 31 [2,3,3,29,29,89,823]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,29,29,89,823] : List ℕ), r = 2 ∨ r = 3 ∨ r = 29 ∨ r = 89 ∨ r = 823 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime29
    · exact prime89
    · exact prime823
  · decide +kernel

private theorem prime1272750343 : Nat.Prime 1272750343 := by
  apply FiniteCapPratt.certify 1272750343 3 31 [2,3,643,329899]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,643,329899] : List ℕ), r = 2 ∨ r = 3 ∨ r = 643 ∨ r = 329899 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime643
    · exact prime329899
  · decide +kernel

private theorem prime2147205121 : Nat.Prime 2147205121 := by
  apply FiniteCapPratt.certify 2147205121 7 31 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,8737] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8737 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime8737
  · decide +kernel

private theorem prime3156397303 : Nat.Prime 3156397303 := by
  apply FiniteCapPratt.certify 3156397303 3 32 [2,3,103,5107439]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,103,5107439] : List ℕ), r = 2 ∨ r = 3 ∨ r = 103 ∨ r = 5107439 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime103
    · exact prime5107439
  · decide +kernel

private theorem prime3220877767 : Nat.Prime 3220877767 := by
  apply FiniteCapPratt.certify 3220877767 3 32 [2,3,17,31577233]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,17,31577233] : List ℕ), r = 2 ∨ r = 3 ∨ r = 17 ∨ r = 31577233 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime17
    · exact prime31577233
  · decide +kernel

private theorem prime25251176647 : Nat.Prime 25251176647 := by
  apply FiniteCapPratt.certify 25251176647 3 35 [2,3,3,137,10239731]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,137,10239731] : List ℕ), r = 2 ∨ r = 3 ∨ r = 137 ∨ r = 10239731 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime137
    · exact prime10239731
  · decide +kernel

private theorem prime57975799807 : Nat.Prime 57975799807 := by
  apply FiniteCapPratt.certify 57975799807 7 36 [2,3,3,3220877767]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,3,3,3220877767] : List ℕ), r = 2 ∨ r = 3 ∨ r = 3220877767 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime3220877767
  · decide +kernel

private theorem prime266186015041 : Nat.Prime 266186015041 := by
  apply FiniteCapPratt.certify 266186015041 13 38 [2,2,2,2,2,2,3,5,11,25207009]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro r hr
    have hs : ∀ r ∈ ([2,2,2,2,2,2,3,5,11,25207009] : List ℕ), r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 11 ∨ r = 25207009 := by decide +kernel
    rcases hs r hr with rfl | rfl | rfl | rfl | rfl
    · exact prime2
    · exact prime3
    · exact prime5
    · exact prime11
    · exact prime25207009
  · decide +kernel

private def suffix90 : List ℕ := []

private def suffix89 : List ℕ := 957659420671 :: suffix90

private def suffix88 : List ℕ := 927613313281 :: suffix89

private def suffix87 : List ℕ := 927606013951 :: suffix88

private def suffix86 : List ℕ := 834314167327 :: suffix87

private def suffix85 : List ℕ := 808037652703 :: suffix86

private def suffix84 : List ℕ := 567712300543 :: suffix85

private def suffix83 : List ℕ := 567646652977 :: suffix84

private def suffix82 : List ℕ := 549686607871 :: suffix83

private def suffix81 : List ℕ := 532372030081 :: suffix82

private def suffix80 : List ℕ := 515668616257 :: suffix81

private def suffix79 : List ℕ := 478830393343 :: suffix80

private def suffix78 : List ℕ := 449199206593 :: suffix79

private def suffix77 : List ℕ := 325863244831 :: suffix78

private def suffix76 : List ℕ := 274918075441 :: suffix77

private def suffix75 : List ℕ := 274842779713 :: suffix76

private def suffix74 : List ℕ := 274842779647 :: suffix75

private def suffix73 : List ℕ := 274842255487 :: suffix74

private def suffix72 : List ℕ := 274810540063 :: suffix73

private def suffix71 : List ℕ := 266218004677 :: suffix72

private def suffix70 : List ℕ := 266187984991 :: suffix71

private def suffix69 : List ℕ := 266186015041 :: suffix70

private def suffix68 : List ℕ := 231874874353 :: suffix69

private def suffix67 : List ℕ := 141928988671 :: suffix68

private def suffix66 : List ℕ := 141911646973 :: suffix67

private def suffix65 : List ℕ := 137437872127 :: suffix66

private def suffix64 : List ℕ := 137422045183 :: suffix65

private def suffix63 : List ℕ := 133110050911 :: suffix64

private def suffix62 : List ℕ := 119721977887 :: suffix63

private def suffix61 : List ℕ := 115951599613 :: suffix62

private def suffix60 : List ℕ := 70955831677 :: suffix61

private def suffix59 : List ℕ := 68718952447 :: suffix60

private def suffix58 : List ℕ := 61816720351 :: suffix59

private def suffix57 : List ℕ := 59860992511 :: suffix58

private def suffix56 : List ℕ := 57975824383 :: suffix57

private def suffix55 : List ℕ := 57975799807 :: suffix56

private def suffix54 : List ℕ := 39449568337 :: suffix55

private def suffix53 : List ℕ := 33277345663 :: suffix54

private def suffix52 : List ℕ := 25251178423 :: suffix53

private def suffix51 : List ℕ := 25251176647 :: suffix52

private def suffix50 : List ℕ := 16636772863 :: suffix51

private def suffix49 : List ℕ := 16636749061 :: suffix50

private def suffix48 : List ℕ := 15454180087 :: suffix49

private def suffix47 : List ℕ := 8588877823 :: suffix48

private def suffix46 : List ℕ := 7482616927 :: suffix47

private def suffix45 : List ℕ := 7246974463 :: suffix46

private def suffix44 : List ℕ := 5091590143 :: suffix45

private def suffix43 : List ℕ := 4159700983 :: suffix44

private def suffix42 : List ℕ := 4159668223 :: suffix43

private def suffix41 : List ℕ := 3156397303 :: suffix42

private def suffix40 : List ℕ := 2147483647 :: suffix41

private def suffix39 : List ℕ := 2147477503 :: suffix40

private def suffix38 : List ℕ := 2147205121 :: suffix39

private def suffix37 : List ℕ := 2079833983 :: suffix38

private def suffix36 : List ℕ := 1272750343 :: suffix37

private def suffix35 : List ℕ := 1108813087 :: suffix36

private def suffix34 : List ℕ := 1073733343 :: suffix35

private def suffix33 : List ℕ := 1039917313 :: suffix34

private def suffix32 : List ℕ := 636452863 :: suffix33

private def suffix31 : List ℕ := 616408327 :: suffix32

private def suffix30 : List ℕ := 554410111 :: suffix31

private def suffix29 : List ℕ := 536866807 :: suffix30

private def suffix28 : List ℕ := 519962623 :: suffix29

private def suffix27 : List ℕ := 452936191 :: suffix28

private def suffix26 : List ℕ := 277205023 :: suffix27

private def suffix25 : List ℕ := 259979263 :: suffix26

private def suffix24 : List ℕ := 233803903 :: suffix25

private def suffix23 : List ℕ := 116916223 :: suffix24

private def suffix22 : List ℕ := 67108351 :: suffix23

private def suffix21 : List ℕ := 56616991 :: suffix22

private def suffix20 : List ℕ := 33554167 :: suffix21

private def suffix19 : List ℕ := 28308493 :: suffix20

private def suffix18 : List ℕ := 17325313 :: suffix19

private def suffix17 : List ℕ := 16777183 :: suffix18

private def suffix16 : List ℕ := 16248823 :: suffix17

private def suffix15 : List ℕ := 16248703 :: suffix16

private def suffix14 : List ℕ := 14154247 :: suffix15

private def suffix13 : List ℕ := 8662657 :: suffix14

private def suffix12 : List ℕ := 7077127 :: suffix13

private def suffix11 : List ℕ := 4194271 :: suffix12

private def suffix10 : List ℕ := 2096893 :: suffix11

private def suffix9 : List ℕ := 2031103 :: suffix10

private def suffix8 : List ℕ := 1769281 :: suffix9

private def suffix7 : List ℕ := 1048573 :: suffix8

private def suffix6 : List ℕ := 1048447 :: suffix7

private def suffix5 : List ℕ := 524287 :: suffix6

private def suffix4 : List ℕ := 524221 :: suffix5

private def suffix3 : List ℕ := 262111 :: suffix4

private def suffix2 : List ℕ := 155383 :: suffix3

private def suffix1 : List ℕ := 131071 :: suffix2

private def suffix0 : List ℕ := 126943 :: suffix1

private theorem tail90 (A : Finset ℕ) : picked A suffix90 ≤ scale 100000000000000000000 := by
  norm_num [picked,suffix90,scale]

private theorem tail89 (A : Finset ℕ) : picked A suffix89 ≤ scale 100000000000104421257 :=
  picked_upper (tail90 A) (by decide +kernel)

private theorem tail88 (A : Finset ℕ) : picked A suffix88 ≤ scale 100000000000212224799 :=
  picked_upper (tail89 A) (by decide +kernel)

private theorem tail87 (A : Finset ℕ) : picked A suffix87 ≤ scale 100000000000320029189 :=
  picked_upper (tail88 A) (by decide +kernel)

private theorem tail86 (A : Finset ℕ) : picked A suffix86 ≤ scale 100000000000439888115 :=
  picked_upper (tail87 A) (by decide +kernel)

private theorem tail85 (A : Finset ℕ) : picked A suffix85 ≤ scale 100000000000563644725 :=
  picked_upper (tail86 A) (by decide +kernel)

private theorem tail84 (A : Finset ℕ) : picked A suffix84 ≤ scale 100000000000739790284 :=
  picked_upper (tail85 A) (by decide +kernel)

private theorem tail83 (A : Finset ℕ) : picked A suffix83 ≤ scale 100000000000915956214 :=
  picked_upper (tail84 A) (by decide +kernel)

private theorem tail82 (A : Finset ℕ) : picked A suffix82 ≤ scale 100000000001097878056 :=
  picked_upper (tail83 A) (by decide +kernel)

private theorem tail81 (A : Finset ℕ) : picked A suffix81 ≤ scale 100000000001285716625 :=
  picked_upper (tail82 A) (by decide +kernel)

private theorem tail80 (A : Finset ℕ) : picked A suffix80 ≤ scale 100000000001479639616 :=
  picked_upper (tail81 A) (by decide +kernel)

private theorem tail79 (A : Finset ℕ) : picked A suffix79 ≤ scale 100000000001688481832 :=
  picked_upper (tail80 A) (by decide +kernel)

private theorem tail78 (A : Finset ℕ) : picked A suffix78 ≤ scale 100000000001911100213 :=
  picked_upper (tail79 A) (by decide +kernel)

private theorem tail77 (A : Finset ℕ) : picked A suffix77 ≤ scale 100000000002217977413 :=
  picked_upper (tail78 A) (by decide +kernel)

private theorem tail76 (A : Finset ℕ) : picked A suffix76 ≤ scale 100000000002581722139 :=
  picked_upper (tail77 A) (by decide +kernel)

private theorem tail75 (A : Finset ℕ) : picked A suffix75 ≤ scale 100000000002945566517 :=
  picked_upper (tail76 A) (by decide +kernel)

private theorem tail74 (A : Finset ℕ) : picked A suffix74 ≤ scale 100000000003309410895 :=
  picked_upper (tail75 A) (by decide +kernel)

private theorem tail73 (A : Finset ℕ) : picked A suffix73 ≤ scale 100000000003673255967 :=
  picked_upper (tail74 A) (by decide +kernel)

private theorem tail72 (A : Finset ℕ) : picked A suffix72 ≤ scale 100000000004037143029 :=
  picked_upper (tail73 A) (by decide +kernel)

private theorem tail71 (A : Finset ℕ) : picked A suffix71 ≤ scale 100000000004412775024 :=
  picked_upper (tail72 A) (by decide +kernel)

private theorem tail70 (A : Finset ℕ) : picked A suffix70 ≤ scale 100000000004788449381 :=
  picked_upper (tail71 A) (by decide +kernel)

private theorem tail69 (A : Finset ℕ) : picked A suffix69 ≤ scale 100000000005164126518 :=
  picked_upper (tail70 A) (by decide +kernel)

private theorem tail68 (A : Finset ℕ) : picked A suffix68 ≤ scale 100000000005595393599 :=
  picked_upper (tail69 A) (by decide +kernel)

private theorem tail67 (A : Finset ℕ) : picked A suffix67 ≤ scale 100000000006299971297 :=
  picked_upper (tail68 A) (by decide +kernel)

private theorem tail66 (A : Finset ℕ) : picked A suffix66 ≤ scale 100000000007004635095 :=
  picked_upper (tail67 A) (by decide +kernel)

private theorem tail65 (A : Finset ℕ) : picked A suffix65 ≤ scale 100000000007732236582 :=
  picked_upper (tail66 A) (by decide +kernel)

private theorem tail64 (A : Finset ℕ) : picked A suffix64 ≤ scale 100000000008459921867 :=
  picked_upper (tail65 A) (by decide +kernel)

private theorem tail63 (A : Finset ℕ) : picked A suffix63 ≤ scale 100000000009211179938 :=
  picked_upper (tail64 A) (by decide +kernel)

private theorem tail62 (A : Finset ℕ) : picked A suffix62 ≤ scale 100000000010046448465 :=
  picked_upper (tail63 A) (by decide +kernel)

private theorem tail61 (A : Finset ℕ) : picked A suffix61 ≤ scale 100000000010908877275 :=
  picked_upper (tail62 A) (by decide +kernel)

private theorem tail60 (A : Finset ℕ) : picked A suffix60 ≤ scale 100000000012318204707 :=
  picked_upper (tail61 A) (by decide +kernel)

private theorem tail59 (A : Finset ℕ) : picked A suffix59 ≤ scale 100000000013773407333 :=
  picked_upper (tail60 A) (by decide +kernel)

private theorem tail58 (A : Finset ℕ) : picked A suffix58 ≤ scale 100000000015391092637 :=
  picked_upper (tail59 A) (by decide +kernel)

private theorem tail57 (A : Finset ℕ) : picked A suffix57 ≤ scale 100000000017061629590 :=
  picked_upper (tail58 A) (by decide +kernel)

private theorem tail56 (A : Finset ℕ) : picked A suffix56 ≤ scale 100000000018786486478 :=
  picked_upper (tail57 A) (by decide +kernel)

private theorem tail55 (A : Finset ℕ) : picked A suffix55 ≤ scale 100000000020511344098 :=
  picked_upper (tail56 A) (by decide +kernel)

private theorem tail54 (A : Finset ℕ) : picked A suffix54 ≤ scale 100000000023046226082 :=
  picked_upper (tail55 A) (by decide +kernel)

private theorem tail53 (A : Finset ℕ) : picked A suffix53 ≤ scale 100000000026051273451 :=
  picked_upper (tail54 A) (by decide +kernel)

private theorem tail52 (A : Finset ℕ) : picked A suffix52 ≤ scale 100000000030011484668 :=
  picked_upper (tail53 A) (by decide +kernel)

private theorem tail51 (A : Finset ℕ) : picked A suffix51 ≤ scale 100000000033971696164 :=
  picked_upper (tail52 A) (by decide +kernel)

private theorem tail50 (A : Finset ℕ) : picked A suffix50 ≤ scale 100000000039982477273 :=
  picked_upper (tail51 A) (by decide +kernel)

private theorem tail49 (A : Finset ℕ) : picked A suffix49 ≤ scale 100000000045993266982 :=
  picked_upper (tail50 A) (by decide +kernel)

private theorem tail48 (A : Finset ℕ) : picked A suffix48 ≤ scale 100000000052464008198 :=
  picked_upper (tail49 A) (by decide +kernel)

private theorem tail47 (A : Finset ℕ) : picked A suffix47 ≤ scale 100000000064106972753 :=
  picked_upper (tail48 A) (by decide +kernel)

private theorem tail46 (A : Finset ℕ) : picked A suffix46 ≤ scale 100000000077471281128 :=
  picked_upper (tail47 A) (by decide +kernel)

private theorem tail45 (A : Finset ℕ) : picked A suffix45 ≤ scale 100000000091270143066 :=
  picked_upper (tail46 A) (by decide +kernel)

private theorem tail44 (A : Finset ℕ) : picked A suffix44 ≤ scale 100000000110910372795 :=
  picked_upper (tail45 A) (by decide +kernel)

private theorem tail43 (A : Finset ℕ) : picked A suffix43 ≤ scale 100000000134950562347 :=
  picked_upper (tail44 A) (by decide +kernel)

private theorem tail42 (A : Finset ℕ) : picked A suffix42 ≤ scale 100000000158990941237 :=
  picked_upper (tail43 A) (by decide +kernel)

private theorem tail41 (A : Finset ℕ) : picked A suffix41 ≤ scale 100000000190672631012 :=
  picked_upper (tail42 A) (by decide +kernel)

private theorem tail40 (A : Finset ℕ) : picked A suffix40 ≤ scale 100000000237238759854 :=
  picked_upper (tail41 A) (by decide +kernel)

private theorem tail39 (A : Finset ℕ) : picked A suffix39 ≤ scale 100000000283805021945 :=
  picked_upper (tail40 A) (by decide +kernel)

private theorem tail38 (A : Finset ℕ) : picked A suffix38 ≤ scale 100000000330377191183 :=
  picked_upper (tail39 A) (by decide +kernel)

private theorem tail37 (A : Finset ℕ) : picked A suffix37 ≤ scale 100000000378457952027 :=
  picked_upper (tail38 A) (by decide +kernel)

private theorem tail36 (A : Finset ℕ) : picked A suffix36 ≤ scale 100000000457027956686 :=
  picked_upper (tail37 A) (by decide +kernel)

private theorem tail35 (A : Finset ℕ) : picked A suffix35 ≤ scale 100000000547214482828 :=
  picked_upper (tail36 A) (by decide +kernel)

private theorem tail34 (A : Finset ℕ) : picked A suffix34 ≤ scale 100000000640347476415 :=
  picked_upper (tail35 A) (by decide +kernel)

private theorem tail33 (A : Finset ℕ) : picked A suffix33 ≤ scale 100000000736508968671 :=
  picked_upper (tail34 A) (by decide +kernel)

private theorem tail32 (A : Finset ℕ) : picked A suffix32 ≤ scale 100000000893629796544 :=
  picked_upper (tail33 A) (by decide +kernel)

private theorem tail31 (A : Finset ℕ) : picked A suffix31 ≤ scale 100000001055859923091 :=
  picked_upper (tail32 A) (by decide +kernel)

private theorem tail30 (A : Finset ℕ) : picked A suffix30 ≤ scale 100000001236231815797 :=
  picked_upper (tail31 A) (by decide +kernel)

private theorem tail29 (A : Finset ℕ) : picked A suffix29 ≤ scale 100000001422497757242 :=
  picked_upper (tail30 A) (by decide +kernel)

private theorem tail28 (A : Finset ℕ) : picked A suffix28 ≤ scale 100000001614819276135 :=
  picked_upper (tail29 A) (by decide +kernel)

private theorem tail27 (A : Finset ℕ) : picked A suffix27 ≤ scale 100000001835600930598 :=
  picked_upper (tail28 A) (by decide +kernel)

private theorem tail26 (A : Finset ℕ) : picked A suffix26 ≤ scale 100000002196344761116 :=
  picked_upper (tail27 A) (by decide +kernel)

private theorem tail25 (A : Finset ℕ) : picked A suffix25 ≤ scale 100000002580990832662 :=
  picked_upper (tail26 A) (by decide +kernel)

private theorem tail24 (A : Finset ℕ) : picked A suffix24 ≤ scale 100000003008699700213 :=
  picked_upper (tail25 A) (by decide +kernel)

private theorem tail23 (A : Finset ℕ) : picked A suffix23 ≤ scale 100000003864013021520 :=
  picked_upper (tail24 A) (by decide +kernel)

private theorem tail22 (A : Finset ℕ) : picked A suffix22 ≤ scale 100000005354140589459 :=
  picked_upper (tail23 A) (by decide +kernel)

private theorem tail21 (A : Finset ℕ) : picked A suffix21 ≤ scale 100000007120394916789 :=
  picked_upper (tail22 A) (by decide +kernel)

private theorem tail20 (A : Finset ℕ) : picked A suffix20 ≤ scale 100000010100650904679 :=
  picked_upper (tail21 A) (by decide +kernel)

private theorem tail19 (A : Finset ℕ) : picked A suffix19 ≤ scale 100000013633160038975 :=
  picked_upper (tail20 A) (by decide +kernel)

private theorem tail18 (A : Finset ℕ) : picked A suffix18 ≤ scale 100000019405062320519 :=
  picked_upper (tail19 A) (by decide +kernel)

private theorem tail17 (A : Finset ℕ) : picked A suffix17 ≤ scale 100000025365539678671 :=
  picked_upper (tail18 A) (by decide +kernel)

private theorem tail16 (A : Finset ℕ) : picked A suffix16 ≤ scale 100000031519833153684 :=
  picked_upper (tail17 A) (by decide +kernel)

private theorem tail15 (A : Finset ℕ) : picked A suffix15 ≤ scale 100000037674172458171 :=
  picked_upper (tail16 A) (by decide +kernel)

private theorem tail14 (A : Finset ℕ) : picked A suffix14 ≤ scale 100000044739192425265 :=
  picked_upper (tail15 A) (by decide +kernel)

private theorem tail13 (A : Finset ℕ) : picked A suffix13 ≤ scale 100000056282999912875 :=
  picked_upper (tail14 A) (by decide +kernel)

private theorem tail12 (A : Finset ℕ) : picked A suffix12 ≤ scale 100000070413035488470 :=
  picked_upper (tail13 A) (by decide +kernel)

private theorem tail11 (A : Finset ℕ) : picked A suffix11 ≤ scale 100000094255097771293 :=
  picked_upper (tail12 A) (by decide +kernel)

private theorem tail10 (A : Finset ℕ) : picked A suffix10 ≤ scale 100000141944748247068 :=
  picked_upper (tail11 A) (by decide +kernel)

private theorem tail9 (A : Finset ℕ) : picked A suffix9 ≤ scale 100000191179150414141 :=
  picked_upper (tail10 A) (by decide +kernel)

private theorem tail8 (A : Finset ℕ) : picked A suffix8 ≤ scale 100000247699392918950 :=
  picked_upper (tail9 A) (by decide +kernel)

private theorem tail7 (A : Finset ℕ) : picked A suffix7 ≤ scale 100000343067333633992 :=
  picked_upper (tail8 A) (by decide +kernel)

private theorem tail6 (A : Finset ℕ) : picked A suffix6 ≤ scale 100000438446826414585 :=
  picked_upper (tail7 A) (by decide +kernel)

private theorem tail5 (A : Finset ℕ) : picked A suffix5 ≤ scale 100000629182889766960 :=
  picked_upper (tail6 A) (by decide +kernel)

private theorem tail4 (A : Finset ℕ) : picked A suffix4 ≤ scale 100000819943330845990 :=
  picked_upper (tail5 A) (by decide +kernel)

private theorem tail3 (A : Finset ℕ) : picked A suffix3 ≤ scale 100001201464213004049 :=
  picked_upper (tail4 A) (by decide +kernel)

private theorem tail2 (A : Finset ℕ) : picked A suffix2 ≤ scale 100001845042992305601 :=
  picked_upper (tail3 A) (by decide +kernel)

private theorem tail1 (A : Finset ℕ) : picked A suffix1 ≤ scale 100002608002342909414 :=
  picked_upper (tail2 A) (by decide +kernel)

private theorem tail0 (A : Finset ℕ) : picked A suffix0 ≤ scale 100003395778021775858 :=
  picked_upper (tail1 A) (by decide +kernel)

private theorem case0 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix2 199995163057540127195 199995163057540127196) : total A ≤ cap := by
  exact below_cap state (tail2 A) (by decide +kernel)

private theorem case1 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix3 199996688911184774295 199996688911184774297) : total A ≤ cap := by
  exact below_cap state (tail3 A) (by decide +kernel)

private theorem case2 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix4 199997976031969616811 199997976031969616814) : total A ≤ cap := by
  exact below_cap state (tail4 A) (by decide +kernel)

private theorem case3 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix5 199998739059755676799 199998739059755676803) : total A ≤ cap := by
  exact below_cap state (tail5 A) (by decide +kernel)

private theorem case4 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix6 199999120575832025811 199999120575832025816) : total A ≤ cap := by
  exact below_cap state (tail6 A) (by decide +kernel)

private theorem case5 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix8 199999502044608813776 199999502044608813782) : total A ≤ cap := by
  exact below_cap state (tail8 A) (by decide +kernel)

private theorem case6 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix10 199999692779542904782 199999692779542904789) : total A ≤ cap := by
  exact below_cap state (tail10 A) (by decide +kernel)

private theorem case7 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix11 199999791248056209889 199999791248056209897) : total A ≤ cap := by
  exact below_cap state (tail11 A) (by decide +kernel)

private theorem case8 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999791248056209889 199999791248056209897) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case7 h (drop_row state m10)

private theorem case9 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999692779542904782 199999692779542904789) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m9 : 2031103 ∈ A
  · exact case8 h (take_row state m9 (by decide +kernel) (by decide +kernel)) m6
  · exact case6 h (drop_row state m9)

private theorem case10 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix11 199999805819638163558 199999805819638163566) : total A ≤ cap := by
  exact below_cap state (tail11 A) (by decide +kernel)

private theorem case11 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999805819638163558 199999805819638163566) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case10 h (drop_row state m10)

private theorem case12 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999805819638163558 199999805819638163566) (m6 : 1048447 ∉ A) (m8 : 1769281 ∈ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m8 (by decide : 2031103 ≠ 1769281) ⟨512, rfl⟩ ⟨446, rfl⟩
  exact case11 h (drop_row state m9) m6

private theorem case13 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999692779542904782 199999692779542904789) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m8 : 1769281 ∈ A
  · exact case12 h (take_row state m8 (by decide +kernel) (by decide +kernel)) m6 m8
  · exact case9 h (drop_row state m8) m6

private theorem case14 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999502044608813776 199999502044608813782) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact case13 h (take_row state m7 (by decide +kernel) (by decide +kernel)) m6
  · exact case5 h (drop_row state m7)

private theorem case15 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999502044608813776 199999502044608813782) (m3 : 262111 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case14 h (drop_row state m6) m6

private theorem case16 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999120575832025811 199999120575832025816) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case15 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m3
  · exact case4 h (drop_row state m5)

private theorem case17 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199998739059755676799 199998739059755676803) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m4 : 524221 ∈ A
  · exact case16 h (take_row state m4 (by decide +kernel) (by decide +kernel)) m3
  · exact case3 h (drop_row state m4)

private theorem case18 {A : Finset ℕ} (h : Input A)
    (state : box A suffix3 199997976031969616811 199997976031969616814) : total A ≤ cap := by
  by_cases m3 : 262111 ∈ A
  · exact case17 h (take_row state m3 (by decide +kernel) (by decide +kernel)) m3
  · exact case2 h (drop_row state m3)

private theorem case19 {A : Finset ℕ} (h : Input A)
    (state : box A suffix2 199996688911184774295 199996688911184774297) : total A ≤ cap := by
  by_cases m2 : 155383 ∈ A
  · exact case18 h (take_row state m2 (by decide +kernel) (by decide +kernel))
  · exact case1 h (drop_row state m2)

private theorem case20 {A : Finset ℕ} (h : Input A)
    (state : box A suffix1 199995163057540127195 199995163057540127196) : total A ≤ cap := by
  by_cases m1 : 131071 ∈ A
  · exact case19 h (take_row state m1 (by decide +kernel) (by decide +kernel))
  · exact case0 h (drop_row state m1)

private theorem case21 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix3 199996738529705252803 199996738529705252805) : total A ≤ cap := by
  exact below_cap state (tail3 A) (by decide +kernel)

private theorem case22 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix4 199998025650809425751 199998025650809425754) : total A ≤ cap := by
  exact below_cap state (tail4 A) (by decide +kernel)

private theorem case23 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix6 199998788678784790422 199998788678784790426) : total A ≤ cap := by
  exact below_cap state (tail6 A) (by decide +kernel)

private theorem case24 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix7 199999170146928533800 199999170146928533805) : total A ≤ cap := by
  exact below_cap state (tail7 A) (by decide +kernel)

private theorem case25 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999170146928533800 199999170146928533805) (m3 : 262111 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case24 h (drop_row state m6)

private theorem case26 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199998788678784790422 199998788678784790426) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case25 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m3
  · exact case23 h (drop_row state m5)

private theorem case27 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix7 199999170194955792317 199999170194955792322) : total A ≤ cap := by
  exact below_cap state (tail7 A) (by decide +kernel)

private theorem case28 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999170194955792317 199999170194955792322) (m3 : 262111 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case27 h (drop_row state m6)

private theorem case29 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix9 199999551663827221430 199999551663827221436) : total A ≤ cap := by
  exact below_cap state (tail9 A) (by decide +kernel)

private theorem case30 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case29 h (drop_row state m8)

private theorem case31 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix11 199999742398808633145 199999742398808633152) : total A ≤ cap := by
  exact below_cap state (tail11 A) (by decide +kernel)

private theorem case32 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999742398808633145 199999742398808633152) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case31 h (drop_row state m10)

private theorem case33 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999742398808633145 199999742398808633152) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case32 h (drop_row state m9) m6

private theorem case34 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999742398808633145 199999742398808633152) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case33 h (drop_row state m8) m0 m6

private theorem case35 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact case34 h (take_row state m7 (by decide +kernel) (by decide +kernel)) m0 m6
  · exact case30 h (drop_row state m7) m0

private theorem case36 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999551663827221430 199999551663827221436) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case35 h (drop_row state m6) m0 m6

private theorem case37 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999170194955792317 199999170194955792322) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case36 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case28 h (drop_row state m5) m3

private theorem case38 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199998788678784790422 199998788678784790426) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m4 : 524221 ∈ A
  · exact case37 h (take_row state m4 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case26 h (drop_row state m4) m3

private theorem case39 {A : Finset ℕ} (h : Input A)
    (state : box A suffix3 199998025650809425751 199998025650809425754) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m3 : 262111 ∈ A
  · exact case38 h (take_row state m3 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case22 h (drop_row state m3)

private theorem case40 {A : Finset ℕ} (h : Input A)
    (state : box A suffix2 199996738529705252803 199996738529705252805) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m2 : 155383 ∈ A
  · exact case39 h (take_row state m2 (by decide +kernel) (by decide +kernel)) m0
  · exact case21 h (drop_row state m2)

private theorem case41 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix4 199998264395369890329 199998264395369890332) : total A ≤ cap := by
  exact below_cap state (tail4 A) (by decide +kernel)

private theorem case42 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix6 199999027424256107885 199999027424256107889) : total A ≤ cap := by
  exact below_cap state (tail6 A) (by decide +kernel)

private theorem case43 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix8 199999408892855222980 199999408892855222985) : total A ≤ cap := by
  exact below_cap state (tail8 A) (by decide +kernel)

private theorem case44 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix9 199999599627700477297 199999599627700477303) : total A ≤ cap := by
  exact below_cap state (tail9 A) (by decide +kernel)

private theorem case45 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999599627700477297 199999599627700477303) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case44 h (drop_row state m8)

private theorem case46 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999408892855222980 199999408892855222985) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact case45 h (take_row state m7 (by decide +kernel) (by decide +kernel)) m0
  · exact case43 h (drop_row state m7)

private theorem case47 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999408892855222980 199999408892855222985) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case46 h (drop_row state m6) m0

private theorem case48 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999027424256107885 199999027424256107889) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case47 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case42 h (drop_row state m5)

private theorem case49 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix8 199999408940882538829 199999408940882538834) : total A ≤ cap := by
  exact below_cap state (tail8 A) (by decide +kernel)

private theorem case50 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999408940882538829 199999408940882538834) (m5 : 524287 ∉ A) : total A ≤ cap := by
  have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
  exact case49 h (drop_row state m7)

private theorem case51 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999408940882538829 199999408940882538834) (m3 : 262111 ∈ A) (m5 : 524287 ∉ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case50 h (drop_row state m6) m5

private theorem case52 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix11 199999790410209340528 199999790410209340534) : total A ≤ cap := by
  exact below_cap state (tail11 A) (by decide +kernel)

private theorem case53 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999790410209340528 199999790410209340534) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case52 h (drop_row state m10)

private theorem case54 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case53 h (drop_row state m9) m6

private theorem case55 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case54 h (drop_row state m8) m0 m6

private theorem case56 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix21 199999981145418439188 199999981145418439195) : total A ≤ cap := by
  exact below_cap state (tail21 A) (by decide +kernel)

private theorem case57 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) : total A ≤ cap := by
  have m20 : 33554167 ∉ A := absent_parent h m11 prime4194271 (by decide) ⟨8, rfl⟩
  exact case56 h (drop_row state m20)

private theorem case58 {A : Finset ℕ} (h : Input A)
    (state : box A suffix19 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
  exact case57 h (drop_row state m19) m11

private theorem case59 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 199999981145418439188 199999981145418439195) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
  exact case58 h (drop_row state m18) m11 m14

private theorem case60 {A : Finset ℕ} (h : Input A)
    (state : box A suffix17 199999981145418439188 199999981145418439195) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m17 : 16777183 ∉ A := double_supply h m5 m7 (by decide : 16777183 ≠ 1048573) ⟨32, rfl⟩ ⟨2, rfl⟩
  exact case59 h (drop_row state m17) m11 m13 m14

private theorem case61 {A : Finset ℕ} (h : Input A)
    (state : box A suffix16 199999981145418439188 199999981145418439195) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
  exact case60 h (drop_row state m16) m5 m7 m11 m13 m14

private theorem case62 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix24 199999993454092008113 199999993454092008121) : total A ≤ cap := by
  exact below_cap state (tail24 A) (by decide +kernel)

private theorem case63 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix26 199999995164718543269 199999995164718543278) : total A ≤ cap := by
  exact below_cap state (tail26 A) (by decide +kernel)

private theorem case64 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999995164718543269 199999995164718543278) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact case63 h (drop_row state m25)

private theorem case65 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999995164718543269 199999995164718543278) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
  exact case64 h (drop_row state m24) m0 m15

private theorem case66 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case65 h (take_row state m23 (by decide +kernel) (by decide +kernel)) m0 m15 m23
  · exact case62 h (drop_row state m23)

private theorem case67 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix28 199999996434346931290 199999996434346931299) : total A ≤ cap := by
  exact below_cap state (tail28 A) (by decide +kernel)

private theorem case68 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
  exact case67 h (drop_row state m27)

private theorem case69 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case68 h (drop_row state m26) m0

private theorem case70 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact case69 h (drop_row state m25) m0 m13

private theorem case71 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 233803903 ≠ 262111) ⟨28544, rfl⟩ ⟨32, rfl⟩
  exact case70 h (drop_row state m24) m0 m13 m15

private theorem case72 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix32 199999998144973491937 199999998144973491947) : total A ≤ cap := by
  exact below_cap state (tail32 A) (by decide +kernel)

private theorem case73 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case72 h (drop_row state m31)

private theorem case74 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 554410111 ≠ 116916223) ⟨2486144, rfl⟩ ⟨524288, rfl⟩
  exact case73 h (drop_row state m30) m0

private theorem case75 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix33 199999998517505366765 199999998517505366776) : total A ≤ cap := by
  exact below_cap state (tail33 A) (by decide +kernel)

private theorem case76 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix35 199999998831747017866 199999998831747017878) : total A ≤ cap := by
  exact below_cap state (tail35 A) (by decide +kernel)

private theorem case77 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999998831747017866 199999998831747017878) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  have m34 : 1073733343 ∉ A := absent_parent h m20 prime33554167 (by decide) ⟨32, rfl⟩
  exact case76 h (drop_row state m34)

private theorem case78 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999998831747017866 199999998831747017878) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case77 h (drop_row state m33) m20

private theorem case79 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  by_cases m32 : 636452863 ∈ A
  · exact case78 h (take_row state m32 (by decide +kernel) (by decide +kernel)) m0 m20
  · exact case75 h (drop_row state m32)

private theorem case80 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case79 h (drop_row state m31) m0 m20

private theorem case81 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999998517505366765 199999998517505366776) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 554410111 ≠ 116916223) ⟨2486144, rfl⟩ ⟨524288, rfl⟩
  exact case80 h (drop_row state m30) m0 m20

private theorem case82 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  by_cases m29 : 536866807 ∈ A
  · exact case81 h (take_row state m29 (by decide +kernel) (by decide +kernel)) m0 m20 m23
  · exact case74 h (drop_row state m29) m0 m23

private theorem case83 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case82 h (drop_row state m28) m0 m20 m23

private theorem case84 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 452936191 ≠ 116916223) ⟨2031104, rfl⟩ ⟨524288, rfl⟩
  exact case83 h (drop_row state m27) m0 m20 m23

private theorem case85 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case84 h (drop_row state m26) m0 m20 m23

private theorem case86 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact case85 h (drop_row state m25) m0 m13 m20 m23

private theorem case87 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999998144973491937 199999998144973491947) (m0 : 126943 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
  exact case86 h (drop_row state m24) m0 m13 m15 m20 m23

private theorem case88 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999996434346931290 199999996434346931299) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case87 h (take_row state m23 (by decide +kernel) (by decide +kernel)) m0 m13 m15 m20 m23
  · exact case71 h (drop_row state m23) m0 m3 m13 m15

private theorem case89 {A : Finset ℕ} (h : Input A)
    (state : box A suffix22 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  by_cases m22 : 67108351 ∈ A
  · exact case88 h (take_row state m22 (by decide +kernel) (by decide +kernel)) m0 m3 m13 m15 m20
  · exact case66 h (drop_row state m22) m0 m15

private theorem case90 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m20 : 33554167 ∉ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case89 h (drop_row state m21) m0 m3 m13 m15 m20

private theorem case91 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m20 : 33554167 ∉ A := absent_parent h m11 prime4194271 (by decide) ⟨8, rfl⟩
  exact case90 h (drop_row state m20) m0 m3 m8 m13 m15 m20

private theorem case92 {A : Finset ℕ} (h : Input A)
    (state : box A suffix19 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
  exact case91 h (drop_row state m19) m0 m3 m8 m11 m13 m15

private theorem case93 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
  exact case92 h (drop_row state m18) m0 m3 m8 m11 m13 m14 m15

private theorem case94 {A : Finset ℕ} (h : Input A)
    (state : box A suffix17 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m17 : 16777183 ∉ A := double_supply h m5 m7 (by decide : 16777183 ≠ 1048573) ⟨32, rfl⟩ ⟨2, rfl⟩
  exact case93 h (drop_row state m17) m0 m3 m8 m11 m13 m14 m15

private theorem case95 {A : Finset ℕ} (h : Input A)
    (state : box A suffix16 199999993454092008113 199999993454092008121) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
  exact case94 h (drop_row state m16) m0 m3 m5 m7 m8 m11 m13 m14 m15

private theorem case96 {A : Finset ℕ} (h : Input A)
    (state : box A suffix15 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  by_cases m15 : 16248703 ∈ A
  · exact case95 h (take_row state m15 (by decide +kernel) (by decide +kernel)) m0 m3 m5 m7 m8 m9 m11 m13 m14 m15
  · exact case61 h (drop_row state m15) m5 m7 m9 m11 m13 m14

private theorem case97 {A : Finset ℕ} (h : Input A)
    (state : box A suffix14 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
  exact case96 h (drop_row state m14) m0 m3 m5 m7 m8 m9 m11 m13 m14

private theorem case98 {A : Finset ℕ} (h : Input A)
    (state : box A suffix14 200000004233020908663 200000004233020908671) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case99 {A : Finset ℕ} (h : Input A)
    (state : box A suffix13 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) : total A ≤ cap := by
  by_cases m13 : 8662657 ∈ A
  · exact case98 h (take_row state m13 (by decide +kernel) (by decide +kernel))
  · exact case97 h (drop_row state m13) m0 m3 m5 m7 m8 m9 m11 m13

private theorem case100 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∉ A) : total A ≤ cap := by
  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
  exact case99 h (drop_row state m12) m0 m3 m5 m7 m8 m9 m11

private theorem case101 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 200000028829504933698 200000028829504933706) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case102 {A : Finset ℕ} (h : Input A)
    (state : box A suffix11 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  by_cases m11 : 4194271 ∈ A
  · exact case101 h (take_row state m11 (by decide +kernel) (by decide +kernel))
  · exact case100 h (drop_row state m11) m0 m3 m5 m7 m8 m9 m11

private theorem case103 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case102 h (drop_row state m10) m0 m3 m5 m7 m8 m9

private theorem case104 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) (m8 : 1769281 ∉ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case103 h (drop_row state m9) m0 m3 m5 m6 m7 m8 m9

private theorem case105 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999981145418439188 199999981145418439195) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∈ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case104 h (drop_row state m8) m0 m3 m5 m6 m7 m8

private theorem case106 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact case105 h (take_row state m7 (by decide +kernel) (by decide +kernel)) m0 m3 m5 m6 m7
  · exact case55 h (drop_row state m7) m0 m6

private theorem case107 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999790410209340528 199999790410209340534) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) (m5 : 524287 ∈ A) : total A ≤ cap := by
  have m6 : 1048447 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m3 (by decide : 1048447 ≠ 262111) ⟨128, rfl⟩ ⟨32, rfl⟩
  exact case106 h (drop_row state m6) m0 m3 m5 m6

private theorem case108 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999408940882538829 199999408940882538834) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case107 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m3 m5
  · exact case51 h (drop_row state m5) m3 m5

private theorem case109 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199999027424256107885 199999027424256107889) (m0 : 126943 ∈ A) (m3 : 262111 ∈ A) : total A ≤ cap := by
  by_cases m4 : 524221 ∈ A
  · exact case108 h (take_row state m4 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case48 h (drop_row state m4) m0 m3

private theorem case110 {A : Finset ℕ} (h : Input A)
    (state : box A suffix3 199998264395369890329 199998264395369890332) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m3 : 262111 ∈ A
  · exact case109 h (take_row state m3 (by decide +kernel) (by decide +kernel)) m0 m3
  · exact case41 h (drop_row state m3)

private theorem case111 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix9 199999551526294092911 199999551526294092915) : total A ≤ cap := by
  exact below_cap state (tail9 A) (by decide +kernel)

private theorem case112 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case111 h (drop_row state m8)

private theorem case113 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) : total A ≤ cap := by
  have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
  exact case112 h (drop_row state m7) m0

private theorem case114 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix11 199999742284197474096 199999742284197474101) : total A ≤ cap := by
  exact below_cap state (tail11 A) (by decide +kernel)

private theorem case115 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix12 199999837663285622226 199999837663285622232) : total A ≤ cap := by
  exact below_cap state (tail12 A) (by decide +kernel)

private theorem case116 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix13 199999885347337907661 199999885347337907668) : total A ≤ cap := by
  exact below_cap state (tail13 A) (by decide +kernel)

private theorem case117 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 199999885347337907661 199999885347337907668) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
  exact case116 h (drop_row state m12)

private theorem case118 {A : Finset ℕ} (h : Input A)
    (state : box A suffix11 199999837663285622226 199999837663285622232) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m11 : 4194271 ∈ A
  · exact case117 h (take_row state m11 (by decide +kernel) (by decide +kernel)) m0
  · exact case115 h (drop_row state m11)

private theorem case119 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m10 : 2096893 ∈ A
  · exact case118 h (take_row state m10 (by decide +kernel) (by decide +kernel)) m0
  · exact case114 h (drop_row state m10)

private theorem case120 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case119 h (drop_row state m9) m0

private theorem case121 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case120 h (drop_row state m8) m0

private theorem case122 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999742284197474096 199999742284197474101) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) : total A ≤ cap := by
  have m7 : 1048573 ∉ A := absent_parent h m5 prime524287 (by decide) ⟨2, rfl⟩
  exact case121 h (drop_row state m7) m0

private theorem case123 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m5 : 524287 ∉ A) : total A ≤ cap := by
  by_cases m6 : 1048447 ∈ A
  · exact case122 h (take_row state m6 (by decide +kernel) (by decide +kernel)) m0 m5
  · exact case113 h (drop_row state m6) m0 m5

private theorem case124 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix16 199999932995892855218 199999932995892855223) : total A ≤ cap := by
  exact below_cap state (tail16 A) (by decide +kernel)

private theorem case125 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix17 199999945304563460859 199999945304563460865) : total A ≤ cap := by
  exact below_cap state (tail17 A) (by decide +kernel)

private theorem case126 {A : Finset ℕ} (h : Input A)
    (state : box A suffix16 199999945304563460859 199999945304563460865) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
  exact case125 h (drop_row state m16)

private theorem case127 {A : Finset ℕ} (h : Input A)
    (state : box A suffix15 199999932995892855218 199999932995892855223) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  by_cases m15 : 16248703 ∈ A
  · exact case126 h (take_row state m15 (by decide +kernel) (by decide +kernel)) m9
  · exact case124 h (drop_row state m15)

private theorem case128 {A : Finset ℕ} (h : Input A)
    (state : box A suffix14 199999932995892855218 199999932995892855223) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
  exact case127 h (drop_row state m14) m9

private theorem case129 {A : Finset ℕ} (h : Input A)
    (state : box A suffix13 199999932995892855218 199999932995892855223) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m13 : 8662657 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 8662657 ≠ 155383) ⟨446, rfl⟩ ⟨8, rfl⟩
  exact case128 h (drop_row state m13) m8 m9

private theorem case130 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
  exact case129 h (drop_row state m12) m2 m8 m9

private theorem case131 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix21 199999980679967869897 199999980679967869903) : total A ≤ cap := by
  exact below_cap state (tail21 A) (by decide +kernel)

private theorem case132 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix22 199999986640478845477 199999986640478845484) : total A ≤ cap := by
  exact below_cap state (tail22 A) (by decide +kernel)

private theorem case133 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999986640478845477 199999986640478845484) (m8 : 1769281 ∉ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case132 h (drop_row state m21)

private theorem case134 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) : total A ≤ cap := by
  by_cases m20 : 33554167 ∈ A
  · exact case133 h (take_row state m20 (by decide +kernel) (by decide +kernel)) m8
  · exact case131 h (drop_row state m20)

private theorem case135 {A : Finset ℕ} (h : Input A)
    (state : box A suffix19 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
  exact case134 h (drop_row state m19) m8

private theorem case136 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 199999980679967869897 199999980679967869903) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
  exact case135 h (drop_row state m18) m8 m14

private theorem case137 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix24 199999992600919121365 199999992600919121372) : total A ≤ cap := by
  exact below_cap state (tail24 A) (by decide +kernel)

private theorem case138 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix25 199999994311545649224 199999994311545649232) : total A ≤ cap := by
  exact below_cap state (tail25 A) (by decide +kernel)

private theorem case139 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999994311545649224 199999994311545649232) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
  exact case138 h (drop_row state m24)

private theorem case140 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999992600919121365 199999992600919121372) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case139 h (take_row state m23 (by decide +kernel) (by decide +kernel)) m23
  · exact case137 h (drop_row state m23)

private theorem case141 {A : Finset ℕ} (h : Input A)
    (state : box A suffix22 199999992600919121365 199999992600919121372) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case140 h (drop_row state m22)

private theorem case142 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999992600919121365 199999992600919121372) (m1 : 131071 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case141 h (drop_row state m21) m1 m11

private theorem case143 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix34 199999998561430452220 199999998561430452228) : total A ≤ cap := by
  exact below_cap state (tail34 A) (by decide +kernel)

private theorem case144 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case143 h (drop_row state m33)

private theorem case145 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case144 h (drop_row state m32) m0

private theorem case146 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case145 h (drop_row state m31) m0 m2

private theorem case147 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
  exact case146 h (drop_row state m30) m0 m2

private theorem case148 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
  exact case147 h (drop_row state m29) m0 m2

private theorem case149 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case148 h (drop_row state m28) m0 m2 m22

private theorem case150 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
  exact case149 h (drop_row state m27) m0 m2 m22

private theorem case151 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m13 : 8662657 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case150 h (drop_row state m26) m0 m2 m22

private theorem case152 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix38 199999999330722572882 199999999330722572891) : total A ≤ cap := by
  exact below_cap state (tail38 A) (by decide +kernel)

private theorem case153 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999330722572882 199999999330722572891) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case152 h (drop_row state m37)

private theorem case154 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999330722572882 199999999330722572891) (m2 : 155383 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case153 h (drop_row state m36) m15

private theorem case155 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix40 199999999511095623737 199999999511095623747) : total A ≤ cap := by
  exact below_cap state (tail40 A) (by decide +kernel)

private theorem case156 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999511095623737 199999999511095623747) (m7 : 1048573 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case155 h (drop_row state m39)

private theorem case157 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
  exact case156 h (drop_row state m38) m7

private theorem case158 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case157 h (drop_row state m37) m1 m7 m11

private theorem case159 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999511095623737 199999999511095623747) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case158 h (drop_row state m36) m1 m7 m11 m15

private theorem case160 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999330722572882 199999999330722572891) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact case159 h (take_row state m35 (by decide +kernel) (by decide +kernel)) m1 m2 m7 m11 m15
  · exact case154 h (drop_row state m35) m2 m15

private theorem case161 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix40 199999999516988558412 199999999516988558422) : total A ≤ cap := by
  exact below_cap state (tail40 A) (by decide +kernel)

private theorem case162 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999516988558412 199999999516988558422) (m7 : 1048573 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case161 h (drop_row state m39)

private theorem case163 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
  exact case162 h (drop_row state m38) m7

private theorem case164 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case163 h (drop_row state m37) m1 m7 m11

private theorem case165 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999516988558412 199999999516988558422) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case164 h (drop_row state m36) m1 m7 m11 m15

private theorem case166 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix43 199999999697361609435 199999999697361609446) : total A ≤ cap := by
  exact below_cap state (tail43 A) (by decide +kernel)

private theorem case167 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m25 (by decide : 4159668223 ≠ 259979263) ⟨32768, rfl⟩ ⟨2048, rfl⟩
  exact case166 h (drop_row state m42)

private theorem case168 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case167 h (drop_row state m41) m0 m25

private theorem case169 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix45 199999999790493866798 199999999790493866810) : total A ≤ cap := by
  exact below_cap state (tail45 A) (by decide +kernel)

private theorem case170 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999790493866798 199999999790493866810) (m2 : 155383 ∈ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m44 : 5091590143 ∉ A := double_supply h m2 m35 (by decide : 5091590143 ≠ 1108813087) ⟨32768, rfl⟩ ⟨7136, rfl⟩
  exact case169 h (drop_row state m44)

private theorem case171 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999790493866798 199999999790493866810) (m2 : 155383 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case170 h (drop_row state m43) m2 m35

private theorem case172 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999790493866798 199999999790493866810) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m25 (by decide : 4159668223 ≠ 259979263) ⟨32768, rfl⟩ ⟨2048, rfl⟩
  exact case171 h (drop_row state m42) m2 m28 m35

private theorem case173 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999790493866798 199999999790493866810) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case172 h (drop_row state m41) m0 m2 m25 m28 m35

private theorem case174 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact case173 h (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m2 m8 m25 m28 m35
  · exact case168 h (drop_row state m40) m0 m8 m25

private theorem case175 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case174 h (drop_row state m39) m0 m2 m8 m25 m28 m35

private theorem case176 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
  exact case175 h (drop_row state m38) m0 m2 m7 m8 m25 m28 m35

private theorem case177 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case176 h (drop_row state m37) m0 m1 m2 m7 m8 m11 m25 m28 m35

private theorem case178 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999697361609435 199999999697361609446) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∈ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case177 h (drop_row state m36) m0 m1 m2 m7 m8 m11 m15 m25 m28 m35

private theorem case179 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999516988558412 199999999516988558422) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact case178 h (take_row state m35 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m15 m25 m28 m35
  · exact case165 h (drop_row state m35) m1 m2 m7 m11 m15

private theorem case180 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact case179 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m15 m25 m28
  · exact case160 h (drop_row state m34) m1 m2 m7 m11 m15

private theorem case181 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case180 h (drop_row state m33) m0 m1 m2 m7 m8 m11 m15 m25 m28

private theorem case182 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case181 h (drop_row state m32) m0 m1 m2 m7 m8 m11 m15 m25 m28

private theorem case183 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case182 h (drop_row state m31) m0 m1 m2 m7 m8 m11 m15 m25 m28

private theorem case184 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
  exact case183 h (drop_row state m30) m0 m1 m2 m7 m8 m11 m15 m25 m28

private theorem case185 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
  exact case184 h (drop_row state m29) m0 m1 m2 m7 m8 m11 m15 m25 m28

private theorem case186 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case185 h (drop_row state m28) m0 m1 m2 m7 m8 m11 m15 m22 m25 m28

private theorem case187 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
  exact case186 h (drop_row state m27) m0 m1 m2 m7 m8 m11 m15 m22 m25

private theorem case188 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999999330722572882 199999999330722572891) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m25 : 259979263 ∈ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case187 h (drop_row state m26) m0 m1 m2 m7 m8 m11 m15 m22 m25

private theorem case189 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  by_cases m25 : 259979263 ∈ A
  · exact case188 h (take_row state m25 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m15 m22 m25
  · exact case151 h (drop_row state m25) m0 m2 m13 m22

private theorem case190 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix39 199999999416848159089 199999999416848159098) : total A ≤ cap := by
  exact below_cap state (tail39 A) (by decide +kernel)

private theorem case191 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999416848159089 199999999416848159098) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact case190 h (drop_row state m38)

private theorem case192 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case191 h (drop_row state m37) m24

private theorem case193 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
  exact case192 h (drop_row state m36) m15 m24

private theorem case194 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999416848159089 199999999416848159098) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
  exact case193 h (drop_row state m35) m15 m24

private theorem case195 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix41 199999999603114144699 199999999603114144709) : total A ≤ cap := by
  exact below_cap state (tail41 A) (by decide +kernel)

private theorem case196 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix43 199999999696246402019 199999999696246402030) : total A ≤ cap := by
  exact below_cap state (tail43 A) (by decide +kernel)

private theorem case197 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix44 199999999744327159659 199999999744327159671) : total A ≤ cap := by
  exact below_cap state (tail44 A) (by decide +kernel)

private theorem case198 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999744327159659 199999999744327159671) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case197 h (drop_row state m43)

private theorem case199 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999696246402019 199999999696246402030) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m42 : 4159668223 ∈ A
  · exact case198 h (take_row state m42 (by decide +kernel) (by decide +kernel)) m28
  · exact case196 h (drop_row state m42)

private theorem case200 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999696246402019 199999999696246402030) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case199 h (drop_row state m41) m28

private theorem case201 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999603114144699 199999999603114144709) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact case200 h (take_row state m40 (by decide +kernel) (by decide +kernel)) m8 m28
  · exact case195 h (drop_row state m40)

private theorem case202 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case201 h (drop_row state m39) m8 m28

private theorem case203 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact case202 h (drop_row state m38) m7 m8 m28

private theorem case204 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m37 : 2079833983 ∉ A := absent_parent h m15 prime16248703 (by decide) ⟨128, rfl⟩
  exact case203 h (drop_row state m37) m7 m8 m24 m28

private theorem case205 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
  exact case204 h (drop_row state m36) m7 m8 m15 m24 m28

private theorem case206 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999603114144699 199999999603114144709) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
  exact case205 h (drop_row state m35) m7 m8 m15 m24 m28

private theorem case207 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999999416848159089 199999999416848159098) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact case206 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m7 m8 m15 m24 m28
  · exact case194 h (drop_row state m34) m15 m24

private theorem case208 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case207 h (drop_row state m33) m7 m8 m15 m24 m28

private theorem case209 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case208 h (drop_row state m32) m0 m7 m8 m15 m24 m28

private theorem case210 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case209 h (drop_row state m31) m0 m2 m7 m8 m15 m24 m28

private theorem case211 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 554410111 ≠ 233803903) ⟨2486144, rfl⟩ ⟨1048448, rfl⟩
  exact case210 h (drop_row state m30) m0 m2 m7 m8 m15 m24 m28

private theorem case212 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
  exact case211 h (drop_row state m29) m0 m2 m7 m8 m15 m24 m28

private theorem case213 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case212 h (drop_row state m28) m0 m2 m7 m8 m15 m22 m24 m28

private theorem case214 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 452936191 ≠ 233803903) ⟨2031104, rfl⟩ ⟨1048448, rfl⟩
  exact case213 h (drop_row state m27) m0 m2 m7 m8 m15 m22 m24

private theorem case215 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case214 h (drop_row state m26) m0 m2 m7 m8 m15 m22 m24

private theorem case216 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 200000000186140283041 200000000186140283051) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case217 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999999416848159089 199999999416848159098) (m0 : 126943 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  by_cases m25 : 259979263 ∈ A
  · exact case216 h (take_row state m25 (by decide +kernel) (by decide +kernel))
  · exact case215 h (drop_row state m25) m0 m2 m7 m8 m13 m15 m22 m24

private theorem case218 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  by_cases m24 : 233803903 ∈ A
  · exact case217 h (take_row state m24 (by decide +kernel) (by decide +kernel)) m0 m2 m7 m8 m13 m15 m22 m24
  · exact case189 h (drop_row state m24) m0 m1 m2 m7 m8 m11 m13 m15 m22

private theorem case219 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 200000000272057031060 200000000272057031069) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case220 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case219 h (take_row state m23 (by decide +kernel) (by decide +kernel))
  · exact case218 h (drop_row state m23) m0 m1 m2 m7 m8 m11 m13 m15 m22

private theorem case221 {A : Finset ℕ} (h : Input A)
    (state : box A suffix22 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case220 h (drop_row state m22) m0 m1 m2 m7 m8 m11 m13 m15 m22

private theorem case222 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999998561430452220 199999998561430452228) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case221 h (drop_row state m21) m0 m1 m2 m7 m8 m11 m13 m15

private theorem case223 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m20 : 33554167 ∈ A
  · exact case222 h (take_row state m20 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m15
  · exact case142 h (drop_row state m20) m1 m8 m11

private theorem case224 {A : Finset ℕ} (h : Input A)
    (state : box A suffix19 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
  exact case223 h (drop_row state m19) m0 m1 m2 m7 m8 m11 m13 m15

private theorem case225 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 199999992600919121365 199999992600919121372) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
  exact case224 h (drop_row state m18) m0 m1 m2 m7 m8 m11 m13 m14 m15

private theorem case226 {A : Finset ℕ} (h : Input A)
    (state : box A suffix17 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  by_cases m17 : 16777183 ∈ A
  · exact case225 h (take_row state m17 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m7 m8 m11 m13 m14 m15
  · exact case136 h (drop_row state m17) m8 m13 m14

private theorem case227 {A : Finset ℕ} (h : Input A)
    (state : box A suffix16 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∉ A) : total A ≤ cap := by
  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
  exact case226 h (drop_row state m16) m0 m1 m2 m7 m8 m11 m13 m14 m15

private theorem case228 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix24 199999992988641410176 199999992988641410183) : total A ≤ cap := by
  exact below_cap state (tail24 A) (by decide +kernel)

private theorem case229 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix25 199999994699267941351 199999994699267941359) : total A ≤ cap := by
  exact below_cap state (tail25 A) (by decide +kernel)

private theorem case230 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999994699267941351 199999994699267941359) (m23 : 116916223 ∈ A) : total A ≤ cap := by
  have m24 : 233803903 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m23 (by decide : 233803903 ≠ 116916223) ⟨1048448, rfl⟩ ⟨524288, rfl⟩
  exact case229 h (drop_row state m24)

private theorem case231 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999992988641410176 199999992988641410183) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case230 h (take_row state m23 (by decide +kernel) (by decide +kernel)) m23
  · exact case228 h (drop_row state m23)

private theorem case232 {A : Finset ℕ} (h : Input A)
    (state : box A suffix22 199999992988641410176 199999992988641410183) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case231 h (drop_row state m22)

private theorem case233 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999992988641410176 199999992988641410183) (m1 : 131071 ∈ A) (m8 : 1769281 ∉ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case232 h (drop_row state m21) m1 m11

private theorem case234 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix36 199999998949152752586 199999998949152752594) : total A ≤ cap := by
  exact below_cap state (tail36 A) (by decide +kernel)

private theorem case235 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix37 199999999129525803097 199999999129525803106) : total A ≤ cap := by
  exact below_cap state (tail37 A) (by decide +kernel)

private theorem case236 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999129525803097 199999999129525803106) (m2 : 155383 ∈ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case235 h (drop_row state m36)

private theorem case237 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999998949152752586 199999998949152752594) (m2 : 155383 ∈ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact case236 h (take_row state m35 (by decide +kernel) (by decide +kernel)) m2
  · exact case234 h (drop_row state m35)

private theorem case238 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix37 199999999135418737761 199999999135418737770) : total A ≤ cap := by
  exact below_cap state (tail37 A) (by decide +kernel)

private theorem case239 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999135418737761 199999999135418737770) (m2 : 155383 ∈ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case238 h (drop_row state m36)

private theorem case240 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix38 199999999315791788440 199999999315791788450) : total A ≤ cap := by
  exact below_cap state (tail38 A) (by decide +kernel)

private theorem case241 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix39 199999999411953309479 199999999411953309490) : total A ≤ cap := by
  exact below_cap state (tail39 A) (by decide +kernel)

private theorem case242 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999411953309479 199999999411953309490) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h m1 m11 (by decide : 2147205121 ≠ 4194271) ⟨16382, rfl⟩ ⟨32, rfl⟩
  exact case241 h (drop_row state m38)

private theorem case243 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999315791788440 199999999315791788450) (m1 : 131071 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  by_cases m37 : 2079833983 ∈ A
  · exact case242 h (take_row state m37 (by decide +kernel) (by decide +kernel)) m1 m11
  · exact case240 h (drop_row state m37)

private theorem case244 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999315791788440 199999999315791788450) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 1272750343 ≠ 155383) ⟨65528, rfl⟩ ⟨8, rfl⟩
  exact case243 h (drop_row state m36) m1 m11

private theorem case245 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999135418737761 199999999135418737770) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  by_cases m35 : 1108813087 ∈ A
  · exact case244 h (take_row state m35 (by decide +kernel) (by decide +kernel)) m1 m2 m11
  · exact case239 h (drop_row state m35) m2

private theorem case246 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999998949152752586 199999998949152752594) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact case245 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m1 m2 m11
  · exact case237 h (drop_row state m34) m2

private theorem case247 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case246 h (drop_row state m33) m1 m2 m11

private theorem case248 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case247 h (drop_row state m32) m0 m1 m2 m11

private theorem case249 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case248 h (drop_row state m31) m0 m1 m2 m11

private theorem case250 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 554410111 ≠ 155383) ⟨28544, rfl⟩ ⟨8, rfl⟩
  exact case249 h (drop_row state m30) m0 m1 m2 m11

private theorem case251 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
  exact case250 h (drop_row state m29) m0 m1 m2 m11

private theorem case252 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case251 h (drop_row state m28) m0 m1 m2 m11 m22

private theorem case253 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 452936191 ≠ 126943) ⟨114176, rfl⟩ ⟨32, rfl⟩
  exact case252 h (drop_row state m27) m0 m1 m2 m11 m22

private theorem case254 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case253 h (drop_row state m26) m0 m1 m2 m11 m22

private theorem case255 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m11 : 4194271 ∈ A) (m13 : 8662657 ∉ A) (m15 : 16248703 ∈ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact case254 h (drop_row state m25) m0 m1 m2 m11 m13 m22

private theorem case256 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix45 199999999804570461113 199999999804570461122) : total A ≤ cap := by
  exact below_cap state (tail45 A) (by decide +kernel)

private theorem case257 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix47 199999999843850920495 199999999843850920505) : total A ≤ cap := by
  exact below_cap state (tail47 A) (by decide +kernel)

private theorem case258 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999843850920495 199999999843850920505) (m7 : 1048573 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case257 h (drop_row state m46)

private theorem case259 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999843850920495 199999999843850920505) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case258 h (drop_row state m45) m7

private theorem case260 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999804570461113 199999999804570461122) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact case259 h (take_row state m44 (by decide +kernel) (by decide +kernel)) m7 m14
  · exact case256 h (drop_row state m44)

private theorem case261 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999804570461113 199999999804570461122) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case260 h (drop_row state m43) m7 m14

private theorem case262 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact case261 h (drop_row state m42) m7 m14 m28

private theorem case263 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case262 h (drop_row state m41) m0 m7 m14 m15 m28

private theorem case264 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix49 199999999897702718526 199999999897702718536) : total A ≤ cap := by
  exact below_cap state (tail49 A) (by decide +kernel)

private theorem case265 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999897702718526 199999999897702718536) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case264 h (drop_row state m48)

private theorem case266 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case265 h (drop_row state m47) m13

private theorem case267 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case266 h (drop_row state m46) m6 m13

private theorem case268 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999897702718526 199999999897702718536) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case267 h (drop_row state m45) m6 m7 m13

private theorem case269 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix53 199999999936983177926 199999999936983177937) : total A ≤ cap := by
  exact below_cap state (tail53 A) (by decide +kernel)

private theorem case270 {A : Finset ℕ} (h : Input A)
    (state : box A suffix52 199999999936983177926 199999999936983177937) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
  exact case269 h (drop_row state m52)

private theorem case271 {A : Finset ℕ} (h : Input A)
    (state : box A suffix51 199999999936983177926 199999999936983177937) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
  exact case270 h (drop_row state m51) m41

private theorem case272 {A : Finset ℕ} (h : Input A)
    (state : box A suffix50 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
  exact case271 h (drop_row state m50) m14 m41

private theorem case273 {A : Finset ℕ} (h : Input A)
    (state : box A suffix49 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
  exact case272 h (drop_row state m49) m0 m14 m41

private theorem case274 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case273 h (drop_row state m48) m0 m10 m14 m41

private theorem case275 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case274 h (drop_row state m47) m0 m10 m13 m14 m41

private theorem case276 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case275 h (drop_row state m46) m0 m6 m10 m13 m14 m41

private theorem case277 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999936983177926 199999999936983177937) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case276 h (drop_row state m45) m0 m6 m7 m10 m13 m14 m41

private theorem case278 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact case277 h (take_row state m44 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m10 m13 m14 m41
  · exact case268 h (drop_row state m44) m6 m7 m13 m14

private theorem case279 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case278 h (drop_row state m43) m0 m6 m7 m10 m13 m14 m41

private theorem case280 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact case279 h (drop_row state m42) m0 m6 m7 m10 m13 m14 m28 m41

private theorem case281 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999897702718526 199999999897702718536) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case280 h (drop_row state m41) m0 m6 m7 m10 m13 m14 m15 m28 m41

private theorem case282 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact case281 h (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m8 m10 m13 m14 m15 m28
  · exact case263 h (drop_row state m40) m0 m7 m8 m14 m15 m28

private theorem case283 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case282 h (drop_row state m39) m0 m6 m7 m8 m10 m13 m14 m15 m28

private theorem case284 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m24 : 233803903 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact case283 h (drop_row state m38) m0 m6 m7 m8 m10 m13 m14 m15 m28

private theorem case285 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix49 199999999900731982387 199999999900731982397) : total A ≤ cap := by
  exact below_cap state (tail49 A) (by decide +kernel)

private theorem case286 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999900731982387 199999999900731982397) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case285 h (drop_row state m48)

private theorem case287 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case286 h (drop_row state m47) m13

private theorem case288 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case287 h (drop_row state m46) m6 m13

private theorem case289 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999900731982387 199999999900731982397) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case288 h (drop_row state m45) m6 m7 m13

private theorem case290 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix53 199999999940012441788 199999999940012441799) : total A ≤ cap := by
  exact below_cap state (tail53 A) (by decide +kernel)

private theorem case291 {A : Finset ℕ} (h : Input A)
    (state : box A suffix52 199999999940012441788 199999999940012441799) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
  exact case290 h (drop_row state m52)

private theorem case292 {A : Finset ℕ} (h : Input A)
    (state : box A suffix51 199999999940012441788 199999999940012441799) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
  exact case291 h (drop_row state m51) m41

private theorem case293 {A : Finset ℕ} (h : Input A)
    (state : box A suffix50 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
  exact case292 h (drop_row state m50) m14 m41

private theorem case294 {A : Finset ℕ} (h : Input A)
    (state : box A suffix49 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
  exact case293 h (drop_row state m49) m0 m14 m41

private theorem case295 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case294 h (drop_row state m48) m0 m10 m14 m41

private theorem case296 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case295 h (drop_row state m47) m0 m10 m13 m14 m41

private theorem case297 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case296 h (drop_row state m46) m0 m6 m10 m13 m14 m41

private theorem case298 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999940012441788 199999999940012441799) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case297 h (drop_row state m45) m0 m6 m7 m10 m13 m14 m41

private theorem case299 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact case298 h (take_row state m44 (by decide +kernel) (by decide +kernel)) m0 m6 m7 m10 m13 m14 m41
  · exact case289 h (drop_row state m44) m6 m7 m13 m14

private theorem case300 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case299 h (drop_row state m43) m0 m6 m7 m10 m13 m14 m41

private theorem case301 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact case300 h (drop_row state m42) m0 m6 m7 m10 m13 m14 m28 m41

private theorem case302 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case301 h (drop_row state m41) m0 m6 m7 m10 m13 m14 m15 m28 m41

private theorem case303 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix88 199999999993864239845 199999999993864239856) : total A ≤ cap := by
  exact below_cap state (tail88 A) (by decide +kernel)

private theorem case304 {A : Finset ℕ} (h : Input A)
    (state : box A suffix87 199999999993864239845 199999999993864239856) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m87 : 927606013951 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 927606013951 ≠ 233803903) ⟨4159668224, rfl⟩ ⟨1048448, rfl⟩
  exact case303 h (drop_row state m87)

private theorem case305 {A : Finset ℕ} (h : Input A)
    (state : box A suffix86 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m86 : 834314167327 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7136, rfl⟩
  exact case304 h (drop_row state m86) m24

private theorem case306 {A : Finset ℕ} (h : Input A)
    (state : box A suffix85 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m85 : 808037652703 ∉ A := absent_parent h m51 prime25251176647 (by decide) ⟨32, rfl⟩
  exact case305 h (drop_row state m85) m23 m24

private theorem case307 {A : Finset ℕ} (h : Input A)
    (state : box A suffix84 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m84 : 567712300543 ∉ A := absent_parent h m35 prime1108813087 (by decide) ⟨512, rfl⟩
  exact case306 h (drop_row state m84) m23 m24 m51

private theorem case308 {A : Finset ℕ} (h : Input A)
    (state : box A suffix83 199999999993864239845 199999999993864239856) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m83 : 567646652977 ∉ A := absent_parent h m36 prime1272750343 (by decide) ⟨446, rfl⟩
  exact case307 h (drop_row state m83) m23 m24 m35 m51

private theorem case309 {A : Finset ℕ} (h : Input A)
    (state : box A suffix82 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m82 : 549686607871 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2097152, rfl⟩
  exact case308 h (drop_row state m82) m23 m24 m35 m36 m51

private theorem case310 {A : Finset ℕ} (h : Input A)
    (state : box A suffix81 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m81 : 532372030081 ∉ A := absent_parent h m69 prime266186015041 (by decide) ⟨2, rfl⟩
  exact case309 h (drop_row state m81) m3 m23 m24 m35 m36 m51

private theorem case311 {A : Finset ℕ} (h : Input A)
    (state : box A suffix80 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m80 : 515668616257 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨253886, rfl⟩
  exact case310 h (drop_row state m80) m3 m23 m24 m35 m36 m51 m69

private theorem case312 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix90 199999999994281924275 199999999994281924287) : total A ≤ cap := by
  exact below_cap state (tail90 A) (by decide +kernel)

private theorem case313 {A : Finset ℕ} (h : Input A)
    (state : box A suffix89 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) : total A ≤ cap := by
  have m89 : 957659420671 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨456704, rfl⟩
  exact case312 h (drop_row state m89)

private theorem case314 {A : Finset ℕ} (h : Input A)
    (state : box A suffix88 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) : total A ≤ cap := by
  have m88 : 927613313281 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7934, rfl⟩
  exact case313 h (drop_row state m88) m10

private theorem case315 {A : Finset ℕ} (h : Input A)
    (state : box A suffix87 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m87 : 927606013951 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 927606013951 ≠ 233803903) ⟨4159668224, rfl⟩ ⟨1048448, rfl⟩
  exact case314 h (drop_row state m87) m10 m23

private theorem case316 {A : Finset ℕ} (h : Input A)
    (state : box A suffix86 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m86 : 834314167327 ∉ A := absent_parent h m23 prime116916223 (by decide) ⟨7136, rfl⟩
  exact case315 h (drop_row state m86) m10 m23 m24

private theorem case317 {A : Finset ℕ} (h : Input A)
    (state : box A suffix85 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m85 : 808037652703 ∉ A := absent_parent h m51 prime25251176647 (by decide) ⟨32, rfl⟩
  exact case316 h (drop_row state m85) m10 m23 m24

private theorem case318 {A : Finset ℕ} (h : Input A)
    (state : box A suffix84 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m84 : 567712300543 ∉ A := absent_parent h m35 prime1108813087 (by decide) ⟨512, rfl⟩
  exact case317 h (drop_row state m84) m10 m23 m24 m51

private theorem case319 {A : Finset ℕ} (h : Input A)
    (state : box A suffix83 199999999994281924275 199999999994281924287) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m83 : 567646652977 ∉ A := absent_parent h m36 prime1272750343 (by decide) ⟨446, rfl⟩
  exact case318 h (drop_row state m83) m10 m23 m24 m35 m51

private theorem case320 {A : Finset ℕ} (h : Input A)
    (state : box A suffix82 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m82 : 549686607871 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2097152, rfl⟩
  exact case319 h (drop_row state m82) m10 m23 m24 m35 m36 m51

private theorem case321 {A : Finset ℕ} (h : Input A)
    (state : box A suffix81 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m81 : 532372030081 ∉ A := absent_parent h m69 prime266186015041 (by decide) ⟨2, rfl⟩
  exact case320 h (drop_row state m81) m3 m10 m23 m24 m35 m36 m51

private theorem case322 {A : Finset ℕ} (h : Input A)
    (state : box A suffix80 199999999994281924275 199999999994281924287) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m80 : 515668616257 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨253886, rfl⟩
  exact case321 h (drop_row state m80) m3 m10 m23 m24 m35 m36 m51 m69

private theorem case323 {A : Finset ℕ} (h : Input A)
    (state : box A suffix79 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  by_cases m79 : 478830393343 ∈ A
  · exact case322 h (take_row state m79 (by decide +kernel) (by decide +kernel)) m3 m9 m10 m23 m24 m35 m36 m51 m69
  · exact case311 h (drop_row state m79) m3 m9 m23 m24 m35 m36 m51 m69

private theorem case324 {A : Finset ℕ} (h : Input A)
    (state : box A suffix78 199999999993864239845 199999999993864239856) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m78 : 449199206593 ∉ A := absent_parent h m21 prime56616991 (by decide) ⟨7934, rfl⟩
  exact case323 h (drop_row state m78) m3 m9 m10 m23 m24 m35 m36 m51 m69

private theorem case325 {A : Finset ℕ} (h : Input A)
    (state : box A suffix77 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m77 : 325863244831 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 325863244831 ≠ 155383) ⟨16777184, rfl⟩ ⟨8, rfl⟩
  exact case324 h (drop_row state m77) m3 m9 m10 m21 m23 m24 m35 m36 m51 m69

private theorem case326 {A : Finset ℕ} (h : Input A)
    (state : box A suffix76 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m76 : 274918075441 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨38846, rfl⟩
  exact case325 h (drop_row state m76) m2 m3 m9 m10 m21 m23 m24 m35 m36 m51 m69

private theorem case327 {A : Finset ℕ} (h : Input A)
    (state : box A suffix75 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m75 : 274842779713 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨1048574, rfl⟩
  exact case326 h (drop_row state m75) m2 m3 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69

private theorem case328 {A : Finset ℕ} (h : Input A)
    (state : box A suffix74 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m74 : 274842779647 ∉ A := absent_parent h m4 prime524221 (by decide) ⟨524288, rfl⟩
  exact case327 h (drop_row state m74) m2 m3 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69

private theorem case329 {A : Finset ℕ} (h : Input A)
    (state : box A suffix73 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m73 : 274842255487 ∉ A := absent_parent h m38 prime2147205121 (by decide) ⟨128, rfl⟩
  exact case328 h (drop_row state m73) m2 m3 m4 m9 m10 m12 m21 m23 m24 m35 m36 m51 m69

private theorem case330 {A : Finset ℕ} (h : Input A)
    (state : box A suffix72 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m72 : 274810540063 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨262112, rfl⟩
  exact case329 h (drop_row state m72) m2 m3 m4 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69

private theorem case331 {A : Finset ℕ} (h : Input A)
    (state : box A suffix71 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m71 : 266218004677 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨253886, rfl⟩
  exact case330 h (drop_row state m71) m2 m3 m4 m6 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69

private theorem case332 {A : Finset ℕ} (h : Input A)
    (state : box A suffix70 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m69 : 266186015041 ∉ A) : total A ≤ cap := by
  have m70 : 266187984991 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨126944, rfl⟩
  exact case331 h (drop_row state m70) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69

private theorem case333 {A : Finset ℕ} (h : Input A)
    (state : box A suffix69 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m69 : 266186015041 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨253886, rfl⟩
  exact case332 h (drop_row state m69) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51 m69

private theorem case334 {A : Finset ℕ} (h : Input A)
    (state : box A suffix68 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m68 : 231874874353 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨16382, rfl⟩
  exact case333 h (drop_row state m68) m2 m3 m4 m6 m7 m9 m10 m12 m21 m23 m24 m35 m36 m38 m51

private theorem case335 {A : Finset ℕ} (h : Input A)
    (state : box A suffix67 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m67 : 141928988671 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 141928988671 ≠ 233803903) ⟨636452864, rfl⟩ ⟨1048448, rfl⟩
  exact case334 h (drop_row state m67) m2 m3 m4 m6 m7 m9 m10 m12 m14 m21 m23 m24 m35 m36 m38 m51

private theorem case336 {A : Finset ℕ} (h : Input A)
    (state : box A suffix66 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m66 : 141911646973 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨16382, rfl⟩
  exact case335 h (drop_row state m66) m2 m3 m4 m6 m7 m9 m10 m12 m14 m21 m23 m24 m35 m36 m38 m51

private theorem case337 {A : Finset ℕ} (h : Input A)
    (state : box A suffix65 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m65 : 137437872127 ∉ A := double_supply h m11 m20 (by decide : 137437872127 ≠ 33554167) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case336 h (drop_row state m65) m2 m3 m4 m6 m7 m9 m10 m12 m13 m14 m21 m23 m24 m35 m36 m38 m51

private theorem case338 {A : Finset ℕ} (h : Input A)
    (state : box A suffix64 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m64 : 137422045183 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨131072, rfl⟩
  exact case337 h (drop_row state m64) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case339 {A : Finset ℕ} (h : Input A)
    (state : box A suffix63 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m63 : 133110050911 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨126944, rfl⟩
  exact case338 h (drop_row state m63) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case340 {A : Finset ℕ} (h : Input A)
    (state : box A suffix62 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m62 : 119721977887 ∉ A := absent_parent h m17 prime16777183 (by decide) ⟨7136, rfl⟩
  exact case339 h (drop_row state m62) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case341 {A : Finset ℕ} (h : Input A)
    (state : box A suffix61 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m61 : 115951599613 ∉ A := absent_parent h m55 prime57975799807 (by decide) ⟨2, rfl⟩
  exact case340 h (drop_row state m61) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case342 {A : Finset ℕ} (h : Input A)
    (state : box A suffix60 199999999993864239845 199999999993864239856) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m60 : 70955831677 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 70955831677 ≠ 233803903) ⟨318187586, rfl⟩ ⟨1048448, rfl⟩
  exact case341 h (drop_row state m60) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case343 {A : Finset ℕ} (h : Input A)
    (state : box A suffix59 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m59 : 68718952447 ∉ A := double_supply h m1 m11 (by decide : 68718952447 ≠ 4194271) ⟨524288, rfl⟩ ⟨32, rfl⟩
  exact case342 h (drop_row state m59) m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case344 {A : Finset ℕ} (h : Input A)
    (state : box A suffix58 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m58 : 61816720351 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨7136, rfl⟩
  exact case343 h (drop_row state m58) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case345 {A : Finset ℕ} (h : Input A)
    (state : box A suffix57 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m57 : 59860992511 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 59860992511 ≠ 233803903) ⟨268434944, rfl⟩ ⟨1048448, rfl⟩
  exact case344 h (drop_row state m57) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case346 {A : Finset ℕ} (h : Input A)
    (state : box A suffix56 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m56 : 57975824383 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨8192, rfl⟩
  exact case345 h (drop_row state m56) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case347 {A : Finset ℕ} (h : Input A)
    (state : box A suffix55 199999999993864239845 199999999993864239856) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m55 : 57975799807 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32768, rfl⟩
  exact case346 h (drop_row state m55) m1 m2 m3 m4 m6 m7 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51 m55

private theorem case348 {A : Finset ℕ} (h : Input A)
    (state : box A suffix54 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m54 : 39449568337 ∉ A := double_supply h m0 m15 (by decide : 39449568337 ≠ 16248703) ⟨310766, rfl⟩ ⟨128, rfl⟩
  exact case347 h (drop_row state m54) m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m17 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case349 {A : Finset ℕ} (h : Input A)
    (state : box A suffix53 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m53 : 33277345663 ∉ A := absent_parent h m25 prime259979263 (by decide) ⟨128, rfl⟩
  exact case348 h (drop_row state m53) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m35 m36 m38 m51

private theorem case350 {A : Finset ℕ} (h : Input A)
    (state : box A suffix52 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) (m51 : 25251176647 ∉ A) : total A ≤ cap := by
  have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
  exact case349 h (drop_row state m52) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m51

private theorem case351 {A : Finset ℕ} (h : Input A)
    (state : box A suffix51 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
  exact case350 h (drop_row state m51) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41 m51

private theorem case352 {A : Finset ℕ} (h : Input A)
    (state : box A suffix50 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
  exact case351 h (drop_row state m50) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case353 {A : Finset ℕ} (h : Input A)
    (state : box A suffix49 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
  exact case352 h (drop_row state m49) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case354 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case353 h (drop_row state m48) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case355 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case354 h (drop_row state m47) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case356 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case355 h (drop_row state m46) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case357 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case356 h (drop_row state m45) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case358 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 200000000033144699264 200000000033144699276) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case359 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact case358 h (take_row state m44 (by decide +kernel) (by decide +kernel))
  · exact case357 h (drop_row state m44) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case360 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case359 h (drop_row state m43) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m35 m36 m38 m41

private theorem case361 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact case360 h (drop_row state m42) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38 m41

private theorem case362 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999993864239845 199999999993864239856) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case361 h (drop_row state m41) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38 m41

private theorem case363 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact case362 h (take_row state m40 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38
  · exact case302 h (drop_row state m40) m0 m6 m7 m8 m10 m13 m14 m15 m28

private theorem case364 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case363 h (drop_row state m39) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38

private theorem case365 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999900731982387 199999999900731982397) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact case364 h (drop_row state m38) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36 m38

private theorem case366 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) (m36 : 1272750343 ∉ A) : total A ≤ cap := by
  by_cases m37 : 2079833983 ∈ A
  · exact case365 h (take_row state m37 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36
  · exact case284 h (drop_row state m37) m0 m6 m7 m8 m10 m13 m14 m15 m24 m28

private theorem case367 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m35 : 1108813087 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
  exact case366 h (drop_row state m36) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35 m36

private theorem case368 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
  exact case367 h (drop_row state m35) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28 m35

private theorem case369 {A : Finset ℕ} (_h : Input A)
    (state : box A suffix79 199999999990836447084 199999999990836447094) : total A ≤ cap := by
  exact below_cap state (tail79 A) (by decide +kernel)

private theorem case370 {A : Finset ℕ} (h : Input A)
    (state : box A suffix78 199999999990836447084 199999999990836447094) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m78 : 449199206593 ∉ A := absent_parent h m21 prime56616991 (by decide) ⟨7934, rfl⟩
  exact case369 h (drop_row state m78)

private theorem case371 {A : Finset ℕ} (h : Input A)
    (state : box A suffix77 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m77 : 325863244831 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 325863244831 ≠ 155383) ⟨16777184, rfl⟩ ⟨8, rfl⟩
  exact case370 h (drop_row state m77) m21

private theorem case372 {A : Finset ℕ} (h : Input A)
    (state : box A suffix76 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m76 : 274918075441 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨38846, rfl⟩
  exact case371 h (drop_row state m76) m2 m21

private theorem case373 {A : Finset ℕ} (h : Input A)
    (state : box A suffix75 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m75 : 274842779713 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨1048574, rfl⟩
  exact case372 h (drop_row state m75) m2 m12 m21

private theorem case374 {A : Finset ℕ} (h : Input A)
    (state : box A suffix74 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m74 : 274842779647 ∉ A := absent_parent h m4 prime524221 (by decide) ⟨524288, rfl⟩
  exact case373 h (drop_row state m74) m2 m3 m12 m21

private theorem case375 {A : Finset ℕ} (h : Input A)
    (state : box A suffix73 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m73 : 274842255487 ∉ A := absent_parent h m38 prime2147205121 (by decide) ⟨128, rfl⟩
  exact case374 h (drop_row state m73) m2 m3 m4 m12 m21

private theorem case376 {A : Finset ℕ} (h : Input A)
    (state : box A suffix72 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m72 : 274810540063 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨262112, rfl⟩
  exact case375 h (drop_row state m72) m2 m3 m4 m12 m21 m38

private theorem case377 {A : Finset ℕ} (h : Input A)
    (state : box A suffix71 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m71 : 266218004677 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨253886, rfl⟩
  exact case376 h (drop_row state m71) m2 m3 m4 m6 m12 m21 m38

private theorem case378 {A : Finset ℕ} (h : Input A)
    (state : box A suffix70 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m70 : 266187984991 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨126944, rfl⟩
  exact case377 h (drop_row state m70) m2 m3 m4 m6 m7 m12 m21 m38

private theorem case379 {A : Finset ℕ} (h : Input A)
    (state : box A suffix69 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m69 : 266186015041 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨253886, rfl⟩
  exact case378 h (drop_row state m69) m2 m3 m4 m6 m7 m10 m12 m21 m38

private theorem case380 {A : Finset ℕ} (h : Input A)
    (state : box A suffix68 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m68 : 231874874353 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨16382, rfl⟩
  exact case379 h (drop_row state m68) m2 m3 m4 m6 m7 m10 m12 m21 m38

private theorem case381 {A : Finset ℕ} (h : Input A)
    (state : box A suffix67 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m67 : 141928988671 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 141928988671 ≠ 233803903) ⟨636452864, rfl⟩ ⟨1048448, rfl⟩
  exact case380 h (drop_row state m67) m2 m3 m4 m6 m7 m10 m12 m14 m21 m38

private theorem case382 {A : Finset ℕ} (h : Input A)
    (state : box A suffix66 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m66 : 141911646973 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨16382, rfl⟩
  exact case381 h (drop_row state m66) m2 m3 m4 m6 m7 m10 m12 m14 m21 m24 m38

private theorem case383 {A : Finset ℕ} (h : Input A)
    (state : box A suffix65 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m65 : 137437872127 ∉ A := double_supply h m11 m20 (by decide : 137437872127 ≠ 33554167) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case382 h (drop_row state m65) m2 m3 m4 m6 m7 m10 m12 m13 m14 m21 m24 m38

private theorem case384 {A : Finset ℕ} (h : Input A)
    (state : box A suffix64 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m64 : 137422045183 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨131072, rfl⟩
  exact case383 h (drop_row state m64) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38

private theorem case385 {A : Finset ℕ} (h : Input A)
    (state : box A suffix63 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m63 : 133110050911 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨126944, rfl⟩
  exact case384 h (drop_row state m63) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38

private theorem case386 {A : Finset ℕ} (h : Input A)
    (state : box A suffix62 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m62 : 119721977887 ∉ A := absent_parent h m17 prime16777183 (by decide) ⟨7136, rfl⟩
  exact case385 h (drop_row state m62) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m20 m21 m24 m38

private theorem case387 {A : Finset ℕ} (h : Input A)
    (state : box A suffix61 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m61 : 115951599613 ∉ A := absent_parent h m55 prime57975799807 (by decide) ⟨2, rfl⟩
  exact case386 h (drop_row state m61) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38

private theorem case388 {A : Finset ℕ} (h : Input A)
    (state : box A suffix60 199999999990836447084 199999999990836447094) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m60 : 70955831677 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 70955831677 ≠ 233803903) ⟨318187586, rfl⟩ ⟨1048448, rfl⟩
  exact case387 h (drop_row state m60) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case389 {A : Finset ℕ} (h : Input A)
    (state : box A suffix59 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m59 : 68718952447 ∉ A := double_supply h m1 m11 (by decide : 68718952447 ≠ 4194271) ⟨524288, rfl⟩ ⟨32, rfl⟩
  exact case388 h (drop_row state m59) m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case390 {A : Finset ℕ} (h : Input A)
    (state : box A suffix58 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m58 : 61816720351 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨7136, rfl⟩
  exact case389 h (drop_row state m58) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case391 {A : Finset ℕ} (h : Input A)
    (state : box A suffix57 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m57 : 59860992511 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 59860992511 ≠ 233803903) ⟨268434944, rfl⟩ ⟨1048448, rfl⟩
  exact case390 h (drop_row state m57) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case392 {A : Finset ℕ} (h : Input A)
    (state : box A suffix56 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) (m55 : 57975799807 ∉ A) : total A ≤ cap := by
  have m56 : 57975824383 ∉ A := absent_parent h m12 prime7077127 (by decide) ⟨8192, rfl⟩
  exact case391 h (drop_row state m56) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case393 {A : Finset ℕ} (h : Input A)
    (state : box A suffix55 199999999990836447084 199999999990836447094) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m55 : 57975799807 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32768, rfl⟩
  exact case392 h (drop_row state m55) m1 m2 m3 m4 m6 m7 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38 m55

private theorem case394 {A : Finset ℕ} (h : Input A)
    (state : box A suffix54 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m54 : 39449568337 ∉ A := double_supply h m0 m15 (by decide : 39449568337 ≠ 16248703) ⟨310766, rfl⟩ ⟨128, rfl⟩
  exact case393 h (drop_row state m54) m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m17 m20 m21 m24 m38

private theorem case395 {A : Finset ℕ} (h : Input A)
    (state : box A suffix53 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m53 : 33277345663 ∉ A := absent_parent h m25 prime259979263 (by decide) ⟨128, rfl⟩
  exact case394 h (drop_row state m53) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m38

private theorem case396 {A : Finset ℕ} (h : Input A)
    (state : box A suffix52 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m52 : 25251178423 ∉ A := absent_parent h m41 prime3156397303 (by decide) ⟨8, rfl⟩
  exact case395 h (drop_row state m52) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38

private theorem case397 {A : Finset ℕ} (h : Input A)
    (state : box A suffix51 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m51 : 25251176647 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨1784, rfl⟩
  exact case396 h (drop_row state m51) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case398 {A : Finset ℕ} (h : Input A)
    (state : box A suffix50 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m50 : 16636772863 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 16636772863 ≠ 126943) ⟨4193792, rfl⟩ ⟨32, rfl⟩
  exact case397 h (drop_row state m50) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case399 {A : Finset ℕ} (h : Input A)
    (state : box A suffix49 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m49 : 16636749061 ∉ A := absent_parent h m10 prime2096893 (by decide) ⟨7934, rfl⟩
  exact case398 h (drop_row state m49) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case400 {A : Finset ℕ} (h : Input A)
    (state : box A suffix48 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m48 : 15454180087 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨1784, rfl⟩
  exact case399 h (drop_row state m48) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case401 {A : Finset ℕ} (h : Input A)
    (state : box A suffix47 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m47 : 8588877823 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨8192, rfl⟩
  exact case400 h (drop_row state m47) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case402 {A : Finset ℕ} (h : Input A)
    (state : box A suffix46 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m46 : 7482616927 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨7136, rfl⟩
  exact case401 h (drop_row state m46) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case403 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m45 : 7246974463 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨512, rfl⟩
  exact case402 h (drop_row state m45) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case404 {A : Finset ℕ} (h : Input A)
    (state : box A suffix45 200000000030116906503 200000000030116906514) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case405 {A : Finset ℕ} (h : Input A)
    (state : box A suffix44 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  by_cases m44 : 5091590143 ∈ A
  · exact case404 h (take_row state m44 (by decide +kernel) (by decide +kernel))
  · exact case403 h (drop_row state m44) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case406 {A : Finset ℕ} (h : Input A)
    (state : box A suffix43 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m43 : 4159700983 ∉ A := absent_parent h m28 prime519962623 (by decide) ⟨8, rfl⟩
  exact case405 h (drop_row state m43) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m38 m41

private theorem case407 {A : Finset ℕ} (h : Input A)
    (state : box A suffix42 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) (m41 : 3156397303 ∉ A) : total A ≤ cap := by
  have m42 : 4159668223 ∉ A := double_supply h m0 m15 (by decide : 4159668223 ≠ 16248703) ⟨32768, rfl⟩ ⟨128, rfl⟩
  exact case406 h (drop_row state m42) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38 m41

private theorem case408 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m41 : 3156397303 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨1784, rfl⟩
  exact case407 h (drop_row state m41) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38 m41

private theorem case409 {A : Finset ℕ} (h : Input A)
    (state : box A suffix41 200000000083968704584 200000000083968704595) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case410 {A : Finset ℕ} (h : Input A)
    (state : box A suffix40 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  by_cases m40 : 2147483647 ∈ A
  · exact case409 h (take_row state m40 (by decide +kernel) (by decide +kernel))
  · exact case408 h (drop_row state m40) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38

private theorem case411 {A : Finset ℕ} (h : Input A)
    (state : box A suffix39 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) (m38 : 2147205121 ∉ A) : total A ≤ cap := by
  have m39 : 2147477503 ∉ A := absent_parent h m7 prime1048573 (by decide) ⟨2048, rfl⟩
  exact case410 h (drop_row state m39) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38

private theorem case412 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m38 : 2147205121 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 2147205121 ≠ 233803903) ⟨262142, rfl⟩ ⟨28544, rfl⟩
  exact case411 h (drop_row state m38) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28 m38

private theorem case413 {A : Finset ℕ} (h : Input A)
    (state : box A suffix38 200000000086997968448 200000000086997968459) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case414 {A : Finset ℕ} (h : Input A)
    (state : box A suffix37 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m37 : 2079833983 ∈ A
  · exact case413 h (take_row state m37 (by decide +kernel) (by decide +kernel))
  · exact case412 h (drop_row state m37) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28

private theorem case415 {A : Finset ℕ} (h : Input A)
    (state : box A suffix36 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m36 : 1272750343 ∉ A := double_supply h (h.base (by decide +kernel : 8191 ∈ fixed)) m24 (by decide : 1272750343 ≠ 233803903) ⟨155384, rfl⟩ ⟨28544, rfl⟩
  exact case414 h (drop_row state m36) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28

private theorem case416 {A : Finset ℕ} (h : Input A)
    (state : box A suffix35 199999999990836447084 199999999990836447094) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m35 : 1108813087 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 1108813087 ≠ 233803903) ⟨4972256, rfl⟩ ⟨1048448, rfl⟩
  exact case415 h (drop_row state m35) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28

private theorem case417 {A : Finset ℕ} (h : Input A)
    (state : box A suffix34 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  by_cases m34 : 1073733343 ∈ A
  · exact case416 h (take_row state m34 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m10 m11 m12 m13 m14 m15 m17 m20 m21 m24 m25 m28
  · exact case368 h (drop_row state m34) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case418 {A : Finset ℕ} (h : Input A)
    (state : box A suffix33 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m33 : 1039917313 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1039917313 ≠ 126943) ⟨262142, rfl⟩ ⟨32, rfl⟩
  exact case417 h (drop_row state m33) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case419 {A : Finset ℕ} (h : Input A)
    (state : box A suffix32 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m32 : 636452863 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 636452863 ≠ 155383) ⟨32768, rfl⟩ ⟨8, rfl⟩
  exact case418 h (drop_row state m32) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case420 {A : Finset ℕ} (h : Input A)
    (state : box A suffix31 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m31 : 616408327 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 616408327 ≠ 126943) ⟨155384, rfl⟩ ⟨32, rfl⟩
  exact case419 h (drop_row state m31) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case421 {A : Finset ℕ} (h : Input A)
    (state : box A suffix30 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m30 : 554410111 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 554410111 ≠ 233803903) ⟨2486144, rfl⟩ ⟨1048448, rfl⟩
  exact case420 h (drop_row state m30) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case422 {A : Finset ℕ} (h : Input A)
    (state : box A suffix29 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) (m28 : 519962623 ∉ A) : total A ≤ cap := by
  have m29 : 536866807 ∉ A := absent_parent h m22 prime67108351 (by decide) ⟨8, rfl⟩
  exact case421 h (drop_row state m29) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m23 m24 m25 m28

private theorem case423 {A : Finset ℕ} (h : Input A)
    (state : box A suffix28 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) : total A ≤ cap := by
  have m28 : 519962623 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 519962623 ≠ 126943) ⟨131072, rfl⟩ ⟨32, rfl⟩
  exact case422 h (drop_row state m28) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25 m28

private theorem case424 {A : Finset ℕ} (h : Input A)
    (state : box A suffix27 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) : total A ≤ cap := by
  have m27 : 452936191 ∉ A := double_supply h (h.base (by decide +kernel : 223 ∈ fixed)) m24 (by decide : 452936191 ≠ 233803903) ⟨2031104, rfl⟩ ⟨1048448, rfl⟩
  exact case423 h (drop_row state m27) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25

private theorem case425 {A : Finset ℕ} (h : Input A)
    (state : box A suffix26 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) (m25 : 259979263 ∉ A) : total A ≤ cap := by
  have m26 : 277205023 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨32, rfl⟩
  exact case424 h (drop_row state m26) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25

private theorem case426 {A : Finset ℕ} (h : Input A)
    (state : box A suffix25 199999999804570461113 199999999804570461122) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) (m24 : 233803903 ∈ A) : total A ≤ cap := by
  have m25 : 259979263 ∉ A := double_supply h m0 m15 (by decide : 259979263 ≠ 16248703) ⟨2048, rfl⟩ ⟨128, rfl⟩
  exact case425 h (drop_row state m25) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24 m25

private theorem case427 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) (m23 : 116916223 ∉ A) : total A ≤ cap := by
  by_cases m24 : 233803903 ∈ A
  · exact case426 h (take_row state m24 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23 m24
  · exact case255 h (drop_row state m24) m0 m1 m2 m11 m13 m15 m22

private theorem case428 {A : Finset ℕ} (h : Input A)
    (state : box A suffix24 200000000659779334742 200000000659779334751) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case429 {A : Finset ℕ} (h : Input A)
    (state : box A suffix23 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) (m22 : 67108351 ∉ A) : total A ≤ cap := by
  by_cases m23 : 116916223 ∈ A
  · exact case428 h (take_row state m23 (by decide +kernel) (by decide +kernel))
  · exact case427 h (drop_row state m23) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22 m23

private theorem case430 {A : Finset ℕ} (h : Input A)
    (state : box A suffix22 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) (m21 : 56616991 ∉ A) : total A ≤ cap := by
  have m22 : 67108351 ∉ A := double_supply h m1 m11 (by decide : 67108351 ≠ 4194271) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case429 h (drop_row state m22) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21 m22

private theorem case431 {A : Finset ℕ} (h : Input A)
    (state : box A suffix21 199999998949152752586 199999998949152752594) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) (m20 : 33554167 ∈ A) : total A ≤ cap := by
  have m21 : 56616991 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨32, rfl⟩
  exact case430 h (drop_row state m21) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20 m21

private theorem case432 {A : Finset ℕ} (h : Input A)
    (state : box A suffix20 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) : total A ≤ cap := by
  by_cases m20 : 33554167 ∈ A
  · exact case431 h (take_row state m20 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17 m20
  · exact case233 h (drop_row state m20) m1 m8 m11

private theorem case433 {A : Finset ℕ} (h : Input A)
    (state : box A suffix19 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) : total A ≤ cap := by
  have m19 : 28308493 ∉ A := absent_parent h m14 prime14154247 (by decide) ⟨2, rfl⟩
  exact case432 h (drop_row state m19) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17

private theorem case434 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) (m17 : 16777183 ∉ A) : total A ≤ cap := by
  have m18 : 17325313 ∉ A := absent_parent h m13 prime8662657 (by decide) ⟨2, rfl⟩
  exact case433 h (drop_row state m18) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17

private theorem case435 {A : Finset ℕ} (h : Input A)
    (state : box A suffix18 200000004909593395300 200000004909593395308) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case436 {A : Finset ℕ} (h : Input A)
    (state : box A suffix17 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  by_cases m17 : 16777183 ∈ A
  · exact case435 h (take_row state m17 (by decide +kernel) (by decide +kernel))
  · exact case434 h (drop_row state m17) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m17

private theorem case437 {A : Finset ℕ} (h : Input A)
    (state : box A suffix16 199999992988641410176 199999992988641410183) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) (m15 : 16248703 ∈ A) : total A ≤ cap := by
  have m16 : 16248823 ∉ A := absent_parent h m9 prime2031103 (by decide) ⟨8, rfl⟩
  exact case436 h (drop_row state m16) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15

private theorem case438 {A : Finset ℕ} (h : Input A)
    (state : box A suffix15 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) (m14 : 14154247 ∉ A) : total A ≤ cap := by
  by_cases m15 : 16248703 ∈ A
  · exact case437 h (take_row state m15 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
  · exact case227 h (drop_row state m15) m0 m1 m2 m7 m8 m9 m11 m13 m14 m15

private theorem case439 {A : Finset ℕ} (h : Input A)
    (state : box A suffix14 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) (m13 : 8662657 ∉ A) : total A ≤ cap := by
  have m14 : 14154247 ∉ A := absent_parent h m8 prime1769281 (by decide) ⟨8, rfl⟩
  exact case438 h (drop_row state m14) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13 m14

private theorem case440 {A : Finset ℕ} (h : Input A)
    (state : box A suffix13 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) (m12 : 7077127 ∉ A) : total A ≤ cap := by
  have m13 : 8662657 ∉ A := double_supply h (h.base (by decide +kernel : 19423 ∈ fixed)) m2 (by decide : 8662657 ≠ 155383) ⟨446, rfl⟩ ⟨8, rfl⟩
  exact case439 h (drop_row state m13) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12 m13

private theorem case441 {A : Finset ℕ} (h : Input A)
    (state : box A suffix12 199999980679967869897 199999980679967869903) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) (m11 : 4194271 ∈ A) : total A ≤ cap := by
  have m12 : 7077127 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 7077127 ≠ 126943) ⟨1784, rfl⟩ ⟨32, rfl⟩
  exact case440 h (drop_row state m12) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11 m12

private theorem case442 {A : Finset ℕ} (h : Input A)
    (state : box A suffix11 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) (m10 : 2096893 ∉ A) : total A ≤ cap := by
  by_cases m11 : 4194271 ∈ A
  · exact case441 h (take_row state m11 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10 m11
  · exact case130 h (drop_row state m11) m0 m2 m8 m9

private theorem case443 {A : Finset ℕ} (h : Input A)
    (state : box A suffix10 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) (m9 : 2031103 ∉ A) : total A ≤ cap := by
  have m10 : 2096893 ∉ A := absent_parent h m6 prime1048447 (by decide) ⟨2, rfl⟩
  exact case442 h (drop_row state m10) m0 m1 m2 m3 m4 m6 m7 m8 m9 m10

private theorem case444 {A : Finset ℕ} (h : Input A)
    (state : box A suffix9 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) (m8 : 1769281 ∉ A) : total A ≤ cap := by
  have m9 : 2031103 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 2031103 ≠ 126943) ⟨512, rfl⟩ ⟨32, rfl⟩
  exact case443 h (drop_row state m9) m0 m1 m2 m3 m4 m6 m7 m8 m9

private theorem case445 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) (m7 : 1048573 ∉ A) : total A ≤ cap := by
  have m8 : 1769281 ∉ A := double_supply h (h.base (by decide +kernel : 3967 ∈ fixed)) m0 (by decide : 1769281 ≠ 126943) ⟨446, rfl⟩ ⟨32, rfl⟩
  exact case444 h (drop_row state m8) m0 m1 m2 m3 m4 m6 m7 m8

private theorem case446 {A : Finset ℕ} (h : Input A)
    (state : box A suffix8 200000123731237934571 200000123731237934577) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case447 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) (m6 : 1048447 ∉ A) : total A ≤ cap := by
  by_cases m7 : 1048573 ∈ A
  · exact case446 h (take_row state m7 (by decide +kernel) (by decide +kernel))
  · exact case445 h (drop_row state m7) m0 m1 m2 m3 m4 m6 m7

private theorem case448 {A : Finset ℕ} (h : Input A)
    (state : box A suffix7 200000123754160078923 200000123754160078929) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case449 {A : Finset ℕ} (h : Input A)
    (state : box A suffix6 199999932995892855218 199999932995892855223) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) : total A ≤ cap := by
  by_cases m6 : 1048447 ∈ A
  · exact case448 h (take_row state m6 (by decide +kernel) (by decide +kernel))
  · exact case447 h (drop_row state m6) m0 m1 m2 m3 m4 m6

private theorem case450 {A : Finset ℕ} (h : Input A)
    (state : box A suffix5 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) (m4 : 524221 ∉ A) : total A ≤ cap := by
  by_cases m5 : 524287 ∈ A
  · exact case449 h (take_row state m5 (by decide +kernel) (by decide +kernel)) m0 m1 m2 m3 m4
  · exact case123 h (drop_row state m5) m0 m5

private theorem case451 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) (m3 : 262111 ∉ A) : total A ≤ cap := by
  have m4 : 524221 ∉ A := absent_parent h m3 prime262111 (by decide) ⟨2, rfl⟩
  exact case450 h (drop_row state m4) m0 m1 m2 m3 m4

private theorem case452 {A : Finset ℕ} (h : Input A)
    (state : box A suffix4 200000314560090943459 200000314560090943464) : total A ≤ cap := by
  exact over_budget state h.budget (by decide +kernel)

private theorem case453 {A : Finset ℕ} (h : Input A)
    (state : box A suffix3 199999551526294092911 199999551526294092915) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) (m2 : 155383 ∈ A) : total A ≤ cap := by
  by_cases m3 : 262111 ∈ A
  · exact case452 h (take_row state m3 (by decide +kernel) (by decide +kernel))
  · exact case451 h (drop_row state m3) m0 m1 m2 m3

private theorem case454 {A : Finset ℕ} (h : Input A)
    (state : box A suffix2 199998264395369890329 199998264395369890332) (m0 : 126943 ∈ A) (m1 : 131071 ∈ A) : total A ≤ cap := by
  by_cases m2 : 155383 ∈ A
  · exact case453 h (take_row state m2 (by decide +kernel) (by decide +kernel)) m0 m1 m2
  · exact case110 h (drop_row state m2) m0

private theorem case455 {A : Finset ℕ} (h : Input A)
    (state : box A suffix1 199996738529705252803 199996738529705252805) (m0 : 126943 ∈ A) : total A ≤ cap := by
  by_cases m1 : 131071 ∈ A
  · exact case454 h (take_row state m1 (by decide +kernel) (by decide +kernel)) m0 m1
  · exact case40 h (drop_row state m1) m0

private theorem case456 {A : Finset ℕ} (h : Input A)
    (state : box A suffix0 199995163057540127195 199995163057540127196) : total A ≤ cap := by
  by_cases m0 : 126943 ∈ A
  · exact case455 h (take_row state m0 (by decide +kernel) (by decide +kernel)) m0
  · exact case20 h (drop_row state m0)

private theorem starting_box {A : Finset ℕ} (h : Input A) :
    box A suffix0 199995163057540127195 199995163057540127196 := by
  let term (p : ℕ) : ℚ := if p ∈ A then w p else 1
  have covered : smallUniverse.filter (fun p => p ∈ A) = A := by
    ext p
    exact ⟨fun hp => (Finset.mem_filter.mp hp).2,
      fun hp => Finset.mem_filter.mpr ⟨h.inside hp, hp⟩⟩
  have hfixed : ∏ p ∈ fixed, term p = ∏ p ∈ fixed, w p :=
    Finset.prod_congr rfl fun p hp => if_pos (h.base hp)
  have disjoint : Disjoint fixed candidates := by decide +kernel
  have hu : total A = (∏ p ∈ fixed, w p) * picked A suffix0 := by
    calc
      total A = ∏ p ∈ smallUniverse, term p := by
        dsimp [total,term]
        rw [←Finset.prod_filter, covered]
      _ = (∏ p ∈ fixed, term p) * ∏ p ∈ candidates, term p := Finset.prod_union disjoint
      _ = _ := by
        have hlist : (∏ p ∈ candidates, term p) = picked A suffix0 :=
          List.prod_toFinset term (l := suffix0) (by decide +kernel)
        exact congrArg₂ (· * ·) hfixed hlist
  have low : scale 199995163057540127195 ≤ ∏ p ∈ fixed, w p := by decide +kernel
  have high : (∏ p ∈ fixed, w p) ≤ scale 199995163057540127196 := by decide +kernel
  have pos := le_trans (by decide : (0:ℚ) ≤ 1) (one_picked A suffix0)
  exact ⟨hu ▸ mul_le_mul_of_nonneg_right low pos, hu ▸ mul_le_mul_of_nonneg_right high pos⟩

/-- Any admissible ordinary subproduct at most two leaves an explicit gap below two. -/
theorem finite_cap {A : Finset ℕ}
    (base : fixed ⊆ A) (inside : A ⊆ smallUniverse)
    (budget : (∏ p ∈ A, w p) ≤ 2)
    (closure : ∀p∈A, ∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈A)
    (unique : ∀c∈A, ∀p∈A, ∀q∈A, c∣p+1 → c∣q+1 → p=q) :
    (∏ p ∈ A, w p) ≤ 2 / (1 + 28 / 1000000000000) := by
  let h : Input A := ⟨base,inside,budget,closure,unique⟩
  exact case456 h (starting_box h)

end OMA.Large128.Kernel19423

/- A third repeated prime in the branch with 19423. -/
namespace OMA.Large128.Kernel19423
open OMA.WeightedLeaf128
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le facts K_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem simple_exponent {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (pr : q.Prime) (odd : q≠2) (qn : q∣n) (simple : q∉S) : n.factorization q=1 := by
  have pos := pr.factorization_pos_of_dvd h.2.ne' qn
  by_contra bad
  exact simple ((hS q).mpr ⟨pr,odd,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)

private theorem balance_value {m K K' : ℕ} {P : Finset ℕ} (hK0 : 0<K)
    (hpos : ∀p∈P,0<p) (E : Balance m K K' P) :
    (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,w p)=2 := by
  have hKq : (0:ℚ)<K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  exact hEq

theorem mass_forced {m K K' : ℕ} {N P : Finset ℕ} (F : Forest N P)
    (hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) (size : ∀z∈N,25000≤z)
    (ordinary : ∀p∈P,p∉N)
    (budget : (∏p∈smallPart P,w p)≤2) (hK : ∀c : ℕ,c.Prime → c∣K → c∈N)
    (ratio : ((K':ℚ)/K) ≤ ∏z∈N,(1+1/(z:ℚ)^2)) (E : Balance m K K' P) (hm : 128 ≤ m)
    (thin : ∏z∈N,(1+5/(z:ℚ))≤epsBound) : False := by
  have small_sub : smallPart P⊆P := Finset.filter_subset _ _
  have base : fixed⊆smallPart P := by
    intro p hp
    have bound : ∀q∈fixed,q≤T := by decide +kernel
    exact Finset.mem_filter.mpr ⟨F.inside hp,bound p hp⟩
  have inside : smallPart P⊆smallUniverse := fun p hp =>
    small_covered F p (small_sub hp) (Finset.mem_filter.mp hp).2
  have closure : ∀p∈smallPart P,∀c : ℕ,c.Prime → c≠2 → c∣p+1 → c∈smallPart P := by
    intro p hp c cp c2 step
    obtain ⟨pm,cut⟩ := Finset.mem_filter.mp hp
    have out := off_small_factor F pm cut cp c2 step
    have le := two_mul_le cp c2 (F.primes p pm).1 (F.primes p pm).2 step
    exact Finset.mem_filter.mpr ⟨F.child c cp c2 out p pm step,by omega⟩
  have unique : ∀c∈smallPart P,∀p∈smallPart P,∀q∈smallPart P,c∣p+1 → c∣q+1 → p=q := by
    intro c hc p hp q hq d e
    have cm := small_sub hc
    exact F.unique c (F.primes c cm).1 (F.primes c cm).2 (ordinary c cm) p (small_sub hp) q (small_sub hq) d e
  have low := finite_cap base inside budget closure unique
  have high := large_product F (fun z hz => (hN z hz).1) thin
  have product : (∏p∈P,w p) ≤ (2/(1+28/1000000000000))*tailCap := by
    rw [←Finset.prod_filter_mul_prod_filter_not P (fun p => p≤T) w]
    exact mul_le_mul low high (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num)
  have kr := ratio.trans (ratio_tiny (Z:=N) Finset.Subset.rfl size thin)
  have dy : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^128 := by
    have pow : (2:ℚ)^128 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) hm
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) pow)
  have eq := balance_value (K_pos hN hK) (fun p hp => (F.primes p hp).1.pos) E
  have combined : 2 ≤ (1+1/(2:ℚ)^128)*kernelCap*((2/(1+28/1000000000000))*tailCap) := by
    apply le_trans eq.ge
    exact mul_le_mul (mul_le_mul dy kr (by positivity) (by positivity)) product
      (Finset.prod_nonneg fun p _ => by dsimp [w]; positivity) (by norm_num [kernelCap])
  exact (not_lt_of_ge combined) (by decide +kernel)

/-- The raw 19423 assumptions force positive kernel mass and a third repeated prime. -/
theorem actual {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p : ℕ,p∈N ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (size : ∀z∈N,25000≤z ∧ N.card+3≤z) (fd : ∀p∈Mass.fixed,p∣n)
    (phase : padicValNat 2 n%256=128)
    (adm : ∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))) ≤ 2101/2097)
    (first : 59649589127497217∈N)
    (localPrimes : ∀r : ℕ,r.Prime → r≠2 → r∣n → n.factorization r=1 → r<50000 →
      r∈insert 19423 Mass.fixed) (d19423 : 19423∣n) :
    (epsBound < ∏z∈N,(1+5/(z:ℚ))) ∧ N.card≤954000000 ∧
      ∃z∈N,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z≠59649589127497217 ∧ z<500000000000000000000 := by
  have hm : 128≤padicValNat 2 n := by omega
  have two : 2∣n := dvd_of_one_le_padicValNat (by omega : 1≤padicValNat 2 n)
  obtain ⟨K,K',P,pr,hK,_,ratio,E,mem⟩ := setup7 h hS two
  have eq : fixed=insert 19423 Mass.fixed := by decide +kernel
  have cert : ∀p∈fixed,p.Prime ∧ p≠2 ∧ p<25000 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inside : fixed⊆P := by
    intro p hp
    obtain ⟨pp,p2,cut⟩ := cert p hp
    rw [eq] at hp
    have pn : p∣n := (Finset.mem_insert.mp hp).elim (fun v => v ▸ d19423) (fd p)
    exact (mem p).mpr ⟨pp,p2,pn,fun ins => (not_le_of_gt cut) (size p ins).1⟩
  have low : ∀p∈P,p<50000 → p∈fixed := by
    intro p hp cut
    obtain ⟨pp,p2,pn,notN⟩ := (mem p).mp hp
    exact eq ▸ localPrimes p pp p2 pn (simple_exponent h hS pp p2 pn notN) cut
  have low_product : (∏p∈smallPart P,w p) ≤ 2 := by
    have sub : smallPart P⊆P := Finset.filter_subset _ _
    have cap := Mass.product_simple_le_two (X:=smallPart P) h (fun p hp => by
      obtain ⟨pp,p2,pn,out⟩ := (mem p).mp (sub hp)
      exact ⟨pp,pn,simple_exponent h hS pp p2 pn out⟩)
    refine le_of_eq_of_le (Finset.prod_congr rfl fun p hp => ?_) cap
    have pos : (0:ℚ)<p := by exact_mod_cast (pr p (sub hp)).1.pos
    dsimp [w,Mass.weight]
    field_simp
    ring
  have forced : epsBound < ∏z∈N,(1+5/(z:ℚ)) := by
    by_contra! thin
    obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts pr hK E
    have F : Forest N P := ⟨pr,inside,low,very_large (fun z hz => ((hS z).mp hz).1.pos) thin,child,unique,square⟩
    exact mass_forced F (fun z hz => ⟨((hS z).mp hz).1,le_trans (by decide) (size z hz).1,
       (size z hz).2⟩) (fun z hz => (size z hz).1) (fun p hp => ((mem p).mp hp).2.2.2)
       low_product hK ratio E hm thin
  obtain ⟨card,z,hz,ne,cut⟩ := bounded_third (fun p hp => (size p hp).2) adm forced first
  exact ⟨forced,card,z,hz,((hS z).mp hz).1,((hS z).mp hz).2.2,(size z hz).1,ne,cut⟩

end OMA.Large128.Kernel19423

/- The literal H4 antecedent of the split forces a third repeated prime. -/
namespace OMA.Large128.Kernel19423

theorem h4_witness : ∀ (n : ℕ) (S : Finset ℕ),
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n → (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀z∈S, 25000≤z ∧ S.card+3≤z) → (∀p∈F, p∣n) → a%256=128 →
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) →
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    P∈S → 16∣e P → e P%128≠64 → e P%256≠128 →
    Q∈S → 8∣e Q → (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) → (∀k∈I, ¬k∣a/128) →
    1000075670/1000000000 ≤ W → W ≤ 4398379319617/4398046511104 →
    (∀r : ℕ, r.Prime → r≠2 → r∣n → e r=1 → r<50000 → r∈insert 19423 F) → ¬16381∣n → 19423∣n →
    ((100000000001:ℚ)/100000000000 < ∏z∈S,(1+5/(z:ℚ))) ∧ S.card≤954000000 ∧
      ∃z∈S,z.Prime ∧ z^2∣n ∧ 25000≤z ∧ z≠59649589127497217 ∧ z<500000000000000000000 := by
  intro n S
  dsimp only
  intro h hs size fd phase adm _ _ first _ _ _ _ _ _ _ _ _ small _ hit
  exact actual h hs size fd phase adm first small hit

end OMA.Large128.Kernel19423

#print axioms OMA.Large128.Kernel19423.actual
#print axioms OMA.Large128.Kernel19423.h4_witness
