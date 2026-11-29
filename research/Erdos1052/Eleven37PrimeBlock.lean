import Eleven37PrimeOnly

/-! Source factorization, one-block obstructions and necessary branching for the three q-residuals. -/

/- Explicit base-three Fermat compositeness witnesses for the four surviving
indices from 241 through 397 in the independent q=47 source sieve. -/

set_option exponentiation.threshold 10000

namespace OMA.PrimeBlock.Fermat
open OMA.QIndex

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

private theorem witness {n r : ℕ} (large : 3<n) (test : ¬r≡1 [MOD n])
    (compute : ((3:ℕ):ZMod n)^(n-1)=r) : ¬n.Prime := by
  intro prime
  have cop : Nat.Coprime 3 n := Nat.prime_three.coprime_iff_not_dvd.mpr (fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
    omega)
  have h := (ZMod.natCast_eq_natCast_iff (3^(n-1)) 1 n).mpr (Nat.ModEq.pow_card_sub_one_eq_one prime cop)
  push_cast at h
  exact test ((ZMod.natCast_eq_natCast_iff r 1 n).mp (compute.symm.trans (by simpa using h)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem composite_241 : ¬(part 241).Prime := by
  change ¬(94601607650902802333853249440258958434308453239219415899443754165874718168848967595436115083775108498600291459872851572924343061464214132817833376853585013617543931605597831250026558650907647347405805405533904965804786062624990492581628798420627335438094347428169800782787692594459021511013804884062737911983604542170816763207774346489238563319762105023857896161227655028581295567634448095303164778855701719618321530282758769488094190888205958454444612744730692047212841976935823929061961709497614911758338051626691771764424134004708133557803657712650855544135310723793624825601:ℕ).Prime
  apply witness (r:=61213021267995763628449025097348785394820757579439365825423299535486469913138840943930380050098163512872950557819167704654707303778587400673759718177384490855772910867952454569021651001347143096015886417148023753048668494102833715523694859247495746340954261761844564093459444471945185786136363483576497549744530750057568172443001312491348265437721127736509870828338484072650262595365004769205108946028242477438573238593016450276414635871144481806172201200780417883912772355946709339830072292436980942463930691393012357348836566267560545300967255053665659049944792110131989896949) (by decide +kernel) (by decide +kernel)
  exact binary_pow 1920 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem composite_293 : ¬(part 293).Prime := by
  change ¬(16009461093064331769713344113837822172217433422966231869763978342613984886482458421675095707758525868021487094345587854611222860734773799294144012782839736108322755620580101269447261978058498933465399512592928286020075510645647879139496654005044903562687598118568733256298465065911036557336007578193199834327908762980310643891756650963577236449892360636362423446029636829988673196728192060920943841654496200481462391752552489115237209797980085495485870671826800262804433105753780273713656921331244749089166925420674338119981554976831954359188858371225004084369705898412806168140982405812563992162857499495578785659300304287989176405439706662138354411068860871901801841882902769923418754924956660373978881:ℕ).Prime
  apply witness (r:=1990952855864718735626734734314267842902817123618130665939201456305001241423448421154910765512787019254023396561983867971837551112279260542933758675387490076886315596938504807529155334696336903579614602850604774670415570089340825612609380336646503788116021169757173235087956403885725621013254168847607261425223993895258393701810566876316373453343355234621891232591006692763402488095938419700351760212335798255411595712538108210266213987658873279081942712372192383850600714062508008413974872647194197733366570829183235950306629674584550966030004535526430522455452782236069014533502259079379021047463659408589399733726743111140692872247393723532614331603014062880627907222875685425972313815018637116760229) (by decide +kernel) (by decide +kernel)
  exact binary_pow 2336 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem composite_311 : ¬(part 311).Prime := by
  change ¬(357022912602217218358009350464709334785893945843775342230555994442933488777451768961017986374349127110536290268503444340031109302186832902985837289268433316802094140735420493892422726621959292004151083254063545131372117081842697041405014168841019775502715829188771098140375116277638741593565372274877202988939180392000230710974138115788060892813914379185382483968216299590970641795837060719798939168502733905594246596416779320812638896138060119803097788092450981302523089469584621208908413752529030877083712710308389176783401166062088683369862953984086923516128026148553815194026101260692105111442695621991040571166234162206478689230222065066297507374141010550548986499017745211924749656854509536638551432952374811419191921016035551756122450886401:ℕ).Prime
  apply witness (r:=288324412970243154672804537679575304306513573958370238797428558559129045876900927837424225434227047088937650636409554789139877923568441294490369316806368208955610997429667191831451878194088282285887769202613607333805020656371369753627975208089665300269251559743188348977165861957426135147442429963144321972441799628927120225001897626445687579298875020084740859713785105226342483966569819975471307380519571717998501325861062500702704224234055222228636047467767485456348110909060018107547063752972043639548634398690454761091452767082711162722677209012162542710334550540588165796521835988102140629383602977036823208288960597725921633137677884742962982096783593948259765471186603408320643244894472914879079914145296701062660157395785579182752358025559) (by decide +kernel) (by decide +kernel)
  exact binary_pow 2480 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem composite_349 : ¬(part 349).Prime := by
  change ¬(11636296277543031166502234695724905322434143793728044074043771148619378317359772013871577103926716886959680723945232234856732008591195913907338442755840701869085420263981776934959315711937851342632155680733009282062512738332181076699587190597179777515483411135720089834413312497583021984295161403314945083912018429568622955599487913779328336121575686212964382916302887794537605871263886603666538536882100715688291130008791428675893696243457533072468402952293082849166591086149619094314738913083795642967954536520681465646361508115636843169771614500989278649957051244227981471702934295937709503259941102852301977812143120475718612166664923324442974034574884955814733312010107334946821901016544264939791276522698317200068363097559232073081629866211107608801612877651038103633410273522336401558254978185663360925131810027171091672530671435521:ℕ).Prime
  apply witness (r:=6035067788373511053810177902612311253432452866651198029437403355647011993322056855092101598063692918493788049778224421880495970444455965324467232740728215918936173979835850416022822818531478063539986234686593362392975276576171792611304031386102677728014468045243098670389475771800543076340542002579076549814028423273028762748588531602664015326245080907389373779598533010120319387137315534092290668096107569272734385762493845609047393694469075643438929781936046395652748922457272954260400885952784055082020655489362406171911969229765454746873305160618807688160950783023342568049469211596154255924191620386887965605254208897070384356806933829310970938989809852640691732005563078714831099400463624444626098114574747762479477006170228164474554427974981281707301437559425536514054340161452818422177316050143813629752789300020796583625312235687) (by decide +kernel) (by decide +kernel)
  exact binary_pow 2784 (by decide +kernel) (by decide +kernel)

end OMA.PrimeBlock.Fermat
#print axioms OMA.PrimeBlock.Fermat.composite_241
#print axioms OMA.PrimeBlock.Fermat.composite_293
#print axioms OMA.PrimeBlock.Fermat.composite_311
#print axioms OMA.PrimeBlock.Fermat.composite_349

/- A single prime source would itself belong to R. Its successor has
forbidden prime factors on the following whole residue classes. -/

set_option exponentiation.threshold 10000
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace OMA.PrimeBlock
open Finset OMA.QIndex

theorem source_member {R : Finset ℕ} {D G n c : ℕ} (pr : ∀r∈R,r.Prime)
    (whole : D*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r)) (pc : c.Prime)
    (c2 : c≠2) (cg : ¬c∣G) (hit : c∣D*(∏r∈R,(r+1))) : c∈R := by
  rw [whole] at hit
  rcases pc.dvd_mul.mp hit with fixed|roots
  · rcases pc.dvd_mul.mp fixed with two|pool
    · exact (c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp (pc.dvd_of_dvd_pow two))).elim
    · exact (cg pool).elim
  · obtain ⟨x,m,d⟩ := pc.prime.exists_mem_finset_dvd roots
    rwa [(Nat.prime_dvd_prime_iff_eq pc (pr x m)).mp d]

private theorem successor_divisor {p k ℓ c : ℕ} (odd : Odd p) (prime : c.Prime) (c257 : c≠257)
    (power : 256^ℓ≡1 [MOD c]) (value : c∣256^k+258) (rem : p%ℓ=k) : c∣part p+1 := by
  have split : p=ℓ*(p/ℓ)+k := by rw [←rem];exact (Nat.div_add_mod p ℓ).symm
  have modP : 256^p≡256^k [MOD c] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (power.pow (p/ℓ)).mul_right (256^k)
  have dvd := Nat.modEq_zero_iff_dvd.mp ((modP.add_right 258).trans (Nat.modEq_zero_iff_dvd.mpr value))
  have seed : 257*(part p+1)=256^p+258 := by rw [mul_add,part_eq odd]
  rw [←seed] at dvd
  exact (prime.dvd_mul.mp dvd).resolve_left (fun v => c257 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 257)).mp v))

def forbiddenIndex (p : ℕ) : Prop :=
  p%11=9 ∨ p%17=9 ∨ p%23=15 ∨ p%33=2 ∨ p%69=11 ∨ p%113=67 ∨ p%5003=241

theorem single_source_sieve {a q p : ℕ} {R : Finset ℕ}
    (hq : q∈({47,53,61} : Finset ℕ)) (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p)
    (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r))
    (excluded : forbiddenIndex p) : ¬(part p).Prime := by
  intro single
  obtain ⟨u,n,odd,au,_,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have pu : u=p := by omega
  subst u
  let G := OMA.QNormalization.pool q
  have pool : G=4366629 ∨ G=547119 ∨ G=548451 := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have lq : 47≤q := by simp only [mem_insert,mem_singleton] at hq;omega
  have lower : 0<G ∧ G≤4366629 := by rcases pool with e|e|e <;> omega
  have dlarge : G<part p := by
    have e := part_eq odd
    have nbig := Nat.pow_le_pow_right (by decide : 0<256) (show 4≤p by omega)
    norm_num at nbig
    omega
  change part p*(∏r∈R,(r+1))=2^n*G*(∏r∈R,r) at whole
  have support := @source_member R (part p) G n (part p) (fun r m => (pr r m).2) whole single
  have dm : part p∈R := support (by omega) (fun h => (Nat.not_le_of_gt dlarge) (Nat.le_of_dvd lower.1 h)) (dvd_mul_right _ _)
  let exceptions : List ℕ := [5,17,19,23,67,137,139,227,277,10007]
  have noc : ∀c∈exceptions,¬c∣G := by rcases pool with e|e|e <;> rw [e] <;> decide
  have down {r c : ℕ} (m : r∈R) (pc : c.Prime) (n2 : c≠2) (good : c∈exceptions) (dv : c∣r+1) : c∈R := by
    apply source_member (fun x h => (pr x h).2) whole pc n2 (noc _ good)
    exact (dv.trans (dvd_prod_of_mem (fun n : ℕ => n+1) m)).mul_left _
  have no5 : 5∉R := fun m => by have := (pr 5 m).1;omega
  have no17 : 17∉R := fun m => by have := (pr 17 m).1;omega
  have no19 : 19∉R := fun m => by have := (pr 19 m).1;omega
  have no23 : 23∉R := fun m => by have := (pr 23 m).1;omega
  have no67 : 67∉R := fun m => no17 (down m (by decide) (by decide) (by decide) (by decide))
  have no137 : 137∉R := fun m => no23 (down m (by decide) (by decide) (by decide) (by decide))
  have no139 : 139∉R := fun m => no5 (down m (by decide) (by decide) (by decide) (by decide))
  have no277 : 277∉R := fun m => no139 (down m (by decide) (by decide) (by decide) (by decide))
  have no227 : 227∉R := fun m => no19 (down m (by decide) (by decide) (by decide) (by decide))
  have no10007 : 10007∉R := fun m => no139 (down m (by decide) (by decide) (by decide) (by decide))
  have reject {k ℓ c : ℕ} (pc : c.Prime) (n2 : c≠2) (n257 : c≠257) (good : c∈exceptions)
      (power : 256^ℓ≡1 [MOD c]) (value : c∣256^k+258) (off : c∉R) (rem : p%ℓ=k) : False :=
    off (down dm pc n2 good (successor_divisor odd pc n257 power value rem))
  rcases excluded with a|a|a|a|a|a|a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no23 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no137 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no277 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no67 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no139 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no227 a
  · exact reject (by decide +kernel) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) no10007 a

end OMA.PrimeBlock
#print axioms OMA.PrimeBlock.single_source_sieve

/- Reduced binary sources are squarefree for prime indices; exact roots and forced splitting. -/
namespace OMA.PrimeBlock
open Finset OMA.QIndex

theorem pool_prime_bound {q c : ℕ} (hq : q∈({47,53,61} : Finset ℕ)) (pc : c.Prime)
    (dv : c∣OMA.QNormalization.pool q) : c≤q := by
  have pool : 0<OMA.QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have member := Nat.mem_primeFactors.mpr ⟨pc,dv,pool.ne'⟩
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · rw [show (OMA.QNormalization.pool 47).primeFactors = {3,31,37,47} by decide +kernel] at member
    simp only [mem_insert,mem_singleton] at member
    omega
  · rw [show (OMA.QNormalization.pool 53).primeFactors = {3,31,37,53} by decide +kernel] at member
    simp only [mem_insert,mem_singleton] at member
    omega
  · rw [show (OMA.QNormalization.pool 61).primeFactors = {3,37,61} by decide +kernel] at member
    simp only [mem_insert,mem_singleton] at member
    omega

theorem outside_valuation {S : Finset ℕ} {D G i : ℕ} (pr : ∀r∈S,r.Prime) (pg : 0<G)
    (bal : D*(∏r∈S,(r+1))=2^i*G*(∏r∈S,r)) (c : ℕ) (n2 : c≠2) (away : ¬c∣G) :
    D.factorization c+(∑r∈S,(r+1).factorization c)=if c∈S then 1 else 0 := by
  have den : (∏r∈S,r) ≠ 0 := (prod_pos fun r m => (pr r m).pos).ne'
  have num : (∏r∈S,(r+1)) ≠ 0 := (prod_pos fun r _ => Nat.succ_pos r).ne'
  have lower : 0<2^i*G*(∏r∈S,r) := by positivity
  rw [←bal] at lower
  have nz := (Nat.pos_of_mul_pos_right lower).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul nz num,Nat.factorization_mul (a:=2^i*G) (by positivity) den,
      Nat.factorization_mul (a:=2^i) (by positivity) pg.ne',Nat.prime_two.factorization_pow,
      Nat.factorization_prod (g:=fun r:ℕ => r+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun r:ℕ => r) (fun r m => (pr r m).ne_zero)] at vector
  have values := congrArg (fun F : ℕ →₀ ℕ => F c) vector
  have simple : (∑r∈S,r.factorization c) = if c∈S then 1 else 0 := by
    calc (∑r∈S,r.factorization c) = ∑r∈S, (if r=c then 1 else 0) := by
          apply sum_congr rfl
          intro r m
          rw [(pr r m).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm n2,if_false,Nat.factorization_eq_zero_of_not_dvd away,zero_add] using values

theorem squarefree_source {a p q : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    Squarefree (part p) ∧ ∀c,c.Prime → c∣part p → c∈R ∧
      (c=257 ∧ p=257 ∨ 32*p∣c-1 ∧ 32*p+1≤c) := by
  obtain ⟨u,n,odd,au,_,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have same : u=p := by omega
  subst u
  have Gpos : 0<OMA.QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have qcap : q≤61 := by simp only [mem_insert,mem_singleton] at hq;omega
  change part p*(∏r∈R,(r+1))=2^n*OMA.QNormalization.pool q*(∏r∈R,r) at whole
  have full : 257*part p=2^a+1 := by rw [simple];exact OMA.QNormalization.part_exact odd
  have shape {c : ℕ} (pc : c.Prime) (cd : c∣part p) : c=257 ∧ p=257 ∨ 32*p∣c-1 ∧ 32*p+1≤c := by
    by_cases base : c=257
    · subst c
      have pd := Nat.modEq_zero_iff_dvd.mp ((part_mod odd).symm.trans (Nat.modEq_zero_iff_dvd.mpr cd))
      exact .inl ⟨rfl,((Nat.prime_dvd_prime_iff_eq pc pp).mp pd).symm⟩
    · have raw : c∣2^a+1 := full ▸ cd.mul_left _
      have ord := OMA.Eleven37Terminal.raw_terminal simple (.inl rfl) pp odd pc base raw
      exact .inr ⟨ord.1,ord.2.2.1⟩
  have lower {c : ℕ} (pc : c.Prime) (cd : c∣part p) : q<c ∧ 2<c := by
    rcases shape pc cd with ⟨rfl,_⟩|⟨_,bound⟩ <;> omega
  constructor
  · have nz : part p≠0 := by
      intro z
      have bad : (2^a+1:ℕ)=0 := full.symm.trans (by rw [z,mul_zero])
      exact Nat.succ_ne_zero _ bad
    apply (Nat.squarefree_iff_factorization_le_one nz).mpr
    intro c
    by_cases pc : c.Prime
    · by_cases cd : c∣part p
      · obtain ⟨large,gt2⟩ := lower pc cd
        have v := outside_valuation (fun r m => (pr r m).2) Gpos whole c (by omega)
          (fun g => (Nat.not_le_of_gt large) (pool_prime_bound hq pc g))
        split at v <;> omega
      · rw [Nat.factorization_eq_zero_of_not_dvd cd];decide
    · rw [Nat.factorization_eq_zero_of_not_prime _ pc];decide
  · intro c pc cd
    obtain ⟨large,gt2⟩ := lower pc cd
    exact ⟨source_member (fun r m => (pr r m).2) whole pc (by omega)
      (fun g => (Nat.not_le_of_gt large) (pool_prime_bound hq pc g)) (cd.mul_right _),shape pc cd⟩

/-- The source primes are exactly the elements of R with no larger vertex supplying them. -/
theorem source_roots {a p q : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    (part p).primeFactors = R.filter (fun c => ∀r∈R,¬c∣r+1) := by
  classical
  obtain ⟨u,n,odd,au,_,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have same : u=p := by omega
  subst u
  have Gpos : 0<OMA.QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have qlo : 47≤q := by simp only [mem_insert,mem_singleton] at hq;omega
  change part p*(∏r∈R,(r+1))=2^n*OMA.QNormalization.pool q*(∏r∈R,r) at whole
  obtain ⟨sq,supported⟩ := squarefree_source hq h8 ha simple pp pr bal
  have eq {c : ℕ} (m : c∈R) : (part p).factorization c+(∑r∈R,(r+1).factorization c)=1 := by
    have cp := pr c m
    simpa only [if_pos m] using outside_valuation (fun r h => (pr r h).2) Gpos whole c
      (by omega) (fun d => (Nat.not_le_of_gt cp.1) (pool_prime_bound hq cp.2 d))
  ext c
  rw [mem_filter]
  constructor
  · intro cn
    obtain ⟨pc,cd,_⟩ := Nat.mem_primeFactors.mp cn
    have m := (supported c pc cd).1
    have own : 0<(part p).factorization c := pc.factorization_pos_of_dvd sq.ne_zero cd
    refine ⟨m,fun r rm rd => ?_⟩
    have re : 0<(r+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) rd
    have others := single_le_sum (f:=fun x:ℕ => (x+1).factorization c) (fun _ _ => Nat.zero_le _) rm
    have total := eq m
    omega
  · rintro ⟨m,none⟩
    have zero : (∑r∈R,(r+1).factorization c)=0 := sum_eq_zero fun r rm =>
      Nat.factorization_eq_zero_of_not_dvd (none r rm)
    have total := eq m
    by_contra off
    have absent : ¬c∣part p := fun dvd => off (Nat.mem_primeFactors.mpr ⟨(pr c m).2,dvd,sq.ne_zero⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd absent,zero] at total
    omega

/-- A composite binary source contains at least two distinct actual primes of R. -/
theorem two_source_primes {a p q : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r))
    (composite : ¬(part p).Prime) : ∃c∈R,∃d∈R,c≠d ∧ c∣part p ∧ d∣part p := by
  obtain ⟨sq,mem⟩ := squarefree_source hq h8 ha simple pp pr bal
  have odd : Odd p := Nat.odd_iff.mpr (by omega)
  have whole := part_eq odd
  have cap := Nat.pow_le_pow_right (by decide : 0<256) (show 2≤p from pp.two_le)
  norm_num at cap
  have large : 2≤part p := by omega
  have np : ¬IsPrimePow (part p) := fun pow => composite (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨sq,pow⟩)
  obtain ⟨c,cm,d,dm,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le large).mp np
  obtain ⟨pc,cd,_⟩ := Nat.mem_primeFactors.mp cm
  obtain ⟨pd,dd,_⟩ := Nat.mem_primeFactors.mp dm
  exact ⟨c,(mem c pc cd).1,d,(mem d pd dd).1,ne,cd,dd⟩

theorem forced_split {a p q : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r))
    (case : forbiddenIndex p ∨ p∈({241,293,311,349} : Finset ℕ)) :
    ∃c∈R,∃d∈R,c≠d ∧ c∣part p ∧ d∣part p := by
  apply two_source_primes hq h8 ha simple pp pr bal
  rcases case with residue|small
  · exact single_source_sieve hq h8 ha simple pr bal residue
  · simp only [mem_insert,mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl
    · exact Fermat.composite_241
    · exact Fermat.composite_293
    · exact Fermat.composite_311
    · exact Fermat.composite_349

end OMA.PrimeBlock
#print axioms OMA.PrimeBlock.squarefree_source
#print axioms OMA.PrimeBlock.source_roots
#print axioms OMA.PrimeBlock.forced_split

/- The mass forces two leaves and a branching vertex for any single prime source. -/
namespace OMA.PrimeBlock
open Finset OMA.QIndex OMA.QSquare OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def leaves (R : Finset ℕ) := R.filter (fun p => ∀q∈R,¬q∣p+1)

private theorem mass_balance {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have clean : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p m
    have nonzero : (p:ℚ)≠0 := by exact_mod_cast (pos p m).ne'
    field_simp
  rw [clean]
  exact_mod_cast eq

private theorem actual_mass {a q : ℕ} {R : Finset ℕ}
    (hq : q∈({47,53,61} : Finset ℕ)) (h8 : a%16=8) (ha : 262≤a) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r)) :
    (209:ℚ)/200 < mass R := by
  obtain ⟨u,n,odd,au,shift,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have scalar := mass_balance (fun r m => (pr r m).2.pos) whole
  have source : (257:ℚ)*(OMA.QNormalization.part u:ℚ)=(2:ℚ)^a+1 := by
    rw [au];exact_mod_cast (OMA.QNormalization.part_exact odd)
  push_cast at scalar
  have idx : n+OMA.QNormalization.shift q=a := by omega
  have eq : (2:ℚ)^(OMA.QNormalization.shift q)*((2:ℚ)^a+1)*mass R=
      (257:ℚ)*(OMA.QNormalization.pool q:ℚ)*(2:ℚ)^a := calc
    _ = 257*(2:ℚ)^(OMA.QNormalization.shift q)*((OMA.QNormalization.part u:ℚ)*mass R) := by rw [←source];ring
    _ = _ := by rw [scalar,←idx,pow_add];ring
  have low : (2:ℚ)^20≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at low
  by_contra! bad
  have cap := mul_le_mul_of_nonneg_left bad (by positivity : 0≤(2:ℚ)^a+1)
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl <;> norm_num [OMA.QNormalization.shift,OMA.QNormalization.pool] at eq <;> linarith

private theorem injective_edges {S : Finset ℕ} {D G i : ℕ}
    (pr : ∀r∈S,r.Prime ∧ r≠2 ∧ ¬r∣G) (pg : 0<G)
    (bal : D*(∏r∈S,(r+1))=2^i*G*(∏r∈S,r))
    {c p q : ℕ} (mc : c∈S) (mp : p∈S) (mq : q∈S) (ep : c∣p+1) (eq : c∣q+1) : p=q := by
  by_contra ne
  have v := outside_valuation (fun r m => (pr r m).1) pg bal c (pr _ mc).2.1 (pr _ mc).2.2
  have ub : (∑r∈S,(r+1).factorization c)≤1 := by split at v <;> omega
  have other : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
  have extra := single_le_sum (f:=fun r:ℕ => (r+1).factorization c) (fun _ _ => Nat.zero_le _) other
  have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
  have pv : 0<(p+1).factorization c := (pr c mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
  have qv : 0<(q+1).factorization c := (pr c mc).1.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
  omega

theorem two_leaves {S : Finset ℕ} {D G i : ℕ} (pr : ∀r∈S,r.Prime ∧ 47≤r ∧ ¬r∣G)
    (pg : 0<G) (bal : D*(∏r∈S,(r+1))=2^i*G*(∏r∈S,r)) (size : (24:ℚ)/23 < mass S) :
    2≤(leaves S).card := by
  classical
  let g (p : ℕ) : ℕ := if h : ∃c∈S,c∣p+1 then h.choose else 1
  have spec {p : ℕ} (mk : ∃c∈S,c∣p+1) : g p∈S ∧ g p∣p+1 := by
    simpa only [g,dif_pos mk] using mk.choose_spec
  have none {p : ℕ} (next : g p∈S) : ∃c∈S,c∣p+1 := by
    by_contra no
    have one : g p=1 := by simp only [g,dif_neg no]
    exact Nat.not_prime_one (pr 1 (one ▸ next)).1
  have gap {p : ℕ} (m : p∈S) (next : g p∈S) : 2*g p≤p+1 := by
    have c := pr (g p) next
    have big := pr p m
    exact two_mul_le c.1 (by omega) big.1 (by omega) (spec (none next)).2
  have le : mass S≤∏r∈S.filter (fun q => g q∉S),B r := by
    apply path_bound g B S.card S rfl (fun r m => (pr r m).1.pos)
    · intro r m next
      have h := gap m next
      have large := (pr _ next).1.two_le
      omega
    · intro p mp q mq im id
      exact injective_edges (fun r m => ⟨(pr r m).1,by have := (pr r m).2.1;omega,(pr r m).2.2⟩)
        pg bal im mp mq (spec (none im)).2 (id ▸ (spec (none (id ▸ im))).2)
    · intro r m;exact one_add_le_B (pr _ m).1.two_le
    · intro r m next;exact B_step (pr _ next).1.two_le (gap m next)
  have same : S.filter (fun q => g q∉S)=leaves S := by
    ext r
    simp only [leaves,mem_filter]
    refine and_congr_right fun _ => ⟨fun ng c m dv => ng (spec ⟨c,m,dv⟩).1,?_⟩
    intro n im
    obtain ⟨c,m,dv⟩ := none im
    exact n c m dv
  rw [same] at le
  by_contra! small
  have prodle : (∏r∈leaves S,B r)≤∏_r∈leaves S,(24:ℚ)/23 := by
    apply prod_le_prod
    · intro r m
      have mq := (pr _ (mem_filter.mp m).1).1.two_le
      have lo : (2:ℚ)≤r := by exact_mod_cast mq
      unfold B
      exact div_nonneg (by positivity) (by linarith)
    · intro r m
      calc B r ≤ B 47 := B_anti (a:=47) (by decide) (pr _ (mem_filter.mp m).1).2.1
           _ = _ := by norm_num [B]
  rw [prod_const] at prodle
  have cap := pow_le_pow_right₀ (by norm_num : 1≤(24:ℚ)/23) (show (leaves S).card≤1 by omega)
  rw [pow_one] at cap
  exact (not_lt_of_ge (le.trans (prodle.trans cap))) size

theorem fork_of_single_source {S : Finset ℕ} {D G i : ℕ} (pr : ∀r∈S,r.Prime)
    (single : D.Prime) (dm : D∈S) (bal : D*(∏r∈S,(r+1))=2^i*G*(∏r∈S,r))
    (leaves2 : 2≤(leaves S).card) :
    ∃z∈S,∃x∈S,∃y∈S,x≠y ∧ x∣z+1 ∧ y∣z+1 := by
  classical
  have child (c : ℕ) (m : c∈S.erase D) : ∃z∈S,c∣z+1 := by
    obtain ⟨ne,cm⟩ := mem_erase.mp m
    have rhs : c∣2^i*G*(∏r∈S,r) := (dvd_prod_of_mem (fun r:ℕ => r) cm).mul_left _
    rw [←bal] at rhs
    rcases (pr c cm).dvd_mul.mp rhs with cd|hit
    · exact (ne ((Nat.prime_dvd_prime_iff_eq (pr c cm) single).mp cd)).elim
    · exact (pr c cm).prime.exists_mem_finset_dvd hit
  let parent (c : ℕ) := if h : c∈S.erase D then (child c h).choose else 0
  have props {c : ℕ} (m : c∈S.erase D) : parent c∈S ∧ c∣parent c+1 := by
    simpa only [parent,dif_pos m] using (child c m).choose_spec
  by_contra! nf
  have card : (S.erase D).card≤(S\leaves S).card := by
    apply card_le_card_of_injOn parent
    · intro c m
      refine mem_sdiff.mpr ⟨(props m).1,?_⟩
      intro last
      exact (mem_filter.mp last).2 c (mem_erase.mp m).2 (props m).2
    · intro x mx y my e
      by_contra ne
      exact nf (parent x) (props mx).1 x (mem_erase.mp mx).2 y (mem_erase.mp my).2 ne (props mx).2 (e ▸ (props my).2)
  have sub : leaves S⊆S := filter_subset _ _
  rw [card_erase_of_mem dm,card_sdiff_of_subset sub] at card
  have contained := card_le_card sub
  omega

theorem raw_fork {a p q : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀r∈R,q<r ∧ r.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏r∈R,(r+1))=2^(a+1)*(3^5*257*37*31*q)*(∏r∈R,r))
    (single : (part p).Prime) :
    ∃z∈R,∃x∈R,∃y∈R,x≠y ∧ x∣z+1 ∧ y∣z+1 := by
  obtain ⟨u,n,odd,au,_,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have pu : u=p := by omega
  subst u
  have qlo : 47≤q := by simp only [mem_insert,mem_singleton] at hq;omega
  have pg : 0<OMA.QNormalization.pool q := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide
  have high := actual_mass hq h8 ha pr bal
  have two := two_leaves (S:=R) (fun r m => ⟨(pr r m).2,by have := (pr r m).1;omega,
    fun dv => (Nat.not_le_of_gt (pr r m).1) (pool_prime_bound hq (pr r m).2 dv)⟩) pg whole
    (show (24:ℚ)/23 < mass R by linarith)
  have dm := ((squarefree_source hq h8 ha simple pp pr bal).2 (part p) single dvd_rfl).1
  exact fork_of_single_source (fun r m => (pr r m).2) single dm whole two

end OMA.PrimeBlock
#print axioms OMA.PrimeBlock.two_leaves
#print axioms OMA.PrimeBlock.raw_fork

/- Every prime source has a lower ordinary supplier. -/
namespace OMA.PrimeBlock
open Finset OMA.QIndex

private def pair_products (L K : List ℕ) : List ℕ :=
  L.flatMap fun x => K.map fun y => x*y

private theorem pair_cover {b c : ℕ} {L K : List ℕ}
    (lb : ∀x,x∣b → x∈L) (rc : ∀y,y∣c → y∈K) :
    ∀h,h∣b*c → h∈pair_products L K := by
  intro h dv
  obtain ⟨x,y,xb,yc,e⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  exact List.mem_flatMap.mpr ⟨x,lb x xb,List.mem_map.mpr ⟨y,rc y yc,e.symm⟩⟩

private theorem small_cover {g : ℕ} {L : List ℕ} (pos : 0<g)
    (check : ∀x∈List.range (g+1), x∣g → x∈L) : ∀h,h∣g → h∈L := by
  intro h dv
  exact check h (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd pos dv))) dv

private theorem terminal_options {h q : ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (dvd : h∣OMA.QNormalization.pool q) (res : h%16=1) (high : q<2*h-1) (rp : (2*h-1).Prime) :
    h∈({5217,4929,2257} : Finset ℕ) := by
  let A : List ℕ := [1,3,9,27,81]
  let B : List ℕ := [1,3,9]
  let C : List ℕ := [1,3,9,27,81,243]
  let primes : List ℕ := [3,7,47,127]
  let last (q h : ℕ) : Prop := h%16=1 ∧ q<2*h-1 ∧ ∀x∈primes,¬x∣2*h-1
  have ca := small_cover (L:=A) (show 0<81 by decide) (by decide +kernel)
  have cb := small_cover (L:=B) (show 0<9 by decide) (by decide +kernel)
  have cc := small_cover (L:=C) (show 0<243 by decide) (by decide +kernel)
  have c31 := small_cover (L:=[1,31]) (show 0<31 by decide) (by decide +kernel)
  have c37 := small_cover (L:=[1,37]) (show 0<37 by decide) (by decide +kernel)
  have c47 := small_cover (L:=[1,47]) (show 0<47 by decide) (by decide +kernel)
  have c53 := small_cover (L:=[1,53]) (show 0<53 by decide) (by decide +kernel)
  have c61 := small_cover (L:=[1,61]) (show 0<61 by decide) (by decide +kernel)
  have screen : last q h := by
    refine ⟨res,high,?_⟩
    intro x m hit
    have p : x.Prime := (show ∀c∈primes,c.Prime by decide +kernel) x m
    have eq := (Nat.prime_dvd_prime_iff_eq p rp).mp hit
    simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> omega
  have evaluate {L : List ℕ} {q : ℕ} (table : ∀x∈L,last q x → x∈({5217,4929,2257}:Finset ℕ)) :=
    fun (h : ℕ) (m : h∈L) (pass : last q h) => table h m pass
  simp only [mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact evaluate (q:=47) (by decide +kernel) h (pair_cover (pair_cover (pair_cover ca c31) c37) c47 h dvd) screen
  · exact evaluate (q:=53) (by decide +kernel) h (pair_cover (pair_cover (pair_cover cb c31) c37) c53 h dvd) screen
  · exact evaluate (q:=61) (by decide +kernel) h (pair_cover (pair_cover cc c37) c61 h dvd) screen

theorem live_source {a p q r : ℕ} {R : Finset ℕ} (hq : q∈({47,53,61} : Finset ℕ))
    (h8 : a%16=8) (ha : 262≤a) (simple : a=8*p) (pp : p.Prime) (pr : ∀x∈R,q<x ∧ x.Prime)
    (bal : (2^a+1)*2^27*(q+1)*(∏x∈R,(x+1))=2^(a+1)*(3^5*257*37*31*q)*(∏x∈R,x))
    (rp : r.Prime) (root : r∣part p) : ∃x∈R,x∣r+1 := by
  classical
  obtain ⟨u,n,odd,au,_,whole⟩ := OMA.QNormalization.raw_h4 hq h8 ha bal
  have same : u=p := by omega
  subst u
  change part p*(∏r∈R,(r+1))=2^n*OMA.QNormalization.pool q*(∏r∈R,r) at whole
  have qlo : 47≤q := by simp only [mem_insert,mem_singleton] at hq;omega
  obtain ⟨rm,form⟩ := (squarefree_source hq h8 ha simple pp pr bal).2 r rp root
  have high := (pr _ rm).1
  rcases form with ⟨base,_⟩|⟨⟨k,ek⟩,_⟩
  · subst r
    have good : ¬43∣OMA.QNormalization.pool q := by
      simp only [mem_insert,mem_singleton] at hq
      rcases hq with rfl|rfl|rfl <;> decide
    have dvd : 43∣∏r∈R,(r+1) := (show 43∣257+1 by decide).trans (dvd_prod_of_mem (fun x:ℕ => x+1) rm)
    have mem := source_member (fun x m => (pr x m).2) whole (show Nat.Prime 43 by decide) (by decide) good (dvd.mul_left _)
    have := (pr 43 mem).1
    omega
  · by_contra! terminal
    rw [Nat.mul_assoc] at ek
    let h := 16*(p*k)+1
    have et : r+1=2*h := by dsimp [h];omega
    have er : 2*h-1=r := by omega
    have hd : h∣r+1 := ⟨2,by omega⟩
    have cd : h.Coprime (∏x∈R,x) := Nat.coprime_prod_right_iff.mpr fun x m =>
      ((pr x m).2.coprime_iff_not_dvd.mpr (fun d => terminal x m (d.trans hd))).symm
    have oddh : Odd h := ⟨8*(p*k),by dsimp [h];omega⟩
    have toNum := (hd.trans (dvd_prod_of_mem (fun x:ℕ => x+1) rm)).mul_left (part p)
    rw [whole] at toNum
    have dh := (oddh.coprime_two_right.pow_right n).dvd_of_dvd_mul_left (cd.dvd_of_dvd_mul_right toNum)
    have opts := terminal_options hq dh (by dsimp [h];omega) (er.symm ▸ high) (er.symm ▸ rp)
    have pdiv {v : ℕ} (eq : p*k=v) : p∣v := ⟨k,eq.symm⟩
    have big : 33≤p := by omega
    simp only [mem_insert,mem_singleton] at opts
    rcases opts with h1|h1|h1
    · have px := Nat.mem_primeFactors.mpr ⟨pp,pdiv (v:=326) (by dsimp [h] at h1;omega),by decide⟩
      rw [show Nat.primeFactors 326={2,163} by decide +kernel] at px
      simp only [mem_insert,mem_singleton] at px
      have pe : p=163 := by omega
      have re : r=10433 := by omega
      rw [pe,re] at root
      exact (by decide +kernel : ¬10433∣part 163) root
    · have px := Nat.mem_primeFactors.mpr ⟨pp,pdiv (v:=308) (by dsimp [h] at h1;omega),by decide⟩
      rw [show Nat.primeFactors 308={2,7,11} by decide +kernel] at px
      simp only [mem_insert,mem_singleton] at px
      omega
    · have px := Nat.mem_primeFactors.mpr ⟨pp,pdiv (v:=141) (by dsimp [h] at h1;omega),by decide⟩
      rw [show Nat.primeFactors 141={3,47} by decide +kernel] at px
      simp only [mem_insert,mem_singleton] at px
      have pe : p=47 := by omega
      have re : r=4513 := by omega
      rw [pe,re] at root
      exact (by decide +kernel : ¬4513∣part 47) root

end OMA.PrimeBlock
#print axioms OMA.PrimeBlock.live_source
