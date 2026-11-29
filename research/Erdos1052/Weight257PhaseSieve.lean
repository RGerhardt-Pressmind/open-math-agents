import Weight257FiveClasses

/-! A strictly increasing dyadic prime ray cannot eventually use just the exponents
3 and 7. The certificate uses 7, 11, 13, 17 and 19. At each stage its explicit
integer ranks decrease along both congruence transitions. If the final rank
were even, the digits would eventually be determined by a finite state,
contradicting prime-ray aperiodicity. No odd ranks survive the fifth stage.
Only ordinary kernel calculations validate these ranks.

Applied to the registered 991 branch of #62857.H4 this narrows the Euler-product
obstruction to a high Mersenne vertex, a 1-mod-5 edge of 2-adic valuation
1 mod 4 and at least 5, or a 3-mod-5 edge of valuation 3 mod 4 and at least 11.
In each latter case both adjacent primes have the indicated residue. Bounding
the count of these vertices is equivalent to bounded exponents at each fixed
companion. The first-phase jumps after primes congruent to 1 modulo 31 or 217
also have explicit numerical lower bounds. -/

/- A word on a bounded state space with deterministic transitions on each
nonbranching rank cannot be aperiodic and remain at one of those ranks. -/
namespace OMA.Weight257Frontier
open Function

def AperiodicDigits (t : ℕ→ℕ) : Prop :=
  ∀m k:ℕ,0<k → ¬∀i:ℕ,t (m+k+i)=t (m+i)

theorem prime_ray_aperiodic {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) : AperiodicDigits t:=by
  intro m k kp period
  have many (b i : ℕ) : t (m+b*k+i)=t (m+i):=by
    induction b with
    | zero=>simp
    | succ b ih=>
      rw [show m+(b+1)*k+i=m+k+(b*k+i) by ring,period]
      simpa only [Nat.add_assoc] using ih
  obtain ⟨b,_,i,_,no⟩:=ray_varies big prime asc edge m k kp
  exact no (by rw [many])

private theorem late_collision {s : ℕ→ℕ} {m : ℕ} (bound : ∀i,s i < m) (N : ℕ) :
    ∃i k:ℕ,N ≤ i ∧ 0<k ∧ s (i+k)=s i:=by
  let key (i : ℕ) : Fin m:=⟨s (N+i),bound _⟩
  obtain ⟨u,v,eq,ne⟩ : ∃u v,key u=key v ∧ u≠v:=by
    simpa only [Injective,not_forall,exists_prop] using not_injective_infinite_finite key
  have same : s (N+u)=s (N+v):=congrArg Fin.val eq
  rcases lt_or_gt_of_ne ne with yes|yes
  · refine ⟨N+u,v-u,by omega,by omega,?_⟩
    simpa only [show N+u+(v-u)=N+v by omega] using same.symm
  · refine ⟨N+v,u-v,by omega,by omega,?_⟩
    rwa [show N+v+(u-v)=N+u by omega]

theorem eventually_odd_rank {s t rank : ℕ→ℕ} {M N : ℕ} (bounded : ∀i,s i<M)
    (ap : AperiodicDigits t)
    (desc : ∀i≥N,rank (s (i+1))≤rank (s i))
    (det : ∀i≥N,∀j≥N,s i=s j → rank (s i)%2=0 →
      rank (s (i+1))=rank (s i) → rank (s (j+1))=rank (s j) →
      t i=t j ∧ s (i+1)=s (j+1)) :
    ∃K≥N,∀i≥K,rank (s i)%2=1:=by
  classical
  have ex : ∃r,∃i≥N,rank (s i)=r:=⟨_,N,le_rfl,rfl⟩
  let r:=Nat.find ex
  obtain ⟨K,kn,atK⟩:=Nat.find_spec ex
  have min (i : ℕ) (hi : N ≤ i) : r≤rank (s i):=Nat.find_min' ex ⟨i,hi,rfl⟩
  have fixed (i : ℕ) (hi : K ≤ i) : rank (s i)=r:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hi
    induction d with
    | zero=>exact atK
    | succ d ih=>
      have next:=desc (K+d) (by omega)
      have floor:=min (K+d+1) (by omega)
      change rank (s (K+d+1))=r
      omega
  have odd : r%2=1:=by
    by_contra! no
    have even : r%2=0:=by omega
    obtain ⟨i,k,ik,kp,same⟩:=late_collision bounded K
    have forward {j l : ℕ} (hj : K≤j) (hl : K ≤ l) (h : s j=s l) :
        t j=t l ∧ s (j+1)=s (l+1):=
      det j (kn.trans hj) l (kn.trans hl) h (by rw [fixed j hj,even])
        ((fixed _ (by omega)).trans (fixed _ hj).symm)
        ((fixed _ (by omega)).trans (fixed _ hl).symm)
    have each (d : ℕ) : s (i+k+d)=s (i+d):=by
      induction d with
      | zero=>exact same
      | succ d ih=>exact (forward (by omega) (by omega) ih).2
    exact ap i k kp (fun d=>(forward (by omega) (by omega) (each d)).1)
  exact ⟨K,kn,fun i hi=>by rw [fixed i hi,odd]⟩

end OMA.Weight257Frontier

/- Checkable rank certificates for the two allowed exponents 3 and 7. -/
namespace OMA.Weight257Frontier
set_option maxHeartbeats 1800000

def advanceResidue (m e x : ℕ) := (2^e*x+(m-1))%m

def digitRow (m : ℕ) (rank : ℕ→ℕ) (next : List ℕ) (x : ℕ) : Bool :=
  let a:=rank (advanceResidue m 3 x)
  let b:=rank (advanceResidue m 7 x)
  let c:=rank x
  decide (a≤c ∧ b≤c ∧ (c%2=0 → ¬(a=c ∧ b=c)) ∧ (c%2=1 → x∈next))

theorem rank_prune {s t rank : ℕ→ℕ} {m N : ℕ} {dom next : List ℕ}
    (rows : dom.all (digitRow m rank next)=true)
    (bound : ∀i,s i < m) (aper : AperiodicDigits t)
    (domain : ∀i≥N,s i∈dom) (pair : ∀i≥N,t i=3 ∨ t i=7)
    (edges : ∀i,s (i+1)=advanceResidue m (t i) (s i)) :
    ∃K≥N,∀i≥K,s i∈next:=by
  have checked (x : ℕ) (hx : x∈dom) :
      rank (advanceResidue m 3 x)≤rank x ∧ rank (advanceResidue m 7 x)≤rank x ∧
      (rank x%2=0 → ¬(rank (advanceResidue m 3 x)=rank x ∧ rank (advanceResidue m 7 x)=rank x)) ∧
      (rank x%2=1 → x∈next):=of_decide_eq_true ((List.all_eq_true.mp rows) x hx)
  have desc (i : ℕ) (h : N ≤ i) : rank (s (i+1))≤rank (s i):=by
    obtain a|b:=pair i h
    · rw [edges,a]
      exact (checked _ (domain _ h)).1
    · rw [edges,b]
      exact (checked _ (domain _ h)).2.1
  have det (i : ℕ) (hi : N ≤ i) (j : ℕ) (hj : N≤j) (same : s i=s j)
      (even : rank (s i)%2=0) (ri : rank (s (i+1))=rank (s i))
      (rj : rank (s (j+1))=rank (s j)) : t i=t j ∧ s (i+1)=s (j+1):=by
    rw [edges i] at ri
    rw [edges j,←same] at rj
    have unc:=(checked _ (domain i hi)).2.2.1 even
    have equal : t i=t j:=by
      obtain a|a:=pair i hi <;> obtain b|b:=pair j hj <;> rw [a] at ri <;> rw [b] at rj <;> omega
    exact ⟨equal,by rw [edges i,edges j,equal,same]⟩
  obtain ⟨K,kn,odd⟩:=eventually_odd_rank bound aper desc det
  exact ⟨K,kn,fun i hi=>(checked _ (domain i (kn.trans hi))).2.2.2 (odd i hi)⟩

def liftDomain (m l : ℕ) (old : List ℕ) : List ℕ :=
  old.flatMap (fun r=>((List.range l).map (fun k=>m*k+r)).filter (fun x=>
    x%l≠0 ∧ (x+1)%l≠0))

theorem mod_step {p q t m : ℕ} (mp : 0 < m) (eq : q+1=2^t*p) :
    q%m=advanceResidue m t (p%m):=by
  have same : q+m=2^t*p+(m-1):=by omega
  have rem : p ≡ p%m [MOD m]:=by change p%m=p%m%m;exact (Nat.mod_mod _ _).symm
  calc q%m=(q+m)%m:=by simp
       _=(2^t*p+(m-1))%m:=by rw [same]
       _=advanceResidue m t (p%m):=
         ((Nat.ModEq.refl (2^t)).mul rem).add_right _

theorem lifted_member {m l p : ℕ} {old : List ℕ} (mp : 0 < m) (lp : 0<l)
    (prev : p%m∈old) (p0 : p%l≠0) (s0 : (p+1)%l≠0) : p%(m*l)∈liftDomain m l old:=by
  let x:=p%(m*l)
  have bound : x < m*l:=Nat.mod_lt _ (Nat.mul_pos mp lp)
  have em : x%m=p%m:=Nat.mod_mod_of_dvd p (dvd_mul_right m l)
  have el : x%l=p%l:=Nat.mod_mod_of_dvd p (dvd_mul_left l m)
  have sl : (x+1)%l=(p+1)%l:=by rw [Nat.add_mod x 1 l,Nat.add_mod p 1 l,el]
  apply List.mem_flatMap.mpr
  refine ⟨p%m,prev,List.mem_filter.mpr ⟨?_,by simp only [decide_eq_true_eq];exact ⟨el ▸ p0,sl ▸ s0⟩⟩⟩
  refine List.mem_map.mpr ⟨x/m,List.mem_range.mpr ?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul mp).mpr (by simpa only [mul_comm] using bound)
  · change m*(x/m)+p%m=x
    rw [←em,add_comm,Nat.mod_add_div]

theorem sieve_step {v t : ℕ→ℕ} {old next : List ℕ} {m l : ℕ} (rank : ℕ→ℕ)
    (mp : 0 < m) (lp : 0<l) (rows : (liftDomain m l old).all (digitRow (m*l) rank next)=true)
    (aper : AperiodicDigits t) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (previous : ∃N,∀i≥N,v i%m∈old) (digits : ∃N,∀i≥N,t i=3 ∨ t i=7)
    (avoid : ∀i≥1,v i%l≠0 ∧ (v i+1)%l≠0) : ∃N,∀i≥N,v i%(m*l)∈next:=by
  obtain ⟨M,prior⟩:=previous
  obtain ⟨E,pair⟩:=digits
  let N:=max 1 (max M E)
  have gM : M≤N:=(le_max_left M E).trans (le_max_right _ _)
  have gE : E≤N:=(le_max_right M E).trans (le_max_right _ _)
  have gs : 1≤N:=le_max_left _ _
  obtain ⟨K,_,kept⟩:=rank_prune rows (fun i=>Nat.mod_lt (v i) (Nat.mul_pos mp lp)) aper
    (fun i (hi:N ≤ i)=>lifted_member mp lp (prior i (gM.trans hi)) (avoid i (gs.trans hi)).1 (avoid i (gs.trans hi)).2)
    (fun i hi=>pair _ (gE.trans hi)) (fun i=>mod_step (Nat.mul_pos mp lp) (edge i))
  exact ⟨K,kept⟩

end OMA.Weight257Frontier

/- Assemble checked rows from separate congruence classes. -/
namespace OMA.Weight257Frontier

theorem rank_blocks_cons {m l r : ℕ} {old : List ℕ} {f : ℕ→Bool}
    (h : (liftDomain m l [r]).all f=true) (t : (liftDomain m l old).all f=true) :
    (liftDomain m l (r::old)).all f=true:=by
  simp only [liftDomain,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.all_append,
    Bool.and_eq_true] at *
  exact ⟨h,t⟩

end OMA.Weight257Frontier

/- Rank certificate for admissible digits 3 and 7, lifting modulus 1 by 7. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def keep1 : List ℕ:=[2,3,4,5]
private def key1 (x : ℕ) : ℕ:=(if x=0 then 0 else 1)
private def tags1 : Array ℕ:=#[0,2,5,5,5,5,0]
def rank1 (x : ℕ) : ℕ:=tags1.getD (key1 (x%1)*7+x/1) 0

theorem valid1 : (liftDomain 1 7 [0]).all (digitRow 7 rank1 keep1)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Rank certificate for admissible digits 3 and 7, lifting modulus 7 by 11. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def keep2 : List ℕ:=[3,5,9,16,17,23,25,26,31,39,45,51,58,59,60,61,73,75]
private def key2 (x : ℕ) : ℕ:=(if x<4 then (if x<3 then (if x=2 then 0 else 4) else (if x=3 then 1 else 4)) else (if x<5 then (if x=4 then 2 else 4) else (if x=5 then 3 else 4)))
private def tags2 : Array ℕ:=#[28,25,25,25,2,14,0,25,25,0,6,25,0,25,28,25,12,25,4,25,0,25,26,0,8,25,0,25,30,16,25,32,18,25,10,20,25,0,22,34,0,25,28,25]
def rank2 (x : ℕ) : ℕ:=tags2.getD (key2 (x%7)*11+x/7) 0

theorem valid2 : (liftDomain 7 11 keep1).all (digitRow 77 rank2 keep2)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Rank certificate for admissible digits 3 and 7, lifting modulus 77 by 13. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def keep3 : List ℕ:=[5,9,16,45,61,73,75,80,86,93,100,102,122,128,136,138,150,152,157,159,170,179,180,185,193,205,213,214,215,236,248,254,256,270,276,289,292,304,306,333,334,353,359,367,388,401,424,430,436,443,444,445,460,465,478,479,487,488,523,542,548,555,556,570,578,590,599,600,614,619,625,632,639,642,647,661,674,698,709,710,716,718,738,744,752,775,787,795,809,815,821,828,829,852,872,873,878,886,892,898,906,907,908,920,929,933,955,969,982,983,985,997]
private def key3 (x : ℕ) : ℕ:=(if x<39 then (if x<17 then (if x<9 then (if x<5 then (if x=3 then 0 else 18) else (if x=5 then 1 else 18)) else (if x<16 then (if x=9 then 2 else 18) else (if x=16 then 3 else 18))) else (if x<25 then (if x<23 then (if x=17 then 4 else 18) else (if x=23 then 5 else 18)) else (if x<26 then (if x=25 then 6 else 18) else (if x<31 then (if x=26 then 7 else 18) else (if x=31 then 8 else 18))))) else (if x<59 then (if x<51 then (if x<45 then (if x=39 then 9 else 18) else (if x=45 then 10 else 18)) else (if x<58 then (if x=51 then 11 else 18) else (if x=58 then 12 else 18))) else (if x<61 then (if x<60 then (if x=59 then 13 else 18) else (if x=60 then 14 else 18)) else (if x<73 then (if x=61 then 15 else 18) else (if x<75 then (if x=73 then 16 else 18) else (if x=75 then 17 else 18))))))
private def tags3 : Array ℕ:=#[68,63,63,0,0,63,63,63,63,74,34,86,116,63,108,63,63,120,0,0,48,124,63,63,63,63,63,63,130,6,96,144,26,63,63,0,0,14,63,63,63,63,0,0,63,63,63,63,63,38,146,138,104,20,80,63,0,0,63,63,30,63,63,44,2,4,63,32,63,54,88,106,46,63,63,0,0,22,0,63,63,63,63,148,63,132,150,63,63,63,0,0,0,63,152,63,92,63,10,63,140,126,63,154,16,156,63,100,158,0,0,63,63,40,76,63,63,0,0,63,63,36,63,118,63,98,160,63,63,122,63,63,136,63,63,63,0,0,63,63,63,63,63,0,63,63,52,63,63,8,63,112,63,63,63,0,28,102,162,63,78,63,0,0,63,18,63,42,63,50,63,63,110,63,63,164,0,0,63,63,63,63,64,166,63,90,168,63,82,63,0,0,56,63,70,63,63,63,63,60,134,63,63,170,0,0,63,63,63,63,24,63,142,12,94,172,0,0,128,63,63,63,63,58,63,66,63,114,63,84,174,0,0,72]
def rank3 (x : ℕ) : ℕ:=tags3.getD (key3 (x%77)*13+x/77) 0

theorem valid3 : (liftDomain 77 13 keep2).all (digitRow 1001 rank3 keep3)=true:=by
  decide +kernel

end OMA.Weight257Frontier.ThreeSeven

/- Sparse rank certificate, checked independently for each residue of the preceding modulus. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def keep4 : List ℕ:=[180,248,353,642,674,738,821,829,982,983,1017,1160,1186,1556,1601,1739,1822,1829,1893,1909,1956,1983,2154,2250,2291,2355,2558,2580,2811,2817,2823,2831,2910,2985,3048,3064,3131,3218,3251,3307,3356,3362,3370,3439,3446,3463,3622,3628,3701,3713,3778,3818,3855,3958,3986,4156,4440,4483,4910,4924,5050,5127,5162,5190,5393,5441,5465,5470,5560,5619,5630,5647,5703,5903,5925,5934,6022,6081,6128,6158,6163,6176,6262,6365,6484,6576,6631,6704,6758,6801,6835,6912,6939,7016,7107,7177,7192,7366,7374,7472,7485,7494,7626,7705,7745,7794,7816,7913,7936,8101,8136,8473,8682,8724,8726,8795,8803,8860,8900,8915,8990,9014,9109,9279,9368,9376,9487,9609,9623,9651,9725,9830,9917,10103,10162,10434,10566,10580,10588,10609,10720,10728,10839,10908,10917,10979,11056,11267,11281,11300,11476,11589,11721,11826,11940,11980,11994,12114,12150,12227,12266,12436,12472,12590,12602,12686,12730,12807,12890,13135,13163,13227,13437,13457,13613,13652,13660,13822,13834,13911,13982,14089,14107,14173,14402,14628,14646,14766,14887,14912,14920,14921,14934,15143,15271,15304,15382,15403,15585,15634,15647,15662,15767,15824,15867,15907,15998,16061,16144,16230,16231,16459,16571,16635,16648,16714,16754,16803,16868,16908,16971]
private def row4x0 : Array ℕ:=#[1162,974,1068,0,506,676,1174,520,182,649,260,0,788,1198,1222,1246,1276]
private def row4x1 : Array ℕ:=#[22,1282,1288,248,1294,0,1300,649,1314,1322,1326,1332,1334,0,138,312,698]
private def row4x2 : Array ℕ:=#[0,649,1316,16,1308,692,649,212,0,132,1462,1094,1124,1464,242,608,638]
private def row4x3 : Array ℕ:=#[892,606,746,943,1306,649,0,1460,1122,240,636,649,14,690,0,130,649]
private def row4x4 : Array ℕ:=#[490,946,1468,943,516,0,922,934,928,1408,1502,496,1420,170,0,1414,940]
private def row4x5 : Array ℕ:=#[1594,1614,1620,0,526,1626,1552,1650,1654,1672,1674,0,568,708,1680,1014,1762]
private def row4x6 : Array ℕ:=#[1788,1880,1924,1946,0,576,943,1966,1042,1972,2008,2012,0,2020,649,1700,1566]
private def row4x7 : Array ℕ:=#[2022,2024,2026,2028,1712,290,0,2030,2032,2034,2036,2038,2040,812,826,0,2042]
private def row4x8 : Array ℕ:=#[1734,0,668,2064,434,2086,2090,2142,2144,0,1524,328,2160,364,848,400,884]
private def row4x9 : Array ℕ:=#[1822,66,950,252,0,1790,2162,2164,649,2166,943,2168,1424,0,649,2170,172]
private def row4x10 : Array ℕ:=#[1344,1850,810,2000,286,1034,468,943,0,649,1938,1916,1872,662,40,720,0]
private def row4x11 : Array ℕ:=#[0,2172,2174,1176,196,1200,2176,1224,84,0,2178,1140,649,2180,2182,2184,618]
private def row4x12 : Array ℕ:=#[2194,2228,0,1150,1186,649,649,962,1210,2230,0,118,1234,649,94,2240,1264]
private def row4x13 : Array ℕ:=#[1496,56,486,943,1394,0,168,1354,649,1864,1404,920,772,0,62,649,943]
private def row4x14 : Array ℕ:=#[0,1628,1736,2242,886,2244,402,2246,850,0,366,436,2248,2250,330,670,1526]
private def row4x15 : Array ℕ:=#[2186,0,2232,86,620,1226,2252,2254,2256,1202,0,198,649,1178,1142,2258,2220]
private def row4x16 : Array ℕ:=#[310,20,1286,1292,1298,1312,1324,0,136,696,1280,246,2262,649,1320,1330,0]
private def row4x17 : Array ℕ:=#[0,144,943,2266,649,2270,649,1088,0,2272,649,1054,2208,2276,2290,2304,2326]
private def row4x18 : Array ℕ:=#[2280,2198,0,2328,578,649,943,1702,2294,1568,1044,0,2330,2340,2108,2342,2316]
private def row4x19 : Array ℕ:=#[1048,943,316,0,1596,1706,2346,2320,2350,2298,582,2284,0,1572,649,2202,2112]
private def row4x20 : Array ℕ:=#[0,1978,1836,2352,1076,1018,649,943,1438,0,2354,724,2356,2358,2360,2362,106]
private def row4x21 : Array ℕ:=#[382,346,1640,1662,2124,0,1004,1584,866,2378,1542,2394,2400,0,416,1752,1604]
private def row4x22 : Array ℕ:=#[649,1328,308,1284,1296,0,134,1278,2260,1318,2402,18,1290,1310,0,694,244]
private def row4x23 : Array ℕ:=#[498,649,1166,98,2406,649,2410,649,0,1190,1214,1238,1268,1154,966,122,0]
private def row4x24 : Array ℕ:=#[1992,2418,2424,0,530,1692,1558,1780,1870,1892,1936,2432,0,718,1958,1032,2446]
private def row4x25 : Array ℕ:=#[2454,0,306,298,1720,2462,414,2470,2472,0,2150,834,820,2480,2050,2072,2098]
private def row4x26 : Array ℕ:=#[2096,2486,296,2460,2468,0,832,2478,2070,2452,304,1718,412,0,2148,818,2048]
private def row4x27 : Array ℕ:=#[682,2488,2292,2274,4,0,1086,2268,2264,128,2306,2278,2196,649,0,104,649]
private def row4x28 : Array ℕ:=#[80,192,2492,649,984,270,0,1806,456,798,1358,1904,943,776,0,546,649]
private def row4x29 : Array ℕ:=#[2146,2046,2484,2458,2496,2476,2450,1716,0,816,2094,294,2466,830,2068,302,0]
private def row4x30 : Array ℕ:=#[649,2504,943,649,1482,0,42,2512,472,906,760,2528,1380,2536,0,2544,2552]
private def row4x31 : Array ℕ:=#[0,1132,1102,2338,2560,1510,220,250,0,1250,2314,2106,649,28,646,616,544]
private def row4x32 : Array ℕ:=#[748,0,1740,2382,894,2562,649,2564,854,0,370,649,2366,2516,334,943,1530]
private def row4x33 : Array ℕ:=#[314,1046,2200,1570,2282,2296,2318,1704,0,943,2110,649,2566,580,2348,2344,0]
private def row4x34 : Array ℕ:=#[356,2152,0,1516,2572,2582,2134,2588,2078,426,2056,0,2594,1726,876,392,840]
private def row4x35 : Array ℕ:=#[0,658,649,992,1766,36,1814,464,806,0,1912,943,1996,2598,554,649,282]
private def row4x36 : Array ℕ:=#[390,354,0,2570,2132,2076,2054,2592,874,838,0,1514,2580,2586,424,2602,1724]
private def row4x37 : Array ℕ:=#[1398,446,784,943,2606,1366,2610,2614,0,158,278,1338,652,408,1474,1846,0]
private def row4x38 : Array ℕ:=#[0,2420,1028,2428,1776,2624,2442,2628,1866,0,1988,714,1888,1688,2414,1954,1932]
private def row4x39 : Array ℕ:=#[2130,2630,388,2600,2584,0,836,2590,2074,2568,352,1722,422,2578,0,872,2052]
private def row4x40 : Array ℕ:=#[1760,1612,2634,1624,1648,1670,0,706,1012,1592,1618,524,1550,1652,0,566,1678]
private def row4x41 : Array ℕ:=#[649,88,649,649,1180,1228,1144,0,2646,2658,2222,2660,2188,1204,1258,0,2234]
private def row4x42 : Array ℕ:=#[890,0,688,649,238,1458,649,943,604,649,0,12,634,1120,2674,1304,744]
private def row4x43 : Array ℕ:=#[484,1392,166,649,1402,0,60,943,54,943,2686,1352,1862,918,0,649,1494]
private def row4x44 : Array ℕ:=#[2692,2698,912,2704,1856,649,1346,0,2680,1386,766,478,48,1488,943,649,0]
private def row4x45 : Array ℕ:=#[358,428,2154,2058,322,0,1518,2706,2708,1728,2710,878,2136,394,0,842,2080]
private def row4x46 : Array ℕ:=#[0,480,914,768,2712,1388,2714,2682,0,162,649,1348,943,649,1490,1858,50]
private def row4x47 : Array ℕ:=#[1638,380,1750,0,2392,2376,1582,2720,1660,344,1602,0,2398,1540,864,1002,2122]
private def row4x48 : Array ℕ:=#[1576,2302,1710,943,649,649,0,320,2206,2288,2324,142,2116,822,0,1600,1052]
private def row4x49 : Array ℕ:=#[728,0,1840,649,2724,2728,1982,1022,150,0,202,1080,1442,2618,110,2436,943]
private def row4x50 : Array ℕ:=#[572,0,2016,1784,2734,1038,2740,1562,1942,1962,0,1696,1920,943,2004,534,1876]
private def row4x51 : Array ℕ:=#[1774,1026,0,1952,1686,712,2744,2626,2622,2426,0,1930,2412,1886,1986,1844,2440]
private def row4x52 : Array ℕ:=#[1110,0,512,943,1448,649,2746,734,2664,0,2748,594,649,228,2750,2752,2754]
private def row4x53 : Array ℕ:=#[2666,1112,626,0,2756,649,596,943,649,1450,230,649,0,2760,2764,736,2768]
private def row4x54 : Array ℕ:=#[1164,0,120,1152,1236,1188,649,649,96,649,0,964,1266,1212,2770,2408,2404]
private def row4x55 : Array ℕ:=#[2558,218,0,2312,649,644,542,1130,2336,1508,0,1248,2104,26,614,2776,1100]
private def row4x56 : Array ℕ:=#[488,1412,170,494,1406,932,0,943,944,938,2778,1418,1500,926,0,514,1466]
private def row4x57 : Array ℕ:=#[880,2060,2138,324,396,664,0,1520,844,2780,2082,2782,360,1730,430,0,2156]
private def row4x58 : Array ℕ:=#[2126,2574,1664,2784,1642,1544,348,0,384,868,1606,1586,1754,1006,418,0,560]
private def row4x59 : Array ℕ:=#[2422,1990,1030,716,2430,1890,1778,1690,0,2416,2444,1956,2786,1934,1868,1556,0]
private def row4x60 : Array ℕ:=#[2736,2730,0,570,528,710,1684,1950,1554,1016,1772,0,1820,1976,1884,2788,1928]
private def row4x61 : Array ℕ:=#[2522,943,754,2498,900,649,0,2546,2506,2538,2790,2792,2794,2530,0,1374,649]
private def row4x62 : Array ℕ:=#[2742,1444,649,1082,1842,204,0,622,730,152,943,1024,2438,1984,112,0,2620]
private def row4x63 : Array ℕ:=#[902,2796,2500,2798,756,0,943,2540,2524,2508,649,2548,1376,0,1478,649,2532]
private def row4x64 : Array ℕ:=#[0,586,649,210,2212,2650,2638,1092,1058,0,943,649,649,2802,148,2806,2810]
private def row4x65 : Array ℕ:=#[1564,1878,1944,574,1964,1970,0,2018,1698,1786,1922,2812,943,1040,2006,0,536]
private def row4x66 : Array ℕ:=#[1770,1682,0,2010,1968,1948,558,1926,1818,1512,649,0,1974,996,700,2814,1882]
private def row4x67 : Array ℕ:=#[1184,649,1208,0,1232,92,1262,2226,1148,649,960,0,116,649,2238,2192,2818]
private def row4x68 : Array ℕ:=#[1854,0,2678,764,46,943,2822,2696,2702,649,0,1384,476,1486,649,2690,910]
private def row4x69 : Array ℕ:=#[1056,2636,2210,649,0,2804,2800,649,2824,1090,2648,208,0,2808,146,649,943]
private def row4x70 : Array ℕ:=#[258,72,178,649,1430,943,649,0,1064,956,1828,2830,2834,2840,1894,0,1796]
private def row4x71 : Array ℕ:=#[460,988,0,780,802,274,1470,442,1362,32,0,550,1908,1810,649,649,943]
private def row4x72 : Array ℕ:=#[1160,1066,504,1172,180,0,288,1220,1274,972,824,674,518,649,0,1196,1244]
private def row4x73 : Array ℕ:=#[649,2842,2826,2844,174,649,1824,0,68,943,952,2836,254,1426,1060,0,1792]
private def row4x74 : Array ℕ:=#[1020,0,1078,2616,2434,726,1838,2722,1980,0,200,1440,108,943,2846,649,2726]
private def row4x75 : Array ℕ:=#[562,386,2128,870,2576,1608,1666,1588,0,1756,1644,1008,1546,420,350,702,0]
private def row4x76 : Array ℕ:=#[649,1216,1168,1240,100,1270,0,1156,649,968,2848,124,649,678,0,500,1192]
private def row4x77 : Array ℕ:=#[2652,0,2214,649,222,649,649,943,588,0,1252,1134,2850,1104,2852,2640,649]
private def row4x78 : Array ℕ:=#[1610,1622,1668,704,1590,522,0,564,1758,2632,1646,2854,1010,1616,1548,0,1676]
private def row4x79 : Array ℕ:=#[1272,680,102,649,1242,126,1170,0,1218,970,649,649,1194,1158,502,0,2]
private def row4x80 : Array ℕ:=#[584,0,624,2662,732,2758,154,1446,943,649,0,1084,2766,2762,2856,206,114]
private def row4x81 : Array ℕ:=#[2490,78,0,774,1902,796,1804,268,649,190,649,0,943,1356,454,2858,982]
private def row4x82 : Array ℕ:=#[649,649,1802,1900,0,1834,1074,649,1436,188,266,794,0,76,980,452,943]
private def row4x83 : Array ℕ:=#[368,1738,438,2380,2364,888,2514,0,332,404,672,2860,1528,852,722,0,1630]
private def row4x84 : Array ℕ:=#[2286,140,0,1598,1574,1708,649,2862,2204,2322,2114,0,1050,2300,943,649,318]
private def row4x85 : Array ℕ:=#[1560,1960,1694,943,532,0,2014,2732,2738,1940,2864,1918,2002,1874,0,1782,1036]
private def row4x86 : Array ℕ:=#[1816,556,38,0,1768,1998,994,943,649,1914,660,0,1342,808,284,466,649]
private def row4x87 : Array ℕ:=#[1146,1260,1230,1206,1182,2190,649,0,649,2224,90,2866,649,2816,2236,0,958]
private def row4x88 : Array ℕ:=#[598,2868,649,2870,2872,0,6,649,628,232,1114,1452,2668,649,0,943,738]
private def row4x89 : Array ℕ:=#[0,1906,649,943,986,778,272,440,0,548,1808,649,458,82,800,194,1360]
private def row4x90 : Array ℕ:=#[943,649,649,0,592,226,2656,1108,510,649,74,0,1256,649,2218,2644,1138]
private def row4x91 : Array ℕ:=#[540,649,2876,2556,2774,24,0,1506,1128,642,2310,216,1098,612,2102,0,2334]
private def row4x92 : Array ℕ:=#[649,1896,943,2878,1432,2880,649,0,184,1830,649,976,262,1070,1798,0,790]
private def row4x93 : Array ℕ:=#[8,0,684,649,2882,2670,2884,1454,649,1116,0,234,600,630,740,649,943]
private def row4x94 : Array ℕ:=#[2372,376,860,0,1578,1746,998,2886,2716,2888,2118,0,1656,2388,1634,1536,340]
private def row4x95 : Array ℕ:=#[156,1336,406,0,1396,782,2604,2608,2890,276,650,1472,0,444,943,1364,2612]
private def row4x96 : Array ℕ:=#[214,610,2892,538,2874,2772,0,1126,2308,1096,2100,2332,649,2554,0,1504,640]
private def row4x97 : Array ℕ:=#[2482,0,300,828,292,814,1714,2474,2456,2044,0,2066,2464,2092,2894,2448,2494]
private def row4x98 : Array ℕ:=#[1422,649,170,64,0,924,1416,936,943,930,492,1410,948,0,1498,649,943]
private def row4x99 : Array ℕ:=#[264,1434,1072,2896,1800,649,450,0,792,186,649,1832,1898,649,943,978,0]
private def row4x100 : Array ℕ:=#[632,2672,742,0,649,1456,943,649,10,1118,1302,0,686,236,649,602,2898]
private def row4x101 : Array ℕ:=#[2700,2820,44,0,1852,2688,1484,1382,649,2694,943,762,0,908,649,474,2900]
private def row4x102 : Array ℕ:=#[2902,943,649,336,0,2518,896,2368,2384,649,1742,372,0,1370,750,856,1532]
private def row4x103 : Array ℕ:=#[2832,0,1794,70,649,943,2904,954,2828,2838,0,256,176,1428,649,1062,1826]
private def row4x104 : Array ℕ:=#[2684,1860,2906,1492,1390,649,0,943,770,1350,916,649,482,164,0,58,52]
private def row4x105 : Array ℕ:=#[1400,160,448,280,786,1340,943,654,0,410,1368,1476,2908,1848,2676,30,0]
private def row4x106 : Array ℕ:=#[2596,649,0,649,1764,1812,804,1910,1994,552,0,656,990,34,462,2910,943]
private def row4x107 : Array ℕ:=#[0,1372,2520,752,898,858,2370,1534,2386,0,649,943,1744,649,374,338,1632]
private def row4x108 : Array ℕ:=#[943,649,2542,2534,2526,904,2510,0,649,2502,2550,2912,1378,758,470,0,1480]
private def row4x109 : Array ℕ:=#[649,2642,943,649,590,2654,508,0,1254,2216,1136,649,2914,224,1106,649,0]
private def row4x110 : Array ℕ:=#[0,1538,1000,1636,1748,2390,1580,1658,0,2396,862,2120,378,2916,2374,2718,342]
private def row4x111 : Array ℕ:=#[846,882,2918,2062,2084,2140,0,326,362,398,1732,666,432,2088,0,1522,2158]
def rank4 (x : ℕ) : ℕ:=
  let r:=x%1001
  let k:=x/1001
  (if r<487 then (if r<215 then (if r<136 then (if r<80 then (if r<45 then (if r<9 then (if r=5 then row4x0.getD k 0 else 0) else (if r<16 then (if r=9 then row4x1.getD k 0 else 0) else (if r=16 then row4x2.getD k 0 else 0))) else (if r<73 then (if r<61 then (if r=45 then row4x3.getD k 0 else 0) else (if r=61 then row4x4.getD k 0 else 0)) else (if r<75 then (if r=73 then row4x5.getD k 0 else 0) else (if r=75 then row4x6.getD k 0 else 0)))) else (if r<100 then (if r<86 then (if r=80 then row4x7.getD k 0 else 0) else (if r<93 then (if r=86 then row4x8.getD k 0 else 0) else (if r=93 then row4x9.getD k 0 else 0))) else (if r<122 then (if r<102 then (if r=100 then row4x10.getD k 0 else 0) else (if r=102 then row4x11.getD k 0 else 0)) else (if r<128 then (if r=122 then row4x12.getD k 0 else 0) else (if r=128 then row4x13.getD k 0 else 0))))) else (if r<179 then (if r<152 then (if r<138 then (if r=136 then row4x14.getD k 0 else 0) else (if r<150 then (if r=138 then row4x15.getD k 0 else 0) else (if r=150 then row4x16.getD k 0 else 0))) else (if r<159 then (if r<157 then (if r=152 then row4x17.getD k 0 else 0) else (if r=157 then row4x18.getD k 0 else 0)) else (if r<170 then (if r=159 then row4x19.getD k 0 else 0) else (if r=170 then row4x20.getD k 0 else 0)))) else (if r<193 then (if r<180 then (if r=179 then row4x21.getD k 0 else 0) else (if r<185 then (if r=180 then row4x22.getD k 0 else 0) else (if r=185 then row4x23.getD k 0 else 0))) else (if r<213 then (if r<205 then (if r=193 then row4x24.getD k 0 else 0) else (if r=205 then row4x25.getD k 0 else 0)) else (if r<214 then (if r=213 then row4x26.getD k 0 else 0) else (if r=214 then row4x27.getD k 0 else 0)))))) else (if r<359 then (if r<289 then (if r<254 then (if r<236 then (if r=215 then row4x28.getD k 0 else 0) else (if r<248 then (if r=236 then row4x29.getD k 0 else 0) else (if r=248 then row4x30.getD k 0 else 0))) else (if r<270 then (if r<256 then (if r=254 then row4x31.getD k 0 else 0) else (if r=256 then row4x32.getD k 0 else 0)) else (if r<276 then (if r=270 then row4x33.getD k 0 else 0) else (if r=276 then row4x34.getD k 0 else 0)))) else (if r<306 then (if r<292 then (if r=289 then row4x35.getD k 0 else 0) else (if r<304 then (if r=292 then row4x36.getD k 0 else 0) else (if r=304 then row4x37.getD k 0 else 0))) else (if r<334 then (if r<333 then (if r=306 then row4x38.getD k 0 else 0) else (if r=333 then row4x39.getD k 0 else 0)) else (if r<353 then (if r=334 then row4x40.getD k 0 else 0) else (if r=353 then row4x41.getD k 0 else 0))))) else (if r<443 then (if r<401 then (if r<367 then (if r=359 then row4x42.getD k 0 else 0) else (if r<388 then (if r=367 then row4x43.getD k 0 else 0) else (if r=388 then row4x44.getD k 0 else 0))) else (if r<430 then (if r<424 then (if r=401 then row4x45.getD k 0 else 0) else (if r=424 then row4x46.getD k 0 else 0)) else (if r<436 then (if r=430 then row4x47.getD k 0 else 0) else (if r=436 then row4x48.getD k 0 else 0)))) else (if r<460 then (if r<444 then (if r=443 then row4x49.getD k 0 else 0) else (if r<445 then (if r=444 then row4x50.getD k 0 else 0) else (if r=445 then row4x51.getD k 0 else 0))) else (if r<478 then (if r<465 then (if r=460 then row4x52.getD k 0 else 0) else (if r=465 then row4x53.getD k 0 else 0)) else (if r<479 then (if r=478 then row4x54.getD k 0 else 0) else (if r=479 then row4x55.getD k 0 else 0))))))) else (if r<752 then (if r<625 then (if r<570 then (if r<542 then (if r<488 then (if r=487 then row4x56.getD k 0 else 0) else (if r<523 then (if r=488 then row4x57.getD k 0 else 0) else (if r=523 then row4x58.getD k 0 else 0))) else (if r<555 then (if r<548 then (if r=542 then row4x59.getD k 0 else 0) else (if r=548 then row4x60.getD k 0 else 0)) else (if r<556 then (if r=555 then row4x61.getD k 0 else 0) else (if r=556 then row4x62.getD k 0 else 0)))) else (if r<599 then (if r<578 then (if r=570 then row4x63.getD k 0 else 0) else (if r<590 then (if r=578 then row4x64.getD k 0 else 0) else (if r=590 then row4x65.getD k 0 else 0))) else (if r<614 then (if r<600 then (if r=599 then row4x66.getD k 0 else 0) else (if r=600 then row4x67.getD k 0 else 0)) else (if r<619 then (if r=614 then row4x68.getD k 0 else 0) else (if r=619 then row4x69.getD k 0 else 0))))) else (if r<698 then (if r<642 then (if r<632 then (if r=625 then row4x70.getD k 0 else 0) else (if r<639 then (if r=632 then row4x71.getD k 0 else 0) else (if r=639 then row4x72.getD k 0 else 0))) else (if r<661 then (if r<647 then (if r=642 then row4x73.getD k 0 else 0) else (if r=647 then row4x74.getD k 0 else 0)) else (if r<674 then (if r=661 then row4x75.getD k 0 else 0) else (if r=674 then row4x76.getD k 0 else 0)))) else (if r<716 then (if r<709 then (if r=698 then row4x77.getD k 0 else 0) else (if r<710 then (if r=709 then row4x78.getD k 0 else 0) else (if r=710 then row4x79.getD k 0 else 0))) else (if r<738 then (if r<718 then (if r=716 then row4x80.getD k 0 else 0) else (if r=718 then row4x81.getD k 0 else 0)) else (if r<744 then (if r=738 then row4x82.getD k 0 else 0) else (if r=744 then row4x83.getD k 0 else 0)))))) else (if r<892 then (if r<828 then (if r<795 then (if r<775 then (if r=752 then row4x84.getD k 0 else 0) else (if r<787 then (if r=775 then row4x85.getD k 0 else 0) else (if r=787 then row4x86.getD k 0 else 0))) else (if r<815 then (if r<809 then (if r=795 then row4x87.getD k 0 else 0) else (if r=809 then row4x88.getD k 0 else 0)) else (if r<821 then (if r=815 then row4x89.getD k 0 else 0) else (if r=821 then row4x90.getD k 0 else 0)))) else (if r<872 then (if r<829 then (if r=828 then row4x91.getD k 0 else 0) else (if r<852 then (if r=829 then row4x92.getD k 0 else 0) else (if r=852 then row4x93.getD k 0 else 0))) else (if r<878 then (if r<873 then (if r=872 then row4x94.getD k 0 else 0) else (if r=873 then row4x95.getD k 0 else 0)) else (if r<886 then (if r=878 then row4x96.getD k 0 else 0) else (if r=886 then row4x97.getD k 0 else 0))))) else (if r<933 then (if r<907 then (if r<898 then (if r=892 then row4x98.getD k 0 else 0) else (if r<906 then (if r=898 then row4x99.getD k 0 else 0) else (if r=906 then row4x100.getD k 0 else 0))) else (if r<920 then (if r<908 then (if r=907 then row4x101.getD k 0 else 0) else (if r=908 then row4x102.getD k 0 else 0)) else (if r<929 then (if r=920 then row4x103.getD k 0 else 0) else (if r=929 then row4x104.getD k 0 else 0)))) else (if r<982 then (if r<955 then (if r=933 then row4x105.getD k 0 else 0) else (if r<969 then (if r=955 then row4x106.getD k 0 else 0) else (if r=969 then row4x107.getD k 0 else 0))) else (if r<985 then (if r<983 then (if r=982 then row4x108.getD k 0 else 0) else (if r=983 then row4x109.getD k 0 else 0)) else (if r<997 then (if r=985 then row4x110.getD k 0 else 0) else (if r=997 then row4x111.getD k 0 else 0))))))))
private def flag4 := digitRow 17017 rank4 keep4
private theorem ok4x0 : (liftDomain 1001 17 [5]).all flag4=true:=by decide +kernel
private theorem ok4x1 : (liftDomain 1001 17 [9]).all flag4=true:=by decide +kernel
private theorem ok4x2 : (liftDomain 1001 17 [16]).all flag4=true:=by decide +kernel
private theorem ok4x3 : (liftDomain 1001 17 [45]).all flag4=true:=by decide +kernel
private theorem ok4x4 : (liftDomain 1001 17 [61]).all flag4=true:=by decide +kernel
private theorem ok4x5 : (liftDomain 1001 17 [73]).all flag4=true:=by decide +kernel
private theorem ok4x6 : (liftDomain 1001 17 [75]).all flag4=true:=by decide +kernel
private theorem ok4x7 : (liftDomain 1001 17 [80]).all flag4=true:=by decide +kernel
private theorem ok4x8 : (liftDomain 1001 17 [86]).all flag4=true:=by decide +kernel
private theorem ok4x9 : (liftDomain 1001 17 [93]).all flag4=true:=by decide +kernel
private theorem ok4x10 : (liftDomain 1001 17 [100]).all flag4=true:=by decide +kernel
private theorem ok4x11 : (liftDomain 1001 17 [102]).all flag4=true:=by decide +kernel
private theorem ok4x12 : (liftDomain 1001 17 [122]).all flag4=true:=by decide +kernel
private theorem ok4x13 : (liftDomain 1001 17 [128]).all flag4=true:=by decide +kernel
private theorem ok4x14 : (liftDomain 1001 17 [136]).all flag4=true:=by decide +kernel
private theorem ok4x15 : (liftDomain 1001 17 [138]).all flag4=true:=by decide +kernel
private theorem ok4x16 : (liftDomain 1001 17 [150]).all flag4=true:=by decide +kernel
private theorem ok4x17 : (liftDomain 1001 17 [152]).all flag4=true:=by decide +kernel
private theorem ok4x18 : (liftDomain 1001 17 [157]).all flag4=true:=by decide +kernel
private theorem ok4x19 : (liftDomain 1001 17 [159]).all flag4=true:=by decide +kernel
private theorem ok4x20 : (liftDomain 1001 17 [170]).all flag4=true:=by decide +kernel
private theorem ok4x21 : (liftDomain 1001 17 [179]).all flag4=true:=by decide +kernel
private theorem ok4x22 : (liftDomain 1001 17 [180]).all flag4=true:=by decide +kernel
private theorem ok4x23 : (liftDomain 1001 17 [185]).all flag4=true:=by decide +kernel
private theorem ok4x24 : (liftDomain 1001 17 [193]).all flag4=true:=by decide +kernel
private theorem ok4x25 : (liftDomain 1001 17 [205]).all flag4=true:=by decide +kernel
private theorem ok4x26 : (liftDomain 1001 17 [213]).all flag4=true:=by decide +kernel
private theorem ok4x27 : (liftDomain 1001 17 [214]).all flag4=true:=by decide +kernel
private theorem ok4x28 : (liftDomain 1001 17 [215]).all flag4=true:=by decide +kernel
private theorem ok4x29 : (liftDomain 1001 17 [236]).all flag4=true:=by decide +kernel
private theorem ok4x30 : (liftDomain 1001 17 [248]).all flag4=true:=by decide +kernel
private theorem ok4x31 : (liftDomain 1001 17 [254]).all flag4=true:=by decide +kernel
private theorem ok4x32 : (liftDomain 1001 17 [256]).all flag4=true:=by decide +kernel
private theorem ok4x33 : (liftDomain 1001 17 [270]).all flag4=true:=by decide +kernel
private theorem ok4x34 : (liftDomain 1001 17 [276]).all flag4=true:=by decide +kernel
private theorem ok4x35 : (liftDomain 1001 17 [289]).all flag4=true:=by decide +kernel
private theorem ok4x36 : (liftDomain 1001 17 [292]).all flag4=true:=by decide +kernel
private theorem ok4x37 : (liftDomain 1001 17 [304]).all flag4=true:=by decide +kernel
private theorem ok4x38 : (liftDomain 1001 17 [306]).all flag4=true:=by decide +kernel
private theorem ok4x39 : (liftDomain 1001 17 [333]).all flag4=true:=by decide +kernel
private theorem ok4x40 : (liftDomain 1001 17 [334]).all flag4=true:=by decide +kernel
private theorem ok4x41 : (liftDomain 1001 17 [353]).all flag4=true:=by decide +kernel
private theorem ok4x42 : (liftDomain 1001 17 [359]).all flag4=true:=by decide +kernel
private theorem ok4x43 : (liftDomain 1001 17 [367]).all flag4=true:=by decide +kernel
private theorem ok4x44 : (liftDomain 1001 17 [388]).all flag4=true:=by decide +kernel
private theorem ok4x45 : (liftDomain 1001 17 [401]).all flag4=true:=by decide +kernel
private theorem ok4x46 : (liftDomain 1001 17 [424]).all flag4=true:=by decide +kernel
private theorem ok4x47 : (liftDomain 1001 17 [430]).all flag4=true:=by decide +kernel
private theorem ok4x48 : (liftDomain 1001 17 [436]).all flag4=true:=by decide +kernel
private theorem ok4x49 : (liftDomain 1001 17 [443]).all flag4=true:=by decide +kernel
private theorem ok4x50 : (liftDomain 1001 17 [444]).all flag4=true:=by decide +kernel
private theorem ok4x51 : (liftDomain 1001 17 [445]).all flag4=true:=by decide +kernel
private theorem ok4x52 : (liftDomain 1001 17 [460]).all flag4=true:=by decide +kernel
private theorem ok4x53 : (liftDomain 1001 17 [465]).all flag4=true:=by decide +kernel
private theorem ok4x54 : (liftDomain 1001 17 [478]).all flag4=true:=by decide +kernel
private theorem ok4x55 : (liftDomain 1001 17 [479]).all flag4=true:=by decide +kernel
private theorem ok4x56 : (liftDomain 1001 17 [487]).all flag4=true:=by decide +kernel
private theorem ok4x57 : (liftDomain 1001 17 [488]).all flag4=true:=by decide +kernel
private theorem ok4x58 : (liftDomain 1001 17 [523]).all flag4=true:=by decide +kernel
private theorem ok4x59 : (liftDomain 1001 17 [542]).all flag4=true:=by decide +kernel
private theorem ok4x60 : (liftDomain 1001 17 [548]).all flag4=true:=by decide +kernel
private theorem ok4x61 : (liftDomain 1001 17 [555]).all flag4=true:=by decide +kernel
private theorem ok4x62 : (liftDomain 1001 17 [556]).all flag4=true:=by decide +kernel
private theorem ok4x63 : (liftDomain 1001 17 [570]).all flag4=true:=by decide +kernel
private theorem ok4x64 : (liftDomain 1001 17 [578]).all flag4=true:=by decide +kernel
private theorem ok4x65 : (liftDomain 1001 17 [590]).all flag4=true:=by decide +kernel
private theorem ok4x66 : (liftDomain 1001 17 [599]).all flag4=true:=by decide +kernel
private theorem ok4x67 : (liftDomain 1001 17 [600]).all flag4=true:=by decide +kernel
private theorem ok4x68 : (liftDomain 1001 17 [614]).all flag4=true:=by decide +kernel
private theorem ok4x69 : (liftDomain 1001 17 [619]).all flag4=true:=by decide +kernel
private theorem ok4x70 : (liftDomain 1001 17 [625]).all flag4=true:=by decide +kernel
private theorem ok4x71 : (liftDomain 1001 17 [632]).all flag4=true:=by decide +kernel
private theorem ok4x72 : (liftDomain 1001 17 [639]).all flag4=true:=by decide +kernel
private theorem ok4x73 : (liftDomain 1001 17 [642]).all flag4=true:=by decide +kernel
private theorem ok4x74 : (liftDomain 1001 17 [647]).all flag4=true:=by decide +kernel
private theorem ok4x75 : (liftDomain 1001 17 [661]).all flag4=true:=by decide +kernel
private theorem ok4x76 : (liftDomain 1001 17 [674]).all flag4=true:=by decide +kernel
private theorem ok4x77 : (liftDomain 1001 17 [698]).all flag4=true:=by decide +kernel
private theorem ok4x78 : (liftDomain 1001 17 [709]).all flag4=true:=by decide +kernel
private theorem ok4x79 : (liftDomain 1001 17 [710]).all flag4=true:=by decide +kernel
private theorem ok4x80 : (liftDomain 1001 17 [716]).all flag4=true:=by decide +kernel
private theorem ok4x81 : (liftDomain 1001 17 [718]).all flag4=true:=by decide +kernel
private theorem ok4x82 : (liftDomain 1001 17 [738]).all flag4=true:=by decide +kernel
private theorem ok4x83 : (liftDomain 1001 17 [744]).all flag4=true:=by decide +kernel
private theorem ok4x84 : (liftDomain 1001 17 [752]).all flag4=true:=by decide +kernel
private theorem ok4x85 : (liftDomain 1001 17 [775]).all flag4=true:=by decide +kernel
private theorem ok4x86 : (liftDomain 1001 17 [787]).all flag4=true:=by decide +kernel
private theorem ok4x87 : (liftDomain 1001 17 [795]).all flag4=true:=by decide +kernel
private theorem ok4x88 : (liftDomain 1001 17 [809]).all flag4=true:=by decide +kernel
private theorem ok4x89 : (liftDomain 1001 17 [815]).all flag4=true:=by decide +kernel
private theorem ok4x90 : (liftDomain 1001 17 [821]).all flag4=true:=by decide +kernel
private theorem ok4x91 : (liftDomain 1001 17 [828]).all flag4=true:=by decide +kernel
private theorem ok4x92 : (liftDomain 1001 17 [829]).all flag4=true:=by decide +kernel
private theorem ok4x93 : (liftDomain 1001 17 [852]).all flag4=true:=by decide +kernel
private theorem ok4x94 : (liftDomain 1001 17 [872]).all flag4=true:=by decide +kernel
private theorem ok4x95 : (liftDomain 1001 17 [873]).all flag4=true:=by decide +kernel
private theorem ok4x96 : (liftDomain 1001 17 [878]).all flag4=true:=by decide +kernel
private theorem ok4x97 : (liftDomain 1001 17 [886]).all flag4=true:=by decide +kernel
private theorem ok4x98 : (liftDomain 1001 17 [892]).all flag4=true:=by decide +kernel
private theorem ok4x99 : (liftDomain 1001 17 [898]).all flag4=true:=by decide +kernel
private theorem ok4x100 : (liftDomain 1001 17 [906]).all flag4=true:=by decide +kernel
private theorem ok4x101 : (liftDomain 1001 17 [907]).all flag4=true:=by decide +kernel
private theorem ok4x102 : (liftDomain 1001 17 [908]).all flag4=true:=by decide +kernel
private theorem ok4x103 : (liftDomain 1001 17 [920]).all flag4=true:=by decide +kernel
private theorem ok4x104 : (liftDomain 1001 17 [929]).all flag4=true:=by decide +kernel
private theorem ok4x105 : (liftDomain 1001 17 [933]).all flag4=true:=by decide +kernel
private theorem ok4x106 : (liftDomain 1001 17 [955]).all flag4=true:=by decide +kernel
private theorem ok4x107 : (liftDomain 1001 17 [969]).all flag4=true:=by decide +kernel
private theorem ok4x108 : (liftDomain 1001 17 [982]).all flag4=true:=by decide +kernel
private theorem ok4x109 : (liftDomain 1001 17 [983]).all flag4=true:=by decide +kernel
private theorem ok4x110 : (liftDomain 1001 17 [985]).all flag4=true:=by decide +kernel
private theorem ok4x111 : (liftDomain 1001 17 [997]).all flag4=true:=by decide +kernel
theorem valid4 : (liftDomain 1001 17 keep3).all (digitRow 17017 rank4 keep4)=true:=by
  exact (rank_blocks_cons ok4x0 (rank_blocks_cons ok4x1 (rank_blocks_cons ok4x2 (rank_blocks_cons ok4x3 (rank_blocks_cons ok4x4 (rank_blocks_cons ok4x5 (rank_blocks_cons ok4x6 (rank_blocks_cons ok4x7 (rank_blocks_cons ok4x8 (rank_blocks_cons ok4x9 (rank_blocks_cons ok4x10 (rank_blocks_cons ok4x11 (rank_blocks_cons ok4x12 (rank_blocks_cons ok4x13 (rank_blocks_cons ok4x14 (rank_blocks_cons ok4x15 (rank_blocks_cons ok4x16 (rank_blocks_cons ok4x17 (rank_blocks_cons ok4x18 (rank_blocks_cons ok4x19 (rank_blocks_cons ok4x20 (rank_blocks_cons ok4x21 (rank_blocks_cons ok4x22 (rank_blocks_cons ok4x23 (rank_blocks_cons ok4x24 (rank_blocks_cons ok4x25 (rank_blocks_cons ok4x26 (rank_blocks_cons ok4x27 (rank_blocks_cons ok4x28 (rank_blocks_cons ok4x29 (rank_blocks_cons ok4x30 (rank_blocks_cons ok4x31 (rank_blocks_cons ok4x32 (rank_blocks_cons ok4x33 (rank_blocks_cons ok4x34 (rank_blocks_cons ok4x35 (rank_blocks_cons ok4x36 (rank_blocks_cons ok4x37 (rank_blocks_cons ok4x38 (rank_blocks_cons ok4x39 (rank_blocks_cons ok4x40 (rank_blocks_cons ok4x41 (rank_blocks_cons ok4x42 (rank_blocks_cons ok4x43 (rank_blocks_cons ok4x44 (rank_blocks_cons ok4x45 (rank_blocks_cons ok4x46 (rank_blocks_cons ok4x47 (rank_blocks_cons ok4x48 (rank_blocks_cons ok4x49 (rank_blocks_cons ok4x50 (rank_blocks_cons ok4x51 (rank_blocks_cons ok4x52 (rank_blocks_cons ok4x53 (rank_blocks_cons ok4x54 (rank_blocks_cons ok4x55 (rank_blocks_cons ok4x56 (rank_blocks_cons ok4x57 (rank_blocks_cons ok4x58 (rank_blocks_cons ok4x59 (rank_blocks_cons ok4x60 (rank_blocks_cons ok4x61 (rank_blocks_cons ok4x62 (rank_blocks_cons ok4x63 (rank_blocks_cons ok4x64 (rank_blocks_cons ok4x65 (rank_blocks_cons ok4x66 (rank_blocks_cons ok4x67 (rank_blocks_cons ok4x68 (rank_blocks_cons ok4x69 (rank_blocks_cons ok4x70 (rank_blocks_cons ok4x71 (rank_blocks_cons ok4x72 (rank_blocks_cons ok4x73 (rank_blocks_cons ok4x74 (rank_blocks_cons ok4x75 (rank_blocks_cons ok4x76 (rank_blocks_cons ok4x77 (rank_blocks_cons ok4x78 (rank_blocks_cons ok4x79 (rank_blocks_cons ok4x80 (rank_blocks_cons ok4x81 (rank_blocks_cons ok4x82 (rank_blocks_cons ok4x83 (rank_blocks_cons ok4x84 (rank_blocks_cons ok4x85 (rank_blocks_cons ok4x86 (rank_blocks_cons ok4x87 (rank_blocks_cons ok4x88 (rank_blocks_cons ok4x89 (rank_blocks_cons ok4x90 (rank_blocks_cons ok4x91 (rank_blocks_cons ok4x92 (rank_blocks_cons ok4x93 (rank_blocks_cons ok4x94 (rank_blocks_cons ok4x95 (rank_blocks_cons ok4x96 (rank_blocks_cons ok4x97 (rank_blocks_cons ok4x98 (rank_blocks_cons ok4x99 (rank_blocks_cons ok4x100 (rank_blocks_cons ok4x101 (rank_blocks_cons ok4x102 (rank_blocks_cons ok4x103 (rank_blocks_cons ok4x104 (rank_blocks_cons ok4x105 (rank_blocks_cons ok4x106 (rank_blocks_cons ok4x107 (rank_blocks_cons ok4x108 (rank_blocks_cons ok4x109 (rank_blocks_cons ok4x110 (rank_blocks_cons ok4x111 (by rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.Weight257Frontier.ThreeSeven

/- Sparse rank certificate, checked independently for each residue of the preceding modulus. -/
namespace OMA.Weight257Frontier.ThreeSeven
open OMA.Weight257Frontier
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def keep5 : List ℕ:=[]
private def row5x0 : Array ℕ:=#[68,90,96,116,0,120,218,322,370,494,496,636,654,828,836,0,868,880,946]
private def row5x1 : Array ℕ:=#[954,1008,1098,0,1120,1230,1246,1266,1270,1306,1318,0,1320,740,1354,1440,1548,1554,1594]
private def row5x2 : Array ℕ:=#[270,126,1608,1618,1622,1638,1670,0,882,1732,1768,1802,1820,1828,1910,578,1922,408,0]
private def row5x3 : Array ℕ:=#[426,760,1942,1962,150,0,1982,1994,2014,2034,2054,2060,2078,0,2082,2102,2122,2142,2162]
private def row5x4 : Array ℕ:=#[420,2174,138,2180,0,590,4,332,2192,2204,656,2216,2228,894,282,0,2240,2252,2264]
private def row5x5 : Array ℕ:=#[2274,2284,2288,2298,2308,0,10,2318,2328,2338,2348,2354,2364,2372,160,2382,0,770,436]
private def row5x6 : Array ℕ:=#[2566,2614,2730,2748,2754,2900,0,2904,2942,2970,3004,3016,3018,2790,3118,3134,2444,0,3166]
private def row5x7 : Array ℕ:=#[3168,1058,700,1190,1508,3176,3316,3378,3390,3424,0,3516,3522,968,3532,3536,1400,3594,0]
private def row5x8 : Array ℕ:=#[3032,3634,0,3654,3746,3782,3916,3816,3934,3940,0,3976,2386,3986,4022,4090,4092,2816,2470]
private def row5x9 : Array ℕ:=#[4134,848,0,474,4138,4180,350,4194,70,302,808,48,198,0,926,4202,616,4242,4276]
private def row5x10 : Array ℕ:=#[4310,1894,1804,1752,4338,1654,4380,0,254,392,562,4446,1786,1716,4452,0,4502,4506,4516]
private def row5x11 : Array ℕ:=#[3102,2714,2954,0,4536,4540,3150,4554,2774,2598,2926,0,2732,2988,4560,2884,4568,2550,4596]
private def row5x12 : Array ℕ:=#[2172,2238,2226,2190,0,418,4602,2214,330,2178,2262,280,0,2,136,2250,892,2202,588]
private def row5x13 : Array ℕ:=#[3630,4614,3028,3936,2466,3930,2812,3812,0,3912,4086,3778,4018,3742,3982,3650,0,4618,3972]
private def row5x14 : Array ℕ:=#[2256,4622,130,886,582,2232,2184,412,2208,0,274,4626,2244,2196,2166,2220,4630,0,324]
private def row5x15 : Array ℕ:=#[4666,4684,4692,4722,4802,1452,4832,0,3460,3322,1134,4842,4846,4862,3262,0,3538,4884,4920]
private def row5x16 : Array ℕ:=#[4772,4486,4942,1770,546,238,4364,4322,0,4294,4992,3226,1700,4430,376,5028,0,1736,1878]
private def row5x17 : Array ℕ:=#[1626,1720,5032,396,1596,1658,1756,1898,5036,0,5040,1790,566,258,5044,5048,1808,0,5052]
private def row5x18 : Array ℕ:=#[2056,2010,5068,1938,2158,2098,2074,2030,1978,1958,0,2118,5074,2050,1990,146,756,2138,0]
private def row5x19 : Array ℕ:=#[4082,3808,2462,4610,0,3978,3774,5098,3926,3024,3968,3646,4014,3908,2808,0,3626,5102,3738]
private def row5x20 : Array ℕ:=#[0,4152,5108,5118,4214,5122,5132,780,0,4248,446,5136,20,5146,4106,5150,5154,170,5164]
private def row5x21 : Array ℕ:=#[952,0,1228,1552,1316,5202,1438,1268,1006,738,1244,1592,0,1118,1546,1304,1096,1352,1264]
private def row5x22 : Array ℕ:=#[3156,0,2434,3124,3108,2780,5208,3006,2994,2960,2932,5214,0,2890,5220,2738,2720,2604,2556]
private def row5x23 : Array ℕ:=#[5222,5224,2818,4024,0,3656,5226,3034,5228,5230,5232,5234,0,5236,2472,3818,5238,5240,2388]
private def row5x24 : Array ℕ:=#[5252,5264,3274,5276,5288,3334,1014,0,5300,664,5310,5322,1146,1356,5334,1464,3550,3472,0]
private def row5x25 : Array ℕ:=#[0,5340,5346,4808,5352,5358,3238,4778,0,4698,5362,5368,5374,5380,5382,4642,5394,4896,3436]
private def row5x26 : Array ℕ:=#[5396,1202,5408,5420,5432,1326,1070,1278,1520,5444,0,1566,5454,712,980,5458,1412,5176,0]
private def row5x27 : Array ℕ:=#[844,804,4130,298,4272,0,4238,4190,612,346,4198,4176,922,0,5460,470,194,5488,44]
private def row5x28 : Array ℕ:=#[0,1284,5492,718,1418,5498,5504,1076,0,5506,5512,5518,5524,1332,1526,1572,986,5182,1208]
private def row5x29 : Array ℕ:=#[5304,1140,5328,3544,5526,5258,5270,3328,5532,0,5316,5538,1458,3466,5246,3268,5282,0,5294]
private def row5x30 : Array ℕ:=#[268,1818,1636,406,1766,1616,576,0,124,1826,1668,5548,1800,1620,1920,1730,1606,1908,0]
private def row5x31 : Array ℕ:=#[0,5550,3876,2416,2850,3706,5558,5608,2516,2640,5654,0,3068,5660,2680,5670,3836,4050,5712]
private def row5x32 : Array ℕ:=#[1236,1220,1110,5194,1088,998,0,1584,5716,1538,1430,1344,730,5724,0,1308,1296,5736,1256]
private def row5x33 : Array ℕ:=#[2898,2612,2442,0,2940,2752,2564,3132,3014,2902,2746,3164,3116,3002,0,2728,5744,2788,2968]
private def row5x34 : Array ℕ:=#[3734,3964,2458,3904,0,3622,3922,4078,3642,4606,2804,3770,0,3020,3804,4010,5758,5786,5094]
private def row5x35 : Array ℕ:=#[2504,5796,5700,2838,2628,2668,5812,3694,5642,0,5840,5844,5872,5888,3864,5596,3056,0,2404]
private def row5x36 : Array ℕ:=#[3050,5590,3858,5882,5866,0,5834,5898,5636,3688,5806,2662,2622,0,5694,5790,2498,5916,5926]
private def row5x37 : Array ℕ:=#[5530,0,5302,3266,5536,3326,3542,5292,5244,5314,5268,5326,0,3464,5930,5256,1138,5280,1456]
private def row5x38 : Array ℕ:=#[5934,5948,3290,0,5950,3352,1032,5964,5978,674,5992,3398,1164,1374,0,1482,3568,3490,6012]
private def row5x39 : Array ℕ:=#[3682,2656,6028,0,5910,6040,3852,5860,5828,5630,5800,0,5688,2492,5920,5584,5876,6042,5892]
private def row5x40 : Array ℕ:=#[1672,4744,6064,6078,6096,6118,6134,518,3198,1850,0,4402,4458,6156,5000,6160,4964,6182,0]
private def row5x41 : Array ℕ:=#[0,4442,1890,558,4306,388,4512,250,0,6186,4498,4376,6198,1650,4448,4334,1712,1748,1782]
private def row5x42 : Array ℕ:=#[6212,0,1386,6216,1176,3302,3410,6218,6234,6250,686,6264,0,3502,6276,3580,1044,1494,3364]
private def row5x43 : Array ℕ:=#[0,3122,2554,5218,2930,5206,2432,2602,2888,2958,2778,0,2718,6280,2992,3106,3154,2736,5212]
private def row5x44 : Array ℕ:=#[1276,0,5452,1324,5174,6290,5418,5456,1518,1200,710,1068,0,1564,5430,1410,5442,5406,978]
private def row5x45 : Array ℕ:=#[4066,3792,2446,6292,5746,6294,3758,5082,6296,0,3952,6298,3998,3892,2792,5774,3610,0,3722]
private def row5x46 : Array ℕ:=#[4188,842,920,6324,5486,4196,296,468,610,802,0,4236,42,4174,4270,192,344,4128,0]
private def row5x47 : Array ℕ:=#[0,2376,2332,2292,6328,2342,2302,764,0,6332,430,2358,6336,2268,2366,2312,2278,154,2322]
private def row5x48 : Array ℕ:=#[1874,5024,1696,4290,4360,0,4768,6340,4426,4988,4318,542,4482,0,372,3222,6346,234,4938]
private def row5x49 : Array ℕ:=#[4416,4928,4978,1864,0,5014,532,1686,4472,4280,6360,4350,0,6362,3212,4758,6376,6390,224]
private def row5x50 : Array ℕ:=#[2702,6400,2586,2976,2538,0,3138,2914,6410,4584,6420,4542,6430,2872,3090,4524,0,6440,6450]
private def row5x51 : Array ℕ:=#[0,6034,6460,2690,2526,5578,5822,2650,0,3846,4572,2860,5904,2574,5624,6022,3078,5854,3676]
private def row5x52 : Array ℕ:=#[6466,936,644,208,58,818,312,80,0,360,6470,6480,484,106,858,6490,0,870,626]
private def row5x53 : Array ℕ:=#[5320,0,5274,6494,5332,5308,1012,3272,3470,0,662,3332,5262,3548,1144,5298,5286,5250,1462]
private def row5x54 : Array ℕ:=#[122,1764,266,1728,5546,0,404,6502,1918,1666,574,1634,1906,0,1824,1614,1816,1604,1798]
private def row5x55 : Array ℕ:=#[4172,800,0,840,342,40,608,5484,4186,190,4234,466,6322,0,4268,6524,294,918,4126]
private def row5x56 : Array ℕ:=#[4232,606,0,916,6542,188,38,798,292,6320,0,340,4170,6522,464,5482,838,4124,4266]
private def row5x57 : Array ℕ:=#[0,6496,6544,1900,6546,1598,568,1722,0,1912,1758,6548,398,1792,1628,5540,1810,1660,260]
private def row5x58 : Array ℕ:=#[386,4440,1710,6196,0,4304,6556,4332,4374,248,556,1780,0,4496,4510,1888,1746,1648,6184]
private def row5x59 : Array ℕ:=#[2266,6330,2340,2374,2276,6334,0,6326,6558,2310,2356,762,2290,2320,0,428,2300,2330,152]
private def row5x60 : Array ℕ:=#[214,112,64,864,824,0,318,5998,86,876,832,632,366,0,92,942,6564,650,490]
private def row5x61 : Array ℕ:=#[4902,6570,6576,4784,6582,0,6588,4866,4814,3244,4704,6590,4648,3442,6596,6602,0,6608,6614]
private def row5x62 : Array ℕ:=#[4116,908,0,6514,4258,6534,6312,456,4224,180,0,5474,598,30,6624,6632,6634,790,4162]
private def row5x63 : Array ℕ:=#[4818,6638,6642,6646,4906,6650,0,3446,6654,3248,4870,4670,4788,6658,0,4848,6662,4652,4708]
private def row5x64 : Array ℕ:=#[1170,1488,6258,3296,3358,0,3404,6206,3496,6672,6682,6270,6228,1380,3574,6244,0,1038,680]
private def row5x65 : Array ℕ:=#[6688,0,6142,6082,6696,6104,6704,6120,4950,504,6168,3184,0,1836,6712,6720,4730,4388,6050]
private def row5x66 : Array ℕ:=#[1772,1738,1702,4324,6722,1640,6188,4366,4488,6724,0,240,6726,378,4296,548,1880,4432,0]
private def row5x67 : Array ℕ:=#[1074,6730,5522,5496,5180,5510,716,1570,0,1282,1330,5502,1206,5516,1416,984,0,5490,1524]
private def row5x68 : Array ℕ:=#[6734,1224,1588,6738,1240,948,734,1260,1002,1348,0,1092,1434,1300,5198,1542,1312,1114,0]
private def row5x69 : Array ℕ:=#[2822,6742,0,6744,5562,2392,5674,6748,5612,6752,3822,4028,6756,0,3660,6760,6764,3038,2476]
private def row5x70 : Array ℕ:=#[5606,0,3066,3704,4048,5652,2414,5668,2514,0,5658,5556,5710,6784,2848,3834,2638,3874,2678]
private def row5x71 : Array ℕ:=#[6792,694,1502,3310,3384,6800,0,3526,1394,6808,1052,1184,3170,3372,3418,3510,962,0,3588]
private def row5x72 : Array ℕ:=#[6072,6112,512,1844,4396,6150,0,6176,6812,6058,6090,6128,3192,6820,0,4994,4958,6826,4738]
private def row5x73 : Array ℕ:=#[2272,2362,0,768,2346,2296,2380,2326,2282,2370,0,434,2352,2306,6830,2336,2286,158,2316]
private def row5x74 : Array ℕ:=#[2636,5708,2512,4046,5604,0,5554,5666,3702,2676,2846,5656,2412,3064,3872,6782,0,5650,6848]
private def row5x75 : Array ℕ:=#[3300,0,1042,6852,6232,1174,6210,3578,6262,0,6214,3362,6274,684,3408,1384,1492,3500,6248]
private def row5x76 : Array ℕ:=#[0,66,6854,634,320,114,944,834,0,216,94,878,826,492,118,88,866,652,368]
private def row5x77 : Array ℕ:=#[4530,2544,6860,0,4590,6866,3144,3096,2982,4548,2708,0,2768,2948,2878,2592,6872,4562,2920]
private def row5x78 : Array ℕ:=#[2210,888,4598,2246,414,132,6874,0,2186,6876,2222,276,2234,2258,2168,0,584,326,2198]
private def row5x79 : Array ℕ:=#[4952,6084,4390,0,6122,6144,4732,3186,6878,6066,6814,6170,6106,6880,0,506,6882,6052,1838]
private def row5x80 : Array ℕ:=#[2984,0,4564,2770,3098,6884,6886,4556,3146,2546,2594,2710,0,4532,2880,4550,4592,2922,2950]
private def row5x81 : Array ℕ:=#[974,1514,5402,0,5438,5414,1406,6286,5426,5170,1560,0,6892,5448,1064,6898,706,1272,1196]
private def row5x82 : Array ℕ:=#[1582,1234,728,996,5734,1428,5192,0,5714,1218,5722,6908,1254,1342,1086,1294,1536,1108,0]
private def row5x83 : Array ℕ:=#[0,5996,212,364,6912,648,830,862,940,84,110,0,316,488,630,822,6562,874,62]
private def row5x84 : Array ℕ:=#[526,4410,6920,1680,4922,3206,4466,4972,4752,0,1858,6370,6354,6928,6384,4344,5008,0,6932]
private def row5x85 : Array ℕ:=#[3938,3780,3632,0,2384,3932,3744,3030,4088,3974,3814,3652,2468,4020,0,3914,6934,2814,3984]
private def row5x86 : Array ℕ:=#[0,3520,3174,3592,6938,1188,3534,3388,1056,966,3314,0,3514,1506,1398,3422,698,3530,3376]
private def row5x87 : Array ℕ:=#[300,4178,846,614,196,0,4136,4132,4200,46,4192,472,4274,924,806,348,0,4240,6940]
private def row5x88 : Array ℕ:=#[4264,462,0,36,6946,4122,6520,6318,186,604,0,4168,290,6540,4230,5480,338,796,914]
private def row5x89 : Array ℕ:=#[0,4404,1674,3200,4966,6948,6364,6922,0,6950,520,6914,6952,4460,4746,1852,6348,6378,5002]
private def row5x90 : Array ℕ:=#[2294,2360,0,2350,2280,2344,2270,2334,432,2324,766,2314,6828,0,2378,6954,156,2304,2368]
private def row5x91 : Array ℕ:=#[3918,4006,3618,3800,6964,0,3900,6976,2454,3766,3960,2800,3730,0,5090,3638,5782,4074,5754]
private def row5x92 : Array ℕ:=#[5922,5632,5912,5894,2494,5830,0,6978,5690,5862,6980,5878,2618,3854,2658,5586,5802,0,3684]
private def row5x93 : Array ℕ:=#[6138,3180,6984,6164,6684,500,6046,4946,4384,0,4726,6700,6716,6100,6708,6692,1832,0,6988]
private def row5x94 : Array ℕ:=#[6438,2870,4582,0,6398,6996,6428,6408,2536,2700,4522,0,2912,2974,6448,3088,6418,3136,2584]
private def row5x95 : Array ℕ:=#[3988,3600,0,6998,7000,3882,7002,2422,3748,3942,2756,3712,7004,0,7006,5764,4056,7008,7010]
private def row5x96 : Array ℕ:=#[1682,6372,528,4754,5010,3208,7012,0,1860,7014,4974,4346,4924,6356,4412,0,220,4468,6386]
private def row5x97 : Array ℕ:=#[4076,3732,0,3620,5784,2802,3902,4008,3640,3962,0,3920,5092,3768,7016,5756,4604,2456,3802]
private def row5x98 : Array ℕ:=#[3668,2484,6772,0,4036,7020,2830,5570,5620,7022,7030,6838,2400,7038,0,3046,7046,5682,3830]
private def row5x99 : Array ℕ:=#[3724,3894,7056,7066,6970,4000,5084,2448,3612,0,3760,3794,5776,3954,6958,4068,2794,0,5748]
private def row5x100 : Array ℕ:=#[0,3444,4816,4786,6648,4650,4868,6644,0,6652,6636,6656,7068,4706,4668,4904,6660,3246,6640]
private def row5x101 : Array ℕ:=#[3692,2502,5870,2666,0,5838,2836,5594,5640,5794,5886,5810,0,5842,2626,3054,7072,5698,3862]
private def row5x102 : Array ℕ:=#[4954,0,6068,6124,1840,7074,7076,6822,6054,6108,3188,4392,0,6172,4734,6086,508,6816,6146]
private def row5x103 : Array ℕ:=#[3114,3012,2938,2896,2726,3162,3130,0,2966,7080,2744,2562,2440,2786,3000,0,2750,2610,5742]
private def row5x104 : Array ℕ:=#[5446,5168,5412,1512,704,6890,5424,5436,972,6896,0,6284,7084,1194,1062,1558,1404,5400,0]
private def row5x105 : Array ℕ:=#[7090,2582,6446,4520,6426,4580,0,2972,2698,6994,2868,6416,2910,2534,6396,6436,3086,0,6406]
private def row5x106 : Array ℕ:=#[4300,0,7092,4492,6192,7096,1706,1776,4436,552,382,244,0,4370,1644,4328,1742,6552,1884]
private def row5x107 : Array ℕ:=#[1288,1212,990,1530,0,5728,1102,6902,1422,7100,1248,5186,1576,1336,7104,0,1080,7108,722]
private def row5x108 : Array ℕ:=#[6836,5568,0,3828,7112,7028,2828,6770,5680,7036,0,7018,2482,7044,2398,5618,4034,3666,3044]
private def row5x109 : Array ℕ:=#[960,0,1392,3382,6790,3508,1182,3524,3308,3586,3416,1050,0,1500,7118,3370,6806,6798,692]
private def row5x110 : Array ℕ:=#[1178,3366,3504,7114,6786,1496,0,7120,1388,1046,7122,3412,956,3582,688,3304,6794,0,6802]
private def row5x111 : Array ℕ:=#[0,356,932,480,54,6486,76,622,0,640,102,814,7128,7134,6462,6476,204,854,308]
private def row5x112 : Array ℕ:=#[0,7136,4654,4790,3448,7138,7140,4672,0,7142,4850,4872,7144,4820,1122,3250,4908,4710,7146]
private def row5x113 : Array ℕ:=#[7054,6956,2430,3720,5772,3996,0,3756,7064,4064,3608,3890,3950,5080,0,3790,6968,2764,7154]
private def row5x114 : Array ℕ:=#[5290,5528,7156,3324,5278,5266,3264,5254,5242,0,3462,3540,1454,5324,5534,1136,5312,0,5928]
private def row5x115 : Array ℕ:=#[6674,1148,6664,666,3474,1016,6200,7158,0,6236,7160,3552,3336,1358,3276,6220,0,6266,1466]
private def row5x116 : Array ℕ:=#[6572,0,6566,4700,4898,3240,6610,4810,6604,0,7162,6584,6598,7164,6592,6578,3438,4780,4644]
private def row5x117 : Array ℕ:=#[1420,0,1286,7166,5184,6900,1528,720,7102,0,1100,988,7106,1334,7098,5726,1210,1078,1574]
private def row5x118 : Array ℕ:=#[5868,2624,5592,3690,0,5836,5696,5884,2664,3052,5638,2500,0,2834,3860,5808,7168,7070,5792]
private def row5x119 : Array ℕ:=#[6678,1166,6668,676,3492,1034,0,7170,3400,6240,7172,3570,3354,1376,3292,6224,6254,0,1484]
private def row5x120 : Array ℕ:=#[5962,5932,1162,3350,3488,5990,0,1480,5976,5946,1372,1030,6010,3396,0,3566,672,3288,7184]
private def row5x121 : Array ℕ:=#[4796,4826,3454,1128,0,3256,7190,4914,4678,4716,1446,7196,0,4836,4856,7202,4878,4660,4686]
private def row5x122 : Array ℕ:=#[3554,6202,1150,6222,0,1018,6676,3278,6238,3476,1468,1360,0,668,6268,3338,7204,6666,6252]
private def row5x123 : Array ℕ:=#[3100,0,4538,2548,2924,7206,2882,2772,2712,2986,3148,4594,0,4534,4566,2596,2952,4558,4552]
private def row5x124 : Array ℕ:=#[1338,1424,1532,0,1578,6904,992,1082,5188,1104,1214,0,1250,5730,1290,7208,7210,5718,724]
private def row5x125 : Array ℕ:=#[2496,2620,5634,5864,0,5788,2660,5896,5880,5924,5692,5804,5832,3856,5914,0,3686,7212,5588]
private def row5x126 : Array ℕ:=#[2170,0,416,2200,2260,2188,2248,328,2236,0,4600,586,278,7214,890,2176,2224,134,2212]
private def row5x127 : Array ℕ:=#[4900,6600,0,4864,4782,6612,6594,4702,6586,6574,6606,3440,3242,0,6568,7216,4646,4812,6580]
private def row5x128 : Array ℕ:=#[3494,3356,1168,6242,0,6204,3294,678,3572,6680,3402,6256,1036,1378,6670,0,1486,7218,6226]
private def row5x129 : Array ℕ:=#[0,5706,7226,2410,3700,5602,2634,6780,0,5664,4044,6846,3870,2844,5552,2510,5648,3062,2674]
private def row5x130 : Array ℕ:=#[1414,1568,1072,1204,5508,0,1328,5494,982,7228,6728,5514,714,1522,5500,5178,0,1280,5520]
private def row5x131 : Array ℕ:=#[516,0,4456,6116,6180,7232,6076,6158,3196,4742,6154,6132,0,4400,6094,4962,1848,6062,4998]
private def row5x132 : Array ℕ:=#[0,5982,7236,5968,5954,1022,3342,7240,0,3280,5938,7244,6002,3480,3558,1472,7176,1364,1154]
private def row5x133 : Array ℕ:=#[2408,2672,0,4042,2632,7224,3060,2842,5662,5600,5704,5646,3868,0,3698,7250,2508,6844,6778]
private def row5x134 : Array ℕ:=#[4420,1690,3216,4982,4284,0,4312,4354,228,536,7254,4932,4476,4762,1868,7258,0,5018,7262]
private def row5x135 : Array ℕ:=#[2002,2066,2110,748,5060,2022,0,2130,1930,1970,2042,7266,2150,1950,0,7268,2090,7276,7284]
private def row5x136 : Array ℕ:=#[5078,4062,3994,0,6966,3948,7062,5770,7052,3788,3888,3754,3718,7152,0,3606,7290,2428,2762]
private def row5x137 : Array ℕ:=#[1160,3286,3394,5944,5988,0,670,6008,5974,3486,5960,3564,1028,1478,3348,7182,0,1370,7296]
private def row5x138 : Array ℕ:=#[2936,2998,7300,3112,2438,3160,2608,2742,2894,0,2964,3010,2784,3128,5740,2560,2724,0,7078]
private def row5x139 : Array ℕ:=#[6510,0,7302,5470,904,7308,4112,176,4158,4220,786,452,0,6308,6628,6530,6620,4254,26]
private def row5x140 : Array ℕ:=#[592,896,140,658,6300,334,0,5462,4094,4204,7310,7312,6,284,4182,4140,422,0,4244]
private def row5x141 : Array ℕ:=#[7314,4098,5384,7316,438,3228,4144,5124,4632,3426,0,772,12,162,5110,4886,5138,5156,0]
private def row5x142 : Array ℕ:=#[3258,4798,4858,4718,0,4688,4838,4680,1130,4662,3318,4916,3456,4880,7318,0,4828,7320,1448]
private def row5x143 : Array ℕ:=#[5410,1060,5434,0,7082,6888,5398,7322,1510,1556,970,5166,1192,5422,0,6282,702,1402,6894]
private def row5x144 : Array ℕ:=#[3658,6746,2820,6754,2390,3036,3820,0,6758,5610,6740,7324,5672,2474,4026,5560,6762,6750,0]
private def row5x145 : Array ℕ:=#[3344,5984,1474,5940,1024,0,3560,3282,5956,1156,3482,7292,5970,1366,6004,7326,0,7178,7328]
private def row5x146 : Array ℕ:=#[390,1652,1892,4500,1784,252,4336,4308,0,4444,7330,1750,4514,4450,560,4378,0,4504,1714]
private def row5x147 : Array ℕ:=#[0,7234,3556,7238,7332,6000,1020,1362,5936,5966,1470,0,5980,3478,3340,1152,7242,5952,7174]
private def row5x148 : Array ℕ:=#[6536,32,0,7334,4164,458,7336,4260,600,910,182,792,6314,0,6516,5476,4118,4226,6942]
private def row5x149 : Array ℕ:=#[6444,6394,0,7088,2908,4578,7340,2866,4518,6434,2696,2580,2532,0,6404,6414,6424,3084,6992]
private def row5x150 : Array ℕ:=#[0,1642,1774,4298,7342,7094,6550,380,4490,4326,4434,0,4368,1704,1882,242,6190,1740,550]
private def row5x151 : Array ℕ:=#[0,6174,6070,3190,6148,6824,6088,1842,0,6810,6110,6818,7344,4736,6126,4394,4956,6056,510]
private def row5x152 : Array ℕ:=#[7346,4822,4656,4852,7192,4674,3252,3450,0,7198,7348,4712,7186,1124,4792,4874,0,1442,4910]
private def row5x153 : Array ℕ:=#[4636,4148,442,5388,0,5160,4890,166,776,3430,5128,3232,0,4102,4210,5142,5114,16,5104]
private def row5x154 : Array ℕ:=#[2024,1952,2112,2044,0,2132,7350,5062,2152,2068,1972,7352,0,1984,750,7354,2004,1932,2092]
private def row5x155 : Array ℕ:=#[2810,3026,4616,3740,3910,3928,4612,0,4016,7356,2464,3628,3648,3776,3810,0,3970,3980,4084]
private def row5x156 : Array ℕ:=#[374,4990,4362,4940,1734,4428,4292,236,4484,0,1698,7358,544,4770,5026,3224,4320,0,1876]
private def row5x157 : Array ℕ:=#[5348,5376,4804,5370,5342,5364,5336,0,7360,4694,3432,7362,4892,4774,5390,3234,4638,5354,0]
private def row5x158 : Array ℕ:=#[5366,4776,4806,3434,0,5360,3236,5344,4894,5378,4696,5356,5338,5392,5372,0,5350,7364,4640]
private def row5x159 : Array ℕ:=#[5852,2572,3844,5576,6032,3076,5902,0,2524,7368,6020,2858,2648,2688,3674,0,4570,5820,6458]
private def row5x160 : Array ℕ:=#[1812,7370,570,6498,5542,1760,1600,0,1630,1914,7372,262,1794,1610,1902,1662,400,1724,0]
private def row5x161 : Array ℕ:=#[7376,2396,6768,6834,2480,7026,3664,0,3826,5616,5678,5566,7042,2826,3042,0,7110,4032,7034]
private def row5x162 : Array ℕ:=#[6484,354,202,7126,0,52,7380,6474,812,620,478,306,0,100,74,930,852,7132,638]
private def row5x163 : Array ℕ:=#[6338,1872,4480,7384,232,4316,4288,3220,4424,5022,0,4766,4936,540,4358,6344,4986,1694,0]
private def row5x164 : Array ℕ:=#[4546,6864,2542,6870,2766,2980,4588,4528,2590,0,3094,7388,2918,2876,2706,3142,6858,0,2946]
private def row5x165 : Array ℕ:=#[1684,4414,0,5012,6388,6358,1862,4756,4470,4926,0,530,222,4348,7390,6374,4278,4976,3210]
private def row5x166 : Array ℕ:=#[0,7366,3842,3672,7392,5850,2646,3074,5818,6018,5574,0,2522,2570,2686,5900,6456,2856,6030]
private def row5x167 : Array ℕ:=#[2254,2242,2230,0,272,884,2218,2206,4620,2194,2182,0,4624,580,4628,7394,128,2164,410]
private def row5x168 : Array ℕ:=#[5042,5038,1754,5030,0,256,7396,1656,1718,1806,564,5034,0,1624,5046,1788,1896,394,5050]
private def row5x169 : Array ℕ:=#[6918,0,6926,7400,3204,4408,5006,6352,4750,0,524,4342,6368,4970,1678,6930,6382,1856,4464]
private def row5x170 : Array ℕ:=#[6986,6706,4724,6044,6982,0,6098,7402,498,3178,1830,6714,4382,0,6136,6690,6698,4944,6162]
private def row5x171 : Array ℕ:=#[534,3214,1866,4352,4418,4474,0,5016,7252,4980,7256,226,1688,4760,0,7260,4930,4282,7404]
private def row5x172 : Array ℕ:=#[3406,3576,3298,6272,1172,3498,0,6850,1382,6260,7406,682,6208,6246,3360,6230,1490,0,1040]
private def row5x173 : Array ℕ:=#[3140,7386,4526,6868,2944,2704,3092,4586,2540,0,2874,7408,2978,6862,6856,2916,2588,0,4544]
private def row5x174 : Array ℕ:=#[6366,4748,3202,6916,0,4340,6350,7398,4462,1676,522,5004,6924,1854,4968,0,4406,7410,6380]
private def row5x175 : Array ℕ:=#[3452,4658,4834,4714,3254,4824,4876,0,4676,7412,4794,7200,7194,4912,1126,0,4854,1444,7188]
private def row5x176 : Array ℕ:=#[0,7148,7414,3714,3990,3750,4058,3884,0,3784,2758,7048,2424,5766,7286,7058,3602,3944,7416]
private def row5x177 : Array ℕ:=#[78,6464,482,816,0,6468,206,6488,7418,934,104,310,624,6478,56,0,358,642,856]
private def row5x178 : Array ℕ:=#[304,6472,7124,0,72,476,7378,200,7130,98,618,50,352,850,0,810,7420,6482,928]
private def row5x179 : Array ℕ:=#[4664,4844,1450,4882,1132,4720,0,3458,4682,4860,4830,4918,4840,4800,0,3320,4690,3260,7422]
private def row5x180 : Array ℕ:=#[1432,1000,1238,6732,1540,1090,1258,6736,0,5196,7424,732,1586,1112,1298,1346,0,1222,1310]
private def row5x181 : Array ℕ:=#[4114,6630,5472,454,6512,4160,6622,0,6310,7426,788,28,178,6532,906,0,596,4222,4256]
private def row5x182 : Array ℕ:=#[2120,2076,2012,148,0,2100,2058,1992,1960,2160,2080,2052,1980,1940,2140,0,2032,7428,758]
private def row5x183 : Array ℕ:=#[0,6518,7430,794,6538,602,4120,460,0,288,184,6944,4262,5478,4166,6316,34,912,4228]
private def row5x184 : Array ℕ:=#[0,5614,6766,3040,7432,7374,7040,7024,4030,5676,6832,0,3824,2394,2824,3662,7032,5564,2478]
private def row5x185 : Array ℕ:=#[1998,1966,7280,1926,7272,2126,2086,7436,0,2018,7440,5056,1946,744,2146,2106,0,2062,2038]
private def row5x186 : Array ℕ:=#[3270,5318,5260,5306,5248,0,6492,5296,3468,7442,3546,1010,1460,3330,5330,5284,0,5272,1142]
private def row5x187 : Array ℕ:=#[5204,3120,3152,2716,2886,2928,0,3104,7444,2600,5216,5210,2990,2776,0,2552,2734,6278,2956]
private def row5x188 : Array ℕ:=#[2654,5874,5686,5826,5908,3680,5582,0,5858,7446,5890,5918,5798,3850,6026,0,2490,5628,6038]
private def row5x189 : Array ℕ:=#[4052,3070,5760,3878,3838,0,5846,6452,5814,7448,3708,3596,2682,2642,2852,6014,0,2518,2418]
private def row5x190 : Array ℕ:=#[872,486,82,646,5994,6560,314,938,6910,0,820,7450,860,362,60,628,108,0,210]
private def row5x191 : Array ℕ:=#[7270,0,2016,7278,2144,7434,1996,1944,2124,0,7438,1924,2104,7452,1964,742,2084,2036,5054]
private def row5x192 : Array ℕ:=#[0,3172,3528,1504,964,1186,3518,696,3512,1054,6936,0,3420,7454,3386,3590,3374,1396,3312]
private def row5x193 : Array ℕ:=#[0,5072,2096,2136,7458,1936,144,1976,2008,2048,2072,0,2116,2156,754,1956,5066,1988,2028]
private def row5x194 : Array ℕ:=#[4080,4012,0,5100,3966,4608,7460,3924,3806,3906,3772,3736,3644,0,3624,3022,2460,2806,5096]
private def row5x195 : Array ℕ:=#[4154,6506,448,5466,0,4108,4250,4216,7462,7464,900,6526,172,22,782,0,6304,7304,6616]
private def row5x196 : Array ℕ:=#[1954,7466,1974,2134,2026,752,2070,0,2094,1986,2154,2046,1934,5070,5064,2114,2006,7456,0]
private def row5x197 : Array ℕ:=#[1968,2108,0,2128,2000,2148,2020,7274,2040,746,0,1928,2064,1948,7468,7282,7264,5058,2088]
private def row5x198 : Array ℕ:=#[1262,1544,1242,1436,1226,1350,1116,736,5200,0,1094,7470,1004,1314,950,1302,1590,0,1550]
private def row5x199 : Array ℕ:=#[4984,5020,4478,4356,3218,0,4934,4314,1692,7472,7382,6342,4422,1870,538,4286,0,4764,230]
private def row5x200 : Array ℕ:=#[7474,18,5120,168,444,5116,5148,0,4150,5144,5130,5162,5134,4212,5152,0,5106,4104,778]
private def row5x201 : Array ℕ:=#[6288,0,5440,7476,1516,5172,1274,1408,1066,0,1322,976,5428,708,5416,5450,5404,1562,1198]
private def row5x202 : Array ℕ:=#[4948,6694,6686,6718,3182,0,6080,6048,6710,6166,6702,6140,4386,1834,502,6102,0,4728,7478]
private def row5x203 : Array ℕ:=#[2450,4070,6972,5778,3896,0,7480,5086,6960,7482,3796,3726,3614,2796,4002,3956,0,3762,5750]
private def row5x204 : Array ℕ:=#[1778,4330,6194,0,4508,554,6554,1708,1646,4494,246,4302,4438,1744,0,4372,7484,384,1886]
private def row5x205 : Array ℕ:=#[7486,3306,6788,958,3368,1048,0,3380,690,7116,3414,1180,1390,6796,1498,3584,3506,0,6804]
private def row5x206 : Array ℕ:=#[0,6114,4996,6092,6152,6074,4454,6060,4398,4740,7230,0,1846,7488,3194,6178,514,4960,6130]
private def row5x207 : Array ℕ:=#[1084,0,1580,1252,1426,1106,5720,994,1292,0,1232,1340,5190,7490,6906,5732,1534,1216,726]
private def row5x208 : Array ℕ:=#[5572,6774,0,6840,2832,2486,3048,7246,7220,3670,0,7492,4038,3832,7494,5622,2616,5684,2402]
private def row5x209 : Array ℕ:=#[5464,4142,6302,8,898,4206,0,6504,4184,660,7496,594,4096,424,336,286,142,0,4246]
private def row5x210 : Array ℕ:=#[5126,4888,440,14,4100,3428,5158,4146,5112,0,774,7498,4634,5140,3230,164,5386,0,4208]
private def row5x211 : Array ℕ:=#[3786,3992,7500,5768,5076,3716,3946,2426,3886,0,3604,7050,4060,7150,7060,2760,3752,0,7288]
private def row5x212 : Array ℕ:=#[3484,3392,3346,6006,1158,1026,0,1368,5958,5942,7180,5972,3284,1476,0,7294,3562,5986,7502]
private def row5x213 : Array ℕ:=#[7504,7298,5738,2740,2934,2782,3158,0,2962,3110,2558,2892,2996,3126,2606,0,3008,2436,2722]
private def row5x214 : Array ℕ:=#[2862,5824,6036,6024,4574,5580,0,5626,3848,2528,3678,2576,2488,2692,5856,5906,2652,0,3080]
private def row5x215 : Array ℕ:=#[264,1602,0,1664,7506,1762,1814,1904,1916,5544,0,1612,1632,6500,1726,1796,1822,572,402]
private def row5x216 : Array ℕ:=#[6454,6016,3840,2684,3072,0,2520,5848,2854,3880,3598,4054,5816,0,2568,2644,5762,3710,2420]
private def row5x217 : Array ℕ:=#[4218,0,6626,174,6508,7508,7306,4252,784,5468,6528,4156,0,6306,4110,24,450,902,6618]
private def row5x218 : Array ℕ:=#[5088,3958,3898,3616,4072,0,3764,7510,4004,5780,3728,2452,6962,0,3636,2798,6974,3798,5752]
private def row5x219 : Array ℕ:=#[7248,5644,2840,4040,6776,3696,5702,3058,0,6842,7512,5598,7222,2670,2506,3866,0,2630,2406]
private def row5x220 : Array ℕ:=#[7514,6432,4576,6392,6422,2530,0,2906,6442,6412,2578,2864,7086,6990,6402,2694,7338,0,3082]
def rank5 (x : ℕ) : ℕ:=
  let r:=x%17017
  let k:=x/17017
  (if r<8136 then (if r<4156 then (if r<2580 then (if r<1556 then (if r<821 then (if r<642 then (if r<248 then (if r=180 then row5x0.getD k 0 else 0) else (if r<353 then (if r=248 then row5x1.getD k 0 else 0) else (if r=353 then row5x2.getD k 0 else 0))) else (if r<674 then (if r=642 then row5x3.getD k 0 else 0) else (if r<738 then (if r=674 then row5x4.getD k 0 else 0) else (if r=738 then row5x5.getD k 0 else 0)))) else (if r<983 then (if r<829 then (if r=821 then row5x6.getD k 0 else 0) else (if r<982 then (if r=829 then row5x7.getD k 0 else 0) else (if r=982 then row5x8.getD k 0 else 0))) else (if r<1160 then (if r<1017 then (if r=983 then row5x9.getD k 0 else 0) else (if r=1017 then row5x10.getD k 0 else 0)) else (if r<1186 then (if r=1160 then row5x11.getD k 0 else 0) else (if r=1186 then row5x12.getD k 0 else 0))))) else (if r<1956 then (if r<1822 then (if r<1601 then (if r=1556 then row5x13.getD k 0 else 0) else (if r<1739 then (if r=1601 then row5x14.getD k 0 else 0) else (if r=1739 then row5x15.getD k 0 else 0))) else (if r<1893 then (if r<1829 then (if r=1822 then row5x16.getD k 0 else 0) else (if r=1829 then row5x17.getD k 0 else 0)) else (if r<1909 then (if r=1893 then row5x18.getD k 0 else 0) else (if r=1909 then row5x19.getD k 0 else 0)))) else (if r<2250 then (if r<1983 then (if r=1956 then row5x20.getD k 0 else 0) else (if r<2154 then (if r=1983 then row5x21.getD k 0 else 0) else (if r=2154 then row5x22.getD k 0 else 0))) else (if r<2355 then (if r<2291 then (if r=2250 then row5x23.getD k 0 else 0) else (if r=2291 then row5x24.getD k 0 else 0)) else (if r<2558 then (if r=2355 then row5x25.getD k 0 else 0) else (if r=2558 then row5x26.getD k 0 else 0)))))) else (if r<3362 then (if r<3048 then (if r<2823 then (if r<2811 then (if r=2580 then row5x27.getD k 0 else 0) else (if r<2817 then (if r=2811 then row5x28.getD k 0 else 0) else (if r=2817 then row5x29.getD k 0 else 0))) else (if r<2910 then (if r<2831 then (if r=2823 then row5x30.getD k 0 else 0) else (if r=2831 then row5x31.getD k 0 else 0)) else (if r<2985 then (if r=2910 then row5x32.getD k 0 else 0) else (if r=2985 then row5x33.getD k 0 else 0)))) else (if r<3218 then (if r<3064 then (if r=3048 then row5x34.getD k 0 else 0) else (if r<3131 then (if r=3064 then row5x35.getD k 0 else 0) else (if r=3131 then row5x36.getD k 0 else 0))) else (if r<3307 then (if r<3251 then (if r=3218 then row5x37.getD k 0 else 0) else (if r=3251 then row5x38.getD k 0 else 0)) else (if r<3356 then (if r=3307 then row5x39.getD k 0 else 0) else (if r=3356 then row5x40.getD k 0 else 0))))) else (if r<3701 then (if r<3446 then (if r<3370 then (if r=3362 then row5x41.getD k 0 else 0) else (if r<3439 then (if r=3370 then row5x42.getD k 0 else 0) else (if r=3439 then row5x43.getD k 0 else 0))) else (if r<3622 then (if r<3463 then (if r=3446 then row5x44.getD k 0 else 0) else (if r=3463 then row5x45.getD k 0 else 0)) else (if r<3628 then (if r=3622 then row5x46.getD k 0 else 0) else (if r=3628 then row5x47.getD k 0 else 0)))) else (if r<3818 then (if r<3713 then (if r=3701 then row5x48.getD k 0 else 0) else (if r<3778 then (if r=3713 then row5x49.getD k 0 else 0) else (if r=3778 then row5x50.getD k 0 else 0))) else (if r<3958 then (if r<3855 then (if r=3818 then row5x51.getD k 0 else 0) else (if r=3855 then row5x52.getD k 0 else 0)) else (if r<3986 then (if r=3958 then row5x53.getD k 0 else 0) else (if r=3986 then row5x54.getD k 0 else 0))))))) else (if r<6262 then (if r<5560 then (if r<5127 then (if r<4910 then (if r<4440 then (if r=4156 then row5x55.getD k 0 else 0) else (if r<4483 then (if r=4440 then row5x56.getD k 0 else 0) else (if r=4483 then row5x57.getD k 0 else 0))) else (if r<4924 then (if r=4910 then row5x58.getD k 0 else 0) else (if r<5050 then (if r=4924 then row5x59.getD k 0 else 0) else (if r=5050 then row5x60.getD k 0 else 0)))) else (if r<5393 then (if r<5162 then (if r=5127 then row5x61.getD k 0 else 0) else (if r<5190 then (if r=5162 then row5x62.getD k 0 else 0) else (if r=5190 then row5x63.getD k 0 else 0))) else (if r<5465 then (if r<5441 then (if r=5393 then row5x64.getD k 0 else 0) else (if r=5441 then row5x65.getD k 0 else 0)) else (if r<5470 then (if r=5465 then row5x66.getD k 0 else 0) else (if r=5470 then row5x67.getD k 0 else 0))))) else (if r<5934 then (if r<5647 then (if r<5619 then (if r=5560 then row5x68.getD k 0 else 0) else (if r<5630 then (if r=5619 then row5x69.getD k 0 else 0) else (if r=5630 then row5x70.getD k 0 else 0))) else (if r<5903 then (if r<5703 then (if r=5647 then row5x71.getD k 0 else 0) else (if r=5703 then row5x72.getD k 0 else 0)) else (if r<5925 then (if r=5903 then row5x73.getD k 0 else 0) else (if r=5925 then row5x74.getD k 0 else 0)))) else (if r<6128 then (if r<6022 then (if r=5934 then row5x75.getD k 0 else 0) else (if r<6081 then (if r=6022 then row5x76.getD k 0 else 0) else (if r=6081 then row5x77.getD k 0 else 0))) else (if r<6163 then (if r<6158 then (if r=6128 then row5x78.getD k 0 else 0) else (if r=6158 then row5x79.getD k 0 else 0)) else (if r<6176 then (if r=6163 then row5x80.getD k 0 else 0) else (if r=6176 then row5x81.getD k 0 else 0)))))) else (if r<7192 then (if r<6801 then (if r<6576 then (if r<6365 then (if r=6262 then row5x82.getD k 0 else 0) else (if r<6484 then (if r=6365 then row5x83.getD k 0 else 0) else (if r=6484 then row5x84.getD k 0 else 0))) else (if r<6704 then (if r<6631 then (if r=6576 then row5x85.getD k 0 else 0) else (if r=6631 then row5x86.getD k 0 else 0)) else (if r<6758 then (if r=6704 then row5x87.getD k 0 else 0) else (if r=6758 then row5x88.getD k 0 else 0)))) else (if r<6939 then (if r<6835 then (if r=6801 then row5x89.getD k 0 else 0) else (if r<6912 then (if r=6835 then row5x90.getD k 0 else 0) else (if r=6912 then row5x91.getD k 0 else 0))) else (if r<7107 then (if r<7016 then (if r=6939 then row5x92.getD k 0 else 0) else (if r=7016 then row5x93.getD k 0 else 0)) else (if r<7177 then (if r=7107 then row5x94.getD k 0 else 0) else (if r=7177 then row5x95.getD k 0 else 0))))) else (if r<7705 then (if r<7472 then (if r<7366 then (if r=7192 then row5x96.getD k 0 else 0) else (if r<7374 then (if r=7366 then row5x97.getD k 0 else 0) else (if r=7374 then row5x98.getD k 0 else 0))) else (if r<7494 then (if r<7485 then (if r=7472 then row5x99.getD k 0 else 0) else (if r=7485 then row5x100.getD k 0 else 0)) else (if r<7626 then (if r=7494 then row5x101.getD k 0 else 0) else (if r=7626 then row5x102.getD k 0 else 0)))) else (if r<7816 then (if r<7745 then (if r=7705 then row5x103.getD k 0 else 0) else (if r<7794 then (if r=7745 then row5x104.getD k 0 else 0) else (if r=7794 then row5x105.getD k 0 else 0))) else (if r<7936 then (if r<7913 then (if r=7816 then row5x106.getD k 0 else 0) else (if r=7913 then row5x107.getD k 0 else 0)) else (if r<8101 then (if r=7936 then row5x108.getD k 0 else 0) else (if r=8101 then row5x109.getD k 0 else 0)))))))) else (if r<12686 then (if r<10580 then (if r<9279 then (if r<8803 then (if r<8724 then (if r<8473 then (if r=8136 then row5x110.getD k 0 else 0) else (if r<8682 then (if r=8473 then row5x111.getD k 0 else 0) else (if r=8682 then row5x112.getD k 0 else 0))) else (if r<8726 then (if r=8724 then row5x113.getD k 0 else 0) else (if r<8795 then (if r=8726 then row5x114.getD k 0 else 0) else (if r=8795 then row5x115.getD k 0 else 0)))) else (if r<8915 then (if r<8860 then (if r=8803 then row5x116.getD k 0 else 0) else (if r<8900 then (if r=8860 then row5x117.getD k 0 else 0) else (if r=8900 then row5x118.getD k 0 else 0))) else (if r<9014 then (if r<8990 then (if r=8915 then row5x119.getD k 0 else 0) else (if r=8990 then row5x120.getD k 0 else 0)) else (if r<9109 then (if r=9014 then row5x121.getD k 0 else 0) else (if r=9109 then row5x122.getD k 0 else 0))))) else (if r<9725 then (if r<9487 then (if r<9368 then (if r=9279 then row5x123.getD k 0 else 0) else (if r<9376 then (if r=9368 then row5x124.getD k 0 else 0) else (if r=9376 then row5x125.getD k 0 else 0))) else (if r<9623 then (if r<9609 then (if r=9487 then row5x126.getD k 0 else 0) else (if r=9609 then row5x127.getD k 0 else 0)) else (if r<9651 then (if r=9623 then row5x128.getD k 0 else 0) else (if r=9651 then row5x129.getD k 0 else 0)))) else (if r<10103 then (if r<9830 then (if r=9725 then row5x130.getD k 0 else 0) else (if r<9917 then (if r=9830 then row5x131.getD k 0 else 0) else (if r=9917 then row5x132.getD k 0 else 0))) else (if r<10434 then (if r<10162 then (if r=10103 then row5x133.getD k 0 else 0) else (if r=10162 then row5x134.getD k 0 else 0)) else (if r<10566 then (if r=10434 then row5x135.getD k 0 else 0) else (if r=10566 then row5x136.getD k 0 else 0)))))) else (if r<11589 then (if r<10917 then (if r<10720 then (if r<10588 then (if r=10580 then row5x137.getD k 0 else 0) else (if r<10609 then (if r=10588 then row5x138.getD k 0 else 0) else (if r=10609 then row5x139.getD k 0 else 0))) else (if r<10839 then (if r<10728 then (if r=10720 then row5x140.getD k 0 else 0) else (if r=10728 then row5x141.getD k 0 else 0)) else (if r<10908 then (if r=10839 then row5x142.getD k 0 else 0) else (if r=10908 then row5x143.getD k 0 else 0)))) else (if r<11267 then (if r<10979 then (if r=10917 then row5x144.getD k 0 else 0) else (if r<11056 then (if r=10979 then row5x145.getD k 0 else 0) else (if r=11056 then row5x146.getD k 0 else 0))) else (if r<11300 then (if r<11281 then (if r=11267 then row5x147.getD k 0 else 0) else (if r=11281 then row5x148.getD k 0 else 0)) else (if r<11476 then (if r=11300 then row5x149.getD k 0 else 0) else (if r=11476 then row5x150.getD k 0 else 0))))) else (if r<12150 then (if r<11940 then (if r<11721 then (if r=11589 then row5x151.getD k 0 else 0) else (if r<11826 then (if r=11721 then row5x152.getD k 0 else 0) else (if r=11826 then row5x153.getD k 0 else 0))) else (if r<11994 then (if r<11980 then (if r=11940 then row5x154.getD k 0 else 0) else (if r=11980 then row5x155.getD k 0 else 0)) else (if r<12114 then (if r=11994 then row5x156.getD k 0 else 0) else (if r=12114 then row5x157.getD k 0 else 0)))) else (if r<12436 then (if r<12227 then (if r=12150 then row5x158.getD k 0 else 0) else (if r<12266 then (if r=12227 then row5x159.getD k 0 else 0) else (if r=12266 then row5x160.getD k 0 else 0))) else (if r<12590 then (if r<12472 then (if r=12436 then row5x161.getD k 0 else 0) else (if r=12472 then row5x162.getD k 0 else 0)) else (if r<12602 then (if r=12590 then row5x163.getD k 0 else 0) else (if r=12602 then row5x164.getD k 0 else 0))))))) else (if r<15143 then (if r<13911 then (if r<13437 then (if r<12890 then (if r<12730 then (if r=12686 then row5x165.getD k 0 else 0) else (if r<12807 then (if r=12730 then row5x166.getD k 0 else 0) else (if r=12807 then row5x167.getD k 0 else 0))) else (if r<13163 then (if r<13135 then (if r=12890 then row5x168.getD k 0 else 0) else (if r=13135 then row5x169.getD k 0 else 0)) else (if r<13227 then (if r=13163 then row5x170.getD k 0 else 0) else (if r=13227 then row5x171.getD k 0 else 0)))) else (if r<13652 then (if r<13457 then (if r=13437 then row5x172.getD k 0 else 0) else (if r<13613 then (if r=13457 then row5x173.getD k 0 else 0) else (if r=13613 then row5x174.getD k 0 else 0))) else (if r<13822 then (if r<13660 then (if r=13652 then row5x175.getD k 0 else 0) else (if r=13660 then row5x176.getD k 0 else 0)) else (if r<13834 then (if r=13822 then row5x177.getD k 0 else 0) else (if r=13834 then row5x178.getD k 0 else 0))))) else (if r<14646 then (if r<14107 then (if r<13982 then (if r=13911 then row5x179.getD k 0 else 0) else (if r<14089 then (if r=13982 then row5x180.getD k 0 else 0) else (if r=14089 then row5x181.getD k 0 else 0))) else (if r<14402 then (if r<14173 then (if r=14107 then row5x182.getD k 0 else 0) else (if r=14173 then row5x183.getD k 0 else 0)) else (if r<14628 then (if r=14402 then row5x184.getD k 0 else 0) else (if r=14628 then row5x185.getD k 0 else 0)))) else (if r<14912 then (if r<14766 then (if r=14646 then row5x186.getD k 0 else 0) else (if r<14887 then (if r=14766 then row5x187.getD k 0 else 0) else (if r=14887 then row5x188.getD k 0 else 0))) else (if r<14921 then (if r<14920 then (if r=14912 then row5x189.getD k 0 else 0) else (if r=14920 then row5x190.getD k 0 else 0)) else (if r<14934 then (if r=14921 then row5x191.getD k 0 else 0) else (if r=14934 then row5x192.getD k 0 else 0)))))) else (if r<16061 then (if r<15647 then (if r<15382 then (if r<15271 then (if r=15143 then row5x193.getD k 0 else 0) else (if r<15304 then (if r=15271 then row5x194.getD k 0 else 0) else (if r=15304 then row5x195.getD k 0 else 0))) else (if r<15585 then (if r<15403 then (if r=15382 then row5x196.getD k 0 else 0) else (if r=15403 then row5x197.getD k 0 else 0)) else (if r<15634 then (if r=15585 then row5x198.getD k 0 else 0) else (if r=15634 then row5x199.getD k 0 else 0)))) else (if r<15824 then (if r<15662 then (if r=15647 then row5x200.getD k 0 else 0) else (if r<15767 then (if r=15662 then row5x201.getD k 0 else 0) else (if r=15767 then row5x202.getD k 0 else 0))) else (if r<15907 then (if r<15867 then (if r=15824 then row5x203.getD k 0 else 0) else (if r=15867 then row5x204.getD k 0 else 0)) else (if r<15998 then (if r=15907 then row5x205.getD k 0 else 0) else (if r=15998 then row5x206.getD k 0 else 0))))) else (if r<16648 then (if r<16231 then (if r<16144 then (if r=16061 then row5x207.getD k 0 else 0) else (if r<16230 then (if r=16144 then row5x208.getD k 0 else 0) else (if r=16230 then row5x209.getD k 0 else 0))) else (if r<16571 then (if r<16459 then (if r=16231 then row5x210.getD k 0 else 0) else (if r=16459 then row5x211.getD k 0 else 0)) else (if r<16635 then (if r=16571 then row5x212.getD k 0 else 0) else (if r=16635 then row5x213.getD k 0 else 0)))) else (if r<16803 then (if r<16714 then (if r=16648 then row5x214.getD k 0 else 0) else (if r<16754 then (if r=16714 then row5x215.getD k 0 else 0) else (if r=16754 then row5x216.getD k 0 else 0))) else (if r<16908 then (if r<16868 then (if r=16803 then row5x217.getD k 0 else 0) else (if r=16868 then row5x218.getD k 0 else 0)) else (if r<16971 then (if r=16908 then row5x219.getD k 0 else 0) else (if r=16971 then row5x220.getD k 0 else 0)))))))))
private def flag5 := digitRow 323323 rank5 keep5
private theorem ok5x0 : (liftDomain 17017 19 [180]).all flag5=true:=by decide +kernel
private theorem ok5x1 : (liftDomain 17017 19 [248]).all flag5=true:=by decide +kernel
private theorem ok5x2 : (liftDomain 17017 19 [353]).all flag5=true:=by decide +kernel
private theorem ok5x3 : (liftDomain 17017 19 [642]).all flag5=true:=by decide +kernel
private theorem ok5x4 : (liftDomain 17017 19 [674]).all flag5=true:=by decide +kernel
private theorem ok5x5 : (liftDomain 17017 19 [738]).all flag5=true:=by decide +kernel
private theorem ok5x6 : (liftDomain 17017 19 [821]).all flag5=true:=by decide +kernel
private theorem ok5x7 : (liftDomain 17017 19 [829]).all flag5=true:=by decide +kernel
private theorem ok5x8 : (liftDomain 17017 19 [982]).all flag5=true:=by decide +kernel
private theorem ok5x9 : (liftDomain 17017 19 [983]).all flag5=true:=by decide +kernel
private theorem ok5x10 : (liftDomain 17017 19 [1017]).all flag5=true:=by decide +kernel
private theorem ok5x11 : (liftDomain 17017 19 [1160]).all flag5=true:=by decide +kernel
private theorem ok5x12 : (liftDomain 17017 19 [1186]).all flag5=true:=by decide +kernel
private theorem ok5x13 : (liftDomain 17017 19 [1556]).all flag5=true:=by decide +kernel
private theorem ok5x14 : (liftDomain 17017 19 [1601]).all flag5=true:=by decide +kernel
private theorem ok5x15 : (liftDomain 17017 19 [1739]).all flag5=true:=by decide +kernel
private theorem ok5x16 : (liftDomain 17017 19 [1822]).all flag5=true:=by decide +kernel
private theorem ok5x17 : (liftDomain 17017 19 [1829]).all flag5=true:=by decide +kernel
private theorem ok5x18 : (liftDomain 17017 19 [1893]).all flag5=true:=by decide +kernel
private theorem ok5x19 : (liftDomain 17017 19 [1909]).all flag5=true:=by decide +kernel
private theorem ok5x20 : (liftDomain 17017 19 [1956]).all flag5=true:=by decide +kernel
private theorem ok5x21 : (liftDomain 17017 19 [1983]).all flag5=true:=by decide +kernel
private theorem ok5x22 : (liftDomain 17017 19 [2154]).all flag5=true:=by decide +kernel
private theorem ok5x23 : (liftDomain 17017 19 [2250]).all flag5=true:=by decide +kernel
private theorem ok5x24 : (liftDomain 17017 19 [2291]).all flag5=true:=by decide +kernel
private theorem ok5x25 : (liftDomain 17017 19 [2355]).all flag5=true:=by decide +kernel
private theorem ok5x26 : (liftDomain 17017 19 [2558]).all flag5=true:=by decide +kernel
private theorem ok5x27 : (liftDomain 17017 19 [2580]).all flag5=true:=by decide +kernel
private theorem ok5x28 : (liftDomain 17017 19 [2811]).all flag5=true:=by decide +kernel
private theorem ok5x29 : (liftDomain 17017 19 [2817]).all flag5=true:=by decide +kernel
private theorem ok5x30 : (liftDomain 17017 19 [2823]).all flag5=true:=by decide +kernel
private theorem ok5x31 : (liftDomain 17017 19 [2831]).all flag5=true:=by decide +kernel
private theorem ok5x32 : (liftDomain 17017 19 [2910]).all flag5=true:=by decide +kernel
private theorem ok5x33 : (liftDomain 17017 19 [2985]).all flag5=true:=by decide +kernel
private theorem ok5x34 : (liftDomain 17017 19 [3048]).all flag5=true:=by decide +kernel
private theorem ok5x35 : (liftDomain 17017 19 [3064]).all flag5=true:=by decide +kernel
private theorem ok5x36 : (liftDomain 17017 19 [3131]).all flag5=true:=by decide +kernel
private theorem ok5x37 : (liftDomain 17017 19 [3218]).all flag5=true:=by decide +kernel
private theorem ok5x38 : (liftDomain 17017 19 [3251]).all flag5=true:=by decide +kernel
private theorem ok5x39 : (liftDomain 17017 19 [3307]).all flag5=true:=by decide +kernel
private theorem ok5x40 : (liftDomain 17017 19 [3356]).all flag5=true:=by decide +kernel
private theorem ok5x41 : (liftDomain 17017 19 [3362]).all flag5=true:=by decide +kernel
private theorem ok5x42 : (liftDomain 17017 19 [3370]).all flag5=true:=by decide +kernel
private theorem ok5x43 : (liftDomain 17017 19 [3439]).all flag5=true:=by decide +kernel
private theorem ok5x44 : (liftDomain 17017 19 [3446]).all flag5=true:=by decide +kernel
private theorem ok5x45 : (liftDomain 17017 19 [3463]).all flag5=true:=by decide +kernel
private theorem ok5x46 : (liftDomain 17017 19 [3622]).all flag5=true:=by decide +kernel
private theorem ok5x47 : (liftDomain 17017 19 [3628]).all flag5=true:=by decide +kernel
private theorem ok5x48 : (liftDomain 17017 19 [3701]).all flag5=true:=by decide +kernel
private theorem ok5x49 : (liftDomain 17017 19 [3713]).all flag5=true:=by decide +kernel
private theorem ok5x50 : (liftDomain 17017 19 [3778]).all flag5=true:=by decide +kernel
private theorem ok5x51 : (liftDomain 17017 19 [3818]).all flag5=true:=by decide +kernel
private theorem ok5x52 : (liftDomain 17017 19 [3855]).all flag5=true:=by decide +kernel
private theorem ok5x53 : (liftDomain 17017 19 [3958]).all flag5=true:=by decide +kernel
private theorem ok5x54 : (liftDomain 17017 19 [3986]).all flag5=true:=by decide +kernel
private theorem ok5x55 : (liftDomain 17017 19 [4156]).all flag5=true:=by decide +kernel
private theorem ok5x56 : (liftDomain 17017 19 [4440]).all flag5=true:=by decide +kernel
private theorem ok5x57 : (liftDomain 17017 19 [4483]).all flag5=true:=by decide +kernel
private theorem ok5x58 : (liftDomain 17017 19 [4910]).all flag5=true:=by decide +kernel
private theorem ok5x59 : (liftDomain 17017 19 [4924]).all flag5=true:=by decide +kernel
private theorem ok5x60 : (liftDomain 17017 19 [5050]).all flag5=true:=by decide +kernel
private theorem ok5x61 : (liftDomain 17017 19 [5127]).all flag5=true:=by decide +kernel
private theorem ok5x62 : (liftDomain 17017 19 [5162]).all flag5=true:=by decide +kernel
private theorem ok5x63 : (liftDomain 17017 19 [5190]).all flag5=true:=by decide +kernel
private theorem ok5x64 : (liftDomain 17017 19 [5393]).all flag5=true:=by decide +kernel
private theorem ok5x65 : (liftDomain 17017 19 [5441]).all flag5=true:=by decide +kernel
private theorem ok5x66 : (liftDomain 17017 19 [5465]).all flag5=true:=by decide +kernel
private theorem ok5x67 : (liftDomain 17017 19 [5470]).all flag5=true:=by decide +kernel
private theorem ok5x68 : (liftDomain 17017 19 [5560]).all flag5=true:=by decide +kernel
private theorem ok5x69 : (liftDomain 17017 19 [5619]).all flag5=true:=by decide +kernel
private theorem ok5x70 : (liftDomain 17017 19 [5630]).all flag5=true:=by decide +kernel
private theorem ok5x71 : (liftDomain 17017 19 [5647]).all flag5=true:=by decide +kernel
private theorem ok5x72 : (liftDomain 17017 19 [5703]).all flag5=true:=by decide +kernel
private theorem ok5x73 : (liftDomain 17017 19 [5903]).all flag5=true:=by decide +kernel
private theorem ok5x74 : (liftDomain 17017 19 [5925]).all flag5=true:=by decide +kernel
private theorem ok5x75 : (liftDomain 17017 19 [5934]).all flag5=true:=by decide +kernel
private theorem ok5x76 : (liftDomain 17017 19 [6022]).all flag5=true:=by decide +kernel
private theorem ok5x77 : (liftDomain 17017 19 [6081]).all flag5=true:=by decide +kernel
private theorem ok5x78 : (liftDomain 17017 19 [6128]).all flag5=true:=by decide +kernel
private theorem ok5x79 : (liftDomain 17017 19 [6158]).all flag5=true:=by decide +kernel
private theorem ok5x80 : (liftDomain 17017 19 [6163]).all flag5=true:=by decide +kernel
private theorem ok5x81 : (liftDomain 17017 19 [6176]).all flag5=true:=by decide +kernel
private theorem ok5x82 : (liftDomain 17017 19 [6262]).all flag5=true:=by decide +kernel
private theorem ok5x83 : (liftDomain 17017 19 [6365]).all flag5=true:=by decide +kernel
private theorem ok5x84 : (liftDomain 17017 19 [6484]).all flag5=true:=by decide +kernel
private theorem ok5x85 : (liftDomain 17017 19 [6576]).all flag5=true:=by decide +kernel
private theorem ok5x86 : (liftDomain 17017 19 [6631]).all flag5=true:=by decide +kernel
private theorem ok5x87 : (liftDomain 17017 19 [6704]).all flag5=true:=by decide +kernel
private theorem ok5x88 : (liftDomain 17017 19 [6758]).all flag5=true:=by decide +kernel
private theorem ok5x89 : (liftDomain 17017 19 [6801]).all flag5=true:=by decide +kernel
private theorem ok5x90 : (liftDomain 17017 19 [6835]).all flag5=true:=by decide +kernel
private theorem ok5x91 : (liftDomain 17017 19 [6912]).all flag5=true:=by decide +kernel
private theorem ok5x92 : (liftDomain 17017 19 [6939]).all flag5=true:=by decide +kernel
private theorem ok5x93 : (liftDomain 17017 19 [7016]).all flag5=true:=by decide +kernel
private theorem ok5x94 : (liftDomain 17017 19 [7107]).all flag5=true:=by decide +kernel
private theorem ok5x95 : (liftDomain 17017 19 [7177]).all flag5=true:=by decide +kernel
private theorem ok5x96 : (liftDomain 17017 19 [7192]).all flag5=true:=by decide +kernel
private theorem ok5x97 : (liftDomain 17017 19 [7366]).all flag5=true:=by decide +kernel
private theorem ok5x98 : (liftDomain 17017 19 [7374]).all flag5=true:=by decide +kernel
private theorem ok5x99 : (liftDomain 17017 19 [7472]).all flag5=true:=by decide +kernel
private theorem ok5x100 : (liftDomain 17017 19 [7485]).all flag5=true:=by decide +kernel
private theorem ok5x101 : (liftDomain 17017 19 [7494]).all flag5=true:=by decide +kernel
private theorem ok5x102 : (liftDomain 17017 19 [7626]).all flag5=true:=by decide +kernel
private theorem ok5x103 : (liftDomain 17017 19 [7705]).all flag5=true:=by decide +kernel
private theorem ok5x104 : (liftDomain 17017 19 [7745]).all flag5=true:=by decide +kernel
private theorem ok5x105 : (liftDomain 17017 19 [7794]).all flag5=true:=by decide +kernel
private theorem ok5x106 : (liftDomain 17017 19 [7816]).all flag5=true:=by decide +kernel
private theorem ok5x107 : (liftDomain 17017 19 [7913]).all flag5=true:=by decide +kernel
private theorem ok5x108 : (liftDomain 17017 19 [7936]).all flag5=true:=by decide +kernel
private theorem ok5x109 : (liftDomain 17017 19 [8101]).all flag5=true:=by decide +kernel
private theorem ok5x110 : (liftDomain 17017 19 [8136]).all flag5=true:=by decide +kernel
private theorem ok5x111 : (liftDomain 17017 19 [8473]).all flag5=true:=by decide +kernel
private theorem ok5x112 : (liftDomain 17017 19 [8682]).all flag5=true:=by decide +kernel
private theorem ok5x113 : (liftDomain 17017 19 [8724]).all flag5=true:=by decide +kernel
private theorem ok5x114 : (liftDomain 17017 19 [8726]).all flag5=true:=by decide +kernel
private theorem ok5x115 : (liftDomain 17017 19 [8795]).all flag5=true:=by decide +kernel
private theorem ok5x116 : (liftDomain 17017 19 [8803]).all flag5=true:=by decide +kernel
private theorem ok5x117 : (liftDomain 17017 19 [8860]).all flag5=true:=by decide +kernel
private theorem ok5x118 : (liftDomain 17017 19 [8900]).all flag5=true:=by decide +kernel
private theorem ok5x119 : (liftDomain 17017 19 [8915]).all flag5=true:=by decide +kernel
private theorem ok5x120 : (liftDomain 17017 19 [8990]).all flag5=true:=by decide +kernel
private theorem ok5x121 : (liftDomain 17017 19 [9014]).all flag5=true:=by decide +kernel
private theorem ok5x122 : (liftDomain 17017 19 [9109]).all flag5=true:=by decide +kernel
private theorem ok5x123 : (liftDomain 17017 19 [9279]).all flag5=true:=by decide +kernel
private theorem ok5x124 : (liftDomain 17017 19 [9368]).all flag5=true:=by decide +kernel
private theorem ok5x125 : (liftDomain 17017 19 [9376]).all flag5=true:=by decide +kernel
private theorem ok5x126 : (liftDomain 17017 19 [9487]).all flag5=true:=by decide +kernel
private theorem ok5x127 : (liftDomain 17017 19 [9609]).all flag5=true:=by decide +kernel
private theorem ok5x128 : (liftDomain 17017 19 [9623]).all flag5=true:=by decide +kernel
private theorem ok5x129 : (liftDomain 17017 19 [9651]).all flag5=true:=by decide +kernel
private theorem ok5x130 : (liftDomain 17017 19 [9725]).all flag5=true:=by decide +kernel
private theorem ok5x131 : (liftDomain 17017 19 [9830]).all flag5=true:=by decide +kernel
private theorem ok5x132 : (liftDomain 17017 19 [9917]).all flag5=true:=by decide +kernel
private theorem ok5x133 : (liftDomain 17017 19 [10103]).all flag5=true:=by decide +kernel
private theorem ok5x134 : (liftDomain 17017 19 [10162]).all flag5=true:=by decide +kernel
private theorem ok5x135 : (liftDomain 17017 19 [10434]).all flag5=true:=by decide +kernel
private theorem ok5x136 : (liftDomain 17017 19 [10566]).all flag5=true:=by decide +kernel
private theorem ok5x137 : (liftDomain 17017 19 [10580]).all flag5=true:=by decide +kernel
private theorem ok5x138 : (liftDomain 17017 19 [10588]).all flag5=true:=by decide +kernel
private theorem ok5x139 : (liftDomain 17017 19 [10609]).all flag5=true:=by decide +kernel
private theorem ok5x140 : (liftDomain 17017 19 [10720]).all flag5=true:=by decide +kernel
private theorem ok5x141 : (liftDomain 17017 19 [10728]).all flag5=true:=by decide +kernel
private theorem ok5x142 : (liftDomain 17017 19 [10839]).all flag5=true:=by decide +kernel
private theorem ok5x143 : (liftDomain 17017 19 [10908]).all flag5=true:=by decide +kernel
private theorem ok5x144 : (liftDomain 17017 19 [10917]).all flag5=true:=by decide +kernel
private theorem ok5x145 : (liftDomain 17017 19 [10979]).all flag5=true:=by decide +kernel
private theorem ok5x146 : (liftDomain 17017 19 [11056]).all flag5=true:=by decide +kernel
private theorem ok5x147 : (liftDomain 17017 19 [11267]).all flag5=true:=by decide +kernel
private theorem ok5x148 : (liftDomain 17017 19 [11281]).all flag5=true:=by decide +kernel
private theorem ok5x149 : (liftDomain 17017 19 [11300]).all flag5=true:=by decide +kernel
private theorem ok5x150 : (liftDomain 17017 19 [11476]).all flag5=true:=by decide +kernel
private theorem ok5x151 : (liftDomain 17017 19 [11589]).all flag5=true:=by decide +kernel
private theorem ok5x152 : (liftDomain 17017 19 [11721]).all flag5=true:=by decide +kernel
private theorem ok5x153 : (liftDomain 17017 19 [11826]).all flag5=true:=by decide +kernel
private theorem ok5x154 : (liftDomain 17017 19 [11940]).all flag5=true:=by decide +kernel
private theorem ok5x155 : (liftDomain 17017 19 [11980]).all flag5=true:=by decide +kernel
private theorem ok5x156 : (liftDomain 17017 19 [11994]).all flag5=true:=by decide +kernel
private theorem ok5x157 : (liftDomain 17017 19 [12114]).all flag5=true:=by decide +kernel
private theorem ok5x158 : (liftDomain 17017 19 [12150]).all flag5=true:=by decide +kernel
private theorem ok5x159 : (liftDomain 17017 19 [12227]).all flag5=true:=by decide +kernel
private theorem ok5x160 : (liftDomain 17017 19 [12266]).all flag5=true:=by decide +kernel
private theorem ok5x161 : (liftDomain 17017 19 [12436]).all flag5=true:=by decide +kernel
private theorem ok5x162 : (liftDomain 17017 19 [12472]).all flag5=true:=by decide +kernel
private theorem ok5x163 : (liftDomain 17017 19 [12590]).all flag5=true:=by decide +kernel
private theorem ok5x164 : (liftDomain 17017 19 [12602]).all flag5=true:=by decide +kernel
private theorem ok5x165 : (liftDomain 17017 19 [12686]).all flag5=true:=by decide +kernel
private theorem ok5x166 : (liftDomain 17017 19 [12730]).all flag5=true:=by decide +kernel
private theorem ok5x167 : (liftDomain 17017 19 [12807]).all flag5=true:=by decide +kernel
private theorem ok5x168 : (liftDomain 17017 19 [12890]).all flag5=true:=by decide +kernel
private theorem ok5x169 : (liftDomain 17017 19 [13135]).all flag5=true:=by decide +kernel
private theorem ok5x170 : (liftDomain 17017 19 [13163]).all flag5=true:=by decide +kernel
private theorem ok5x171 : (liftDomain 17017 19 [13227]).all flag5=true:=by decide +kernel
private theorem ok5x172 : (liftDomain 17017 19 [13437]).all flag5=true:=by decide +kernel
private theorem ok5x173 : (liftDomain 17017 19 [13457]).all flag5=true:=by decide +kernel
private theorem ok5x174 : (liftDomain 17017 19 [13613]).all flag5=true:=by decide +kernel
private theorem ok5x175 : (liftDomain 17017 19 [13652]).all flag5=true:=by decide +kernel
private theorem ok5x176 : (liftDomain 17017 19 [13660]).all flag5=true:=by decide +kernel
private theorem ok5x177 : (liftDomain 17017 19 [13822]).all flag5=true:=by decide +kernel
private theorem ok5x178 : (liftDomain 17017 19 [13834]).all flag5=true:=by decide +kernel
private theorem ok5x179 : (liftDomain 17017 19 [13911]).all flag5=true:=by decide +kernel
private theorem ok5x180 : (liftDomain 17017 19 [13982]).all flag5=true:=by decide +kernel
private theorem ok5x181 : (liftDomain 17017 19 [14089]).all flag5=true:=by decide +kernel
private theorem ok5x182 : (liftDomain 17017 19 [14107]).all flag5=true:=by decide +kernel
private theorem ok5x183 : (liftDomain 17017 19 [14173]).all flag5=true:=by decide +kernel
private theorem ok5x184 : (liftDomain 17017 19 [14402]).all flag5=true:=by decide +kernel
private theorem ok5x185 : (liftDomain 17017 19 [14628]).all flag5=true:=by decide +kernel
private theorem ok5x186 : (liftDomain 17017 19 [14646]).all flag5=true:=by decide +kernel
private theorem ok5x187 : (liftDomain 17017 19 [14766]).all flag5=true:=by decide +kernel
private theorem ok5x188 : (liftDomain 17017 19 [14887]).all flag5=true:=by decide +kernel
private theorem ok5x189 : (liftDomain 17017 19 [14912]).all flag5=true:=by decide +kernel
private theorem ok5x190 : (liftDomain 17017 19 [14920]).all flag5=true:=by decide +kernel
private theorem ok5x191 : (liftDomain 17017 19 [14921]).all flag5=true:=by decide +kernel
private theorem ok5x192 : (liftDomain 17017 19 [14934]).all flag5=true:=by decide +kernel
private theorem ok5x193 : (liftDomain 17017 19 [15143]).all flag5=true:=by decide +kernel
private theorem ok5x194 : (liftDomain 17017 19 [15271]).all flag5=true:=by decide +kernel
private theorem ok5x195 : (liftDomain 17017 19 [15304]).all flag5=true:=by decide +kernel
private theorem ok5x196 : (liftDomain 17017 19 [15382]).all flag5=true:=by decide +kernel
private theorem ok5x197 : (liftDomain 17017 19 [15403]).all flag5=true:=by decide +kernel
private theorem ok5x198 : (liftDomain 17017 19 [15585]).all flag5=true:=by decide +kernel
private theorem ok5x199 : (liftDomain 17017 19 [15634]).all flag5=true:=by decide +kernel
private theorem ok5x200 : (liftDomain 17017 19 [15647]).all flag5=true:=by decide +kernel
private theorem ok5x201 : (liftDomain 17017 19 [15662]).all flag5=true:=by decide +kernel
private theorem ok5x202 : (liftDomain 17017 19 [15767]).all flag5=true:=by decide +kernel
private theorem ok5x203 : (liftDomain 17017 19 [15824]).all flag5=true:=by decide +kernel
private theorem ok5x204 : (liftDomain 17017 19 [15867]).all flag5=true:=by decide +kernel
private theorem ok5x205 : (liftDomain 17017 19 [15907]).all flag5=true:=by decide +kernel
private theorem ok5x206 : (liftDomain 17017 19 [15998]).all flag5=true:=by decide +kernel
private theorem ok5x207 : (liftDomain 17017 19 [16061]).all flag5=true:=by decide +kernel
private theorem ok5x208 : (liftDomain 17017 19 [16144]).all flag5=true:=by decide +kernel
private theorem ok5x209 : (liftDomain 17017 19 [16230]).all flag5=true:=by decide +kernel
private theorem ok5x210 : (liftDomain 17017 19 [16231]).all flag5=true:=by decide +kernel
private theorem ok5x211 : (liftDomain 17017 19 [16459]).all flag5=true:=by decide +kernel
private theorem ok5x212 : (liftDomain 17017 19 [16571]).all flag5=true:=by decide +kernel
private theorem ok5x213 : (liftDomain 17017 19 [16635]).all flag5=true:=by decide +kernel
private theorem ok5x214 : (liftDomain 17017 19 [16648]).all flag5=true:=by decide +kernel
private theorem ok5x215 : (liftDomain 17017 19 [16714]).all flag5=true:=by decide +kernel
private theorem ok5x216 : (liftDomain 17017 19 [16754]).all flag5=true:=by decide +kernel
private theorem ok5x217 : (liftDomain 17017 19 [16803]).all flag5=true:=by decide +kernel
private theorem ok5x218 : (liftDomain 17017 19 [16868]).all flag5=true:=by decide +kernel
private theorem ok5x219 : (liftDomain 17017 19 [16908]).all flag5=true:=by decide +kernel
private theorem ok5x220 : (liftDomain 17017 19 [16971]).all flag5=true:=by decide +kernel
theorem valid5 : (liftDomain 17017 19 keep4).all (digitRow 323323 rank5 keep5)=true:=by
  exact (rank_blocks_cons ok5x0 (rank_blocks_cons ok5x1 (rank_blocks_cons ok5x2 (rank_blocks_cons ok5x3 (rank_blocks_cons ok5x4 (rank_blocks_cons ok5x5 (rank_blocks_cons ok5x6 (rank_blocks_cons ok5x7 (rank_blocks_cons ok5x8 (rank_blocks_cons ok5x9 (rank_blocks_cons ok5x10 (rank_blocks_cons ok5x11 (rank_blocks_cons ok5x12 (rank_blocks_cons ok5x13 (rank_blocks_cons ok5x14 (rank_blocks_cons ok5x15 (rank_blocks_cons ok5x16 (rank_blocks_cons ok5x17 (rank_blocks_cons ok5x18 (rank_blocks_cons ok5x19 (rank_blocks_cons ok5x20 (rank_blocks_cons ok5x21 (rank_blocks_cons ok5x22 (rank_blocks_cons ok5x23 (rank_blocks_cons ok5x24 (rank_blocks_cons ok5x25 (rank_blocks_cons ok5x26 (rank_blocks_cons ok5x27 (rank_blocks_cons ok5x28 (rank_blocks_cons ok5x29 (rank_blocks_cons ok5x30 (rank_blocks_cons ok5x31 (rank_blocks_cons ok5x32 (rank_blocks_cons ok5x33 (rank_blocks_cons ok5x34 (rank_blocks_cons ok5x35 (rank_blocks_cons ok5x36 (rank_blocks_cons ok5x37 (rank_blocks_cons ok5x38 (rank_blocks_cons ok5x39 (rank_blocks_cons ok5x40 (rank_blocks_cons ok5x41 (rank_blocks_cons ok5x42 (rank_blocks_cons ok5x43 (rank_blocks_cons ok5x44 (rank_blocks_cons ok5x45 (rank_blocks_cons ok5x46 (rank_blocks_cons ok5x47 (rank_blocks_cons ok5x48 (rank_blocks_cons ok5x49 (rank_blocks_cons ok5x50 (rank_blocks_cons ok5x51 (rank_blocks_cons ok5x52 (rank_blocks_cons ok5x53 (rank_blocks_cons ok5x54 (rank_blocks_cons ok5x55 (rank_blocks_cons ok5x56 (rank_blocks_cons ok5x57 (rank_blocks_cons ok5x58 (rank_blocks_cons ok5x59 (rank_blocks_cons ok5x60 (rank_blocks_cons ok5x61 (rank_blocks_cons ok5x62 (rank_blocks_cons ok5x63 (rank_blocks_cons ok5x64 (rank_blocks_cons ok5x65 (rank_blocks_cons ok5x66 (rank_blocks_cons ok5x67 (rank_blocks_cons ok5x68 (rank_blocks_cons ok5x69 (rank_blocks_cons ok5x70 (rank_blocks_cons ok5x71 (rank_blocks_cons ok5x72 (rank_blocks_cons ok5x73 (rank_blocks_cons ok5x74 (rank_blocks_cons ok5x75 (rank_blocks_cons ok5x76 (rank_blocks_cons ok5x77 (rank_blocks_cons ok5x78 (rank_blocks_cons ok5x79 (rank_blocks_cons ok5x80 (rank_blocks_cons ok5x81 (rank_blocks_cons ok5x82 (rank_blocks_cons ok5x83 (rank_blocks_cons ok5x84 (rank_blocks_cons ok5x85 (rank_blocks_cons ok5x86 (rank_blocks_cons ok5x87 (rank_blocks_cons ok5x88 (rank_blocks_cons ok5x89 (rank_blocks_cons ok5x90 (rank_blocks_cons ok5x91 (rank_blocks_cons ok5x92 (rank_blocks_cons ok5x93 (rank_blocks_cons ok5x94 (rank_blocks_cons ok5x95 (rank_blocks_cons ok5x96 (rank_blocks_cons ok5x97 (rank_blocks_cons ok5x98 (rank_blocks_cons ok5x99 (rank_blocks_cons ok5x100 (rank_blocks_cons ok5x101 (rank_blocks_cons ok5x102 (rank_blocks_cons ok5x103 (rank_blocks_cons ok5x104 (rank_blocks_cons ok5x105 (rank_blocks_cons ok5x106 (rank_blocks_cons ok5x107 (rank_blocks_cons ok5x108 (rank_blocks_cons ok5x109 (rank_blocks_cons ok5x110 (rank_blocks_cons ok5x111 (rank_blocks_cons ok5x112 (rank_blocks_cons ok5x113 (rank_blocks_cons ok5x114 (rank_blocks_cons ok5x115 (rank_blocks_cons ok5x116 (rank_blocks_cons ok5x117 (rank_blocks_cons ok5x118 (rank_blocks_cons ok5x119 (rank_blocks_cons ok5x120 (rank_blocks_cons ok5x121 (rank_blocks_cons ok5x122 (rank_blocks_cons ok5x123 (rank_blocks_cons ok5x124 (rank_blocks_cons ok5x125 (rank_blocks_cons ok5x126 (rank_blocks_cons ok5x127 (rank_blocks_cons ok5x128 (rank_blocks_cons ok5x129 (rank_blocks_cons ok5x130 (rank_blocks_cons ok5x131 (rank_blocks_cons ok5x132 (rank_blocks_cons ok5x133 (rank_blocks_cons ok5x134 (rank_blocks_cons ok5x135 (rank_blocks_cons ok5x136 (rank_blocks_cons ok5x137 (rank_blocks_cons ok5x138 (rank_blocks_cons ok5x139 (rank_blocks_cons ok5x140 (rank_blocks_cons ok5x141 (rank_blocks_cons ok5x142 (rank_blocks_cons ok5x143 (rank_blocks_cons ok5x144 (rank_blocks_cons ok5x145 (rank_blocks_cons ok5x146 (rank_blocks_cons ok5x147 (rank_blocks_cons ok5x148 (rank_blocks_cons ok5x149 (rank_blocks_cons ok5x150 (rank_blocks_cons ok5x151 (rank_blocks_cons ok5x152 (rank_blocks_cons ok5x153 (rank_blocks_cons ok5x154 (rank_blocks_cons ok5x155 (rank_blocks_cons ok5x156 (rank_blocks_cons ok5x157 (rank_blocks_cons ok5x158 (rank_blocks_cons ok5x159 (rank_blocks_cons ok5x160 (rank_blocks_cons ok5x161 (rank_blocks_cons ok5x162 (rank_blocks_cons ok5x163 (rank_blocks_cons ok5x164 (rank_blocks_cons ok5x165 (rank_blocks_cons ok5x166 (rank_blocks_cons ok5x167 (rank_blocks_cons ok5x168 (rank_blocks_cons ok5x169 (rank_blocks_cons ok5x170 (rank_blocks_cons ok5x171 (rank_blocks_cons ok5x172 (rank_blocks_cons ok5x173 (rank_blocks_cons ok5x174 (rank_blocks_cons ok5x175 (rank_blocks_cons ok5x176 (rank_blocks_cons ok5x177 (rank_blocks_cons ok5x178 (rank_blocks_cons ok5x179 (rank_blocks_cons ok5x180 (rank_blocks_cons ok5x181 (rank_blocks_cons ok5x182 (rank_blocks_cons ok5x183 (rank_blocks_cons ok5x184 (rank_blocks_cons ok5x185 (rank_blocks_cons ok5x186 (rank_blocks_cons ok5x187 (rank_blocks_cons ok5x188 (rank_blocks_cons ok5x189 (rank_blocks_cons ok5x190 (rank_blocks_cons ok5x191 (rank_blocks_cons ok5x192 (rank_blocks_cons ok5x193 (rank_blocks_cons ok5x194 (rank_blocks_cons ok5x195 (rank_blocks_cons ok5x196 (rank_blocks_cons ok5x197 (rank_blocks_cons ok5x198 (rank_blocks_cons ok5x199 (rank_blocks_cons ok5x200 (rank_blocks_cons ok5x201 (rank_blocks_cons ok5x202 (rank_blocks_cons ok5x203 (rank_blocks_cons ok5x204 (rank_blocks_cons ok5x205 (rank_blocks_cons ok5x206 (rank_blocks_cons ok5x207 (rank_blocks_cons ok5x208 (rank_blocks_cons ok5x209 (rank_blocks_cons ok5x210 (rank_blocks_cons ok5x211 (rank_blocks_cons ok5x212 (rank_blocks_cons ok5x213 (rank_blocks_cons ok5x214 (rank_blocks_cons ok5x215 (rank_blocks_cons ok5x216 (rank_blocks_cons ok5x217 (rank_blocks_cons ok5x218 (rank_blocks_cons ok5x219 (rank_blocks_cons ok5x220 (by rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.Weight257Frontier.ThreeSeven

/- A uniformly prime dyadic ray cannot eventually use just the exponents 3 and 7. -/
namespace OMA.Weight257Frontier
set_option maxHeartbeats 1700000

private theorem avoid_on_ray {v t : ℕ→ℕ} {L l : ℕ} (prime : ∀i,(v i).Prime)
    (big : ∀i,L≤v i) (lp : l.Prime) (small : l<L) (odd : l≠2)
    (edge : ∀i,v (i+1)+1=2^(t i)*v i) : ∀i≥1,v i%l≠0 ∧ (v i+1)%l≠0:=by
  have noD (n : ℕ) : ¬l∣v n:=fun d=>by
    have eq:=(Nat.prime_dvd_prime_iff_eq lp (prime n)).mp d
    have floor:=big n
    omega
  intro i hi
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  refine ⟨fun h=>noD _ (Nat.dvd_iff_mod_eq_zero.mpr h),fun h=>?_⟩
  have d : l∣v (k+1)+1:=Nat.dvd_iff_mod_eq_zero.mpr h
  rw [edge] at d
  obtain a|b:=lp.dvd_mul.mp d
  · exact odd ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow a))
  · exact noD k b

/-- This obstruction is independent of the 991 source. -/
theorem no_three_seven {v t : ℕ→ℕ} (high : ∀i,19<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    ¬∃N,∀i≥N,t i=3 ∨ t i=7:=by
  intro ds
  have aper:=prime_ray_aperiodic (fun i=>by have h:=high i;omega) prime asc edge
  have avoid (l : ℕ) (p : l.Prime) (bound : l<20) (n2 : l≠2) :=
    avoid_on_ray prime (fun i=>high i) p bound n2 edge
  have start : ∃N,∀i≥N,v i%1∈([0] : List ℕ):=⟨0,by intro i _;simp [Nat.mod_one]⟩
  have s1:=sieve_step ThreeSeven.rank1 (by decide) (by decide) ThreeSeven.valid1 aper edge start ds
    (avoid 7 (by decide) (by decide) (by decide))
  have s2:=sieve_step ThreeSeven.rank2 (by decide) (by decide) ThreeSeven.valid2 aper edge s1 ds
    (avoid 11 (by decide) (by decide) (by decide))
  have s3:=sieve_step ThreeSeven.rank3 (by decide) (by decide) ThreeSeven.valid3 aper edge s2 ds
    (avoid 13 (by decide) (by decide) (by decide))
  have s4:=sieve_step ThreeSeven.rank4 (by decide) (by decide) ThreeSeven.valid4 aper edge s3 ds
    (avoid 17 (by decide) (by decide) (by decide))
  obtain ⟨N,s5⟩:=sieve_step ThreeSeven.rank5 (by decide) (by decide) ThreeSeven.valid5 aper edge s4 ds
    (avoid 19 (by decide) (by decide) (by decide))
  have bad : v N%323323∈([]:List ℕ):=s5 N le_rfl
  exact List.not_mem_nil bad

/-- Every admissible pure ray in its stable residue class 3 mod 5 has infinitely
many parents whose successor is divisible by 2048. -/
theorem deep_three_phase {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i)
    (stable : ∃N,∀i≥N,v i%5=3 ∧ t i%4=3) :
    {i | v i%5=3 ∧ t i%4=3 ∧ 11≤t i}.Infinite:=by
  intro fin
  obtain ⟨M,cap⟩:=fin.bddAbove
  obtain ⟨N,per⟩:=stable
  apply no_three_seven (v:=v) (t:=t) (fun i=>by have lo:=(pr i).2.1;omega)
    (fun i=>(pr i).2.2.1) asc edge
  refine ⟨max (M+1) N,fun i hi=>?_⟩
  have upper : M+1 ≤ i :=(le_max_left _ _).trans hi
  have ps:=per i ((le_max_right _ _).trans hi)
  have small : t i < 11 :=by
    by_contra! no
    have clash:=cap (show i∈{i | v i%5=3 ∧ t i%4=3 ∧ 11≤t i} from ⟨ps.1,ps.2,no⟩)
    omega
  omega

end OMA.Weight257Frontier

/- Controlled first non-unit dyadic step after a congruence-one vertex. -/
namespace OMA.Weight257Frontier
set_option maxHeartbeats 1300000

/-- If the starting prime is one modulo m and every allowed small non-unit
exponent t has a nontrivial divisor of 2^t-1 in m, the first non-unit step
occurs within p steps and its exponent exceeds the prescribed bound. -/
theorem residue_one_jump {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N m B : ℕ)
    (start : v N ≡ 1 [MOD m])
    (cover : ∀d<v N,t (N+d)≠1 → t (N+d)≤B → ∃l,1<l ∧ l∣m ∧ l∣2^(t (N+d))-1) :
    ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD m] ∧ B<t (N+d):=by
  classical
  obtain ⟨b,bn,i,ik,diff⟩:=ray_varies big prime asc edge N 1 (by decide)
  have ii : i=0:=by omega
  subst i
  simp only [mul_one,Nat.add_zero] at diff
  have existsD : ∃d, d<v N ∧ t (N+d)≠1 := by
    by_cases yes:t N=1
    · exact ⟨b,bn,fun e=>diff (by rw [e,yes])⟩
    · exact ⟨0,by have h:=big N;omega,by simpa only [Nat.add_zero] using yes⟩
  let d:=Nat.find existsD
  obtain ⟨db,notOne⟩:=Nat.find_spec existsD
  have first (k : ℕ) (kd : k<d) : t (N+k)=1:=by
    by_contra! bad
    exact Nat.find_min existsD kd ⟨kd.trans db,bad⟩
  have congruent (k : ℕ) (kd : k≤d) : v (N+k) ≡ 1 [MOD m]:=by
    induction k with
    | zero=>simpa only [Nat.add_zero] using start
    | succ k ih=>
      have eqn:=edge (N+k)
      rw [first k (by omega),pow_one] at eqn
      apply Nat.ModEq.add_right_cancel' 1
      change v (N+k+1)+1 ≡ 1+1 [MOD m]
      rw [eqn]
      simpa only [mul_one] using (Nat.ModEq.refl 2).mul (ih (by omega))
  have node:=congruent d le_rfl
  refine ⟨d,db,first,node,?_⟩
  by_contra! small
  obtain ⟨l,lo,dvd,div⟩:=cover d db notOne small
  have tpos : 0<t (N+d):=by
    apply Nat.pos_of_ne_zero
    intro z
    have nxt : v (N+d+1)+1=v (N+d):=by simpa only [z,pow_zero,one_mul] using edge (N+d)
    have inc : v (N+d)<v (N+d+1):=asc (by omega)
    omega
  have base : 1<2^(t (N+d)):=one_lt_pow₀ (by decide : 1<(2:ℕ)) tpos.ne'
  have powOne : 2^(t (N+d)) ≡ 1 [MOD l]:=((Nat.modEq_iff_dvd' base.le).mpr div).symm
  have vOne : v (N+d) ≡ 1 [MOD l]:=node.of_dvd dvd
  have prod : v (N+d+1)+1 ≡ 0+1 [MOD l]:=by
    rw [edge]
    simpa only [one_mul,Nat.zero_add] using powOne.mul vOne
  have ld : l∣v (N+d+1):=Nat.dvd_iff_mod_eq_zero.mpr (by
    rw [←Nat.zero_mod l]
    exact Nat.ModEq.add_right_cancel' 1 prod)
  have val:=(Nat.dvd_prime (prime (N+d+1))).mp ld
  have smaller:=Nat.le_of_dvd (by omega : 0<2^t (N+d)-1) div
  have head:=big (N+d)
  have next:=edge (N+d)
  have mulge : 2^t (N+d)*2≤2^t (N+d)*v (N+d):=Nat.mul_le_mul_left _ (by omega)
  omega

/-- A prime ray in the stable first phase needs a jump of at least nine after
any vertex that is one modulo 31. Divisibility of p-1 by 217 forces at
least thirteen, using in addition the factor 7 of 2^9-1. -/
theorem first_phase_jumps {v t : ℕ→ℕ} (big : ∀i,2<v i) (prime : ∀i,(v i).Prime)
    (asc : StrictMono v) (edge : ∀i,v (i+1)+1=2^(t i)*v i) (N : ℕ)
    (digits : ∀d,t (N+d)%4=1) :
    (v N ≡ 1 [MOD 31] → ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD 31] ∧ 9≤t (N+d)) ∧
    (v N ≡ 1 [MOD 217] → ∃d<v N,(∀k<d,t (N+k)=1) ∧ v (N+d) ≡ 1 [MOD 217] ∧ 13≤t (N+d)):=by
  constructor
  · intro base
    apply residue_one_jump big prime asc edge N 31 8 base
    intro d _ nonone small
    have digit:=digits d
    have eq : t (N+d)=5:=by omega
    exact ⟨31,by decide,dvd_refl _,by rw [eq];decide⟩
  · intro base
    apply residue_one_jump big prime asc edge N 217 12 base
    intro d _ nonone small
    have digit:=digits d
    have eq : t (N+d)=5 ∨ t (N+d)=9:=by omega
    rcases eq with eq|eq
    · exact ⟨31,by decide,by decide,by rw [eq];decide⟩
    · exact ⟨7,by decide,by decide,by rw [eq];decide⟩

end OMA.Weight257Frontier

/- Two distinct residue and valuation classes suffice for the 991 branch. -/
namespace OMA.Weight257Frontier
open Finset
set_option maxHeartbeats 2200000

/-- A high Mersenne vertex, or a pure edge in one of the two stable phases. -/
def phaseUnary (H : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (high32Unary H U).filter (fun p=>dyadicChild p=1 ∨
    (p%5=1 ∧ dyadicChild p%5=1 ∧ (p+1).factorization 2%4=1) ∨
    (p%5=3 ∧ dyadicChild p%5=3 ∧ (p+1).factorization 2%4=3 ∧ 11≤(p+1).factorization 2))

private theorem phase_steps {V : Finset ℕ} {v t : ℕ→ℕ} (pr : ∀i,v i∈admissible991 V)
    (asc : StrictMono v) (ot : ∀i,Odd (t i)) (edge : ∀i,v (i+1)+1=2^(t i)*v i) :
    {i | (v i%5=1 ∧ v (i+1)%5=1 ∧ t i%4=1 ∧ 5≤t i) ∨
      (v i%5=3 ∧ v (i+1)%5=3 ∧ t i%4=3 ∧ 11≤t i)}.Infinite:=by
  rcases five_phases pr ot edge with first|⟨N,last⟩
  · obtain ⟨c,_,inf⟩:=many_five_steps pr asc ot edge
    exact inf.mono (by
      rintro i ⟨same,_,big⟩
      have a:=first i
      exact Or.inl ⟨a.1,(first (i+1)).1,a.2,by omega⟩)
  · have inf:=deep_three_phase pr asc edge ⟨N,last⟩
    apply (inf.sdiff (Set.finite_le_nat N)).mono
    rintro i ⟨⟨cla,et,big⟩,late⟩
    have ng : ¬i≤N:=late
    exact Or.inr ⟨cla,(last (i+1) (by omega)).1,et,big⟩

private theorem phase_edge_value {p q t : ℕ} (qp : 0<q) (odd : ¬2∣q) (edge : p+1=2^t*q) :
    (p+1).factorization 2=t ∧ dyadicChild p=q:=by
  have v : (p+1).factorization 2=t:=by
    rw [edge,Nat.factorization_mul (by positivity) qp.ne',Nat.prime_two.factorization_pow,
      Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]
  exact ⟨v,by rw [dyadicChild,v,edge,Nat.mul_div_cancel_left _ (by positivity)]⟩

private theorem phase_mersenne {p H : ℕ} {U V : Finset ℕ} (mp : p∈U) (high : H<p)
    (good : p∈admissible991 V) (mer : 2^(Nat.log 2 (p+1))=p+1) : p∈high32Unary H U:=by
  let t:=Nat.log 2 (p+1)
  have card : 5≤t:=by
    have min:=good.2.1
    by_contra! small
    have q : 2^t≤16:=Nat.pow_le_pow_right (by decide) (show t≤4 by omega)
    change 2^t=p+1 at mer
    omega
  have eq : p+1=2^t*1:=by simpa only [mul_one] using mer.symm
  have val:=phase_edge_value (by decide : 0<1) (by decide) eq
  have modP : p%3=1:=by
    have low:=good.2.1
    have np : ¬3∣p:=fun h=>by have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three good.2.2.1).mp h;omega
    have ns:=good.2.2.2.2.2.2.1
    omega
  have oddT : Odd t:=by
    rcases Nat.even_or_odd t with ⟨d,still⟩|yes
    · have td : t=2*d:=by omega
      have two : (2:ℕ)^t ≡ 1 [MOD 3]:=by
        rw [td,pow_mul]
        simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow d
      have z : (2^t)%3=1:=two
      change 2^t=p+1 at mer
      omega
    · exact yes
  exact mem_filter.mpr ⟨mp,high,val.1.symm ▸ card,val.1.symm ▸ oddT,Or.inl val.2⟩

/-- Uniform bound for sources with at most C vertices in these specified classes. -/
theorem bound_of_phase_unary (V : Finset ℕ) (H C : ℕ) :
    ∃A:ℕ,∀a U,Source991 V a U → (phaseUnary H U).card ≤ C → a≤A:=by
  classical
  by_contra! unbound
  have un : ∀N:ℕ,∃a U,N≤a ∧ Source991 V a U ∧ (phaseUnary H U).card ≤ C:=by
    intro N
    obtain ⟨a,U,src,num,big⟩:=unbound N
    exact ⟨a,U,big.le,src,num⟩
  rcases registered_two_disjoint_rays_for V (fun _ U=>(phaseUnary H U).card≤C) un with
    ⟨K,inf,shape,recur⟩|⟨v,w,_,vr,_,recur⟩
  · obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    obtain ⟨a,U,_,_,cap,mem⟩:=recur W (fun p hp=>(sub hp).1) 0
    have wanted : W⊆phaseUnary H U:=by
      intro p hp
      have k:=sub hp
      obtain ⟨prime,mer⟩:=shape _ k.1
      have yes:=phase_mersenne (H:=H) (mem hp) (by have h:¬p≤H:=k.2;omega) prime mer
      have pure : p+1=2^(Nat.log 2 (p+1))*1:=by simpa only [mul_one] using mer.symm
      exact mem_filter.mpr ⟨yes,Or.inl (phase_edge_value (by decide : 0<1) (by decide) pure).2⟩
    have large:=(card_le_card wanted).trans cap
    omega
  · have asc:=strictMono_nat_of_lt_succ (fun i=>(vr i).2.1)
    choose t odd edges using fun i=>(vr i).2.2
    have inf:=phase_steps (fun i=>(vr i).1) asc odd edges
    obtain ⟨W,sub,size⟩:=(inf.sdiff (Set.finite_le_nat H)).exists_subset_card_eq (C+1)
    let f (i : ℕ):=v (i+1)
    have inj : Function.Injective f:=by
      intro i j h
      have same:=asc.injective h
      omega
    obtain ⟨a,U,_,_,cap,mem⟩:=recur (W.sup id+1) 0
    have wanted : W.image f⊆phaseUnary H U:=by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      have bounds : i≤W.sup id:=le_sup (f:=id) hi
      have height : H < f i:=by
        have idx : ¬i≤H:=(sub hi).2
        have z : i+1≤v (i+1):=asc.id_le _
        dsimp only [f];omega
      have good:=(vr i).1
      have low:=good.2.1
      have po:=good.2.2.1
      have nd : ¬2∣v i:=fun dvd=>by have eq:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two po).mp dvd;omega
      have val:=phase_edge_value po.pos nd (edges i)
      have phase:=(sub hi).1
      change (v i%5=1 ∧ v (i+1)%5=1 ∧ t i%4=1 ∧ 5≤t i) ∨
        (v i%5=3 ∧ v (i+1)%5=3 ∧ t i%4=3 ∧ 11≤t i) at phase
      have big : 5≤t i:=by rcases phase with ⟨_,_,_,b⟩|⟨_,_,_,b⟩ <;> omega
      have node : f i∈high32Unary H U:=mem_filter.mpr ⟨(mem (i+1) (by omega)).1,height,
        val.1.symm ▸ big,val.1.symm ▸ odd i,Or.inr (val.2.symm ▸ (mem i (by omega)).1)⟩
      apply mem_filter.mpr
      refine ⟨node,?_⟩
      dsimp only [f]
      rw [val.1,val.2]
      rcases phase with ⟨s,n,d,_⟩|⟨s,n,d,b⟩
      · exact Or.inr (Or.inl ⟨n,s,d⟩)
      · exact Or.inr (Or.inr ⟨n,s,d,b⟩)
    have many:=(card_le_card wanted).trans cap
    rw [card_image_of_injective _ inj,size] at many
    omega

/-- Under the literal 991 hypotheses it suffices to bound the count of the
specified Mersenne and same-residue pure vertices, above any fixed cutoff H. -/
theorem phase_unary_iff (V : Finset ℕ) (H : ℕ) :
    (∃A:ℕ,∀a U,Source991 V a U → a≤A) ↔
      ∃C:ℕ,∀a U,Source991 V a U → (phaseUnary H U).card ≤ C:=by
  constructor
  · intro yes
    obtain ⟨C,cap⟩:=(high32_iff V H).mp yes
    exact ⟨C,fun a U src=>(card_le_card (filter_subset _ _)).trans (cap a U src)⟩
  · rintro ⟨C,cap⟩
    obtain ⟨A,bound⟩:=bound_of_phase_unary V H C
    exact ⟨A,fun a U src=>bound a U src (cap a U src)⟩

end OMA.Weight257Frontier

#print axioms OMA.Weight257Frontier.no_three_seven
#print axioms OMA.Weight257Frontier.deep_three_phase
#print axioms OMA.Weight257Frontier.first_phase_jumps
#print axioms OMA.Weight257Frontier.phase_unary_iff
