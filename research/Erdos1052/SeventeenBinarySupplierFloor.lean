import SeventeenFixedIndexFloor

/-! Every prime divisor other than 17 of the binary source in the fixed 17/29 phase
is at least 2,013,457. The certificate tests 41,696 candidate indices and rules out the
248 surviving modular residues by explicit prime-supplier chains. -/


/- The order and size of every nonexceptional prime of the binary source in the fixed phase. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

theorem dyadic_class {a q : ℕ} (ha : a%8=4) (hq : q.Prime) (hs : q∣2^a+1) :
    ∃ d, d ∣ a/4 ∧ orderOf (2 : ZMod q) = 8*d ∧ 16*d ∣ q-1 ∧
      (d=1 → q=17) := by
  have apos : 0 < a := by omega
  have nd : ¬q ∣ 2 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self 2 apos.ne'))).mp hs)
  have : Fact q.Prime := ⟨hq⟩
  have nz : (2:ZMod q) ≠ 0 := by simpa using (mt ((ZMod.natCast_eq_zero_iff 2 q).mp) nd)
  have neg : (2:ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have nondiv : ¬ orderOf (2:ZMod q) ∣ a := by
    intro h
    have he := (orderOf_dvd_iff_pow_eq_one.mp h).symm.trans neg
    apply nz
    calc (2:ZMod q) = 1+1 := by norm_num
         _ = -1+1 := congrArg (·+1) he
         _ = 0 := by ring
  have dbl : orderOf (2:ZMod q) ∣ 2*a := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [Nat.mul_comm 2 a, pow_mul, neg]
    norm_num
  obtain ⟨k,hk⟩ := dbl
  have kpos : 0 < k := by
    by_contra! z
    have zk : k=0 := by omega
    simp [zk] at hk
    omega
  have kodd : Odd k := by
    rw [Nat.odd_iff]
    by_contra he
    have ke : k = 2*(k/2) := by omega
    apply nondiv
    refine ⟨k/2,?_⟩
    have heq : 2*a = 2*(orderOf (2:ZMod q)*(k/2)) := by
      calc 2*a = orderOf (2:ZMod q)*k := hk
           _ = orderOf (2:ZMod q)*(2*(k/2)) := congrArg (_*·) ke
           _ = _ := by ring
    omega
  have cop : k.Coprime 8 := by
    exact kodd.coprime_two_right.pow_right 3
  have decomp : 2*a = 8*(a/4) := by omega
  have kd : k ∣ a/4 := cop.dvd_of_dvd_mul_left (by
    rw [← decomp,hk]
    exact dvd_mul_left _ _)
  obtain ⟨d,dt⟩ := kd
  have ddiv : d ∣ a/4 := ⟨k,dt.trans (Nat.mul_comm _ _)⟩
  have ord : orderOf (2:ZMod q) = 8*d := by
    apply Nat.eq_of_mul_eq_mul_right kpos
    calc orderOf (2:ZMod q)*k = 2*a := hk.symm
         _ = 8*(a/4) := decomp
         _ = (8*d)*k := by rw [dt]; ring
  have gdvd := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at gdvd
  have qpos := hq.pos
  have mod8 : q%8=1 := by
    have dvd8 : 8 ∣ q-1 := (dvd_mul_right _ _).trans gdvd
    omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (fun e => nd (e ▸ dvd_rfl))).mpr
    (Or.inl (by omega : q%8=1))
  have bnz : b ≠ 0 := by rintro rfl; simp at hb; exact nz hb
  have bf := ZMod.pow_card_sub_one_eq_one bnz
  have half : 2*((q-1)/2) = q-1 := by omega
  have hdbl : orderOf (2:ZMod q) ∣ (q-1)/2 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [hb, ← sq, ← pow_mul, half]
    exact bf
  rw [ord] at hdbl
  refine ⟨d,ddiv,ord,?_,?_⟩
  · obtain ⟨w,hw⟩ := hdbl
    exact ⟨w,by calc q-1 = 2*((q-1)/2) := half.symm
                     _ = 16*d*w := by rw [hw]; ring⟩
  · rintro rfl
    simp only [mul_one] at ord
    have hred := pow_mod_orderOf (2:ZMod q) a
    rw [ord,ha,neg] at hred
    have h17 : q ∣ 17 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc ((17 : ℕ):ZMod q) = 2^4+1 := by norm_num
           _ = -1+1 := congrArg (·+1) hred
           _ = 0 := by ring
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp h17).resolve_left hq.ne_one

theorem terminal_divisor {n a r : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1)
    (pp : r.Prime) (r17 : r≠17) (source : r∣2^a+1) :
    ∃ p d : ℕ, p.Prime ∧ 251≤p ∧ p∣d ∧ d∣a/4 ∧ orderOf (2:ZMod r)=8*d ∧
        48*p∣r-1 ∧ 12049≤r := by
  obtain ⟨d,dh,order,divisor,small⟩ := dyadic_class X.residue pp source
  obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd (fun eq => r17 (small eq))
  have pi := pd.trans dh
  have ex := X.residue
  have p2 : p≠2 := by rintro rfl; omega
  have floor : 251≤p := by
    by_contra bad
    exact no_small_prime X phase p prime p2 (by omega) ((show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right pi 4)
  have rpositive := pp.two_le
  have dv : 16*p∣r-1 := (Nat.mul_dvd_mul_left 16 pd).trans divisor
  have sz : 16*p≤r-1 := Nat.le_of_dvd (by omega) dv
  have nodiv3 : ¬3∣r := fun v => (by omega : r≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp v).symm
  have r3 : r%3≠2 := by
    intro red
    have fmt := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.fermat_src
      X.perfect X.repeated X.unique pp red (X.exp2 ▸ source)
    simp only [Finset.mem_insert,Finset.mem_singleton] at fmt
    omega
  have pd3 : ¬3∣p := fun v => (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp v).symm
  have cop : Nat.Coprime 3 (16*p) :=
    (show Nat.Coprime 3 16 by decide).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr pd3)
  have three : 3∣r-1 := by omega
  have full := cop.mul_dvd_of_dvd_of_dvd three dv
  rw [←Nat.mul_assoc] at full
  have big := Nat.le_of_dvd (by omega : 0<r-1) full
  exact ⟨p,d,prime,floor,pd,dh,order,full,by omega⟩


end OMA.Fresh0510.FixedCutoff


/- Shortlist all admissible binary suppliers below 2,013,457 using a modular-power test. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

def smoothMultiplier : ℕ := 10451359603699216847721976174587644371674479116394165468674702536417594861343993851570758077348933082915755644875108654023328232498211730159378247339138559320124199680638451156347527344983964815932544027894188531861011613625766454922025455095521981668009127103758722777359207722837378287047401553418946625164910026633025015257059867883356521438556866751977004650156566748495612523703997730687866115562238036657303545347326046567697531850164888718504714283382164704947613816719962596596529487017420004053355005137707727152546461643901529210517011730883071381140620339575320535391919785296474024418503389089365626138045721265577848077363975752557847503524160313666882046856316285678408231663989564906221161694820906711812396050415717763852299401995606634129000002053092075464689969103356547180151864727346749787785400895774290921461944536225780099110073095621181440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem multiplier_eq : smoothMultiplier = (Nat.factorial 250)^2 := by decide +kernel

def reduced (k : ℕ) : ℕ := k/(Nat.gcd k smoothMultiplier)

def scan (k : ℕ) : Bool :=
  let r := 48*k+1
  let w := reduced k
  w%2 != 1 || (Certs.Pratt.modPow r 16 16 w + 1)%r == 0

private theorem exact_seed {r d : ℕ} (rp : r.Prime) (od : orderOf (2:ZMod r)=8*d) (dp : 0<d) :
    r∣16^d+1 := by
  let : Fact r.Prime := ⟨rp⟩
  have sq : ((2:ZMod r)^(4*d))^2=1 := by
    rw [←pow_mul,show 4*d*2=8*d by omega,←od,pow_orderOf_eq_one]
  have diff : (2:ZMod r)^(4*d)≠1 := by
    intro hh
    have divides := orderOf_dvd_iff_pow_eq_one.mpr hh
    rw [od] at divides
    have low := Nat.le_of_dvd (by omega : 0<4*d) divides
    omega
  have neg := (sq_eq_one_iff.mp sq).resolve_left diff
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [show (16:ZMod r)=2^4 by norm_num,←pow_mul,neg]
  simp

theorem scan_of_source {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1)
    (rp : r.Prime) (source : r∣2^a+1) (rk : r=48*k+1) (maxk : k<41947) :
    scan k=true := by
  obtain ⟨d,dt,ord,d16,_⟩ := dyadic_class X.residue rp source
  have dp : 0<d := by
    have atzero : 0<a/4 := by have := X.residue; omega
    have hp := Nat.pos_of_dvd_of_pos dt atzero
    exact hp
  have ha := X.residue
  have da : d∣a := (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right dt 4
  have d3 : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun h => no_small_prime X phase 3 Nat.prime_three (by decide) (by decide) (h.trans da))).symm
  have v16 : 16*d∣16*(3*k) := by rwa [←Nat.mul_assoc,show (16:ℕ)*3=48 by decide,←Nat.add_sub_cancel (48*k) 1,←rk]
  have dk : d∣k := d3.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<16) v16)
  have cop : Nat.Coprime d smoothMultiplier := Nat.coprime_of_dvd fun p pp pd pn => by
    rw [multiplier_eq] at pn
    have le := pp.dvd_factorial.mp (pp.dvd_of_dvd_pow pn)
    have p2 : p≠2 := by
      rintro rfl
      have := pd.trans dt
      omega
    exact no_small_prime X phase p pp p2 (by omega) (pd.trans da)
  have gcdcop := cop.coprime_dvd_right (Nat.gcd_dvd_right k smoothMultiplier)
  have dw : d∣reduced k := gcdcop.dvd_of_dvd_mul_left
    (show d∣(Nat.gcd k smoothMultiplier)*reduced k by rwa [reduced,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)])
  by_cases wo : (reduced k)%2=1
  · obtain ⟨u,eq⟩ := dw
    have uo : Odd u := (Nat.odd_mul.mp (eq ▸ Nat.odd_iff.mpr wo)).2
    have lift : 16^d+1∣16^(reduced k)+1 := by
      rw [eq,pow_mul]
      simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (16^d) 1
    have dv := (exact_seed rp ord dp).trans lift
    have cap : reduced k<2^16 := by have := Nat.div_le_self k (Nat.gcd k smoothMultiplier); change k/_<_; omega
    simp only [scan,wo,bne_self_eq_false,Bool.false_or,beq_iff_eq,←rk]
    rw [Certs.Pratt.modPow_correct _ _ _ _ rp.pos cap,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd dv
  · simp [scan]
    exact Or.inl (by omega)

theorem in_block {k start width : ℕ} {rows : List ℕ} (s : scan k=true)
    (lower : start≤k) (upper : k<start+width)
    (eq : (List.range width).filter (fun i => scan (start+i))=rows) : k-start∈rows := by
  rw [←eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa only [Nat.add_sub_of_le lower] using s⟩

theorem supplied {n a r : ℕ} (X : TwoData n a 5 29) (source : r∣2^a+1) : Signal n 2 r := by
  have pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect X.perfect,X.perfect.2.ne'⟩
  exact ⟨pf,by rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq,←X.exp2,add_comm 1];exact source⟩

end OMA.Fresh0510.FixedCutoff


/- Small Lucas primality certificates used by the supplier chains. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem p2 : Nat.Prime 2 := Certs.pr2

theorem p3 : Nat.Prime 3 := Certs.pr3

theorem p5 : Nat.Prime 5 := Certs.pr5

theorem p7 : Nat.Prime 7 := Certs.pr7

theorem p11 : Nat.Prime 11 := Certs.pr11

theorem p13 : Nat.Prime 13 := Certs.pr13

theorem p17 : Nat.Prime 17 := Certs.pr17

theorem p19 : Nat.Prime 19 := Certs.pr19

theorem p23 : Nat.Prime 23 := Certs.pr23

theorem p29 : Nat.Prime 29 := Certs.pr29

theorem p31 : Nat.Prime 31 := Certs.pr31

theorem p37 : Nat.Prime 37 := Certs.pr37

theorem p41 : Nat.Prime 41 := Certs.pr41

theorem p43 : Nat.Prime 43 := Certs.pr43

theorem p47 : Nat.Prime 47 := Certs.pr47

theorem p53 : Nat.Prime 53 := Certs.pr53

theorem p59 : Nat.Prime 59 := Certs.pr59

theorem p61 : Nat.Prime 61 := CutPrimes.p61

theorem p67 : Nat.Prime 67 := Certs.pr67

theorem p71 : Nat.Prime 71 := Certs.pr71

theorem p73 : Nat.Prime 73 := Certs.pr73

theorem p79 : Nat.Prime 79 := Certs.pr79

theorem p83 : Nat.Prime 83 := Certs.pr83

theorem p89 : Nat.Prime 89 := Certs.pr89

theorem p97 : Nat.Prime 97 := Certs.pr97

theorem p101 : Nat.Prime 101 := Certs.pr101

theorem p107 : Nat.Prime 107 := by decide +kernel

theorem p109 : Nat.Prime 109 := Certs.pr109

theorem p113 : Nat.Prime 113 := Certs.pr113

theorem p127 : Nat.Prime 127 := Certs.pr127

theorem p131 : Nat.Prime 131 := by decide +kernel

theorem p137 : Nat.Prime 137 := Certs.pr137

theorem p139 : Nat.Prime 139 := Certs.pr139

theorem p151 : Nat.Prime 151 := Certs.pr151

theorem p157 : Nat.Prime 157 := Certs.pr157

theorem p163 : Nat.Prime 163 := Certs.pr163

theorem p167 : Nat.Prime 167 := CutPrimes.p167

theorem p179 : Nat.Prime 179 := Certs.pr179

theorem p181 : Nat.Prime 181 := Certs.pr181

theorem p191 : Nat.Prime 191 := by decide +kernel

theorem p197 : Nat.Prime 197 := Certs.pr197

theorem p199 : Nat.Prime 199 := by decide +kernel

theorem p211 : Nat.Prime 211 := by decide +kernel

theorem p227 : Nat.Prime 227 := Certs.pr227

theorem p229 : Nat.Prime 229 := CutPrimes.p229

theorem p233 : Nat.Prime 233 := Certs.pr233

theorem p239 : Nat.Prime 239 := by decide +kernel

theorem p241 : Nat.Prime 241 := Certs.pr241

theorem p251 : Nat.Prime 251 := Certs.pr251

theorem p257 : Nat.Prime 257 := Certs.pr257

theorem p263 : Nat.Prime 263 := CutPrimes.p263

theorem p277 : Nat.Prime 277 := Certs.pr277

theorem p283 : Nat.Prime 283 := by decide +kernel

theorem p293 : Nat.Prime 293 := Certs.pr293

theorem p307 : Nat.Prime 307 := Certs.pr307

theorem p311 : Nat.Prime 311 := CutPrimes.p311

theorem p313 : Nat.Prime 313 := by decide +kernel

theorem p317 : Nat.Prime 317 := CutPrimes.p317

theorem p331 : Nat.Prime 331 := by decide +kernel

theorem p337 : Nat.Prime 337 := Certs.pr337

theorem p347 : Nat.Prime 347 := Certs.pr347

theorem p349 : Nat.Prime 349 := Certs.pr349

theorem p353 : Nat.Prime 353 := Certs.pr353

theorem p367 : Nat.Prime 367 := by decide +kernel

theorem p373 : Nat.Prime 373 := by decide +kernel

theorem p379 : Nat.Prime 379 := Certs.pr379

theorem p389 : Nat.Prime 389 := CutPrimes.p389

theorem p397 : Nat.Prime 397 := Certs.pr397

theorem p401 : Nat.Prime 401 := by decide +kernel

theorem p409 : Nat.Prime 409 := by decide +kernel

theorem p421 : Nat.Prime 421 := CutPrimes.p421

theorem p431 : Nat.Prime 431 := CutPrimes.p431

theorem p433 : Nat.Prime 433 := CutPrimes.p433

theorem p439 : Nat.Prime 439 := by decide +kernel

theorem p443 : Nat.Prime 443 := CutPrimes.p443

theorem p449 : Nat.Prime 449 := Certs.pr449

theorem p457 : Nat.Prime 457 := by decide +kernel

theorem p463 : Nat.Prime 463 := by decide +kernel

theorem p467 : Nat.Prime 467 := by decide +kernel

theorem p479 : Nat.Prime 479 := by decide +kernel

theorem p503 : Nat.Prime 503 := by decide +kernel

theorem p509 : Nat.Prime 509 := by decide +kernel

theorem p557 : Nat.Prime 557 := by decide +kernel

theorem p563 : Nat.Prime 563 := by decide +kernel

theorem p587 : Nat.Prime 587 := by decide +kernel

theorem p599 : Nat.Prime 599 := by decide +kernel

theorem p601 : Nat.Prime 601 := by decide +kernel

theorem p619 : Nat.Prime 619 := by decide +kernel

theorem p641 : Nat.Prime 641 := Certs.pr641

theorem p643 : Nat.Prime 643 := by decide +kernel

theorem p653 : Nat.Prime 653 := by decide +kernel

theorem p661 : Nat.Prime 661 := by decide +kernel

theorem p677 : Nat.Prime 677 := Certs.pr677

theorem p683 : Nat.Prime 683 := Certs.pr683

theorem p691 : Nat.Prime 691 := Certs.pr691

theorem p701 : Nat.Prime 701 := by decide +kernel

theorem p719 : Nat.Prime 719 := by decide +kernel

theorem p727 : Nat.Prime 727 := CutPrimes.p727

theorem p733 : Nat.Prime 733 := by decide +kernel

theorem p739 : Nat.Prime 739 := by decide +kernel

theorem p751 : Nat.Prime 751 := by decide +kernel

theorem p787 : Nat.Prime 787 := Certs.pr787

theorem p797 : Nat.Prime 797 := by decide +kernel

theorem p811 : Nat.Prime 811 := by decide +kernel

theorem p827 : Nat.Prime 827 := Certs.pr827

theorem p829 : Nat.Prime 829 := by decide +kernel

theorem p853 : Nat.Prime 853 := by decide +kernel

theorem p881 : Nat.Prime 881 := by decide +kernel

theorem p883 : Nat.Prime 883 := by decide +kernel

theorem p887 : Nat.Prime 887 := by decide +kernel

theorem p911 : Nat.Prime 911 := by decide +kernel

theorem p941 : Nat.Prime 941 := by decide +kernel

theorem p947 : Nat.Prime 947 := by decide +kernel

theorem p967 : Nat.Prime 967 := Certs.pr967

theorem p983 : Nat.Prime 983 := by decide +kernel

theorem p991 : Nat.Prime 991 := by decide +kernel

theorem p1009 : Nat.Prime 1009 := by decide +kernel

theorem p1019 : Nat.Prime 1019 := CutPrimes.p1019

theorem p1021 : Nat.Prime 1021 := by decide +kernel

theorem p1051 : Nat.Prime 1051 := by decide +kernel

theorem p1061 : Nat.Prime 1061 := by decide +kernel

theorem p1091 : Nat.Prime 1091 := CutPrimes.p1091

theorem p1109 : Nat.Prime 1109 := by decide +kernel

theorem p1117 : Nat.Prime 1117 := by decide +kernel

theorem p1129 : Nat.Prime 1129 := by decide +kernel

theorem p1163 : Nat.Prime 1163 := by decide +kernel

theorem p1171 : Nat.Prime 1171 := by decide +kernel

theorem p1201 : Nat.Prime 1201 := by decide +kernel

theorem p1217 : Nat.Prime 1217 := Certs.pr1217

theorem p1237 : Nat.Prime 1237 := Certs.pr1237

theorem p1259 : Nat.Prime 1259 := by decide +kernel

theorem p1279 : Nat.Prime 1279 := by decide +kernel

theorem p1283 : Nat.Prime 1283 := CutPrimes.p1283

theorem p1297 : Nat.Prime 1297 := by decide +kernel

theorem p1301 : Nat.Prime 1301 := Certs.pr1301

theorem p1319 : Nat.Prime 1319 := by decide +kernel

theorem p1321 : Nat.Prime 1321 := by decide +kernel

theorem p1367 : Nat.Prime 1367 := by decide +kernel

theorem p1373 : Nat.Prime 1373 := by decide +kernel

theorem p1409 : Nat.Prime 1409 := by decide +kernel

theorem p1423 : Nat.Prime 1423 := by decide +kernel

theorem p1439 : Nat.Prime 1439 := by decide +kernel

theorem p1453 : Nat.Prime 1453 := by decide +kernel

theorem p1459 : Nat.Prime 1459 := by decide +kernel

theorem p1471 : Nat.Prime 1471 := by decide +kernel

theorem p1553 : Nat.Prime 1553 := by decide +kernel

theorem p1567 : Nat.Prime 1567 := by decide +kernel

theorem p1583 : Nat.Prime 1583 := by decide +kernel

theorem p1607 : Nat.Prime 1607 := by decide +kernel

theorem p1609 : Nat.Prime 1609 := by decide +kernel

theorem p1613 : Nat.Prime 1613 := by decide +kernel

theorem p1721 : Nat.Prime 1721 := by decide +kernel

theorem p1753 : Nat.Prime 1753 := by decide +kernel

theorem p1777 : Nat.Prime 1777 := CutPrimes.p1777

theorem p1811 : Nat.Prime 1811 := by decide +kernel

theorem p1889 : Nat.Prime 1889 := Certs.pr1889

theorem p1931 : Nat.Prime 1931 := by decide +kernel

theorem p1933 : Nat.Prime 1933 := by decide +kernel

theorem p1949 : Nat.Prime 1949 := by decide +kernel

theorem p2003 : Nat.Prime 2003 := by decide +kernel

theorem p2027 : Nat.Prime 2027 := by decide +kernel

theorem p2029 : Nat.Prime 2029 := by decide +kernel

theorem p2087 : Nat.Prime 2087 := by decide +kernel

theorem p2099 : Nat.Prime 2099 := by decide +kernel

theorem p2207 : Nat.Prime 2207 := by decide +kernel

theorem p2213 : Nat.Prime 2213 := Certs.pr2213

theorem p2221 : Nat.Prime 2221 := by decide +kernel

theorem p2269 : Nat.Prime 2269 := CutPrimes.p2269

theorem p2287 : Nat.Prime 2287 := by decide +kernel

theorem p2293 : Nat.Prime 2293 := by decide +kernel

theorem p2339 : Nat.Prime 2339 := CutPrimes.p2339

theorem p2351 : Nat.Prime 2351 := by decide +kernel

theorem p2677 : Nat.Prime 2677 := by decide +kernel

theorem p2797 : Nat.Prime 2797 := by decide +kernel

theorem p2819 : Nat.Prime 2819 := CutPrimes.p2819

theorem p2879 : Nat.Prime 2879 := by decide +kernel

theorem p2897 : Nat.Prime 2897 := Certs.pr2897

theorem p2903 : Nat.Prime 2903 := by decide +kernel

theorem p2939 : Nat.Prime 2939 := by decide +kernel

theorem p3041 : Nat.Prime 3041 := by
  apply Certs.Pratt.certify 3041 3 12 [2,2,2,2,2,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,19]:List ℕ), z=2 ∨ z=5 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p19
  · decide +kernel

theorem p3163 : Nat.Prime 3163 := by
  apply Certs.Pratt.certify 3163 3 12 [2,3,17,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,17,31]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17
    · exact p31
  · decide +kernel

theorem p3181 : Nat.Prime 3181 := Certs.pr3181

theorem p3187 : Nat.Prime 3187 := by
  apply Certs.Pratt.certify 3187 2 12 [2,3,3,3,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,59]:List ℕ), z=2 ∨ z=3 ∨ z=59 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p59
  · decide +kernel

theorem p3331 : Nat.Prime 3331 := by
  apply Certs.Pratt.certify 3331 3 12 [2,3,3,5,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,37]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=37 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p37
  · decide +kernel

theorem p3413 : Nat.Prime 3413 := by
  apply Certs.Pratt.certify 3413 2 12 [2,2,853] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,853]:List ℕ), z=2 ∨ z=853 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p853
  · decide +kernel

theorem p3449 : Nat.Prime 3449 := by
  apply Certs.Pratt.certify 3449 3 12 [2,2,2,431] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,431]:List ℕ), z=2 ∨ z=431 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p431
  · decide +kernel

theorem p3547 : Nat.Prime 3547 := by
  apply Certs.Pratt.certify 3547 2 12 [2,3,3,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,197]:List ℕ), z=2 ∨ z=3 ∨ z=197 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p197
  · decide +kernel

theorem p3557 : Nat.Prime 3557 := by
  apply Certs.Pratt.certify 3557 2 12 [2,2,7,127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,7,127]:List ℕ), z=2 ∨ z=7 ∨ z=127 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p127
  · decide +kernel

theorem p3581 : Nat.Prime 3581 := by
  apply Certs.Pratt.certify 3581 2 12 [2,2,5,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,179]:List ℕ), z=2 ∨ z=5 ∨ z=179 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p179
  · decide +kernel

theorem p3607 : Nat.Prime 3607 := by
  apply Certs.Pratt.certify 3607 5 12 [2,3,601] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,601]:List ℕ), z=2 ∨ z=3 ∨ z=601 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p601
  · decide +kernel

theorem p3623 : Nat.Prime 3623 := by
  apply Certs.Pratt.certify 3623 5 12 [2,1811] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,1811]:List ℕ), z=2 ∨ z=1811 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p1811
  · decide +kernel

theorem p3719 : Nat.Prime 3719 := by
  apply Certs.Pratt.certify 3719 7 12 [2,11,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,11,13,13]:List ℕ), z=2 ∨ z=11 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p13
  · decide +kernel

theorem p3769 : Nat.Prime 3769 := Certs.pr3769

theorem p3779 : Nat.Prime 3779 := by
  apply Certs.Pratt.certify 3779 2 12 [2,1889] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,1889]:List ℕ), z=2 ∨ z=1889 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p1889
  · decide +kernel

theorem p3889 : Nat.Prime 3889 := by
  apply Certs.Pratt.certify 3889 11 12 [2,2,2,2,3,3,3,3,3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,3,3,3]:List ℕ), z=2 ∨ z=3 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3
  · decide +kernel

theorem p3907 : Nat.Prime 3907 := by
  apply Certs.Pratt.certify 3907 2 12 [2,3,3,7,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,7,31]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p31
  · decide +kernel

theorem p4007 : Nat.Prime 4007 := by
  apply Certs.Pratt.certify 4007 5 12 [2,2003] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2003]:List ℕ), z=2 ∨ z=2003 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p2003
  · decide +kernel

theorem p4073 : Nat.Prime 4073 := by
  apply Certs.Pratt.certify 4073 3 12 [2,2,2,509] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,509]:List ℕ), z=2 ∨ z=509 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p509
  · decide +kernel

theorem p4093 : Nat.Prime 4093 := by
  apply Certs.Pratt.certify 4093 2 12 [2,2,3,11,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,11,31]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p31
  · decide +kernel

theorem p4211 : Nat.Prime 4211 := CutPrimes.p4211

theorem p4409 : Nat.Prime 4409 := by
  apply Certs.Pratt.certify 4409 3 13 [2,2,2,19,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,19,29]:List ℕ), z=2 ∨ z=19 ∨ z=29 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p19
    · exact p29
  · decide +kernel

theorem p4451 : Nat.Prime 4451 := by
  apply Certs.Pratt.certify 4451 2 13 [2,5,5,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,89]:List ℕ), z=2 ∨ z=5 ∨ z=89 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p89
  · decide +kernel

theorem p4463 : Nat.Prime 4463 := by
  apply Certs.Pratt.certify 4463 5 13 [2,23,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,23,97]:List ℕ), z=2 ∨ z=23 ∨ z=97 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p23
    · exact p97
  · decide +kernel

theorem p4507 : Nat.Prime 4507 := by
  apply Certs.Pratt.certify 4507 2 13 [2,3,751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,751]:List ℕ), z=2 ∨ z=3 ∨ z=751 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p751
  · decide +kernel

theorem p4733 : Nat.Prime 4733 := by
  apply Certs.Pratt.certify 4733 5 13 [2,2,7,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,7,13,13]:List ℕ), z=2 ∨ z=7 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p13
  · decide +kernel

theorem p4943 : Nat.Prime 4943 := by
  apply Certs.Pratt.certify 4943 7 13 [2,7,353] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,7,353]:List ℕ), z=2 ∨ z=7 ∨ z=353 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p353
  · decide +kernel

theorem p5021 : Nat.Prime 5021 := by
  apply Certs.Pratt.certify 5021 3 13 [2,2,5,251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,251]:List ℕ), z=2 ∨ z=5 ∨ z=251 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p251
  · decide +kernel

theorem p5081 : Nat.Prime 5081 := by
  apply Certs.Pratt.certify 5081 3 13 [2,2,2,5,127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,127]:List ℕ), z=2 ∨ z=5 ∨ z=127 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p127
  · decide +kernel

theorem p5197 : Nat.Prime 5197 := by
  apply Certs.Pratt.certify 5197 7 13 [2,2,3,433] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,433]:List ℕ), z=2 ∨ z=3 ∨ z=433 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p433
  · decide +kernel

theorem p5209 : Nat.Prime 5209 := by
  apply Certs.Pratt.certify 5209 17 13 [2,2,2,3,7,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,7,31]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p31
  · decide +kernel

theorem p5297 : Nat.Prime 5297 := by
  apply Certs.Pratt.certify 5297 3 13 [2,2,2,2,331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,331]:List ℕ), z=2 ∨ z=331 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p331
  · decide +kernel

theorem p5303 : Nat.Prime 5303 := by
  apply Certs.Pratt.certify 5303 5 13 [2,11,241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,11,241]:List ℕ), z=2 ∨ z=11 ∨ z=241 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p241
  · decide +kernel

theorem p5333 : Nat.Prime 5333 := by
  apply Certs.Pratt.certify 5333 2 13 [2,2,31,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,31,43]:List ℕ), z=2 ∨ z=31 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p31
    · exact p43
  · decide +kernel

theorem p5347 : Nat.Prime 5347 := by
  apply Certs.Pratt.certify 5347 3 13 [2,3,3,3,3,3,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,11]:List ℕ), z=2 ∨ z=3 ∨ z=11 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
  · decide +kernel

theorem p5407 : Nat.Prime 5407 := by
  apply Certs.Pratt.certify 5407 3 13 [2,3,17,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,17,53]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=53 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17
    · exact p53
  · decide +kernel

theorem p5519 : Nat.Prime 5519 := by
  apply Certs.Pratt.certify 5519 13 13 [2,31,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,31,89]:List ℕ), z=2 ∨ z=31 ∨ z=89 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p31
    · exact p89
  · decide +kernel

theorem p5557 : Nat.Prime 5557 := by
  apply Certs.Pratt.certify 5557 2 13 [2,2,3,463] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,463]:List ℕ), z=2 ∨ z=3 ∨ z=463 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p463
  · decide +kernel

theorem p5659 : Nat.Prime 5659 := by
  apply Certs.Pratt.certify 5659 2 13 [2,3,23,41] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,23,41]:List ℕ), z=2 ∨ z=3 ∨ z=23 ∨ z=41 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p23
    · exact p41
  · decide +kernel

theorem p5689 : Nat.Prime 5689 := Certs.pr5689

theorem p6067 : Nat.Prime 6067 := by
  apply Certs.Pratt.certify 6067 2 13 [2,3,3,337] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,337]:List ℕ), z=2 ∨ z=3 ∨ z=337 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p337
  · decide +kernel

theorem p6203 : Nat.Prime 6203 := by
  apply Certs.Pratt.certify 6203 2 13 [2,7,443] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,7,443]:List ℕ), z=2 ∨ z=7 ∨ z=443 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p443
  · decide +kernel

theorem p6211 : Nat.Prime 6211 := by
  apply Certs.Pratt.certify 6211 2 13 [2,3,3,3,5,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,5,23]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=23 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p23
  · decide +kernel

theorem p6247 : Nat.Prime 6247 := by
  apply Certs.Pratt.certify 6247 5 13 [2,3,3,347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,347]:List ℕ), z=2 ∨ z=3 ∨ z=347 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p347
  · decide +kernel

theorem p6269 : Nat.Prime 6269 := by
  apply Certs.Pratt.certify 6269 2 13 [2,2,1567] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,1567]:List ℕ), z=2 ∨ z=1567 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p1567
  · decide +kernel

theorem p6299 : Nat.Prime 6299 := by
  apply Certs.Pratt.certify 6299 2 13 [2,47,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,47,67]:List ℕ), z=2 ∨ z=47 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p47
    · exact p67
  · decide +kernel

theorem p6367 : Nat.Prime 6367 := by
  apply Certs.Pratt.certify 6367 3 13 [2,3,1061] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,1061]:List ℕ), z=2 ∨ z=3 ∨ z=1061 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1061
  · decide +kernel

theorem p6373 : Nat.Prime 6373 := by
  apply Certs.Pratt.certify 6373 2 13 [2,2,3,3,3,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,59]:List ℕ), z=2 ∨ z=3 ∨ z=59 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p59
  · decide +kernel

theorem p6547 : Nat.Prime 6547 := by
  apply Certs.Pratt.certify 6547 2 13 [2,3,1091] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,1091]:List ℕ), z=2 ∨ z=3 ∨ z=1091 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1091
  · decide +kernel

theorem p6551 : Nat.Prime 6551 := by
  apply Certs.Pratt.certify 6551 17 13 [2,5,5,131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,131]:List ℕ), z=2 ∨ z=5 ∨ z=131 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p131
  · decide +kernel

theorem p6761 : Nat.Prime 6761 := by
  apply Certs.Pratt.certify 6761 3 13 [2,2,2,5,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,13,13]:List ℕ), z=2 ∨ z=5 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p13
  · decide +kernel

theorem p6899 : Nat.Prime 6899 := by
  apply Certs.Pratt.certify 6899 2 13 [2,3449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3449]:List ℕ), z=2 ∨ z=3449 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3449
  · decide +kernel

theorem p6991 : Nat.Prime 6991 := by
  apply Certs.Pratt.certify 6991 6 13 [2,3,5,233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,233]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=233 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p233
  · decide +kernel

theorem p7013 : Nat.Prime 7013 := by
  apply Certs.Pratt.certify 7013 2 13 [2,2,1753] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,1753]:List ℕ), z=2 ∨ z=1753 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p1753
  · decide +kernel

theorem p7247 : Nat.Prime 7247 := by
  apply Certs.Pratt.certify 7247 5 13 [2,3623] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3623]:List ℕ), z=2 ∨ z=3623 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3623
  · decide +kernel

theorem p7349 : Nat.Prime 7349 := by
  apply Certs.Pratt.certify 7349 2 13 [2,2,11,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,167]:List ℕ), z=2 ∨ z=11 ∨ z=167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p167
  · decide +kernel

theorem p7559 : Nat.Prime 7559 := by
  apply Certs.Pratt.certify 7559 13 13 [2,3779] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3779]:List ℕ), z=2 ∨ z=3779 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3779
  · decide +kernel

theorem p7639 : Nat.Prime 7639 := by
  apply Certs.Pratt.certify 7639 7 13 [2,3,19,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,19,67]:List ℕ), z=2 ∨ z=3 ∨ z=19 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p19
    · exact p67
  · decide +kernel

theorem p7699 : Nat.Prime 7699 := by
  apply Certs.Pratt.certify 7699 3 13 [2,3,1283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,1283]:List ℕ), z=2 ∨ z=3 ∨ z=1283 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1283
  · decide +kernel

theorem p7919 : Nat.Prime 7919 := by
  apply Certs.Pratt.certify 7919 7 13 [2,37,107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,37,107]:List ℕ), z=2 ∨ z=37 ∨ z=107 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p37
    · exact p107
  · decide +kernel

theorem p7927 : Nat.Prime 7927 := by
  apply Certs.Pratt.certify 7927 3 13 [2,3,1321] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,1321]:List ℕ), z=2 ∨ z=3 ∨ z=1321 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1321
  · decide +kernel

theorem p8147 : Nat.Prime 8147 := by
  apply Certs.Pratt.certify 8147 2 13 [2,4073] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,4073]:List ℕ), z=2 ∨ z=4073 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p4073
  · decide +kernel

theorem p8237 : Nat.Prime 8237 := by
  apply Certs.Pratt.certify 8237 2 14 [2,2,29,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,29,71]:List ℕ), z=2 ∨ z=29 ∨ z=71 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p29
    · exact p71
  · decide +kernel

theorem p8243 : Nat.Prime 8243 := by
  apply Certs.Pratt.certify 8243 2 14 [2,13,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,317]:List ℕ), z=2 ∨ z=13 ∨ z=317 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p317
  · decide +kernel

theorem p8293 : Nat.Prime 8293 := by
  apply Certs.Pratt.certify 8293 2 14 [2,2,3,691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,691]:List ℕ), z=2 ∨ z=3 ∨ z=691 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p691
  · decide +kernel

theorem p8329 : Nat.Prime 8329 := by
  apply Certs.Pratt.certify 8329 7 14 [2,2,2,3,347] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,347]:List ℕ), z=2 ∨ z=3 ∨ z=347 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p347
  · decide +kernel

theorem p8713 : Nat.Prime 8713 := by
  apply Certs.Pratt.certify 8713 5 14 [2,2,2,3,3,11,11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,11,11]:List ℕ), z=2 ∨ z=3 ∨ z=11 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
  · decide +kernel

theorem p9157 : Nat.Prime 9157 := by
  apply Certs.Pratt.certify 9157 6 14 [2,2,3,7,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,7,109]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p109
  · decide +kernel

theorem p9413 : Nat.Prime 9413 := by
  apply Certs.Pratt.certify 9413 3 14 [2,2,13,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,13,181]:List ℕ), z=2 ∨ z=13 ∨ z=181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p181
  · decide +kernel

theorem p9491 : Nat.Prime 9491 := by
  apply Certs.Pratt.certify 9491 2 14 [2,5,13,73] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,13,73]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=73 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p13
    · exact p73
  · decide +kernel

theorem p9859 : Nat.Prime 9859 := by
  apply Certs.Pratt.certify 9859 2 14 [2,3,31,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,31,53]:List ℕ), z=2 ∨ z=3 ∨ z=31 ∨ z=53 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p31
    · exact p53
  · decide +kernel

theorem p10039 : Nat.Prime 10039 := by
  apply Certs.Pratt.certify 10039 3 14 [2,3,7,239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,239]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=239 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p239
  · decide +kernel

theorem p10163 : Nat.Prime 10163 := by
  apply Certs.Pratt.certify 10163 2 14 [2,5081] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5081]:List ℕ), z=2 ∨ z=5081 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p5081
  · decide +kernel

theorem p10667 : Nat.Prime 10667 := by
  apply Certs.Pratt.certify 10667 2 14 [2,5333] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5333]:List ℕ), z=2 ∨ z=5333 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p5333
  · decide +kernel

theorem p10709 : Nat.Prime 10709 := by
  apply Certs.Pratt.certify 10709 2 14 [2,2,2677] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2677]:List ℕ), z=2 ∨ z=2677 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p2677
  · decide +kernel

theorem p11261 : Nat.Prime 11261 := by
  apply Certs.Pratt.certify 11261 2 14 [2,2,5,563] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,563]:List ℕ), z=2 ∨ z=5 ∨ z=563 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p563
  · decide +kernel

theorem p11317 : Nat.Prime 11317 := by
  apply Certs.Pratt.certify 11317 2 14 [2,2,3,23,41] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,23,41]:List ℕ), z=2 ∨ z=3 ∨ z=23 ∨ z=41 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p23
    · exact p41
  · decide +kernel

theorem p11953 : Nat.Prime 11953 := Certs.pr11953

theorem p12479 : Nat.Prime 12479 := by
  apply Certs.Pratt.certify 12479 23 14 [2,17,367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,17,367]:List ℕ), z=2 ∨ z=17 ∨ z=367 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p367
  · decide +kernel

theorem p13327 : Nat.Prime 13327 := by
  apply Certs.Pratt.certify 13327 3 14 [2,3,2221] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,2221]:List ℕ), z=2 ∨ z=3 ∨ z=2221 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p2221
  · decide +kernel

theorem p14369 : Nat.Prime 14369 := by
  apply Certs.Pratt.certify 14369 3 14 [2,2,2,2,2,449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,449]:List ℕ), z=2 ∨ z=449 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p449
  · decide +kernel

theorem p14897 : Nat.Prime 14897 := by
  apply Certs.Pratt.certify 14897 3 14 [2,2,2,2,7,7,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,7,7,19]:List ℕ), z=2 ∨ z=7 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p19
  · decide +kernel

theorem p15077 : Nat.Prime 15077 := by
  apply Certs.Pratt.certify 15077 2 14 [2,2,3769] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3769]:List ℕ), z=2 ∨ z=3769 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3769
  · decide +kernel

theorem p15629 : Nat.Prime 15629 := by
  apply Certs.Pratt.certify 15629 2 14 [2,2,3907] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3907]:List ℕ), z=2 ∨ z=3907 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p3907
  · decide +kernel

theorem p16097 : Nat.Prime 16097 := by
  apply Certs.Pratt.certify 16097 3 14 [2,2,2,2,2,503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,503]:List ℕ), z=2 ∨ z=503 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p503
  · decide +kernel

theorem p16427 : Nat.Prime 16427 := by
  apply Certs.Pratt.certify 16427 2 15 [2,43,191] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,43,191]:List ℕ), z=2 ∨ z=43 ∨ z=191 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p43
    · exact p191
  · decide +kernel

theorem p17317 : Nat.Prime 17317 := by
  apply Certs.Pratt.certify 17317 2 15 [2,2,3,3,13,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,13,37]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=37 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
    · exact p37
  · decide +kernel

theorem p17477 : Nat.Prime 17477 := by
  apply Certs.Pratt.certify 17477 2 15 [2,2,17,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,17,257]:List ℕ), z=2 ∨ z=17 ∨ z=257 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p257
  · decide +kernel

theorem p17657 : Nat.Prime 17657 := by
  apply Certs.Pratt.certify 17657 3 15 [2,2,2,2207] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2207]:List ℕ), z=2 ∨ z=2207 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p2207
  · decide +kernel

theorem p17981 : Nat.Prime 17981 := by
  apply Certs.Pratt.certify 17981 2 15 [2,2,5,29,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,29,31]:List ℕ), z=2 ∨ z=5 ∨ z=29 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p29
    · exact p31
  · decide +kernel

theorem p18539 : Nat.Prime 18539 := by
  apply Certs.Pratt.certify 18539 6 15 [2,13,23,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,23,31]:List ℕ), z=2 ∨ z=13 ∨ z=23 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p23
    · exact p31
  · decide +kernel

theorem p18661 : Nat.Prime 18661 := by
  apply Certs.Pratt.certify 18661 10 15 [2,2,3,5,311] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,311]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=311 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p311
  · decide +kernel

theorem p18701 : Nat.Prime 18701 := by
  apply Certs.Pratt.certify 18701 2 15 [2,2,5,5,11,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,5,11,17]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p11
    · exact p17
  · decide +kernel

theorem p19087 : Nat.Prime 19087 := by
  apply Certs.Pratt.certify 19087 19 15 [2,3,3181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3181]:List ℕ), z=2 ∨ z=3 ∨ z=3181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p3181
  · decide +kernel

theorem p19249 : Nat.Prime 19249 := by
  apply Certs.Pratt.certify 19249 7 15 [2,2,2,2,3,401] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,401]:List ℕ), z=2 ∨ z=3 ∨ z=401 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p401
  · decide +kernel

theorem p19709 : Nat.Prime 19709 := by
  apply Certs.Pratt.certify 19709 2 15 [2,2,13,379] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,13,379]:List ℕ), z=2 ∨ z=13 ∨ z=379 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p379
  · decide +kernel

theorem p20269 : Nat.Prime 20269 := by
  apply Certs.Pratt.certify 20269 2 15 [2,2,3,3,563] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,563]:List ℕ), z=2 ∨ z=3 ∨ z=563 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p563
  · decide +kernel

theorem p20753 : Nat.Prime 20753 := by
  apply Certs.Pratt.certify 20753 3 15 [2,2,2,2,1297] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,1297]:List ℕ), z=2 ∨ z=1297 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p1297
  · decide +kernel

theorem p21019 : Nat.Prime 21019 := by
  apply Certs.Pratt.certify 21019 2 15 [2,3,31,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,31,113]:List ℕ), z=2 ∨ z=3 ∨ z=31 ∨ z=113 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p31
    · exact p113
  · decide +kernel

theorem p21211 : Nat.Prime 21211 := CutPrimes.p21211

theorem p21419 : Nat.Prime 21419 := by
  apply Certs.Pratt.certify 21419 2 15 [2,10709] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,10709]:List ℕ), z=2 ∨ z=10709 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p10709
  · decide +kernel

theorem p21589 : Nat.Prime 21589 := by
  apply Certs.Pratt.certify 21589 2 15 [2,2,3,7,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,7,257]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=257 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p257
  · decide +kernel

theorem p22037 : Nat.Prime 22037 := by
  apply Certs.Pratt.certify 22037 2 15 [2,2,7,787] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,7,787]:List ℕ), z=2 ∨ z=7 ∨ z=787 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p787
  · decide +kernel

theorem p22369 : Nat.Prime 22369 := by
  apply Certs.Pratt.certify 22369 11 15 [2,2,2,2,2,3,233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,233]:List ℕ), z=2 ∨ z=3 ∨ z=233 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p233
  · decide +kernel

theorem p22447 : Nat.Prime 22447 := by
  apply Certs.Pratt.certify 22447 3 15 [2,3,3,29,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,29,43]:List ℕ), z=2 ∨ z=3 ∨ z=29 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p29
    · exact p43
  · decide +kernel

theorem p23333 : Nat.Prime 23333 := by
  apply Certs.Pratt.certify 23333 2 15 [2,2,19,307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,19,307]:List ℕ), z=2 ∨ z=19 ∨ z=307 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p19
    · exact p307
  · decide +kernel

theorem p23497 : Nat.Prime 23497 := by
  apply Certs.Pratt.certify 23497 5 15 [2,2,2,3,11,89] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,11,89]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=89 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p89
  · decide +kernel

theorem p23509 : Nat.Prime 23509 := by
  apply Certs.Pratt.certify 23509 2 15 [2,2,3,3,653] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,653]:List ℕ), z=2 ∨ z=3 ∨ z=653 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p653
  · decide +kernel

theorem p25469 : Nat.Prime 25469 := by
  apply Certs.Pratt.certify 25469 2 15 [2,2,6367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,6367]:List ℕ), z=2 ∨ z=6367 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p6367
  · decide +kernel

theorem p26189 : Nat.Prime 26189 := by
  apply Certs.Pratt.certify 26189 2 15 [2,2,6547] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,6547]:List ℕ), z=2 ∨ z=6547 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p6547
  · decide +kernel

theorem p26431 : Nat.Prime 26431 := by
  apply Certs.Pratt.certify 26431 3 15 [2,3,5,881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,881]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=881 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p881
  · decide +kernel

theorem p26759 : Nat.Prime 26759 := by
  apply Certs.Pratt.certify 26759 13 15 [2,17,787] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,17,787]:List ℕ), z=2 ∨ z=17 ∨ z=787 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p787
  · decide +kernel

theorem p27487 : Nat.Prime 27487 := by
  apply Certs.Pratt.certify 27487 3 15 [2,3,3,3,509] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,509]:List ℕ), z=2 ∨ z=3 ∨ z=509 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p509
  · decide +kernel

theorem p27809 : Nat.Prime 27809 := by
  apply Certs.Pratt.certify 27809 3 15 [2,2,2,2,2,11,79] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,11,79]:List ℕ), z=2 ∨ z=11 ∨ z=79 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p11
    · exact p79
  · decide +kernel

theorem p28447 : Nat.Prime 28447 := by
  apply Certs.Pratt.certify 28447 3 15 [2,3,11,431] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,431]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=431 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p431
  · decide +kernel

theorem p29209 : Nat.Prime 29209 := by
  apply Certs.Pratt.certify 29209 7 15 [2,2,2,3,1217] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,1217]:List ℕ), z=2 ∨ z=3 ∨ z=1217 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1217
  · decide +kernel

theorem p33713 : Nat.Prime 33713 := by
  apply Certs.Pratt.certify 33713 3 16 [2,2,2,2,7,7,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,7,7,43]:List ℕ), z=2 ∨ z=7 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p43
  · decide +kernel

theorem p34421 : Nat.Prime 34421 := by
  apply Certs.Pratt.certify 34421 2 16 [2,2,5,1721] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,1721]:List ℕ), z=2 ∨ z=5 ∨ z=1721 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p1721
  · decide +kernel

theorem p34549 : Nat.Prime 34549 := by
  apply Certs.Pratt.certify 34549 2 16 [2,2,3,2879] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,2879]:List ℕ), z=2 ∨ z=3 ∨ z=2879 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p2879
  · decide +kernel

theorem p35677 : Nat.Prime 35677 := by
  apply Certs.Pratt.certify 35677 2 16 [2,2,3,3,991] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,991]:List ℕ), z=2 ∨ z=3 ∨ z=991 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p991
  · decide +kernel

theorem p35837 : Nat.Prime 35837 := by
  apply Certs.Pratt.certify 35837 2 16 [2,2,17,17,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,17,17,31]:List ℕ), z=2 ∨ z=17 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p31
  · decide +kernel

theorem p36629 : Nat.Prime 36629 := by
  apply Certs.Pratt.certify 36629 2 16 [2,2,9157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,9157]:List ℕ), z=2 ∨ z=9157 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p9157
  · decide +kernel

theorem p37253 : Nat.Prime 37253 := by
  apply Certs.Pratt.certify 37253 2 16 [2,2,67,139] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,67,139]:List ℕ), z=2 ∨ z=67 ∨ z=139 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p67
    · exact p139
  · decide +kernel

theorem p37307 : Nat.Prime 37307 := by
  apply Certs.Pratt.certify 37307 2 16 [2,23,811] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,23,811]:List ℕ), z=2 ∨ z=23 ∨ z=811 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p23
    · exact p811
  · decide +kernel

theorem p37567 : Nat.Prime 37567 := by
  apply Certs.Pratt.certify 37567 3 16 [2,3,3,2087] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,2087]:List ℕ), z=2 ∨ z=3 ∨ z=2087 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p2087
  · decide +kernel

theorem p38447 : Nat.Prime 38447 := by
  apply Certs.Pratt.certify 38447 5 16 [2,47,409] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,47,409]:List ℕ), z=2 ∨ z=47 ∨ z=409 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p47
    · exact p409
  · decide +kernel

theorem p38569 : Nat.Prime 38569 := by
  apply Certs.Pratt.certify 38569 14 16 [2,2,2,3,1607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,1607]:List ℕ), z=2 ∨ z=3 ∨ z=1607 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1607
  · decide +kernel

theorem p39103 : Nat.Prime 39103 := by
  apply Certs.Pratt.certify 39103 5 16 [2,3,7,7,7,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,7,7,19]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p19
  · decide +kernel

theorem p39217 : Nat.Prime 39217 := by
  apply Certs.Pratt.certify 39217 7 16 [2,2,2,2,3,19,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,19,43]:List ℕ), z=2 ∨ z=3 ∨ z=19 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p19
    · exact p43
  · decide +kernel

theorem p40841 : Nat.Prime 40841 := by
  apply Certs.Pratt.certify 40841 3 16 [2,2,2,5,1021] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,1021]:List ℕ), z=2 ∨ z=5 ∨ z=1021 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p1021
  · decide +kernel

theorem p41141 : Nat.Prime 41141 := by
  apply Certs.Pratt.certify 41141 2 16 [2,2,5,11,11,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,11,11,17]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p11
    · exact p17
  · decide +kernel

theorem p41507 : Nat.Prime 41507 := by
  apply Certs.Pratt.certify 41507 2 16 [2,20753] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,20753]:List ℕ), z=2 ∨ z=20753 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p20753
  · decide +kernel

theorem p41737 : Nat.Prime 41737 := by
  apply Certs.Pratt.certify 41737 5 16 [2,2,2,3,37,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,37,47]:List ℕ), z=2 ∨ z=3 ∨ z=37 ∨ z=47 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p37
    · exact p47
  · decide +kernel

theorem p41947 : Nat.Prime 41947 := by
  apply Certs.Pratt.certify 41947 5 16 [2,3,6991] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,6991]:List ℕ), z=2 ∨ z=3 ∨ z=6991 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p6991
  · decide +kernel

theorem p42649 : Nat.Prime 42649 := by
  apply Certs.Pratt.certify 42649 11 16 [2,2,2,3,1777] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,1777]:List ℕ), z=2 ∨ z=3 ∨ z=1777 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1777
  · decide +kernel

theorem p44893 : Nat.Prime 44893 := by
  apply Certs.Pratt.certify 44893 5 16 [2,2,3,3,29,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,29,43]:List ℕ), z=2 ∨ z=3 ∨ z=29 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p29
    · exact p43
  · decide +kernel

theorem p46901 : Nat.Prime 46901 := by
  apply Certs.Pratt.certify 46901 11 16 [2,2,5,5,7,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,5,7,67]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p7
    · exact p67
  · decide +kernel

theorem p47017 : Nat.Prime 47017 := by
  apply Certs.Pratt.certify 47017 7 16 [2,2,2,3,3,653] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,653]:List ℕ), z=2 ∨ z=3 ∨ z=653 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p653
  · decide +kernel

theorem p48677 : Nat.Prime 48677 := by
  apply Certs.Pratt.certify 48677 2 16 [2,2,43,283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,43,283]:List ℕ), z=2 ∨ z=43 ∨ z=283 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p43
    · exact p283
  · decide +kernel

theorem p48857 : Nat.Prime 48857 := by
  apply Certs.Pratt.certify 48857 3 16 [2,2,2,31,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,31,197]:List ℕ), z=2 ∨ z=31 ∨ z=197 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p31
    · exact p197
  · decide +kernel

theorem p48883 : Nat.Prime 48883 := by
  apply Certs.Pratt.certify 48883 2 16 [2,3,8147] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,8147]:List ℕ), z=2 ∨ z=3 ∨ z=8147 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p8147
  · decide +kernel

theorem p52379 : Nat.Prime 52379 := by
  apply Certs.Pratt.certify 52379 2 16 [2,26189] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,26189]:List ℕ), z=2 ∨ z=26189 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p26189
  · decide +kernel

theorem p56393 : Nat.Prime 56393 := by
  apply Certs.Pratt.certify 56393 3 16 [2,2,2,7,19,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,7,19,53]:List ℕ), z=2 ∨ z=7 ∨ z=19 ∨ z=53 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p7
    · exact p19
    · exact p53
  · decide +kernel

theorem p56893 : Nat.Prime 56893 := by
  apply Certs.Pratt.certify 56893 2 16 [2,2,3,11,431] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,11,431]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=431 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p431
  · decide +kernel

theorem p61471 : Nat.Prime 61471 := by
  apply Certs.Pratt.certify 61471 3 16 [2,3,3,5,683] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,683]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=683 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p683
  · decide +kernel

theorem p65551 : Nat.Prime 65551 := by
  apply Certs.Pratt.certify 65551 6 17 [2,3,5,5,19,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,5,19,23]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=19 ∨ z=23 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5
    · exact p19
    · exact p23
  · decide +kernel

theorem p67129 : Nat.Prime 67129 := by
  apply Certs.Pratt.certify 67129 7 17 [2,2,2,3,2797] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,2797]:List ℕ), z=2 ∨ z=3 ∨ z=2797 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p2797
  · decide +kernel

theorem p67427 : Nat.Prime 67427 := by
  apply Certs.Pratt.certify 67427 2 17 [2,33713] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,33713]:List ℕ), z=2 ∨ z=33713 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p33713
  · decide +kernel

theorem p67589 : Nat.Prime 67589 := by
  apply Certs.Pratt.certify 67589 2 17 [2,2,61,277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,61,277]:List ℕ), z=2 ∨ z=61 ∨ z=277 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p61
    · exact p277
  · decide +kernel

theorem p73259 : Nat.Prime 73259 := by
  apply Certs.Pratt.certify 73259 2 17 [2,36629] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,36629]:List ℕ), z=2 ∨ z=36629 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p36629
  · decide +kernel

theorem p74507 : Nat.Prime 74507 := by
  apply Certs.Pratt.certify 74507 2 17 [2,37253] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,37253]:List ℕ), z=2 ∨ z=37253 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p37253
  · decide +kernel

theorem p80651 : Nat.Prime 80651 := by
  apply Certs.Pratt.certify 80651 2 17 [2,5,5,1613] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,1613]:List ℕ), z=2 ∨ z=5 ∨ z=1613 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p1613
  · decide +kernel

theorem p84389 : Nat.Prime 84389 := by
  apply Certs.Pratt.certify 84389 2 17 [2,2,17,17,73] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,17,17,73]:List ℕ), z=2 ∨ z=17 ∨ z=73 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p17
    · exact p73
  · decide +kernel

theorem p94121 : Nat.Prime 94121 := by
  apply Certs.Pratt.certify 94121 3 17 [2,2,2,5,13,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,13,181]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p13
    · exact p181
  · decide +kernel

theorem p112207 : Nat.Prime 112207 := by
  apply Certs.Pratt.certify 112207 5 17 [2,3,18701] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,18701]:List ℕ), z=2 ∨ z=3 ∨ z=18701 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p18701
  · decide +kernel

theorem p119237 : Nat.Prime 119237 := by
  apply Certs.Pratt.certify 119237 2 17 [2,2,13,2293] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,13,2293]:List ℕ), z=2 ∨ z=13 ∨ z=2293 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p2293
  · decide +kernel

theorem p127447 : Nat.Prime 127447 := by
  apply Certs.Pratt.certify 127447 3 17 [2,3,11,1931] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,1931]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=1931 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p1931
  · decide +kernel

theorem p129769 : Nat.Prime 129769 := by
  apply Certs.Pratt.certify 129769 7 17 [2,2,2,3,5407] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,5407]:List ℕ), z=2 ∨ z=3 ∨ z=5407 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5407
  · decide +kernel

theorem p130447 : Nat.Prime 130447 := by
  apply Certs.Pratt.certify 130447 3 17 [2,3,3,7247] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,7247]:List ℕ), z=2 ∨ z=3 ∨ z=7247 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7247
  · decide +kernel

theorem p134047 : Nat.Prime 134047 := by
  apply Certs.Pratt.certify 134047 6 18 [2,3,3,11,677] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,11,677]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=677 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p677
  · decide +kernel

theorem p136537 : Nat.Prime 136537 := by
  apply Certs.Pratt.certify 136537 5 18 [2,2,2,3,5689] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,5689]:List ℕ), z=2 ∨ z=3 ∨ z=5689 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5689
  · decide +kernel

theorem p140929 : Nat.Prime 140929 := by
  apply Certs.Pratt.certify 140929 7 18 [2,2,2,2,2,2,2,3,367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,3,367]:List ℕ), z=2 ∨ z=3 ∨ z=367 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p367
  · decide +kernel

theorem p155381 : Nat.Prime 155381 := by
  apply Certs.Pratt.certify 155381 2 18 [2,2,5,17,457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,17,457]:List ℕ), z=2 ∨ z=5 ∨ z=17 ∨ z=457 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p5
    · exact p17
    · exact p457
  · decide +kernel

theorem p162917 : Nat.Prime 162917 := by
  apply Certs.Pratt.certify 162917 2 18 [2,2,13,13,241] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,13,13,241]:List ℕ), z=2 ∨ z=13 ∨ z=241 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p13
    · exact p241
  · decide +kernel

theorem p166949 : Nat.Prime 166949 := by
  apply Certs.Pratt.certify 166949 2 18 [2,2,41737] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,41737]:List ℕ), z=2 ∨ z=41737 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact p2
    · exact p41737
  · decide +kernel

theorem p184777 : Nat.Prime 184777 := by
  apply Certs.Pratt.certify 184777 7 18 [2,2,2,3,7699] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,7699]:List ℕ), z=2 ∨ z=3 ∨ z=7699 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7699
  · decide +kernel

theorem p192173 : Nat.Prime 192173 := by
  apply Certs.Pratt.certify 192173 2 18 [2,2,107,449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,107,449]:List ℕ), z=2 ∨ z=107 ∨ z=449 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p107
    · exact p449
  · decide +kernel

theorem p197689 : Nat.Prime 197689 := by
  apply Certs.Pratt.certify 197689 19 18 [2,2,2,3,8237] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,8237]:List ℕ), z=2 ∨ z=3 ∨ z=8237 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p8237
  · decide +kernel

theorem p210097 : Nat.Prime 210097 := by
  apply Certs.Pratt.certify 210097 5 18 [2,2,2,2,3,3,1459] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,1459]:List ℕ), z=2 ∨ z=3 ∨ z=1459 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p1459
  · decide +kernel

theorem p272737 : Nat.Prime 272737 := by
  apply Certs.Pratt.certify 272737 5 19 [2,2,2,2,2,3,3,947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,3,947]:List ℕ), z=2 ∨ z=3 ∨ z=947 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p947
  · decide +kernel

theorem p291217 : Nat.Prime 291217 := by
  apply Certs.Pratt.certify 291217 7 19 [2,2,2,2,3,6067] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,6067]:List ℕ), z=2 ∨ z=3 ∨ z=6067 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p6067
  · decide +kernel

theorem p319849 : Nat.Prime 319849 := by
  apply Certs.Pratt.certify 319849 11 19 [2,2,2,3,13327] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,13327]:List ℕ), z=2 ∨ z=3 ∨ z=13327 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13327
  · decide +kernel

theorem p321109 : Nat.Prime 321109 := by
  apply Certs.Pratt.certify 321109 2 19 [2,2,3,26759] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,26759]:List ℕ), z=2 ∨ z=3 ∨ z=26759 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p26759
  · decide +kernel

theorem p344857 : Nat.Prime 344857 := by
  apply Certs.Pratt.certify 344857 5 19 [2,2,2,3,14369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,14369]:List ℕ), z=2 ∨ z=3 ∨ z=14369 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p14369
  · decide +kernel

theorem p375049 : Nat.Prime 375049 := by
  apply Certs.Pratt.certify 375049 7 19 [2,2,2,3,3,5209] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,5209]:List ℕ), z=2 ∨ z=3 ∨ z=5209 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p5209
  · decide +kernel

theorem p386329 : Nat.Prime 386329 := by
  apply Certs.Pratt.certify 386329 7 19 [2,2,2,3,16097] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,16097]:List ℕ), z=2 ∨ z=3 ∨ z=16097 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p16097
  · decide +kernel

theorem p394249 : Nat.Prime 394249 := by
  apply Certs.Pratt.certify 394249 13 19 [2,2,2,3,16427] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,16427]:List ℕ), z=2 ∨ z=3 ∨ z=16427 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p16427
  · decide +kernel

theorem p395377 : Nat.Prime 395377 := by
  apply Certs.Pratt.certify 395377 5 19 [2,2,2,2,3,8237] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,8237]:List ℕ), z=2 ∨ z=3 ∨ z=8237 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p8237
  · decide +kernel

theorem p415609 : Nat.Prime 415609 := by
  apply Certs.Pratt.certify 415609 7 19 [2,2,2,3,17317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,17317]:List ℕ), z=2 ∨ z=3 ∨ z=17317 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17317
  · decide +kernel

theorem p419449 : Nat.Prime 419449 := by
  apply Certs.Pratt.certify 419449 11 19 [2,2,2,3,17477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,17477]:List ℕ), z=2 ∨ z=3 ∨ z=17477 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17477
  · decide +kernel

theorem p423769 : Nat.Prime 423769 := by
  apply Certs.Pratt.certify 423769 7 19 [2,2,2,3,17657] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,17657]:List ℕ), z=2 ∨ z=3 ∨ z=17657 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p17657
  · decide +kernel

theorem p444937 : Nat.Prime 444937 := by
  apply Certs.Pratt.certify 444937 5 19 [2,2,2,3,18539] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,18539]:List ℕ), z=2 ∨ z=3 ∨ z=18539 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p18539
  · decide +kernel

theorem p461977 : Nat.Prime 461977 := by
  apply Certs.Pratt.certify 461977 5 19 [2,2,2,3,19249] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,19249]:List ℕ), z=2 ∨ z=3 ∨ z=19249 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p19249
  · decide +kernel

theorem p504457 : Nat.Prime 504457 := by
  apply Certs.Pratt.certify 504457 10 19 [2,2,2,3,21019] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,21019]:List ℕ), z=2 ∨ z=3 ∨ z=21019 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p21019
  · decide +kernel

theorem p514057 : Nat.Prime 514057 := by
  apply Certs.Pratt.certify 514057 7 19 [2,2,2,3,21419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,21419]:List ℕ), z=2 ∨ z=3 ∨ z=21419 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p21419
  · decide +kernel

theorem p529129 : Nat.Prime 529129 := by
  apply Certs.Pratt.certify 529129 7 20 [2,2,2,3,3,7349] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,7349]:List ℕ), z=2 ∨ z=3 ∨ z=7349 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7349
  · decide +kernel

theorem p536857 : Nat.Prime 536857 := by
  apply Certs.Pratt.certify 536857 7 20 [2,2,2,3,22369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,22369]:List ℕ), z=2 ∨ z=3 ∨ z=22369 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p22369
  · decide +kernel

theorem p563929 : Nat.Prime 563929 := by
  apply Certs.Pratt.certify 563929 13 20 [2,2,2,3,23497] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,23497]:List ℕ), z=2 ∨ z=3 ∨ z=23497 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p23497
  · decide +kernel

theorem p577009 : Nat.Prime 577009 := by
  apply Certs.Pratt.certify 577009 14 20 [2,2,2,2,3,3,4007] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,4007]:List ℕ), z=2 ∨ z=3 ∨ z=4007 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p4007
  · decide +kernel

theorem p597577 : Nat.Prime 597577 := by
  apply Certs.Pratt.certify 597577 5 20 [2,2,2,3,7,3557] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,7,3557]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=3557 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p7
    · exact p3557
  · decide +kernel

theorem p608089 : Nat.Prime 608089 := by
  apply Certs.Pratt.certify 608089 29 20 [2,2,2,3,13,1949] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,13,1949]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=1949 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p13
    · exact p1949
  · decide +kernel

theorem p611257 : Nat.Prime 611257 := by
  apply Certs.Pratt.certify 611257 7 20 [2,2,2,3,25469] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,25469]:List ℕ), z=2 ∨ z=3 ∨ z=25469 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p25469
  · decide +kernel

theorem p612169 : Nat.Prime 612169 := by
  apply Certs.Pratt.certify 612169 7 20 [2,2,2,3,23,1109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,23,1109]:List ℕ), z=2 ∨ z=3 ∨ z=23 ∨ z=1109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p23
    · exact p1109
  · decide +kernel

theorem p642217 : Nat.Prime 642217 := by
  apply Certs.Pratt.certify 642217 5 20 [2,2,2,3,26759] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,26759]:List ℕ), z=2 ∨ z=3 ∨ z=26759 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p26759
  · decide +kernel

theorem p659689 : Nat.Prime 659689 := by
  apply Certs.Pratt.certify 659689 11 20 [2,2,2,3,27487] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,27487]:List ℕ), z=2 ∨ z=3 ∨ z=27487 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p27487
  · decide +kernel

theorem p667417 : Nat.Prime 667417 := by
  apply Certs.Pratt.certify 667417 5 20 [2,2,2,3,27809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,27809]:List ℕ), z=2 ∨ z=3 ∨ z=27809 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p27809
  · decide +kernel

theorem p698017 : Nat.Prime 698017 := by
  apply Certs.Pratt.certify 698017 5 20 [2,2,2,2,2,3,11,661] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,11,661]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=661 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p11
    · exact p661
  · decide +kernel

theorem p806017 : Nat.Prime 806017 := by
  apply Certs.Pratt.certify 806017 10 20 [2,2,2,2,2,2,2,3,2099] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,3,2099]:List ℕ), z=2 ∨ z=3 ∨ z=2099 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p2099
  · decide +kernel

theorem p829177 : Nat.Prime 829177 := by
  apply Certs.Pratt.certify 829177 7 20 [2,2,2,3,34549] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,34549]:List ℕ), z=2 ∨ z=3 ∨ z=34549 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p34549
  · decide +kernel

theorem p836449 : Nat.Prime 836449 := by
  apply Certs.Pratt.certify 836449 7 20 [2,2,2,2,2,3,8713] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,8713]:List ℕ), z=2 ∨ z=3 ∨ z=8713 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p8713
  · decide +kernel

theorem p856249 : Nat.Prime 856249 := by
  apply Certs.Pratt.certify 856249 17 20 [2,2,2,3,35677] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,35677]:List ℕ), z=2 ∨ z=3 ∨ z=35677 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p35677
  · decide +kernel

theorem p860089 : Nat.Prime 860089 := by
  apply Certs.Pratt.certify 860089 7 20 [2,2,2,3,35837] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,35837]:List ℕ), z=2 ∨ z=3 ∨ z=35837 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p35837
  · decide +kernel

theorem p895729 : Nat.Prime 895729 := by
  apply Certs.Pratt.certify 895729 19 20 [2,2,2,2,3,18661] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,18661]:List ℕ), z=2 ∨ z=3 ∨ z=18661 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p18661
  · decide +kernel

theorem p903649 : Nat.Prime 903649 := by
  apply Certs.Pratt.certify 903649 7 20 [2,2,2,2,2,3,9413] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,9413]:List ℕ), z=2 ∨ z=3 ∨ z=9413 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p9413
  · decide +kernel

theorem p916177 : Nat.Prime 916177 := by
  apply Certs.Pratt.certify 916177 5 20 [2,2,2,2,3,19087] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,19087]:List ℕ), z=2 ∨ z=3 ∨ z=19087 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p19087
  · decide +kernel

theorem p922729 : Nat.Prime 922729 := by
  apply Certs.Pratt.certify 922729 7 20 [2,2,2,3,38447] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,38447]:List ℕ), z=2 ∨ z=3 ∨ z=38447 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p38447
  · decide +kernel

theorem p941209 : Nat.Prime 941209 := by
  apply Certs.Pratt.certify 941209 7 20 [2,2,2,3,39217] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,39217]:List ℕ), z=2 ∨ z=3 ∨ z=39217 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p39217
  · decide +kernel

theorem p996169 : Nat.Prime 996169 := by
  apply Certs.Pratt.certify 996169 7 20 [2,2,2,3,41507] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,41507]:List ℕ), z=2 ∨ z=3 ∨ z=41507 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p41507
  · decide +kernel

theorem p2013457 : Nat.Prime 2013457 := by
  apply Certs.Pratt.certify 2013457 5 21 [2,2,2,2,3,41947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,41947]:List ℕ), z=2 ∨ z=3 ∨ z=41947 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact p2
    · exact p3
    · exact p41947
  · decide +kernel

end OMA.Fresh0510.FixedCutoff.Terminals


/- Every modular candidate below the bound has a conflicting prime supplier. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n a : ℕ} (X : TwoData n a 5 29)
include X

theorem ban13009 (rp : Nat.Prime 13009) (g0 : Signal n 2 13009) : False := by
  have g1 : Signal n 13009 1301 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1301:ℕ)≠5) (X.colored_q g1 Terminals.p1301 (by decide) (by decide) (by decide) (by decide))

theorem ban13297 (rp : Nat.Prime 13297) (g0 : Signal n 2 13297) : False := by
  have g1 : Signal n 13297 109 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 109 11 := X.step g1 Terminals.p109 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g2 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban15889 (rp : Nat.Prime 15889) (g0 : Signal n 2 15889) : False := by
  have g1 : Signal n 15889 227 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (227:ℕ)≠5) (X.colored_q g1 Terminals.p227 (by decide) (by decide) (by decide) (by decide))

theorem ban16657 (rp : Nat.Prime 16657) (g0 : Signal n 2 16657) : False := by
  have g1 : Signal n 16657 8329 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 8329 49 := X.step g1 Terminals.p8329 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban22129 (rp : Nat.Prime 22129) (g0 : Signal n 2 22129) : False := by
  have g1 : Signal n 22129 2213 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2213:ℕ)≠5) (X.colored_q g1 Terminals.p2213 (by decide) (by decide) (by decide) (by decide))

theorem ban27697 (rp : Nat.Prime 27697) (g0 : Signal n 2 27697) : False := by
  have g1 : Signal n 27697 1259 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1259:ℕ)≠5) (X.colored_q g1 Terminals.p1259 (by decide) (by decide) (by decide) (by decide))

theorem ban35809 (rp : Nat.Prime 35809) (g0 : Signal n 2 35809) : False := by
  have g1 : Signal n 35809 3581 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (3581:ℕ)≠5) (X.colored_q g1 Terminals.p3581 (by decide) (by decide) (by decide) (by decide))

theorem ban53233 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 53233) (g0 : Signal n 2 53233) : False := by
  have g1 : Signal n 53233 619 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 619 5 := X.step g1 Terminals.p619 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g2 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban56209 (rp : Nat.Prime 56209) (g0 : Signal n 2 56209) : False := by
  have g1 : Signal n 56209 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 56209 73 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 73 37 := X.step g2 Terminals.p73 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 37 19 := X.step g3 Terminals.p37 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 19 5 := X.step g4 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g5 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban58417 (rp : Nat.Prime 58417) (g0 : Signal n 2 58417) : False := by
  have g1 : Signal n 58417 29209 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 29209 23 := X.step g1 Terminals.p29209 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g2 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban71329 (rp : Nat.Prime 71329) (g0 : Signal n 2 71329) : False := by
  have g1 : Signal n 71329 1019 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1019:ℕ)≠5) (X.colored_q g1 Terminals.p1019 (by decide) (by decide) (by decide) (by decide))

theorem ban77137 (rp : Nat.Prime 77137) (g0 : Signal n 2 77137) : False := by
  have g1 : Signal n 77137 38569 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 38569 5 := X.step g1 Terminals.p38569 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 38569 19 := X.step g1 Terminals.p38569 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 19 5 := X.step g3 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban85297 (rp : Nat.Prime 85297) (g0 : Signal n 2 85297) : False := by
  have g1 : Signal n 85297 42649 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 42649 25 := X.step g1 Terminals.p42649 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban94033 (rp : Nat.Prime 94033) (g0 : Signal n 2 94033) : False := by
  have g1 : Signal n 94033 47017 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 47017 23509 := X.step g1 Terminals.p47017 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 23509 2351 := X.step g2 Terminals.p23509 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2351:ℕ)≠5) (X.colored_q g3 Terminals.p2351 (by decide) (by decide) (by decide) (by decide))

theorem ban112657 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 112657) (g0 : Signal n 2 112657) : False := by
  have g1 : Signal n 112657 619 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 619 5 := X.step g1 Terminals.p619 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g2 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban124897 (rp : Nat.Prime 124897) (g0 : Signal n 2 124897) : False := by
  have g1 : Signal n 124897 317 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (317:ℕ)≠5) (X.colored_q g1 Terminals.p317 (by decide) (by decide) (by decide) (by decide))

theorem ban133873 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 133873) (g0 : Signal n 2 133873) : False := by
  have g1 : Signal n 133873 19 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 19 5 := X.step g1 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g2 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban134257 (rp : Nat.Prime 134257) (g0 : Signal n 2 134257) : False := by
  have g1 : Signal n 134257 67129 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 67129 49 := X.step g1 Terminals.p67129 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban138577 (rp : Nat.Prime 138577) (g0 : Signal n 2 138577) : False := by
  have g1 : Signal n 138577 6299 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6299:ℕ)≠5) (X.colored_q g1 Terminals.p6299 (by decide) (by decide) (by decide) (by decide))

theorem ban139297 (rp : Nat.Prime 139297) (g0 : Signal n 2 139297) : False := by
  have g1 : Signal n 139297 241 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 241 121 := X.step g1 Terminals.p241 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g2 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban142369 (rp : Nat.Prime 142369) (g0 : Signal n 2 142369) : False := by
  have g1 : Signal n 142369 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 142369 619 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 619 5 := X.step g2 Terminals.p619 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban150769 (rp : Nat.Prime 150769) (g0 : Signal n 2 150769) : False := by
  have g1 : Signal n 150769 15077 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (15077:ℕ)≠5) (X.colored_q g1 Terminals.p15077 (by decide) (by decide) (by decide) (by decide))

theorem ban153313 (rp : Nat.Prime 153313) (g0 : Signal n 2 153313) : False := by
  have g1 : Signal n 153313 233 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (233:ℕ)≠5) (X.colored_q g1 Terminals.p233 (by decide) (by decide) (by decide) (by decide))

theorem ban153841 (rp : Nat.Prime 153841) (g0 : Signal n 2 153841) : False := by
  have g1 : Signal n 153841 97 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 97 49 := X.step g1 Terminals.p97 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban159793 (rp : Nat.Prime 159793) (g0 : Signal n 2 159793) : False := by
  have g1 : Signal n 159793 733 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 733 367 := X.step g1 Terminals.p733 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 367 23 := X.step g2 Terminals.p367 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g3 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban197089 (rp : Nat.Prime 197089) (g0 : Signal n 2 197089) : False := by
  have g1 : Signal n 197089 19709 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (19709:ℕ)≠5) (X.colored_q g1 Terminals.p19709 (by decide) (by decide) (by decide) (by decide))

theorem ban207457 (rp : Nat.Prime 207457) (g0 : Signal n 2 207457) : False := by
  have g1 : Signal n 207457 2207 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2207:ℕ)≠5) (X.colored_q g1 Terminals.p2207 (by decide) (by decide) (by decide) (by decide))

theorem ban214129 (rp : Nat.Prime 214129) (g0 : Signal n 2 214129) : False := by
  have g1 : Signal n 214129 49 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g1 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban215617 (rp : Nat.Prime 215617) (g0 : Signal n 2 215617) : False := by
  have g1 : Signal n 215617 13 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 215617 8293 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 8293 13 := X.step g2 Terminals.p8293 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p13 (by decide) (by decide) (by decide)

theorem ban220369 (rp : Nat.Prime 220369) (g0 : Signal n 2 220369) : False := by
  have g1 : Signal n 220369 22037 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (22037:ℕ)≠5) (X.colored_q g1 Terminals.p22037 (by decide) (by decide) (by decide) (by decide))

theorem ban233329 (rp : Nat.Prime 233329) (g0 : Signal n 2 233329) : False := by
  have g1 : Signal n 233329 23333 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23333:ℕ)≠5) (X.colored_q g1 Terminals.p23333 (by decide) (by decide) (by decide) (by decide))

theorem ban234673 (rp : Nat.Prime 234673) (g0 : Signal n 2 234673) : False := by
  have g1 : Signal n 234673 10667 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (10667:ℕ)≠5) (X.colored_q g1 Terminals.p10667 (by decide) (by decide) (by decide) (by decide))

theorem ban236449 (rp : Nat.Prime 236449) (g0 : Signal n 2 236449) : False := by
  have g1 : Signal n 236449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban238417 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 238417) (g0 : Signal n 2 238417) : False := by
  have g1 : Signal n 238417 73 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 73 37 := X.step g1 Terminals.p73 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 37 19 := X.step g2 Terminals.p37 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 19 5 := X.step g3 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban245473 (rp : Nat.Prime 245473) (g0 : Signal n 2 245473) : False := by
  have g1 : Signal n 245473 883 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 883 13 := X.step g1 Terminals.p883 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 13 7 := X.step g2 Terminals.p13 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 245473 139 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 139 7 := X.step g4 Terminals.p139 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g3 g5 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban259537 (rp : Nat.Prime 259537) (g0 : Signal n 2 259537) : False := by
  have g1 : Signal n 259537 129769 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 129769 683 := X.step g1 Terminals.p129769 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (683:ℕ)≠5) (X.colored_q g2 Terminals.p683 (by decide) (by decide) (by decide) (by decide))

theorem ban270577 (rp : Nat.Prime 270577) (g0 : Signal n 2 270577) : False := by
  have g1 : Signal n 270577 49 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g1 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban271057 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 271057) (g0 : Signal n 2 271057) : False := by
  have g1 : Signal n 271057 313 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 313 157 := X.step g1 Terminals.p313 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 157 79 := X.step g2 Terminals.p157 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 79 5 := X.step g3 Terminals.p79 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban273073 (rp : Nat.Prime 273073) (g0 : Signal n 2 273073) : False := by
  have g1 : Signal n 273073 136537 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 136537 293 := X.step g1 Terminals.p136537 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (293:ℕ)≠5) (X.colored_q g2 Terminals.p293 (by decide) (by decide) (by decide) (by decide))

theorem ban281857 (rp : Nat.Prime 281857) (g0 : Signal n 2 281857) : False := by
  have g1 : Signal n 281857 140929 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 140929 5 := X.step g1 Terminals.p140929 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 140929 829 := X.step g1 Terminals.p140929 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 829 5 := X.step g3 Terminals.p829 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban291217 (rp : Nat.Prime 291217) (g0 : Signal n 2 291217) : False := by
  have g1 : Signal n 291217 5021 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5021:ℕ)≠5) (X.colored_q g1 Terminals.p5021 (by decide) (by decide) (by decide) (by decide))

theorem ban292849 (rp : Nat.Prime 292849) (g0 : Signal n 2 292849) : False := by
  have g1 : Signal n 292849 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban294241 (rp : Nat.Prime 294241) (g0 : Signal n 2 294241) : False := by
  have g1 : Signal n 294241 11317 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 11317 5659 := X.step g1 Terminals.p11317 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 5659 283 := X.step g2 Terminals.p5659 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 283 71 := X.step g3 Terminals.p283 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (71:ℕ)≠5) (X.colored_q g4 Terminals.p71 (by decide) (by decide) (by decide) (by decide))

theorem ban311569 (rp : Nat.Prime 311569) (g0 : Signal n 2 311569) : False := by
  have g1 : Signal n 311569 4451 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4451:ℕ)≠5) (X.colored_q g1 Terminals.p4451 (by decide) (by decide) (by decide) (by decide))

theorem ban316753 (rp : Nat.Prime 316753) (g0 : Signal n 2 316753) : False := by
  have g1 : Signal n 316753 1453 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1453 727 := X.step g1 Terminals.p1453 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 727 7 := X.step g2 Terminals.p727 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 727 13 := X.step g2 Terminals.p727 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 13 7 := X.step g4 Terminals.p13 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g3 g5 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban325537 (rp : Nat.Prime 325537) (g0 : Signal n 2 325537) : False := by
  have g1 : Signal n 325537 1171 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1171 293 := X.step g1 Terminals.p1171 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (293:ℕ)≠5) (X.colored_q g2 Terminals.p293 (by decide) (by decide) (by decide) (by decide))

theorem ban326449 (rp : Nat.Prime 326449) (g0 : Signal n 2 326449) : False := by
  have g1 : Signal n 326449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban353137 (rp : Nat.Prime 353137) (g0 : Signal n 2 353137) : False := by
  have g1 : Signal n 353137 557 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (557:ℕ)≠5) (X.colored_q g1 Terminals.p557 (by decide) (by decide) (by decide) (by decide))

theorem ban369553 (rp : Nat.Prime 369553) (g0 : Signal n 2 369553) : False := by
  have g1 : Signal n 369553 184777 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 184777 227 := X.step g1 Terminals.p184777 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (227:ℕ)≠5) (X.colored_q g2 Terminals.p227 (by decide) (by decide) (by decide) (by decide))

theorem ban370033 (rp : Nat.Prime 370033) (g0 : Signal n 2 370033) : False := by
  have g1 : Signal n 370033 7 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 370033 26431 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 26431 7 := X.step g2 Terminals.p26431 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban370897 (rp : Nat.Prime 370897) (g0 : Signal n 2 370897) : False := by
  have g1 : Signal n 370897 23 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 370897 733 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 733 367 := X.step g2 Terminals.p733 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 367 23 := X.step g3 Terminals.p367 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g4 (by decide) Terminals.p23 (by decide) (by decide) (by decide)

theorem ban376609 (rp : Nat.Prime 376609) (g0 : Signal n 2 376609) : False := by
  have g1 : Signal n 376609 2897 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2897:ℕ)≠5) (X.colored_q g1 Terminals.p2897 (by decide) (by decide) (by decide) (by decide))

theorem ban387313 (rp : Nat.Prime 387313) (g0 : Signal n 2 387313) : False := by
  have g1 : Signal n 387313 6247 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 6247 71 := X.step g1 Terminals.p6247 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (71:ℕ)≠5) (X.colored_q g2 Terminals.p71 (by decide) (by decide) (by decide) (by decide))

theorem ban388273 (rp : Nat.Prime 388273) (g0 : Signal n 2 388273) : False := by
  have g1 : Signal n 388273 2339 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2339:ℕ)≠5) (X.colored_q g1 Terminals.p2339 (by decide) (by decide) (by decide) (by decide))

theorem ban399793 (rp : Nat.Prime 399793) (g0 : Signal n 2 399793) : False := by
  have g1 : Signal n 399793 113 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (113:ℕ)≠5) (X.colored_q g1 Terminals.p113 (by decide) (by decide) (by decide) (by decide))

theorem ban411409 (rp : Nat.Prime 411409) (g0 : Signal n 2 411409) : False := by
  have g1 : Signal n 411409 41141 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41141:ℕ)≠5) (X.colored_q g1 Terminals.p41141 (by decide) (by decide) (by decide) (by decide))

theorem ban414769 (rp : Nat.Prime 414769) (g0 : Signal n 2 414769) : False := by
  have g1 : Signal n 414769 59 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (59:ℕ)≠5) (X.colored_q g1 Terminals.p59 (by decide) (by decide) (by decide) (by decide))

theorem ban418273 (rp : Nat.Prime 418273) (g0 : Signal n 2 418273) : False := by
  have g1 : Signal n 418273 739 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 739 5 := X.step g1 Terminals.p739 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 739 37 := X.step g1 Terminals.p739 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 37 19 := X.step g3 Terminals.p37 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 19 5 := X.step g4 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g5 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban420193 (rp : Nat.Prime 420193) (g0 : Signal n 2 420193) : False := by
  have g1 : Signal n 420193 210097 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 210097 349 := X.step g1 Terminals.p210097 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 349 25 := X.step g2 Terminals.p349 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g3 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban434209 (rp : Nat.Prime 434209) (g0 : Signal n 2 434209) : False := by
  have g1 : Signal n 434209 6203 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6203:ℕ)≠5) (X.colored_q g1 Terminals.p6203 (by decide) (by decide) (by decide) (by decide))

theorem ban434353 (rp : Nat.Prime 434353) (g0 : Signal n 2 434353) : False := by
  have g1 : Signal n 434353 5297 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5297:ℕ)≠5) (X.colored_q g1 Terminals.p5297 (by decide) (by decide) (by decide) (by decide))

theorem ban456529 (rp : Nat.Prime 456529) (g0 : Signal n 2 456529) : False := by
  have g1 : Signal n 456529 643 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 643 23 := X.step g1 Terminals.p643 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g2 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban459841 (rp : Nat.Prime 459841) (g0 : Signal n 2 459841) : False := by
  have g1 : Signal n 459841 5347 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 5347 191 := X.step g1 Terminals.p5347 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (191:ℕ)≠5) (X.colored_q g2 Terminals.p191 (by decide) (by decide) (by decide) (by decide))

theorem ban467953 (rp : Nat.Prime 467953) (g0 : Signal n 2 467953) : False := by
  have g1 : Signal n 467953 2819 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2819:ℕ)≠5) (X.colored_q g1 Terminals.p2819 (by decide) (by decide) (by decide) (by decide))

theorem ban469009 (rp : Nat.Prime 469009) (g0 : Signal n 2 469009) : False := by
  have g1 : Signal n 469009 46901 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (46901:ℕ)≠5) (X.colored_q g1 Terminals.p46901 (by decide) (by decide) (by decide) (by decide))

theorem ban475297 (rp : Nat.Prime 475297) (g0 : Signal n 2 475297) : False := by
  have g1 : Signal n 475297 3547 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 3547 887 := X.step g1 Terminals.p3547 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (887:ℕ)≠5) (X.colored_q g2 Terminals.p887 (by decide) (by decide) (by decide) (by decide))

theorem ban486769 (rp : Nat.Prime 486769) (g0 : Signal n 2 486769) : False := by
  have g1 : Signal n 486769 48677 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (48677:ℕ)≠5) (X.colored_q g1 Terminals.p48677 (by decide) (by decide) (by decide) (by decide))

theorem ban503857 (rp : Nat.Prime 503857) (g0 : Signal n 2 503857) : False := by
  have g1 : Signal n 503857 1319 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1319:ℕ)≠5) (X.colored_q g1 Terminals.p1319 (by decide) (by decide) (by decide) (by decide))

theorem ban506449 (rp : Nat.Prime 506449) (g0 : Signal n 2 506449) : False := by
  have g1 : Signal n 506449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban521329 (rp : Nat.Prime 521329) (g0 : Signal n 2 521329) : False := by
  have g1 : Signal n 521329 1409 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1409:ℕ)≠5) (X.colored_q g1 Terminals.p1409 (by decide) (by decide) (by decide) (by decide))

theorem ban525937 (rp : Nat.Prime 525937) (g0 : Signal n 2 525937) : False := by
  have g1 : Signal n 525937 37567 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 37567 587 := X.step g1 Terminals.p37567 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (587:ℕ)≠5) (X.colored_q g2 Terminals.p587 (by decide) (by decide) (by decide) (by decide))

theorem ban526993 (rp : Nat.Prime 526993) (g0 : Signal n 2 526993) : False := by
  have g1 : Signal n 526993 20269 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 20269 2027 := X.step g1 Terminals.p20269 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2027:ℕ)≠5) (X.colored_q g2 Terminals.p2027 (by decide) (by decide) (by decide) (by decide))

theorem ban527377 (rp : Nat.Prime 527377) (g0 : Signal n 2 527377) : False := by
  have g1 : Signal n 527377 457 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 457 229 := X.step g1 Terminals.p457 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 229 23 := X.step g2 Terminals.p229 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g3 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban528097 (rp : Nat.Prime 528097) (g0 : Signal n 2 528097) : False := by
  have g1 : Signal n 528097 3719 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (3719:ℕ)≠5) (X.colored_q g1 Terminals.p3719 (by decide) (by decide) (by decide) (by decide))

theorem ban541249 (rp : Nat.Prime 541249) (g0 : Signal n 2 541249) : False := by
  have g1 : Signal n 541249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban545473 (rp : Nat.Prime 545473) (g0 : Signal n 2 545473) : False := by
  have g1 : Signal n 545473 272737 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 272737 83 := X.step g1 Terminals.p272737 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (83:ℕ)≠5) (X.colored_q g2 Terminals.p83 (by decide) (by decide) (by decide) (by decide))

theorem ban547441 (rp : Nat.Prime 547441) (g0 : Signal n 2 547441) : False := by
  have g1 : Signal n 547441 39103 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 39103 47 := X.step g1 Terminals.p39103 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (47:ℕ)≠5) (X.colored_q g2 Terminals.p47 (by decide) (by decide) (by decide) (by decide))

theorem ban551569 (rp : Nat.Prime 551569) (g0 : Signal n 2 551569) : False := by
  have g1 : Signal n 551569 2903 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2903:ℕ)≠5) (X.colored_q g1 Terminals.p2903 (by decide) (by decide) (by decide) (by decide))

theorem ban561313 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 561313) (g0 : Signal n 2 561313) : False := by
  have g1 : Signal n 561313 21589 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 21589 5 := X.step g1 Terminals.p21589 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g2 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban567793 (rp : Nat.Prime 567793) (g0 : Signal n 2 567793) : False := by
  have g1 : Signal n 567793 3889 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 3889 389 := X.step g1 Terminals.p3889 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (389:ℕ)≠5) (X.colored_q g2 Terminals.p389 (by decide) (by decide) (by decide) (by decide))

theorem ban569617 (rp : Nat.Prime 569617) (g0 : Signal n 2 569617) : False := by
  have g1 : Signal n 569617 23 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g1 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban571633 (rp : Nat.Prime 571633) (g0 : Signal n 2 571633) : False := by
  have g1 : Signal n 571633 49 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g1 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban574033 (rp : Nat.Prime 574033) (g0 : Signal n 2 574033) : False := by
  have g1 : Signal n 574033 12479 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (12479:ℕ)≠5) (X.colored_q g1 Terminals.p12479 (by decide) (by decide) (by decide) (by decide))

theorem ban576193 (rp : Nat.Prime 576193) (g0 : Signal n 2 576193) : False := by
  have g1 : Signal n 576193 257 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (257:ℕ)≠5) (X.colored_q g1 Terminals.p257 (by decide) (by decide) (by decide) (by decide))

theorem ban582433 (rp : Nat.Prime 582433) (g0 : Signal n 2 582433) : False := by
  have g1 : Signal n 582433 291217 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 291217 5021 := X.step g1 Terminals.p291217 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5021:ℕ)≠5) (X.colored_q g2 Terminals.p5021 (by decide) (by decide) (by decide) (by decide))

theorem ban615793 (rp : Nat.Prime 615793) (g0 : Signal n 2 615793) : False := by
  have g1 : Signal n 615793 6551 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6551:ℕ)≠5) (X.colored_q g1 Terminals.p6551 (by decide) (by decide) (by decide) (by decide))

theorem ban631249 (rp : Nat.Prime 631249) (g0 : Signal n 2 631249) : False := by
  have g1 : Signal n 631249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban639697 (rp : Nat.Prime 639697) (g0 : Signal n 2 639697) : False := by
  have g1 : Signal n 639697 319849 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 319849 25 := X.step g1 Terminals.p319849 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban645313 (rp : Nat.Prime 645313) (g0 : Signal n 2 645313) : False := by
  have g1 : Signal n 645313 1051 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1051 263 := X.step g1 Terminals.p1051 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (263:ℕ)≠5) (X.colored_q g2 Terminals.p263 (by decide) (by decide) (by decide) (by decide))

theorem ban660337 (rp : Nat.Prime 660337) (g0 : Signal n 2 660337) : False := by
  have g1 : Signal n 660337 467 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (467:ℕ)≠5) (X.colored_q g1 Terminals.p467 (by decide) (by decide) (by decide) (by decide))

theorem ban664369 (rp : Nat.Prime 664369) (g0 : Signal n 2 664369) : False := by
  have g1 : Signal n 664369 9491 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (9491:ℕ)≠5) (X.colored_q g1 Terminals.p9491 (by decide) (by decide) (by decide) (by decide))

theorem ban675889 (rp : Nat.Prime 675889) (g0 : Signal n 2 675889) : False := by
  have g1 : Signal n 675889 67589 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (67589:ℕ)≠5) (X.colored_q g1 Terminals.p67589 (by decide) (by decide) (by decide) (by decide))

theorem ban689713 (rp : Nat.Prime 689713) (g0 : Signal n 2 689713) : False := by
  have g1 : Signal n 689713 344857 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 344857 641 := X.step g1 Terminals.p344857 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (641:ℕ)≠5) (X.colored_q g2 Terminals.p641 (by decide) (by decide) (by decide) (by decide))

theorem ban690673 (rp : Nat.Prime 690673) (g0 : Signal n 2 690673) : False := by
  have g1 : Signal n 690673 2287 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 2287 11 := X.step g1 Terminals.p2287 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g2 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban711409 (rp : Nat.Prime 711409) (g0 : Signal n 2 711409) : False := by
  have g1 : Signal n 711409 10163 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (10163:ℕ)≠5) (X.colored_q g1 Terminals.p10163 (by decide) (by decide) (by decide) (by decide))

theorem ban728881 (rp : Nat.Prime 728881) (g0 : Signal n 2 728881) : False := by
  have g1 : Signal n 728881 4733 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4733:ℕ)≠5) (X.colored_q g1 Terminals.p4733 (by decide) (by decide) (by decide) (by decide))

theorem ban739393 (rp : Nat.Prime 739393) (g0 : Signal n 2 739393) : False := by
  have g1 : Signal n 739393 71 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (71:ℕ)≠5) (X.colored_q g1 Terminals.p71 (by decide) (by decide) (by decide) (by decide))

theorem ban750097 (rp : Nat.Prime 750097) (g0 : Signal n 2 750097) : False := by
  have g1 : Signal n 750097 375049 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 375049 25 := X.step g1 Terminals.p375049 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban772657 (rp : Nat.Prime 772657) (g0 : Signal n 2 772657) : False := by
  have g1 : Signal n 772657 386329 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 386329 5519 := X.step g1 Terminals.p386329 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5519:ℕ)≠5) (X.colored_q g2 Terminals.p5519 (by decide) (by decide) (by decide) (by decide))

theorem ban788497 (rp : Nat.Prime 788497) (g0 : Signal n 2 788497) : False := by
  have g1 : Signal n 788497 394249 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 394249 25 := X.step g1 Terminals.p394249 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban790753 (rp : Nat.Prime 790753) (g0 : Signal n 2 790753) : False := by
  have g1 : Signal n 790753 395377 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 395377 197689 := X.step g1 Terminals.p395377 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 197689 373 := X.step g2 Terminals.p197689 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 373 11 := X.step g3 Terminals.p373 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g4 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban803857 (rp : Nat.Prime 803857) (g0 : Signal n 2 803857) : False := by
  have g1 : Signal n 803857 599 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (599:ℕ)≠5) (X.colored_q g1 Terminals.p599 (by decide) (by decide) (by decide) (by decide))

theorem ban805153 (rp : Nat.Prime 805153) (g0 : Signal n 2 805153) : False := by
  have g1 : Signal n 805153 199 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 199 25 := X.step g1 Terminals.p199 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban820753 (rp : Nat.Prime 820753) (g0 : Signal n 2 820753) : False := by
  have g1 : Signal n 820753 37307 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (37307:ℕ)≠5) (X.colored_q g1 Terminals.p37307 (by decide) (by decide) (by decide) (by decide))

theorem ban830353 (rp : Nat.Prime 830353) (g0 : Signal n 2 830353) : False := by
  have g1 : Signal n 830353 49 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g1 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban831217 (rp : Nat.Prime 831217) (g0 : Signal n 2 831217) : False := by
  have g1 : Signal n 831217 415609 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 415609 5 := X.step g1 Terminals.p415609 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 415609 139 := X.step g1 Terminals.p415609 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 139 5 := X.step g3 Terminals.p139 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban835249 (rp : Nat.Prime 835249) (g0 : Signal n 2 835249) : False := by
  have g1 : Signal n 835249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban838897 (rp : Nat.Prime 838897) (g0 : Signal n 2 838897) : False := by
  have g1 : Signal n 838897 419449 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 419449 25 := X.step g1 Terminals.p419449 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban840289 (rp : Nat.Prime 840289) (g0 : Signal n 2 840289) : False := by
  have g1 : Signal n 840289 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 840289 7639 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 7639 5 := X.step g2 Terminals.p7639 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban842449 (rp : Nat.Prime 842449) (g0 : Signal n 2 842449) : False := by
  have g1 : Signal n 842449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban843889 (rp : Nat.Prime 843889) (g0 : Signal n 2 843889) : False := by
  have g1 : Signal n 843889 84389 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (84389:ℕ)≠5) (X.colored_q g1 Terminals.p84389 (by decide) (by decide) (by decide) (by decide))

theorem ban847537 (rp : Nat.Prime 847537) (g0 : Signal n 2 847537) : False := by
  have g1 : Signal n 847537 423769 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 423769 1367 := X.step g1 Terminals.p423769 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1367:ℕ)≠5) (X.colored_q g2 Terminals.p1367 (by decide) (by decide) (by decide) (by decide))

theorem ban860593 (rp : Nat.Prime 860593) (g0 : Signal n 2 860593) : False := by
  have g1 : Signal n 860593 61471 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 61471 113 := X.step g1 Terminals.p61471 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (113:ℕ)≠5) (X.colored_q g2 Terminals.p113 (by decide) (by decide) (by decide) (by decide))

theorem ban878929 (rp : Nat.Prime 878929) (g0 : Signal n 2 878929) : False := by
  have g1 : Signal n 878929 6761 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6761:ℕ)≠5) (X.colored_q g1 Terminals.p6761 (by decide) (by decide) (by decide) (by decide))

theorem ban883489 (rp : Nat.Prime 883489) (g0 : Signal n 2 883489) : False := by
  have g1 : Signal n 883489 5197 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 5197 113 := X.step g1 Terminals.p5197 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (113:ℕ)≠5) (X.colored_q g2 Terminals.p113 (by decide) (by decide) (by decide) (by decide))

theorem ban889873 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 889873) (g0 : Signal n 2 889873) : False := by
  have g1 : Signal n 889873 444937 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 444937 157 := X.step g1 Terminals.p444937 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 157 79 := X.step g2 Terminals.p157 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 79 5 := X.step g3 Terminals.p79 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban897649 (rp : Nat.Prime 897649) (g0 : Signal n 2 897649) : False := by
  have g1 : Signal n 897649 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban903649 (rp : Nat.Prime 903649) (g0 : Signal n 2 903649) : False := by
  have g1 : Signal n 903649 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban917713 (rp : Nat.Prime 917713) (g0 : Signal n 2 917713) : False := by
  have g1 : Signal n 917713 65551 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 65551 241 := X.step g1 Terminals.p65551 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 241 121 := X.step g2 Terminals.p241 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g3 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban923953 (rp : Nat.Prime 923953) (g0 : Signal n 2 923953) : False := by
  have g1 : Signal n 923953 461977 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 461977 121 := X.step g1 Terminals.p461977 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g2 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban927313 (rp : Nat.Prime 927313) (g0 : Signal n 2 927313) : False := by
  have g1 : Signal n 927313 1061 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1061:ℕ)≠5) (X.colored_q g1 Terminals.p1061 (by decide) (by decide) (by decide) (by decide))

theorem ban930289 (rp : Nat.Prime 930289) (g0 : Signal n 2 930289) : False := by
  have g1 : Signal n 930289 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 930289 2269 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 2269 5 := X.step g2 Terminals.p2269 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban933217 (rp : Nat.Prime 933217) (g0 : Signal n 2 933217) : False := by
  have g1 : Signal n 933217 169 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=13) g1 Terminals.p13 (by decide) (by decide) (by decide)

theorem ban944689 (rp : Nat.Prime 944689) (g0 : Signal n 2 944689) : False := by
  have g1 : Signal n 944689 5557 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 5557 397 := X.step g1 Terminals.p5557 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 397 199 := X.step g2 Terminals.p397 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 199 25 := X.step g3 Terminals.p199 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g4 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban949153 (rp : Nat.Prime 949153) (g0 : Signal n 2 949153) : False := by
  have g1 : Signal n 949153 701 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (701:ℕ)≠5) (X.colored_q g1 Terminals.p701 (by decide) (by decide) (by decide) (by decide))

theorem ban957553 (rp : Nat.Prime 957553) (g0 : Signal n 2 957553) : False := by
  have g1 : Signal n 957553 169 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=13) g1 Terminals.p13 (by decide) (by decide) (by decide)

theorem ban962257 (rp : Nat.Prime 962257) (g0 : Signal n 2 962257) : False := by
  have g1 : Signal n 962257 229 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 229 23 := X.step g1 Terminals.p229 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g2 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban970657 (rp : Nat.Prime 970657) (g0 : Signal n 2 970657) : False := by
  have g1 : Signal n 970657 1009 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1009 101 := X.step g1 Terminals.p1009 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (101:ℕ)≠5) (X.colored_q g2 Terminals.p101 (by decide) (by decide) (by decide) (by decide))

theorem ban994417 (rp : Nat.Prime 994417) (g0 : Signal n 2 994417) : False := by
  have g1 : Signal n 994417 373 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 373 11 := X.step g1 Terminals.p373 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g2 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban1004449 (rp : Nat.Prime 1004449) (g0 : Signal n 2 1004449) : False := by
  have g1 : Signal n 1004449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1008913 (rp : Nat.Prime 1008913) (g0 : Signal n 2 1008913) : False := by
  have g1 : Signal n 1008913 504457 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 504457 401 := X.step g1 Terminals.p504457 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (401:ℕ)≠5) (X.colored_q g2 Terminals.p401 (by decide) (by decide) (by decide) (by decide))

theorem ban1010833 (rp : Nat.Prime 1010833) (g0 : Signal n 2 1010833) : False := by
  have g1 : Signal n 1010833 121 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g1 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban1028113 (rp : Nat.Prime 1028113) (g0 : Signal n 2 1028113) : False := by
  have g1 : Signal n 1028113 514057 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 514057 6269 := X.step g1 Terminals.p514057 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6269:ℕ)≠5) (X.colored_q g2 Terminals.p6269 (by decide) (by decide) (by decide) (by decide))

theorem ban1042897 (rp : Nat.Prime 1042897) (g0 : Signal n 2 1042897) : False := by
  have g1 : Signal n 1042897 17981 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (17981:ℕ)≠5) (X.colored_q g1 Terminals.p17981 (by decide) (by decide) (by decide) (by decide))

theorem ban1048273 (rp : Nat.Prime 1048273) (g0 : Signal n 2 1048273) : False := by
  have g1 : Signal n 1048273 941 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (941:ℕ)≠5) (X.colored_q g1 Terminals.p941 (by decide) (by decide) (by decide) (by decide))

theorem ban1050769 (rp : Nat.Prime 1050769) (g0 : Signal n 2 1050769) : False := by
  have g1 : Signal n 1050769 7 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1050769 883 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 883 13 := X.step g2 Terminals.p883 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 13 7 := X.step g3 Terminals.p13 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g4 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1058257 (rp : Nat.Prime 1058257) (g0 : Signal n 2 1058257) : False := by
  have g1 : Signal n 1058257 529129 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 529129 7559 := X.step g1 Terminals.p529129 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (7559:ℕ)≠5) (X.colored_q g2 Terminals.p7559 (by decide) (by decide) (by decide) (by decide))

theorem ban1073713 (rp : Nat.Prime 1073713) (g0 : Signal n 2 1073713) : False := by
  have g1 : Signal n 1073713 536857 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 536857 31 := X.step g1 Terminals.p536857 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 536857 1237 := X.step g1 Terminals.p536857 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 1237 619 := X.step g3 Terminals.p1237 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 619 31 := X.step g4 Terminals.p619 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g5 (by decide) Terminals.p31 (by decide) (by decide) (by decide)

theorem ban1083409 (rp : Nat.Prime 1083409) (g0 : Signal n 2 1083409) : False := by
  have g1 : Signal n 1083409 6373 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 6373 3187 := X.step g1 Terminals.p6373 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 3187 797 := X.step g2 Terminals.p3187 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (797:ℕ)≠5) (X.colored_q g3 Terminals.p797 (by decide) (by decide) (by decide) (by decide))

theorem ban1103281 (rp : Nat.Prime 1103281) (g0 : Signal n 2 1103281) : False := by
  have g1 : Signal n 1103281 4211 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4211:ℕ)≠5) (X.colored_q g1 Terminals.p4211 (by decide) (by decide) (by decide) (by decide))

theorem ban1104289 (rp : Nat.Prime 1104289) (g0 : Signal n 2 1104289) : False := by
  have g1 : Signal n 1104289 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1104289 10039 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 10039 5 := X.step g2 Terminals.p10039 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1125169 (rp : Nat.Prime 1125169) (g0 : Signal n 2 1125169) : False := by
  have g1 : Signal n 1125169 3041 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (3041:ℕ)≠5) (X.colored_q g1 Terminals.p3041 (by decide) (by decide) (by decide) (by decide))

theorem ban1127857 (rp : Nat.Prime 1127857) (g0 : Signal n 2 1127857) : False := by
  have g1 : Signal n 1127857 563929 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 563929 56393 := X.step g1 Terminals.p563929 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (56393:ℕ)≠5) (X.colored_q g2 Terminals.p56393 (by decide) (by decide) (by decide) (by decide))

theorem ban1137457 (rp : Nat.Prime 1137457) (g0 : Signal n 2 1137457) : False := by
  have g1 : Signal n 1137457 719 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (719:ℕ)≠5) (X.colored_q g1 Terminals.p719 (by decide) (by decide) (by decide) (by decide))

theorem ban1152337 (rp : Nat.Prime 1152337) (g0 : Signal n 2 1152337) : False := by
  have g1 : Signal n 1152337 52379 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (52379:ℕ)≠5) (X.colored_q g1 Terminals.p52379 (by decide) (by decide) (by decide) (by decide))

theorem ban1154017 (rp : Nat.Prime 1154017) (g0 : Signal n 2 1154017) : False := by
  have g1 : Signal n 1154017 577009 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 577009 8243 := X.step g1 Terminals.p577009 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (8243:ℕ)≠5) (X.colored_q g2 Terminals.p8243 (by decide) (by decide) (by decide) (by decide))

theorem ban1167217 (rp : Nat.Prime 1167217) (g0 : Signal n 2 1167217) : False := by
  have g1 : Signal n 1167217 44893 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 44893 22447 := X.step g1 Terminals.p44893 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 22447 23 := X.step g2 Terminals.p22447 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g3 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban1175953 (rp : Nat.Prime 1175953) (g0 : Signal n 2 1175953) : False := by
  have g1 : Signal n 1175953 1459 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1459 5 := X.step g1 Terminals.p1459 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 1459 73 := X.step g1 Terminals.p1459 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 73 37 := X.step g3 Terminals.p73 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 37 19 := X.step g4 Terminals.p37 (by decide) (by decide) (by decide) (by decide +kernel)
  have g6 : Signal n 19 5 := X.step g5 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g6 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1176433 (rp : Nat.Prime 1176433) (g0 : Signal n 2 1176433) : False := by
  have g1 : Signal n 1176433 4943 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4943:ℕ)≠5) (X.colored_q g1 Terminals.p4943 (by decide) (by decide) (by decide) (by decide))

theorem ban1178833 (rp : Nat.Prime 1178833) (g0 : Signal n 2 1178833) : False := by
  have g1 : Signal n 1178833 911 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (911:ℕ)≠5) (X.colored_q g1 Terminals.p911 (by decide) (by decide) (by decide) (by decide))

theorem ban1180897 (rp : Nat.Prime 1180897) (g0 : Signal n 2 1180897) : False := by
  have g1 : Signal n 1180897 3413 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (3413:ℕ)≠5) (X.colored_q g1 Terminals.p3413 (by decide) (by decide) (by decide) (by decide))

theorem ban1192369 (rp : Nat.Prime 1192369) (g0 : Signal n 2 1192369) : False := by
  have g1 : Signal n 1192369 119237 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (119237:ℕ)≠5) (X.colored_q g1 Terminals.p119237 (by decide) (by decide) (by decide) (by decide))

theorem ban1193233 (rp : Nat.Prime 1193233) (g0 : Signal n 2 1193233) : False := by
  have g1 : Signal n 1193233 2939 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (2939:ℕ)≠5) (X.colored_q g1 Terminals.p2939 (by decide) (by decide) (by decide) (by decide))

theorem ban1195153 (rp : Nat.Prime 1195153) (g0 : Signal n 2 1195153) : False := by
  have g1 : Signal n 1195153 597577 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 597577 4093 := X.step g1 Terminals.p597577 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 4093 89 := X.step g2 Terminals.p4093 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (89:ℕ)≠5) (X.colored_q g3 Terminals.p89 (by decide) (by decide) (by decide) (by decide))

theorem ban1216177 (rp : Nat.Prime 1216177) (g0 : Signal n 2 1216177) : False := by
  have g1 : Signal n 1216177 608089 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 608089 49 := X.step g1 Terminals.p608089 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1221457 (rp : Nat.Prime 1221457) (g0 : Signal n 2 1221457) : False := by
  have g1 : Signal n 1221457 7 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1221457 2029 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 2029 7 := X.step g2 Terminals.p2029 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1222513 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 1222513) (g0 : Signal n 2 1222513) : False := by
  have g1 : Signal n 1222513 611257 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 611257 9859 := X.step g1 Terminals.p611257 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 9859 5 := X.step g2 Terminals.p9859 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1224337 (rp : Nat.Prime 1224337) (g0 : Signal n 2 1224337) : False := by
  have g1 : Signal n 1224337 612169 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 612169 5 := X.step g1 Terminals.p612169 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 612169 277 := X.step g1 Terminals.p612169 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 277 139 := X.step g3 Terminals.p277 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 139 5 := X.step g4 Terminals.p139 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g5 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1224481 (rp : Nat.Prime 1224481) (g0 : Signal n 2 1224481) : False := by
  have g1 : Signal n 1224481 587 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (587:ℕ)≠5) (X.colored_q g1 Terminals.p587 (by decide) (by decide) (by decide) (by decide))

theorem ban1238449 (rp : Nat.Prime 1238449) (g0 : Signal n 2 1238449) : False := by
  have g1 : Signal n 1238449 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1248673 (rp : Nat.Prime 1248673) (g0 : Signal n 2 1248673) : False := by
  have g1 : Signal n 1248673 1129 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1129 113 := X.step g1 Terminals.p1129 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (113:ℕ)≠5) (X.colored_q g2 Terminals.p113 (by decide) (by decide) (by decide) (by decide))

theorem ban1284433 (rp : Nat.Prime 1284433) (g0 : Signal n 2 1284433) : False := by
  have g1 : Signal n 1284433 642217 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 642217 321109 := X.step g1 Terminals.p642217 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 321109 197 := X.step g2 Terminals.p321109 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (197:ℕ)≠5) (X.colored_q g3 Terminals.p197 (by decide) (by decide) (by decide) (by decide))

theorem ban1305121 (rp : Nat.Prime 1305121) (g0 : Signal n 2 1305121) : False := by
  have g1 : Signal n 1305121 101 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (101:ℕ)≠5) (X.colored_q g1 Terminals.p101 (by decide) (by decide) (by decide) (by decide))

theorem ban1317697 (rp : Nat.Prime 1317697) (g0 : Signal n 2 1317697) : False := by
  have g1 : Signal n 1317697 1423 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1423 89 := X.step g1 Terminals.p1423 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (89:ℕ)≠5) (X.colored_q g2 Terminals.p89 (by decide) (by decide) (by decide) (by decide))

theorem ban1319377 (rp : Nat.Prime 1319377) (g0 : Signal n 2 1319377) : False := by
  have g1 : Signal n 1319377 659689 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 659689 5 := X.step g1 Terminals.p659689 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 659689 1609 := X.step g1 Terminals.p659689 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 1609 5 := X.step g3 Terminals.p1609 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1334833 (rp : Nat.Prime 1334833) (g0 : Signal n 2 1334833) : False := by
  have g1 : Signal n 1334833 667417 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 667417 307 := X.step g1 Terminals.p667417 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 307 11 := X.step g2 Terminals.p307 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g3 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban1349233 (rp : Nat.Prime 1349233) (g0 : Signal n 2 1349233) : False := by
  have g1 : Signal n 1349233 1933 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1933 967 := X.step g1 Terminals.p1933 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 967 121 := X.step g2 Terminals.p967 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g3 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban1358257 (rp : Nat.Prime 1358257) (g0 : Signal n 2 1358257) : False := by
  have g1 : Signal n 1358257 107 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (107:ℕ)≠5) (X.colored_q g1 Terminals.p107 (by decide) (by decide) (by decide) (by decide))

theorem ban1359313 (rp : Nat.Prime 1359313) (g0 : Signal n 2 1359313) : False := by
  have g1 : Signal n 1359313 121 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g1 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban1365361 (rp : Nat.Prime 1365361) (g0 : Signal n 2 1365361) : False := by
  have g1 : Signal n 1365361 1163 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1163:ℕ)≠5) (X.colored_q g1 Terminals.p1163 (by decide) (by decide) (by decide) (by decide))

theorem ban1368529 (rp : Nat.Prime 1368529) (g0 : Signal n 2 1368529) : False := by
  have g1 : Signal n 1368529 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1368529 1279 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 1279 5 := X.step g2 Terminals.p1279 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1385953 (rp : Nat.Prime 1385953) (g0 : Signal n 2 1385953) : False := by
  have g1 : Signal n 1385953 1201 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1201 601 := X.step g1 Terminals.p1201 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 601 43 := X.step g2 Terminals.p601 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 43 11 := X.step g3 Terminals.p43 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g4 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban1388593 (rp : Nat.Prime 1388593) (g0 : Signal n 2 1388593) : False := by
  have g1 : Signal n 1388593 40841 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (40841:ℕ)≠5) (X.colored_q g1 Terminals.p40841 (by decide) (by decide) (by decide) (by decide))

theorem ban1396033 (rp : Nat.Prime 1396033) (g0 : Signal n 2 1396033) : False := by
  have g1 : Signal n 1396033 698017 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 698017 829 := X.step g1 Terminals.p698017 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 829 83 := X.step g2 Terminals.p829 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (83:ℕ)≠5) (X.colored_q g3 Terminals.p83 (by decide) (by decide) (by decide) (by decide))

theorem ban1405681 (rp : Nat.Prime 1405681) (g0 : Signal n 2 1405681) : False := by
  have g1 : Signal n 1405681 3331 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 3331 49 := X.step g1 Terminals.p3331 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1419697 (rp : Nat.Prime 1419697) (g0 : Signal n 2 1419697) : False := by
  have g1 : Signal n 1419697 4409 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4409:ℕ)≠5) (X.colored_q g1 Terminals.p4409 (by decide) (by decide) (by decide) (by decide))

theorem ban1428529 (rp : Nat.Prime 1428529) (g0 : Signal n 2 1428529) : False := by
  have g1 : Signal n 1428529 6211 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 6211 1553 := X.step g1 Terminals.p6211 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1553:ℕ)≠5) (X.colored_q g2 Terminals.p1553 (by decide) (by decide) (by decide) (by decide))

theorem ban1429249 (rp : Nat.Prime 1429249) (g0 : Signal n 2 1429249) : False := by
  have g1 : Signal n 1429249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1451713 (rp : Nat.Prime 1451713) (g0 : Signal n 2 1451713) : False := by
  have g1 : Signal n 1451713 19 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1451713 151 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 151 19 := X.step g2 Terminals.p151 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p19 (by decide) (by decide) (by decide)

theorem ban1460497 (rp : Nat.Prime 1460497) (g0 : Signal n 2 1460497) : False := by
  have g1 : Signal n 1460497 169 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=13) g1 Terminals.p13 (by decide) (by decide) (by decide)

theorem ban1479217 (rp : Nat.Prime 1479217) (g0 : Signal n 2 1479217) : False := by
  have g1 : Signal n 1479217 56893 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 56893 28447 := X.step g1 Terminals.p56893 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 28447 7 := X.step g2 Terminals.p28447 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 1479217 13 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 13 7 := X.step g4 Terminals.p13 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g3 g5 (by decide) Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1483393 (rp : Nat.Prime 1483393) (g0 : Signal n 2 1483393) : False := by
  have g1 : Signal n 1483393 67427 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (67427:ℕ)≠5) (X.colored_q g1 Terminals.p67427 (by decide) (by decide) (by decide) (by decide))

theorem ban1486609 (rp : Nat.Prime 1486609) (g0 : Signal n 2 1486609) : False := by
  have g1 : Signal n 1486609 3163 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 3163 113 := X.step g1 Terminals.p3163 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (113:ℕ)≠5) (X.colored_q g2 Terminals.p113 (by decide) (by decide) (by decide) (by decide))

theorem ban1489729 (rp : Nat.Prime 1489729) (g0 : Signal n 2 1489729) : False := by
  have g1 : Signal n 1489729 467 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (467:ℕ)≠5) (X.colored_q g1 Terminals.p467 (by decide) (by decide) (by decide) (by decide))

theorem ban1490641 (rp : Nat.Prime 1490641) (g0 : Signal n 2 1490641) : False := by
  have g1 : Signal n 1490641 4463 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (4463:ℕ)≠5) (X.colored_q g1 Terminals.p4463 (by decide) (by decide) (by decide) (by decide))

theorem ban1504417 (rp : Nat.Prime 1504417) (g0 : Signal n 2 1504417) : False := by
  have g1 : Signal n 1504417 109 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 109 11 := X.step g1 Terminals.p109 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11:ℕ)≠5) (X.colored_q g2 Terminals.p11 (by decide) (by decide) (by decide) (by decide))

theorem ban1516513 (rp : Nat.Prime 1516513) (g0 : Signal n 2 1516513) : False := by
  have g1 : Signal n 1516513 1583 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1583:ℕ)≠5) (X.colored_q g1 Terminals.p1583 (by decide) (by decide) (by decide) (by decide))

theorem ban1553809 (rp : Nat.Prime 1553809) (g0 : Signal n 2 1553809) : False := by
  have g1 : Signal n 1553809 155381 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (155381:ℕ)≠5) (X.colored_q g1 Terminals.p155381 (by decide) (by decide) (by decide) (by decide))

theorem ban1555249 (rp : Nat.Prime 1555249) (g0 : Signal n 2 1555249) : False := by
  have g1 : Signal n 1555249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1570897 (rp : Nat.Prime 1570897) (g0 : Signal n 2 1570897) : False := by
  have g1 : Signal n 1570897 112207 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 112207 7013 := X.step g1 Terminals.p112207 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (7013:ℕ)≠5) (X.colored_q g2 Terminals.p7013 (by decide) (by decide) (by decide) (by decide))

theorem ban1571569 (rp : Nat.Prime 1571569) (g0 : Signal n 2 1571569) : False := by
  have g1 : Signal n 1571569 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1571569 157 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 157 79 := X.step g2 Terminals.p157 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 79 5 := X.step g3 Terminals.p79 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g4 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1573009 (rp : Nat.Prime 1573009) (g0 : Signal n 2 1573009) : False := by
  have g1 : Signal n 1573009 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1573009 19 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 19 5 := X.step g2 Terminals.p19 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1581169 (rp : Nat.Prime 1581169) (g0 : Signal n 2 1581169) : False := by
  have g1 : Signal n 1581169 131 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (131:ℕ)≠5) (X.colored_q g1 Terminals.p131 (by decide) (by decide) (by decide) (by decide))

theorem ban1611697 (rp : Nat.Prime 1611697) (g0 : Signal n 2 1611697) : False := by
  have g1 : Signal n 1611697 73259 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (73259:ℕ)≠5) (X.colored_q g1 Terminals.p73259 (by decide) (by decide) (by decide) (by decide))

theorem ban1612033 (rp : Nat.Prime 1612033) (g0 : Signal n 2 1612033) : False := by
  have g1 : Signal n 1612033 806017 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 806017 21211 := X.step g1 Terminals.p806017 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 21211 5303 := X.step g2 Terminals.p21211 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (5303:ℕ)≠5) (X.colored_q g3 Terminals.p5303 (by decide) (by decide) (by decide) (by decide))

theorem ban1628689 (rp : Nat.Prime 1628689) (g0 : Signal n 2 1628689) : False := by
  have g1 : Signal n 1628689 5 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1628689 439 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 439 5 := X.step g2 Terminals.p439 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g1 g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1629169 (rp : Nat.Prime 1629169) (g0 : Signal n 2 1629169) : False := by
  have g1 : Signal n 1629169 162917 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (162917:ℕ)≠5) (X.colored_q g1 Terminals.p162917 (by decide) (by decide) (by decide) (by decide))

theorem ban1639153 (rp : Nat.Prime 1639153) (g0 : Signal n 2 1639153) : False := by
  have g1 : Signal n 1639153 74507 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (74507:ℕ)≠5) (X.colored_q g1 Terminals.p74507 (by decide) (by decide) (by decide) (by decide))

theorem ban1656673 (rp : Nat.Prime 1656673) (g0 : Signal n 2 1656673) : False := by
  have g1 : Signal n 1656673 15629 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (15629:ℕ)≠5) (X.colored_q g1 Terminals.p15629 (by decide) (by decide) (by decide) (by decide))

theorem ban1658353 (rp : Nat.Prime 1658353) (g0 : Signal n 2 1658353) : False := by
  have g1 : Signal n 1658353 829177 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 829177 49 := X.step g1 Terminals.p829177 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1661137 (rp : Nat.Prime 1661137) (g0 : Signal n 2 1661137) : False := by
  have g1 : Signal n 1661137 48857 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (48857:ℕ)≠5) (X.colored_q g1 Terminals.p48857 (by decide) (by decide) (by decide) (by decide))

theorem ban1669489 (rp : Nat.Prime 1669489) (g0 : Signal n 2 1669489) : False := by
  have g1 : Signal n 1669489 166949 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (166949:ℕ)≠5) (X.colored_q g1 Terminals.p166949 (by decide) (by decide) (by decide) (by decide))

theorem ban1672081 (rp : Nat.Prime 1672081) (g0 : Signal n 2 1672081) : False := by
  have g1 : Signal n 1672081 227 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (227:ℕ)≠5) (X.colored_q g1 Terminals.p227 (by decide) (by decide) (by decide) (by decide))

theorem ban1672849 (rp : Nat.Prime 1672849) (g0 : Signal n 2 1672849) : False := by
  have g1 : Signal n 1672849 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1672897 (rp : Nat.Prime 1672897) (g0 : Signal n 2 1672897) : False := by
  have g1 : Signal n 1672897 836449 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 836449 25 := X.step g1 Terminals.p836449 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1685617 (rp : Nat.Prime 1685617) (g0 : Signal n 2 1685617) : False := by
  have g1 : Signal n 1685617 4507 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 4507 49 := X.step g1 Terminals.p4507 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1695553 (rp : Nat.Prime 1695553) (g0 : Signal n 2 1695553) : False := by
  have g1 : Signal n 1695553 431 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (431:ℕ)≠5) (X.colored_q g1 Terminals.p431 (by decide) (by decide) (by decide) (by decide))

theorem ban1696657 (rp : Nat.Prime 1696657) (g0 : Signal n 2 1696657) : False := by
  have g1 : Signal n 1696657 983 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (983:ℕ)≠5) (X.colored_q g1 Terminals.p983 (by decide) (by decide) (by decide) (by decide))

theorem ban1699249 (rp : Nat.Prime 1699249) (g0 : Signal n 2 1699249) : False := by
  have g1 : Signal n 1699249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1708657 (rp : Nat.Prime 1708657) (g0 : Signal n 2 1708657) : False := by
  have g1 : Signal n 1708657 961 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=31) g1 Terminals.p31 (by decide) (by decide) (by decide)

theorem ban1712497 (rp : Nat.Prime 1712497) (g0 : Signal n 2 1712497) : False := by
  have g1 : Signal n 1712497 856249 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 856249 25 := X.step g1 Terminals.p856249 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1720177 (rp : Nat.Prime 1720177) (g0 : Signal n 2 1720177) : False := by
  have g1 : Signal n 1720177 860089 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 860089 11 := X.step g1 Terminals.p860089 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 860089 1117 := X.step g1 Terminals.p860089 (by decide) (by decide) (by decide) (by decide +kernel)
  have g4 : Signal n 1117 43 := X.step g3 Terminals.p1117 (by decide) (by decide) (by decide) (by decide +kernel)
  have g5 : Signal n 43 11 := X.step g4 Terminals.p43 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit g2 g5 (by decide) Terminals.p11 (by decide) (by decide) (by decide)

theorem ban1729249 (rp : Nat.Prime 1729249) (g0 : Signal n 2 1729249) : False := by
  have g1 : Signal n 1729249 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1734193 (rp : Nat.Prime 1734193) (g0 : Signal n 2 1734193) : False := by
  have g1 : Signal n 1734193 11261 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (11261:ℕ)≠5) (X.colored_q g1 Terminals.p11261 (by decide) (by decide) (by decide) (by decide))

theorem ban1745137 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 1745137) (g0 : Signal n 2 1745137) : False := by
  have g1 : Signal n 1745137 11953 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 11953 139 := X.step g1 Terminals.p11953 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 139 5 := X.step g2 Terminals.p139 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g3 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1746673 (phase : padicValNat 2 (n.factorization 17)=1) (rp : Nat.Prime 1746673) (g0 : Signal n 2 1746673) : False := by
  have g1 : Signal n 1746673 139 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 139 5 := X.step g1 Terminals.p139 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) g2 (by decide) Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1748833 (rp : Nat.Prime 1748833) (g0 : Signal n 2 1748833) : False := by
  have g1 : Signal n 1748833 421 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 421 211 := X.step g1 Terminals.p421 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 211 53 := X.step g2 Terminals.p211 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (53:ℕ)≠5) (X.colored_q g3 Terminals.p53 (by decide) (by decide) (by decide) (by decide))

theorem ban1764817 (rp : Nat.Prime 1764817) (g0 : Signal n 2 1764817) : False := by
  have g1 : Signal n 1764817 827 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (827:ℕ)≠5) (X.colored_q g1 Terminals.p827 (by decide) (by decide) (by decide) (by decide))

theorem ban1774321 (rp : Nat.Prime 1774321) (g0 : Signal n 2 1774321) : False := by
  have g1 : Signal n 1774321 80651 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (80651:ℕ)≠5) (X.colored_q g1 Terminals.p80651 (by decide) (by decide) (by decide) (by decide))

theorem ban1784257 (rp : Nat.Prime 1784257) (g0 : Signal n 2 1784257) : False := by
  have g1 : Signal n 1784257 127447 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 127447 179 := X.step g1 Terminals.p127447 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (179:ℕ)≠5) (X.colored_q g2 Terminals.p179 (by decide) (by decide) (by decide) (by decide))

theorem ban1789153 (rp : Nat.Prime 1789153) (g0 : Signal n 2 1789153) : False := by
  have g1 : Signal n 1789153 239 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (239:ℕ)≠5) (X.colored_q g1 Terminals.p239 (by decide) (by decide) (by decide) (by decide))

theorem ban1791457 (rp : Nat.Prime 1791457) (g0 : Signal n 2 1791457) : False := by
  have g1 : Signal n 1791457 895729 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 895729 479 := X.step g1 Terminals.p895729 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (479:ℕ)≠5) (X.colored_q g2 Terminals.p479 (by decide) (by decide) (by decide) (by decide))

theorem ban1793137 (rp : Nat.Prime 1793137) (g0 : Signal n 2 1793137) : False := by
  have g1 : Signal n 1793137 1373 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1373:ℕ)≠5) (X.colored_q g1 Terminals.p1373 (by decide) (by decide) (by decide) (by decide))

theorem ban1793329 (rp : Nat.Prime 1793329) (g0 : Signal n 2 1793329) : False := by
  have g1 : Signal n 1793329 137 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (137:ℕ)≠5) (X.colored_q g1 Terminals.p137 (by decide) (by decide) (by decide) (by decide))

theorem ban1803553 (rp : Nat.Prime 1803553) (g0 : Signal n 2 1803553) : False := by
  have g1 : Signal n 1803553 1931 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1931:ℕ)≠5) (X.colored_q g1 Terminals.p1931 (by decide) (by decide) (by decide) (by decide))

theorem ban1807297 (rp : Nat.Prime 1807297) (g0 : Signal n 2 1807297) : False := by
  have g1 : Signal n 1807297 903649 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 903649 25 := X.step g1 Terminals.p903649 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g2 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1807537 (rp : Nat.Prime 1807537) (g0 : Signal n 2 1807537) : False := by
  have g1 : Signal n 1807537 6899 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (6899:ℕ)≠5) (X.colored_q g1 Terminals.p6899 (by decide) (by decide) (by decide) (by decide))

theorem ban1826257 (rp : Nat.Prime 1826257) (g0 : Signal n 2 1826257) : False := by
  have g1 : Signal n 1826257 130447 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 130447 263 := X.step g1 Terminals.p130447 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (263:ℕ)≠5) (X.colored_q g2 Terminals.p263 (by decide) (by decide) (by decide) (by decide))

theorem ban1832353 (rp : Nat.Prime 1832353) (g0 : Signal n 2 1832353) : False := by
  have g1 : Signal n 1832353 916177 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 916177 3607 := X.step g1 Terminals.p916177 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 3607 41 := X.step g2 Terminals.p3607 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41:ℕ)≠5) (X.colored_q g3 Terminals.p41 (by decide) (by decide) (by decide) (by decide))

theorem ban1834513 (rp : Nat.Prime 1834513) (g0 : Signal n 2 1834513) : False := by
  have g1 : Signal n 1834513 1367 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1367:ℕ)≠5) (X.colored_q g1 Terminals.p1367 (by decide) (by decide) (by decide) (by decide))

theorem ban1839697 (rp : Nat.Prime 1839697) (g0 : Signal n 2 1839697) : False := by
  have g1 : Signal n 1839697 397 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 397 199 := X.step g1 Terminals.p397 (by decide) (by decide) (by decide) (by decide +kernel)
  have g3 : Signal n 199 25 := X.step g2 Terminals.p199 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g3 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1845457 (rp : Nat.Prime 1845457) (g0 : Signal n 2 1845457) : False := by
  have g1 : Signal n 1845457 922729 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 922729 53 := X.step g1 Terminals.p922729 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (53:ℕ)≠5) (X.colored_q g2 Terminals.p53 (by decide) (by decide) (by decide) (by decide))

theorem ban1857553 (rp : Nat.Prime 1857553) (g0 : Signal n 2 1857553) : False := by
  have g1 : Signal n 1857553 48883 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 48883 121 := X.step g1 Terminals.p48883 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=11) g2 Terminals.p11 (by decide) (by decide) (by decide)

theorem ban1873969 (rp : Nat.Prime 1873969) (g0 : Signal n 2 1873969) : False := by
  have g1 : Signal n 1873969 1409 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1409:ℕ)≠5) (X.colored_q g1 Terminals.p1409 (by decide) (by decide) (by decide) (by decide))

theorem ban1876657 (rp : Nat.Prime 1876657) (g0 : Signal n 2 1876657) : False := by
  have g1 : Signal n 1876657 134047 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 134047 71 := X.step g1 Terminals.p134047 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (71:ℕ)≠5) (X.colored_q g2 Terminals.p71 (by decide) (by decide) (by decide) (by decide))

theorem ban1882417 (rp : Nat.Prime 1882417) (g0 : Signal n 2 1882417) : False := by
  have g1 : Signal n 1882417 941209 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 941209 94121 := X.step g1 Terminals.p941209 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (94121:ℕ)≠5) (X.colored_q g2 Terminals.p94121 (by decide) (by decide) (by decide) (by decide))

theorem ban1884721 (rp : Nat.Prime 1884721) (g0 : Signal n 2 1884721) : False := by
  have g1 : Signal n 1884721 7919 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (7919:ℕ)≠5) (X.colored_q g1 Terminals.p7919 (by decide) (by decide) (by decide) (by decide))

theorem ban1921729 (rp : Nat.Prime 1921729) (g0 : Signal n 2 1921729) : False := by
  have g1 : Signal n 1921729 192173 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (192173:ℕ)≠5) (X.colored_q g1 Terminals.p192173 (by decide) (by decide) (by decide) (by decide))

theorem ban1936609 (rp : Nat.Prime 1936609) (g0 : Signal n 2 1936609) : False := by
  have g1 : Signal n 1936609 14897 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (14897:ℕ)≠5) (X.colored_q g1 Terminals.p14897 (by decide) (by decide) (by decide) (by decide))

theorem ban1956049 (rp : Nat.Prime 1956049) (g0 : Signal n 2 1956049) : False := by
  have g1 : Signal n 1956049 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1960369 (rp : Nat.Prime 1960369) (g0 : Signal n 2 1960369) : False := by
  have g1 : Signal n 1960369 97 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 97 49 := X.step g1 Terminals.p97 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1962193 (rp : Nat.Prime 1962193) (g0 : Signal n 2 1962193) : False := by
  have g1 : Signal n 1962193 163 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 163 41 := X.step g1 Terminals.p163 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (41:ℕ)≠5) (X.colored_q g2 Terminals.p41 (by decide) (by decide) (by decide) (by decide))

theorem ban1983649 (rp : Nat.Prime 1983649) (g0 : Signal n 2 1983649) : False := by
  have g1 : Signal n 1983649 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1984849 (rp : Nat.Prime 1984849) (g0 : Signal n 2 1984849) : False := by
  have g1 : Signal n 1984849 25 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=5) g1 Terminals.p5 (by decide) (by decide) (by decide)

theorem ban1992337 (rp : Nat.Prime 1992337) (g0 : Signal n 2 1992337) : False := by
  have g1 : Signal n 1992337 996169 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 996169 49 := X.step g1 Terminals.p996169 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.square_hit (p:=7) g2 Terminals.p7 (by decide) (by decide) (by decide)

theorem ban1996417 (rp : Nat.Prime 1996417) (g0 : Signal n 2 1996417) : False := by
  have g1 : Signal n 1996417 34421 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (34421:ℕ)≠5) (X.colored_q g1 Terminals.p34421 (by decide) (by decide) (by decide) (by decide))

theorem ban1997617 (rp : Nat.Prime 1997617) (g0 : Signal n 2 1997617) : False := by
  have g1 : Signal n 1997617 1471 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  have g2 : Signal n 1471 23 := X.step g1 Terminals.p1471 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (23:ℕ)≠5) (X.colored_q g2 Terminals.p23 (by decide) (by decide) (by decide) (by decide))

theorem ban2000209 (rp : Nat.Prime 2000209) (g0 : Signal n 2 2000209) : False := by
  have g1 : Signal n 2000209 1439 := X.step g0 rp (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1439:ℕ)≠5) (X.colored_q g1 Terminals.p1439 (by decide) (by decide) (by decide) (by decide))

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block251 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 251≤k) (hi : k<507) : False := by
  have listed := in_block (rows:=[20,26,80,96,210]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=13009 := by omega
    exact ban13009 X rp sig
  · obtain rfl : r=13297 := by omega
    exact ban13297 X rp sig
  · obtain rfl : r=15889 := by omega
    exact ban15889 X rp sig
  · obtain rfl : r=16657 := by omega
    exact ban16657 X rp sig
  · obtain rfl : r=22129 := by omega
    exact ban22129 X rp sig

theorem block507 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 507≤k) (hi : k<763) : False := by
  have listed := in_block (rows:=[70,239]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=27697 := by omega
    exact ban27697 X rp sig
  · obtain rfl : r=35809 := by omega
    exact ban35809 X rp sig

theorem block763 {k : ℕ} (check : scan k=true) (lo : 763≤k) (hi : k<1019) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block1019 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 1019≤k) (hi : k<1275) : False := by
  have listed := in_block (rows:=[90,152,198]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=53233 := by omega
    exact ban53233 X phase rp sig
  · obtain rfl : r=56209 := by omega
    exact ban56209 X rp sig
  · obtain rfl : r=58417 := by omega
    exact ban58417 X rp sig

theorem block1275 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 1275≤k) (hi : k<1531) : False := by
  have listed := in_block (rows:=[211]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=71329 := by omega
  exact ban71329 X rp sig

theorem block1531 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 1531≤k) (hi : k<1787) : False := by
  have listed := in_block (rows:=[76,246]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=77137 := by omega
    exact ban77137 X rp sig
  · obtain rfl : r=85297 := by omega
    exact ban85297 X rp sig

theorem block1787 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 1787≤k) (hi : k<2043) : False := by
  have listed := in_block (rows:=[172]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=94033 := by omega
  exact ban94033 X rp sig

theorem block2043 {k : ℕ} (check : scan k=true) (lo : 2043≤k) (hi : k<2299) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block2299 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 2299≤k) (hi : k<2555) : False := by
  have listed := in_block (rows:=[48]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=112657 := by omega
  exact ban112657 X phase rp sig

theorem block2555 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 2555≤k) (hi : k<2811) : False := by
  have listed := in_block (rows:=[47,234,242]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=124897 := by omega
    exact ban124897 X rp sig
  · obtain rfl : r=133873 := by omega
    exact ban133873 X phase rp sig
  · obtain rfl : r=134257 := by omega
    exact ban134257 X rp sig

theorem block2811 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 2811≤k) (hi : k<3067) : False := by
  have listed := in_block (rows:=[76,91,155]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=138577 := by omega
    exact ban138577 X rp sig
  · obtain rfl : r=139297 := by omega
    exact ban139297 X rp sig
  · obtain rfl : r=142369 := by omega
    exact ban142369 X rp sig

theorem block3067 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 3067≤k) (hi : k<3323) : False := by
  have listed := in_block (rows:=[74,127,138]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=150769 := by omega
    exact ban150769 X rp sig
  · obtain rfl : r=153313 := by omega
    exact ban153313 X rp sig
  · obtain rfl : r=153841 := by omega
    exact ban153841 X rp sig

theorem block3323 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 3323≤k) (hi : k<3579) : False := by
  have listed := in_block (rows:=[6]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=159793 := by omega
  exact ban159793 X rp sig

theorem block3579 {k : ℕ} (check : scan k=true) (lo : 3579≤k) (hi : k<3835) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block3835 {k : ℕ} (check : scan k=true) (lo : 3835≤k) (hi : k<4091) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block4091 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 4091≤k) (hi : k<4347) : False := by
  have listed := in_block (rows:=[15,231]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=197089 := by omega
    exact ban197089 X rp sig
  · obtain rfl : r=207457 := by omega
    exact ban207457 X rp sig

theorem block4347 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 4347≤k) (hi : k<4603) : False := by
  have listed := in_block (rows:=[114,145,244]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=214129 := by omega
    exact ban214129 X rp sig
  · obtain rfl : r=215617 := by omega
    exact ban215617 X rp sig
  · obtain rfl : r=220369 := by omega
    exact ban220369 X rp sig

theorem block4603 {k : ℕ} (check : scan k=true) (lo : 4603≤k) (hi : k<4859) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block4859 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 4859≤k) (hi : k<5115) : False := by
  have listed := in_block (rows:=[2,30,67,108,255]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=233329 := by omega
    exact ban233329 X rp sig
  · obtain rfl : r=234673 := by omega
    exact ban234673 X rp sig
  · obtain rfl : r=236449 := by omega
    exact ban236449 X rp sig
  · obtain rfl : r=238417 := by omega
    exact ban238417 X phase rp sig
  · obtain rfl : r=245473 := by omega
    exact ban245473 X rp sig

theorem block5115 {k : ℕ} (check : scan k=true) (lo : 5115≤k) (hi : k<5371) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block5371 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 5371≤k) (hi : k<5627) : False := by
  have listed := in_block (rows:=[36]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=259537 := by omega
  exact ban259537 X rp sig

theorem block5627 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 5627≤k) (hi : k<5883) : False := by
  have listed := in_block (rows:=[10,20,62,245]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=270577 := by omega
    exact ban270577 X rp sig
  · obtain rfl : r=271057 := by omega
    exact ban271057 X phase rp sig
  · obtain rfl : r=273073 := by omega
    exact ban273073 X rp sig
  · obtain rfl : r=281857 := by omega
    exact ban281857 X rp sig

theorem block5883 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 5883≤k) (hi : k<6139) : False := by
  have listed := in_block (rows:=[184,218,247]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=291217 := by omega
    exact ban291217 X rp sig
  · obtain rfl : r=292849 := by omega
    exact ban292849 X rp sig
  · obtain rfl : r=294241 := by omega
    exact ban294241 X rp sig

theorem block6139 {k : ℕ} (check : scan k=true) (lo : 6139≤k) (hi : k<6395) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block6395 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 6395≤k) (hi : k<6651) : False := by
  have listed := in_block (rows:=[96,204]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=311569 := by omega
    exact ban311569 X rp sig
  · obtain rfl : r=316753 := by omega
    exact ban316753 X rp sig

theorem block6651 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 6651≤k) (hi : k<6907) : False := by
  have listed := in_block (rows:=[131,150]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=325537 := by omega
    exact ban325537 X rp sig
  · obtain rfl : r=326449 := by omega
    exact ban326449 X rp sig

theorem block6907 {k : ℕ} (check : scan k=true) (lo : 6907≤k) (hi : k<7163) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block7163 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 7163≤k) (hi : k<7419) : False := by
  have listed := in_block (rows:=[194]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=353137 := by omega
  exact ban353137 X rp sig

theorem block7419 {k : ℕ} (check : scan k=true) (lo : 7419≤k) (hi : k<7675) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block7675 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 7675≤k) (hi : k<7931) : False := by
  have listed := in_block (rows:=[24,34,52,171]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=369553 := by omega
    exact ban369553 X rp sig
  · obtain rfl : r=370033 := by omega
    exact ban370033 X rp sig
  · obtain rfl : r=370897 := by omega
    exact ban370897 X rp sig
  · obtain rfl : r=376609 := by omega
    exact ban376609 X rp sig

theorem block7931 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 7931≤k) (hi : k<8187) : False := by
  have listed := in_block (rows:=[138,158]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=387313 := by omega
    exact ban387313 X rp sig
  · obtain rfl : r=388273 := by omega
    exact ban388273 X rp sig

theorem block8187 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 8187≤k) (hi : k<8443) : False := by
  have listed := in_block (rows:=[142]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=399793 := by omega
  exact ban399793 X rp sig

theorem block8443 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 8443≤k) (hi : k<8699) : False := by
  have listed := in_block (rows:=[128,198]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=411409 := by omega
    exact ban411409 X rp sig
  · obtain rfl : r=414769 := by omega
    exact ban414769 X rp sig

theorem block8699 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 8699≤k) (hi : k<8955) : False := by
  have listed := in_block (rows:=[15,55]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=418273 := by omega
    exact ban418273 X rp sig
  · obtain rfl : r=420193 := by omega
    exact ban420193 X rp sig

theorem block8955 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 8955≤k) (hi : k<9211) : False := by
  have listed := in_block (rows:=[91,94]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=434209 := by omega
    exact ban434209 X rp sig
  · obtain rfl : r=434353 := by omega
    exact ban434353 X rp sig

theorem block9211 {k : ℕ} (check : scan k=true) (lo : 9211≤k) (hi : k<9467) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block9467 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 9467≤k) (hi : k<9723) : False := by
  have listed := in_block (rows:=[44,113]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=456529 := by omega
    exact ban456529 X rp sig
  · obtain rfl : r=459841 := by omega
    exact ban459841 X rp sig

theorem block9723 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 9723≤k) (hi : k<9979) : False := by
  have listed := in_block (rows:=[26,48,179]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=467953 := by omega
    exact ban467953 X rp sig
  · obtain rfl : r=469009 := by omega
    exact ban469009 X rp sig
  · obtain rfl : r=475297 := by omega
    exact ban475297 X rp sig

theorem block9979 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 9979≤k) (hi : k<10235) : False := by
  have listed := in_block (rows:=[162]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=486769 := by omega
  exact ban486769 X rp sig

theorem block10235 {k : ℕ} (check : scan k=true) (lo : 10235≤k) (hi : k<10491) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block10491 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 10491≤k) (hi : k<10747) : False := by
  have listed := in_block (rows:=[6,60]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=503857 := by omega
    exact ban503857 X rp sig
  · obtain rfl : r=506449 := by omega
    exact ban506449 X rp sig

theorem block10747 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 10747≤k) (hi : k<11003) : False := by
  have listed := in_block (rows:=[114,210,232,240,255]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=521329 := by omega
    exact ban521329 X rp sig
  · obtain rfl : r=525937 := by omega
    exact ban525937 X rp sig
  · obtain rfl : r=526993 := by omega
    exact ban526993 X rp sig
  · obtain rfl : r=527377 := by omega
    exact ban527377 X rp sig
  · obtain rfl : r=528097 := by omega
    exact ban528097 X rp sig

theorem block11003 {k : ℕ} (check : scan k=true) (lo : 11003≤k) (hi : k<11259) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block11259 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 11259≤k) (hi : k<11515) : False := by
  have listed := in_block (rows:=[17,105,146,232]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=541249 := by omega
    exact ban541249 X rp sig
  · obtain rfl : r=545473 := by omega
    exact ban545473 X rp sig
  · obtain rfl : r=547441 := by omega
    exact ban547441 X rp sig
  · obtain rfl : r=551569 := by omega
    exact ban551569 X rp sig

theorem block11515 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 11515≤k) (hi : k<11771) : False := by
  have listed := in_block (rows:=[179]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=561313 := by omega
  exact ban561313 X phase rp sig

theorem block11771 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 11771≤k) (hi : k<12027) : False := by
  have listed := in_block (rows:=[58,96,138,188,233]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=567793 := by omega
    exact ban567793 X rp sig
  · obtain rfl : r=569617 := by omega
    exact ban569617 X rp sig
  · obtain rfl : r=571633 := by omega
    exact ban571633 X rp sig
  · obtain rfl : r=574033 := by omega
    exact ban574033 X rp sig
  · obtain rfl : r=576193 := by omega
    exact ban576193 X rp sig

theorem block12027 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 12027≤k) (hi : k<12283) : False := by
  have listed := in_block (rows:=[107]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=582433 := by omega
  exact ban582433 X rp sig

theorem block12283 {k : ℕ} (check : scan k=true) (lo : 12283≤k) (hi : k<12539) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block12539 {k : ℕ} (check : scan k=true) (lo : 12539≤k) (hi : k<12795) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block12795 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 12795≤k) (hi : k<13051) : False := by
  have listed := in_block (rows:=[34]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=615793 := by omega
  exact ban615793 X rp sig

theorem block13051 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 13051≤k) (hi : k<13307) : False := by
  have listed := in_block (rows:=[100]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=631249 := by omega
  exact ban631249 X rp sig

theorem block13307 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 13307≤k) (hi : k<13563) : False := by
  have listed := in_block (rows:=[20,137]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=639697 := by omega
    exact ban639697 X rp sig
  · obtain rfl : r=645313 := by omega
    exact ban645313 X rp sig

theorem block13563 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 13563≤k) (hi : k<13819) : False := by
  have listed := in_block (rows:=[194]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=660337 := by omega
  exact ban660337 X rp sig

theorem block13819 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 13819≤k) (hi : k<14075) : False := by
  have listed := in_block (rows:=[22]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=664369 := by omega
  exact ban664369 X rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block14075 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 14075≤k) (hi : k<14331) : False := by
  have listed := in_block (rows:=[6]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=675889 := by omega
  exact ban675889 X rp sig

theorem block14331 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 14331≤k) (hi : k<14587) : False := by
  have listed := in_block (rows:=[38,58]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=689713 := by omega
    exact ban689713 X rp sig
  · obtain rfl : r=690673 := by omega
    exact ban690673 X rp sig

theorem block14587 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 14587≤k) (hi : k<14843) : False := by
  have listed := in_block (rows:=[234]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=711409 := by omega
  exact ban711409 X rp sig

theorem block14843 {k : ℕ} (check : scan k=true) (lo : 14843≤k) (hi : k<15099) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block15099 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 15099≤k) (hi : k<15355) : False := by
  have listed := in_block (rows:=[86]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=728881 := by omega
  exact ban728881 X rp sig

theorem block15355 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 15355≤k) (hi : k<15611) : False := by
  have listed := in_block (rows:=[49]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=739393 := by omega
  exact ban739393 X rp sig

theorem block15611 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 15611≤k) (hi : k<15867) : False := by
  have listed := in_block (rows:=[16]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=750097 := by omega
  exact ban750097 X rp sig

theorem block15867 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 15867≤k) (hi : k<16123) : False := by
  have listed := in_block (rows:=[230]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=772657 := by omega
  exact ban772657 X rp sig

theorem block16123 {k : ℕ} (check : scan k=true) (lo : 16123≤k) (hi : k<16379) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block16379 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 16379≤k) (hi : k<16635) : False := by
  have listed := in_block (rows:=[48,95]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=788497 := by omega
    exact ban788497 X rp sig
  · obtain rfl : r=790753 := by omega
    exact ban790753 X rp sig

theorem block16635 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 16635≤k) (hi : k<16891) : False := by
  have listed := in_block (rows:=[112,139]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=803857 := by omega
    exact ban803857 X rp sig
  · obtain rfl : r=805153 := by omega
    exact ban805153 X rp sig

theorem block16891 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 16891≤k) (hi : k<17147) : False := by
  have listed := in_block (rows:=[208]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=820753 := by omega
  exact ban820753 X rp sig

theorem block17147 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 17147≤k) (hi : k<17403) : False := by
  have listed := in_block (rows:=[152,170,254]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=830353 := by omega
    exact ban830353 X rp sig
  · obtain rfl : r=831217 := by omega
    exact ban831217 X rp sig
  · obtain rfl : r=835249 := by omega
    exact ban835249 X rp sig

theorem block17403 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 17403≤k) (hi : k<17659) : False := by
  have listed := in_block (rows:=[74,103,148,178,254]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=838897 := by omega
    exact ban838897 X rp sig
  · obtain rfl : r=840289 := by omega
    exact ban840289 X rp sig
  · obtain rfl : r=842449 := by omega
    exact ban842449 X rp sig
  · obtain rfl : r=843889 := by omega
    exact ban843889 X rp sig
  · obtain rfl : r=847537 := by omega
    exact ban847537 X rp sig

theorem block17659 {k : ℕ} (check : scan k=true) (lo : 17659≤k) (hi : k<17915) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block17915 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 17915≤k) (hi : k<18171) : False := by
  have listed := in_block (rows:=[14]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=860593 := by omega
  exact ban860593 X rp sig

theorem block18171 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 18171≤k) (hi : k<18427) : False := by
  have listed := in_block (rows:=[140,235]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=878929 := by omega
    exact ban878929 X rp sig
  · obtain rfl : r=883489 := by omega
    exact ban883489 X rp sig

theorem block18427 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 18427≤k) (hi : k<18683) : False := by
  have listed := in_block (rows:=[112]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=889873 := by omega
  exact ban889873 X phase rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block18683 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 18683≤k) (hi : k<18939) : False := by
  have listed := in_block (rows:=[18,143]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=897649 := by omega
    exact ban897649 X rp sig
  · obtain rfl : r=903649 := by omega
    exact ban903649 X rp sig

theorem block18939 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 18939≤k) (hi : k<19195) : False := by
  have listed := in_block (rows:=[180]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=917713 := by omega
  exact ban917713 X rp sig

theorem block19195 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 19195≤k) (hi : k<19451) : False := by
  have listed := in_block (rows:=[54,124,186,247]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=923953 := by omega
    exact ban923953 X rp sig
  · obtain rfl : r=927313 := by omega
    exact ban927313 X rp sig
  · obtain rfl : r=930289 := by omega
    exact ban930289 X rp sig
  · obtain rfl : r=933217 := by omega
    exact ban933217 X rp sig

theorem block19451 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 19451≤k) (hi : k<19707) : False := by
  have listed := in_block (rows:=[230]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=944689 := by omega
  exact ban944689 X rp sig

theorem block19707 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 19707≤k) (hi : k<19963) : False := by
  have listed := in_block (rows:=[67,242]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=949153 := by omega
    exact ban949153 X rp sig
  · obtain rfl : r=957553 := by omega
    exact ban957553 X rp sig

theorem block19963 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 19963≤k) (hi : k<20219) : False := by
  have listed := in_block (rows:=[84]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=962257 := by omega
  exact ban962257 X rp sig

theorem block20219 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 20219≤k) (hi : k<20475) : False := by
  have listed := in_block (rows:=[3]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=970657 := by omega
  exact ban970657 X rp sig

theorem block20475 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 20475≤k) (hi : k<20731) : False := by
  have listed := in_block (rows:=[242]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=994417 := by omega
  exact ban994417 X rp sig

theorem block20731 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 20731≤k) (hi : k<20987) : False := by
  have listed := in_block (rows:=[195]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1004449 := by omega
  exact ban1004449 X rp sig

theorem block20987 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 20987≤k) (hi : k<21243) : False := by
  have listed := in_block (rows:=[32,72]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1008913 := by omega
    exact ban1008913 X rp sig
  · obtain rfl : r=1010833 := by omega
    exact ban1010833 X rp sig

theorem block21243 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 21243≤k) (hi : k<21499) : False := by
  have listed := in_block (rows:=[176]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1028113 := by omega
  exact ban1028113 X rp sig

theorem block21499 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 21499≤k) (hi : k<21755) : False := by
  have listed := in_block (rows:=[228]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1042897 := by omega
  exact ban1042897 X rp sig

theorem block21755 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 21755≤k) (hi : k<22011) : False := by
  have listed := in_block (rows:=[84,136]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1048273 := by omega
    exact ban1048273 X rp sig
  · obtain rfl : r=1050769 := by omega
    exact ban1050769 X rp sig

theorem block22011 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 22011≤k) (hi : k<22267) : False := by
  have listed := in_block (rows:=[36]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1058257 := by omega
  exact ban1058257 X rp sig

theorem block22267 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 22267≤k) (hi : k<22523) : False := by
  have listed := in_block (rows:=[102]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1073713 := by omega
  exact ban1073713 X rp sig

theorem block22523 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 22523≤k) (hi : k<22779) : False := by
  have listed := in_block (rows:=[48]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1083409 := by omega
  exact ban1083409 X rp sig

theorem block22779 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 22779≤k) (hi : k<23035) : False := by
  have listed := in_block (rows:=[206,227]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1103281 := by omega
    exact ban1103281 X rp sig
  · obtain rfl : r=1104289 := by omega
    exact ban1104289 X rp sig

theorem block23035 {k : ℕ} (check : scan k=true) (lo : 23035≤k) (hi : k<23291) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block23291 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 23291≤k) (hi : k<23547) : False := by
  have listed := in_block (rows:=[150,206]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1125169 := by omega
    exact ban1125169 X rp sig
  · obtain rfl : r=1127857 := by omega
    exact ban1127857 X rp sig

theorem block23547 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 23547≤k) (hi : k<23803) : False := by
  have listed := in_block (rows:=[150]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1137457 := by omega
  exact ban1137457 X rp sig

theorem block23803 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 23803≤k) (hi : k<24059) : False := by
  have listed := in_block (rows:=[204,239]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1152337 := by omega
    exact ban1152337 X rp sig
  · obtain rfl : r=1154017 := by omega
    exact ban1154017 X rp sig

theorem block24059 {k : ℕ} (check : scan k=true) (lo : 24059≤k) (hi : k<24315) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block24315 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 24315≤k) (hi : k<24571) : False := by
  have listed := in_block (rows:=[2,184,194,244]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=1167217 := by omega
    exact ban1167217 X rp sig
  · obtain rfl : r=1175953 := by omega
    exact ban1175953 X rp sig
  · obtain rfl : r=1176433 := by omega
    exact ban1176433 X rp sig
  · obtain rfl : r=1178833 := by omega
    exact ban1178833 X rp sig

theorem block24571 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 24571≤k) (hi : k<24827) : False := by
  have listed := in_block (rows:=[31]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1180897 := by omega
  exact ban1180897 X rp sig

theorem block24827 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 24827≤k) (hi : k<25083) : False := by
  have listed := in_block (rows:=[14,32,72]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1192369 := by omega
    exact ban1192369 X rp sig
  · obtain rfl : r=1193233 := by omega
    exact ban1193233 X rp sig
  · obtain rfl : r=1195153 := by omega
    exact ban1195153 X rp sig

theorem block25083 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 25083≤k) (hi : k<25339) : False := by
  have listed := in_block (rows:=[254]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1216177 := by omega
  exact ban1216177 X rp sig

theorem block25339 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 25339≤k) (hi : k<25595) : False := by
  have listed := in_block (rows:=[108,130,168,171]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=1221457 := by omega
    exact ban1221457 X rp sig
  · obtain rfl : r=1222513 := by omega
    exact ban1222513 X phase rp sig
  · obtain rfl : r=1224337 := by omega
    exact ban1224337 X rp sig
  · obtain rfl : r=1224481 := by omega
    exact ban1224481 X rp sig

theorem block25595 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 25595≤k) (hi : k<25851) : False := by
  have listed := in_block (rows:=[206]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1238449 := by omega
  exact ban1238449 X rp sig

theorem block25851 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 25851≤k) (hi : k<26107) : False := by
  have listed := in_block (rows:=[163]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1248673 := by omega
  exact ban1248673 X rp sig

theorem block26107 {k : ℕ} (check : scan k=true) (lo : 26107≤k) (hi : k<26363) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block26363 {k : ℕ} (check : scan k=true) (lo : 26363≤k) (hi : k<26619) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block26619 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 26619≤k) (hi : k<26875) : False := by
  have listed := in_block (rows:=[140]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1284433 := by omega
  exact ban1284433 X rp sig

theorem block26875 {k : ℕ} (check : scan k=true) (lo : 26875≤k) (hi : k<27131) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block27131 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 27131≤k) (hi : k<27387) : False := by
  have listed := in_block (rows:=[59]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1305121 := by omega
  exact ban1305121 X rp sig

theorem block27387 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 27387≤k) (hi : k<27643) : False := by
  have listed := in_block (rows:=[65,100]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1317697 := by omega
    exact ban1317697 X rp sig
  · obtain rfl : r=1319377 := by omega
    exact ban1319377 X rp sig

theorem block27643 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 27643≤k) (hi : k<27899) : False := by
  have listed := in_block (rows:=[166]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1334833 := by omega
  exact ban1334833 X rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block27899 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 27899≤k) (hi : k<28155) : False := by
  have listed := in_block (rows:=[210]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1349233 := by omega
  exact ban1349233 X rp sig

theorem block28155 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 28155≤k) (hi : k<28411) : False := by
  have listed := in_block (rows:=[142,164]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1358257 := by omega
    exact ban1358257 X rp sig
  · obtain rfl : r=1359313 := by omega
    exact ban1359313 X rp sig

theorem block28411 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 28411≤k) (hi : k<28667) : False := by
  have listed := in_block (rows:=[34,100]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1365361 := by omega
    exact ban1365361 X rp sig
  · obtain rfl : r=1368529 := by omega
    exact ban1368529 X rp sig

theorem block28667 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 28667≤k) (hi : k<28923) : False := by
  have listed := in_block (rows:=[207]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1385953 := by omega
  exact ban1385953 X rp sig

theorem block28923 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 28923≤k) (hi : k<29179) : False := by
  have listed := in_block (rows:=[6,161]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1388593 := by omega
    exact ban1388593 X rp sig
  · obtain rfl : r=1396033 := by omega
    exact ban1396033 X rp sig

theorem block29179 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 29179≤k) (hi : k<29435) : False := by
  have listed := in_block (rows:=[106]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1405681 := by omega
  exact ban1405681 X rp sig

theorem block29435 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 29435≤k) (hi : k<29691) : False := by
  have listed := in_block (rows:=[142]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1419697 := by omega
  exact ban1419697 X rp sig

theorem block29691 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 29691≤k) (hi : k<29947) : False := by
  have listed := in_block (rows:=[70,85]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1428529 := by omega
    exact ban1428529 X rp sig
  · obtain rfl : r=1429249 := by omega
    exact ban1429249 X rp sig

theorem block29947 {k : ℕ} (check : scan k=true) (lo : 29947≤k) (hi : k<30203) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block30203 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 30203≤k) (hi : k<30459) : False := by
  have listed := in_block (rows:=[41,224]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1451713 := by omega
    exact ban1451713 X rp sig
  · obtain rfl : r=1460497 := by omega
    exact ban1460497 X rp sig

theorem block30459 {k : ℕ} (check : scan k=true) (lo : 30459≤k) (hi : k<30715) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block30715 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 30715≤k) (hi : k<30971) : False := by
  have listed := in_block (rows:=[102,189]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1479217 := by omega
    exact ban1479217 X rp sig
  · obtain rfl : r=1483393 := by omega
    exact ban1483393 X rp sig

theorem block30971 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 30971≤k) (hi : k<31227) : False := by
  have listed := in_block (rows:=[0,65,84]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1486609 := by omega
    exact ban1486609 X rp sig
  · obtain rfl : r=1489729 := by omega
    exact ban1489729 X rp sig
  · obtain rfl : r=1490641 := by omega
    exact ban1490641 X rp sig

theorem block31227 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 31227≤k) (hi : k<31483) : False := by
  have listed := in_block (rows:=[115]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1504417 := by omega
  exact ban1504417 X rp sig

theorem block31483 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 31483≤k) (hi : k<31739) : False := by
  have listed := in_block (rows:=[111]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1516513 := by omega
  exact ban1516513 X rp sig

theorem block31739 {k : ℕ} (check : scan k=true) (lo : 31739≤k) (hi : k<31995) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block31995 {k : ℕ} (check : scan k=true) (lo : 31995≤k) (hi : k<32251) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block32251 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 32251≤k) (hi : k<32507) : False := by
  have listed := in_block (rows:=[120,150]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1553809 := by omega
    exact ban1553809 X rp sig
  · obtain rfl : r=1555249 := by omega
    exact ban1555249 X rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block32507 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 32507≤k) (hi : k<32763) : False := by
  have listed := in_block (rows:=[220,234]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1570897 := by omega
    exact ban1570897 X rp sig
  · obtain rfl : r=1571569 := by omega
    exact ban1571569 X rp sig

theorem block32763 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 32763≤k) (hi : k<33019) : False := by
  have listed := in_block (rows:=[8,178]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1573009 := by omega
    exact ban1573009 X rp sig
  · obtain rfl : r=1581169 := by omega
    exact ban1581169 X rp sig

theorem block33019 {k : ℕ} (check : scan k=true) (lo : 33019≤k) (hi : k<33275) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block33275 {k : ℕ} (check : scan k=true) (lo : 33275≤k) (hi : k<33531) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block33531 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 33531≤k) (hi : k<33787) : False := by
  have listed := in_block (rows:=[46,53]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1611697 := by omega
    exact ban1611697 X rp sig
  · obtain rfl : r=1612033 := by omega
    exact ban1612033 X rp sig

theorem block33787 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 33787≤k) (hi : k<34043) : False := by
  have listed := in_block (rows:=[144,154]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1628689 := by omega
    exact ban1628689 X rp sig
  · obtain rfl : r=1629169 := by omega
    exact ban1629169 X rp sig

theorem block34043 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 34043≤k) (hi : k<34299) : False := by
  have listed := in_block (rows:=[106]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1639153 := by omega
  exact ban1639153 X rp sig

theorem block34299 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 34299≤k) (hi : k<34555) : False := by
  have listed := in_block (rows:=[215,250]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1656673 := by omega
    exact ban1656673 X rp sig
  · obtain rfl : r=1658353 := by omega
    exact ban1658353 X rp sig

theorem block34555 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 34555≤k) (hi : k<34811) : False := by
  have listed := in_block (rows:=[52,226]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1661137 := by omega
    exact ban1661137 X rp sig
  · obtain rfl : r=1669489 := by omega
    exact ban1669489 X rp sig

theorem block34811 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 34811≤k) (hi : k<35067) : False := by
  have listed := in_block (rows:=[24,40,41]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1672081 := by omega
    exact ban1672081 X rp sig
  · obtain rfl : r=1672849 := by omega
    exact ban1672849 X rp sig
  · obtain rfl : r=1672897 := by omega
    exact ban1672897 X rp sig

theorem block35067 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 35067≤k) (hi : k<35323) : False := by
  have listed := in_block (rows:=[50]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1685617 := by omega
  exact ban1685617 X rp sig

theorem block35323 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 35323≤k) (hi : k<35579) : False := by
  have listed := in_block (rows:=[1,24,78]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1695553 := by omega
    exact ban1695553 X rp sig
  · obtain rfl : r=1696657 := by omega
    exact ban1696657 X rp sig
  · obtain rfl : r=1699249 := by omega
    exact ban1699249 X rp sig

theorem block35579 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 35579≤k) (hi : k<35835) : False := by
  have listed := in_block (rows:=[18,98]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1708657 := by omega
    exact ban1708657 X rp sig
  · obtain rfl : r=1712497 := by omega
    exact ban1712497 X rp sig

theorem block35835 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 35835≤k) (hi : k<36091) : False := by
  have listed := in_block (rows:=[2,191]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1720177 := by omega
    exact ban1720177 X rp sig
  · obtain rfl : r=1729249 := by omega
    exact ban1729249 X rp sig

theorem block36091 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 36091≤k) (hi : k<36347) : False := by
  have listed := in_block (rows:=[38]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1734193 := by omega
  exact ban1734193 X rp sig

theorem block36347 {n a r k : ℕ} (X : TwoData n a 5 29) (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 36347≤k) (hi : k<36603) : False := by
  have listed := in_block (rows:=[10,42,87]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1745137 := by omega
    exact ban1745137 X phase rp sig
  · obtain rfl : r=1746673 := by omega
    exact ban1746673 X phase rp sig
  · obtain rfl : r=1748833 := by omega
    exact ban1748833 X rp sig

theorem block36603 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 36603≤k) (hi : k<36859) : False := by
  have listed := in_block (rows:=[164]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1764817 := by omega
  exact ban1764817 X rp sig

theorem block36859 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 36859≤k) (hi : k<37115) : False := by
  have listed := in_block (rows:=[106]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1774321 := by omega
  exact ban1774321 X rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block37115 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 37115≤k) (hi : k<37371) : False := by
  have listed := in_block (rows:=[57,159,207,242,246]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h | h
  · obtain rfl : r=1784257 := by omega
    exact ban1784257 X rp sig
  · obtain rfl : r=1789153 := by omega
    exact ban1789153 X rp sig
  · obtain rfl : r=1791457 := by omega
    exact ban1791457 X rp sig
  · obtain rfl : r=1793137 := by omega
    exact ban1793137 X rp sig
  · obtain rfl : r=1793329 := by omega
    exact ban1793329 X rp sig

theorem block37371 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 37371≤k) (hi : k<37627) : False := by
  have listed := in_block (rows:=[203]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1803553 := by omega
  exact ban1803553 X rp sig

theorem block37627 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 37627≤k) (hi : k<37883) : False := by
  have listed := in_block (rows:=[25,30]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1807297 := by omega
    exact ban1807297 X rp sig
  · obtain rfl : r=1807537 := by omega
    exact ban1807537 X rp sig

theorem block37883 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 37883≤k) (hi : k<38139) : False := by
  have listed := in_block (rows:=[164]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1826257 := by omega
  exact ban1826257 X rp sig

theorem block38139 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 38139≤k) (hi : k<38395) : False := by
  have listed := in_block (rows:=[35,80,188]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1832353 := by omega
    exact ban1832353 X rp sig
  · obtain rfl : r=1834513 := by omega
    exact ban1834513 X rp sig
  · obtain rfl : r=1839697 := by omega
    exact ban1839697 X rp sig

theorem block38395 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 38395≤k) (hi : k<38651) : False := by
  have listed := in_block (rows:=[52]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1845457 := by omega
  exact ban1845457 X rp sig

theorem block38651 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 38651≤k) (hi : k<38907) : False := by
  have listed := in_block (rows:=[48]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1857553 := by omega
  exact ban1857553 X rp sig

theorem block38907 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 38907≤k) (hi : k<39163) : False := by
  have listed := in_block (rows:=[134,190]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1873969 := by omega
    exact ban1873969 X rp sig
  · obtain rfl : r=1876657 := by omega
    exact ban1876657 X rp sig

theorem block39163 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 39163≤k) (hi : k<39419) : False := by
  have listed := in_block (rows:=[54,102]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1882417 := by omega
    exact ban1882417 X rp sig
  · obtain rfl : r=1884721 := by omega
    exact ban1884721 X rp sig

theorem block39419 {k : ℕ} (check : scan k=true) (lo : 39419≤k) (hi : k<39675) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block39675 {k : ℕ} (check : scan k=true) (lo : 39675≤k) (hi : k<39931) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block39931 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 39931≤k) (hi : k<40187) : False := by
  have listed := in_block (rows:=[105]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1921729 := by omega
  exact ban1921729 X rp sig

theorem block40187 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 40187≤k) (hi : k<40443) : False := by
  have listed := in_block (rows:=[159]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  obtain rfl : r=1936609 := by omega
  exact ban1936609 X rp sig

theorem block40443 {k : ℕ} (check : scan k=true) (lo : 40443≤k) (hi : k<40699) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block40699 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 40699≤k) (hi : k<40955) : False := by
  have listed := in_block (rows:=[52,142,180]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h
  · obtain rfl : r=1956049 := by omega
    exact ban1956049 X rp sig
  · obtain rfl : r=1960369 := by omega
    exact ban1960369 X rp sig
  · obtain rfl : r=1962193 := by omega
    exact ban1962193 X rp sig

theorem block40955 {k : ℕ} (check : scan k=true) (lo : 40955≤k) (hi : k<41211) : False := by
  have listed := in_block (rows:=[]) check lo (width:=256) hi (by decide +kernel)
  exact List.not_mem_nil listed

theorem block41211 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 41211≤k) (hi : k<41467) : False := by
  have listed := in_block (rows:=[115,140]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h
  · obtain rfl : r=1983649 := by omega
    exact ban1983649 X rp sig
  · obtain rfl : r=1984849 := by omega
    exact ban1984849 X rp sig

theorem block41467 {n a r k : ℕ} (X : TwoData n a 5 29) (rp : r.Prime) (sig : Signal n 2 r) (rk : r=48*k+1) (check : scan k=true) (lo : 41467≤k) (hi : k<41723) : False := by
  have listed := in_block (rows:=[40,125,150,204]) check lo (width:=256) hi (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h | h | h | h
  · obtain rfl : r=1992337 := by omega
    exact ban1992337 X rp sig
  · obtain rfl : r=1996417 := by omega
    exact ban1996417 X rp sig
  · obtain rfl : r=1997617 := by omega
    exact ban1997617 X rp sig
  · obtain rfl : r=2000209 := by omega
    exact ban2000209 X rp sig

end OMA.Fresh0510.FixedCutoff.Terminals


/- Bounded modular-power tests on disjoint arithmetic intervals. -/

namespace OMA.Fresh0510.FixedCutoff.Terminals

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem block41723 {k : ℕ} (check : scan k=true) (lo : 41723≤k) (hi : k<41947) : False := by
  have listed := in_block (rows:=[]) check lo (width:=224) hi (by decide +kernel)
  exact List.not_mem_nil listed

end OMA.Fresh0510.FixedCutoff.Terminals


/- Exact verified first surviving binary supplier in the fixed phase. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary
open Terminals

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem binary_prime_floor {n a r : ℕ} (X : TwoData n a 5 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (rp : r.Prime) (r17 : r≠17) (source : r∣2^a+1) :
    2013457≤r := by
  by_contra small
  obtain ⟨p,d,_,_,_,_,_,dv,floor⟩ := terminal_divisor X phase rp r17 source
  have rpos := rp.two_le
  have forty : 48∣r-1 := (dvd_mul_right 48 p).trans dv
  obtain ⟨k,hk⟩ := forty
  have rk : r=48*k+1 := by omega
  have kl : 251≤k := by omega
  have ku : k<41947 := by omega
  have check := scan_of_source X phase rp source rk ku
  have sig := supplied X source
  by_cases h20987 : k<20987
  · by_cases h10491 : k<10491
    · by_cases h5371 : k<5371
      · by_cases h2811 : k<2811
        · by_cases h1531 : k<1531
          · by_cases h763 : k<763
            · by_cases h507 : k<507
              · exact block251 X rp sig rk check (by omega) (by omega)
              · exact block507 X rp sig rk check (by omega) (by omega)
            · by_cases h1019 : k<1019
              · exact block763 check (by omega) (by omega)
              · by_cases h1275 : k<1275
                · exact block1019 X phase rp sig rk check (by omega) (by omega)
                · exact block1275 X rp sig rk check (by omega) (by omega)
          · by_cases h2043 : k<2043
            · by_cases h1787 : k<1787
              · exact block1531 X rp sig rk check (by omega) (by omega)
              · exact block1787 X rp sig rk check (by omega) (by omega)
            · by_cases h2299 : k<2299
              · exact block2043 check (by omega) (by omega)
              · by_cases h2555 : k<2555
                · exact block2299 X phase rp sig rk check (by omega) (by omega)
                · exact block2555 X phase rp sig rk check (by omega) (by omega)
        · by_cases h4091 : k<4091
          · by_cases h3323 : k<3323
            · by_cases h3067 : k<3067
              · exact block2811 X rp sig rk check (by omega) (by omega)
              · exact block3067 X rp sig rk check (by omega) (by omega)
            · by_cases h3579 : k<3579
              · exact block3323 X rp sig rk check (by omega) (by omega)
              · by_cases h3835 : k<3835
                · exact block3579 check (by omega) (by omega)
                · exact block3835 check (by omega) (by omega)
          · by_cases h4603 : k<4603
            · by_cases h4347 : k<4347
              · exact block4091 X rp sig rk check (by omega) (by omega)
              · exact block4347 X rp sig rk check (by omega) (by omega)
            · by_cases h4859 : k<4859
              · exact block4603 check (by omega) (by omega)
              · by_cases h5115 : k<5115
                · exact block4859 X phase rp sig rk check (by omega) (by omega)
                · exact block5115 check (by omega) (by omega)
      · by_cases h7931 : k<7931
        · by_cases h6651 : k<6651
          · by_cases h5883 : k<5883
            · by_cases h5627 : k<5627
              · exact block5371 X rp sig rk check (by omega) (by omega)
              · exact block5627 X phase rp sig rk check (by omega) (by omega)
            · by_cases h6139 : k<6139
              · exact block5883 X rp sig rk check (by omega) (by omega)
              · by_cases h6395 : k<6395
                · exact block6139 check (by omega) (by omega)
                · exact block6395 X rp sig rk check (by omega) (by omega)
          · by_cases h7163 : k<7163
            · by_cases h6907 : k<6907
              · exact block6651 X rp sig rk check (by omega) (by omega)
              · exact block6907 check (by omega) (by omega)
            · by_cases h7419 : k<7419
              · exact block7163 X rp sig rk check (by omega) (by omega)
              · by_cases h7675 : k<7675
                · exact block7419 check (by omega) (by omega)
                · exact block7675 X rp sig rk check (by omega) (by omega)
        · by_cases h9211 : k<9211
          · by_cases h8443 : k<8443
            · by_cases h8187 : k<8187
              · exact block7931 X rp sig rk check (by omega) (by omega)
              · exact block8187 X rp sig rk check (by omega) (by omega)
            · by_cases h8699 : k<8699
              · exact block8443 X rp sig rk check (by omega) (by omega)
              · by_cases h8955 : k<8955
                · exact block8699 X rp sig rk check (by omega) (by omega)
                · exact block8955 X rp sig rk check (by omega) (by omega)
          · by_cases h9723 : k<9723
            · by_cases h9467 : k<9467
              · exact block9211 check (by omega) (by omega)
              · exact block9467 X rp sig rk check (by omega) (by omega)
            · by_cases h9979 : k<9979
              · exact block9723 X rp sig rk check (by omega) (by omega)
              · by_cases h10235 : k<10235
                · exact block9979 X rp sig rk check (by omega) (by omega)
                · exact block10235 check (by omega) (by omega)
    · by_cases h15611 : k<15611
      · by_cases h13051 : k<13051
        · by_cases h11771 : k<11771
          · by_cases h11003 : k<11003
            · by_cases h10747 : k<10747
              · exact block10491 X rp sig rk check (by omega) (by omega)
              · exact block10747 X rp sig rk check (by omega) (by omega)
            · by_cases h11259 : k<11259
              · exact block11003 check (by omega) (by omega)
              · by_cases h11515 : k<11515
                · exact block11259 X rp sig rk check (by omega) (by omega)
                · exact block11515 X phase rp sig rk check (by omega) (by omega)
          · by_cases h12283 : k<12283
            · by_cases h12027 : k<12027
              · exact block11771 X rp sig rk check (by omega) (by omega)
              · exact block12027 X rp sig rk check (by omega) (by omega)
            · by_cases h12539 : k<12539
              · exact block12283 check (by omega) (by omega)
              · by_cases h12795 : k<12795
                · exact block12539 check (by omega) (by omega)
                · exact block12795 X rp sig rk check (by omega) (by omega)
        · by_cases h14331 : k<14331
          · by_cases h13563 : k<13563
            · by_cases h13307 : k<13307
              · exact block13051 X rp sig rk check (by omega) (by omega)
              · exact block13307 X rp sig rk check (by omega) (by omega)
            · by_cases h13819 : k<13819
              · exact block13563 X rp sig rk check (by omega) (by omega)
              · by_cases h14075 : k<14075
                · exact block13819 X rp sig rk check (by omega) (by omega)
                · exact block14075 X rp sig rk check (by omega) (by omega)
          · by_cases h14843 : k<14843
            · by_cases h14587 : k<14587
              · exact block14331 X rp sig rk check (by omega) (by omega)
              · exact block14587 X rp sig rk check (by omega) (by omega)
            · by_cases h15099 : k<15099
              · exact block14843 check (by omega) (by omega)
              · by_cases h15355 : k<15355
                · exact block15099 X rp sig rk check (by omega) (by omega)
                · exact block15355 X rp sig rk check (by omega) (by omega)
      · by_cases h18171 : k<18171
        · by_cases h16891 : k<16891
          · by_cases h16123 : k<16123
            · by_cases h15867 : k<15867
              · exact block15611 X rp sig rk check (by omega) (by omega)
              · exact block15867 X rp sig rk check (by omega) (by omega)
            · by_cases h16379 : k<16379
              · exact block16123 check (by omega) (by omega)
              · by_cases h16635 : k<16635
                · exact block16379 X rp sig rk check (by omega) (by omega)
                · exact block16635 X rp sig rk check (by omega) (by omega)
          · by_cases h17403 : k<17403
            · by_cases h17147 : k<17147
              · exact block16891 X rp sig rk check (by omega) (by omega)
              · exact block17147 X rp sig rk check (by omega) (by omega)
            · by_cases h17659 : k<17659
              · exact block17403 X rp sig rk check (by omega) (by omega)
              · by_cases h17915 : k<17915
                · exact block17659 check (by omega) (by omega)
                · exact block17915 X rp sig rk check (by omega) (by omega)
        · by_cases h19451 : k<19451
          · by_cases h18683 : k<18683
            · by_cases h18427 : k<18427
              · exact block18171 X rp sig rk check (by omega) (by omega)
              · exact block18427 X phase rp sig rk check (by omega) (by omega)
            · by_cases h18939 : k<18939
              · exact block18683 X rp sig rk check (by omega) (by omega)
              · by_cases h19195 : k<19195
                · exact block18939 X rp sig rk check (by omega) (by omega)
                · exact block19195 X rp sig rk check (by omega) (by omega)
          · by_cases h20219 : k<20219
            · by_cases h19707 : k<19707
              · exact block19451 X rp sig rk check (by omega) (by omega)
              · by_cases h19963 : k<19963
                · exact block19707 X rp sig rk check (by omega) (by omega)
                · exact block19963 X rp sig rk check (by omega) (by omega)
            · by_cases h20475 : k<20475
              · exact block20219 X rp sig rk check (by omega) (by omega)
              · by_cases h20731 : k<20731
                · exact block20475 X rp sig rk check (by omega) (by omega)
                · exact block20731 X rp sig rk check (by omega) (by omega)
  · by_cases h31483 : k<31483
    · by_cases h26107 : k<26107
      · by_cases h23547 : k<23547
        · by_cases h22267 : k<22267
          · by_cases h21499 : k<21499
            · by_cases h21243 : k<21243
              · exact block20987 X rp sig rk check (by omega) (by omega)
              · exact block21243 X rp sig rk check (by omega) (by omega)
            · by_cases h21755 : k<21755
              · exact block21499 X rp sig rk check (by omega) (by omega)
              · by_cases h22011 : k<22011
                · exact block21755 X rp sig rk check (by omega) (by omega)
                · exact block22011 X rp sig rk check (by omega) (by omega)
          · by_cases h22779 : k<22779
            · by_cases h22523 : k<22523
              · exact block22267 X rp sig rk check (by omega) (by omega)
              · exact block22523 X rp sig rk check (by omega) (by omega)
            · by_cases h23035 : k<23035
              · exact block22779 X rp sig rk check (by omega) (by omega)
              · by_cases h23291 : k<23291
                · exact block23035 check (by omega) (by omega)
                · exact block23291 X rp sig rk check (by omega) (by omega)
        · by_cases h24827 : k<24827
          · by_cases h24059 : k<24059
            · by_cases h23803 : k<23803
              · exact block23547 X rp sig rk check (by omega) (by omega)
              · exact block23803 X rp sig rk check (by omega) (by omega)
            · by_cases h24315 : k<24315
              · exact block24059 check (by omega) (by omega)
              · by_cases h24571 : k<24571
                · exact block24315 X rp sig rk check (by omega) (by omega)
                · exact block24571 X rp sig rk check (by omega) (by omega)
          · by_cases h25339 : k<25339
            · by_cases h25083 : k<25083
              · exact block24827 X rp sig rk check (by omega) (by omega)
              · exact block25083 X rp sig rk check (by omega) (by omega)
            · by_cases h25595 : k<25595
              · exact block25339 X phase rp sig rk check (by omega) (by omega)
              · by_cases h25851 : k<25851
                · exact block25595 X rp sig rk check (by omega) (by omega)
                · exact block25851 X rp sig rk check (by omega) (by omega)
      · by_cases h28667 : k<28667
        · by_cases h27387 : k<27387
          · by_cases h26619 : k<26619
            · by_cases h26363 : k<26363
              · exact block26107 check (by omega) (by omega)
              · exact block26363 check (by omega) (by omega)
            · by_cases h26875 : k<26875
              · exact block26619 X rp sig rk check (by omega) (by omega)
              · by_cases h27131 : k<27131
                · exact block26875 check (by omega) (by omega)
                · exact block27131 X rp sig rk check (by omega) (by omega)
          · by_cases h27899 : k<27899
            · by_cases h27643 : k<27643
              · exact block27387 X rp sig rk check (by omega) (by omega)
              · exact block27643 X rp sig rk check (by omega) (by omega)
            · by_cases h28155 : k<28155
              · exact block27899 X rp sig rk check (by omega) (by omega)
              · by_cases h28411 : k<28411
                · exact block28155 X rp sig rk check (by omega) (by omega)
                · exact block28411 X rp sig rk check (by omega) (by omega)
        · by_cases h29947 : k<29947
          · by_cases h29179 : k<29179
            · by_cases h28923 : k<28923
              · exact block28667 X rp sig rk check (by omega) (by omega)
              · exact block28923 X rp sig rk check (by omega) (by omega)
            · by_cases h29435 : k<29435
              · exact block29179 X rp sig rk check (by omega) (by omega)
              · by_cases h29691 : k<29691
                · exact block29435 X rp sig rk check (by omega) (by omega)
                · exact block29691 X rp sig rk check (by omega) (by omega)
          · by_cases h30715 : k<30715
            · by_cases h30203 : k<30203
              · exact block29947 check (by omega) (by omega)
              · by_cases h30459 : k<30459
                · exact block30203 X rp sig rk check (by omega) (by omega)
                · exact block30459 check (by omega) (by omega)
            · by_cases h30971 : k<30971
              · exact block30715 X rp sig rk check (by omega) (by omega)
              · by_cases h31227 : k<31227
                · exact block30971 X rp sig rk check (by omega) (by omega)
                · exact block31227 X rp sig rk check (by omega) (by omega)
    · by_cases h36603 : k<36603
      · by_cases h34043 : k<34043
        · by_cases h32763 : k<32763
          · by_cases h31995 : k<31995
            · by_cases h31739 : k<31739
              · exact block31483 X rp sig rk check (by omega) (by omega)
              · exact block31739 check (by omega) (by omega)
            · by_cases h32251 : k<32251
              · exact block31995 check (by omega) (by omega)
              · by_cases h32507 : k<32507
                · exact block32251 X rp sig rk check (by omega) (by omega)
                · exact block32507 X rp sig rk check (by omega) (by omega)
          · by_cases h33275 : k<33275
            · by_cases h33019 : k<33019
              · exact block32763 X rp sig rk check (by omega) (by omega)
              · exact block33019 check (by omega) (by omega)
            · by_cases h33531 : k<33531
              · exact block33275 check (by omega) (by omega)
              · by_cases h33787 : k<33787
                · exact block33531 X rp sig rk check (by omega) (by omega)
                · exact block33787 X rp sig rk check (by omega) (by omega)
        · by_cases h35323 : k<35323
          · by_cases h34555 : k<34555
            · by_cases h34299 : k<34299
              · exact block34043 X rp sig rk check (by omega) (by omega)
              · exact block34299 X rp sig rk check (by omega) (by omega)
            · by_cases h34811 : k<34811
              · exact block34555 X rp sig rk check (by omega) (by omega)
              · by_cases h35067 : k<35067
                · exact block34811 X rp sig rk check (by omega) (by omega)
                · exact block35067 X rp sig rk check (by omega) (by omega)
          · by_cases h35835 : k<35835
            · by_cases h35579 : k<35579
              · exact block35323 X rp sig rk check (by omega) (by omega)
              · exact block35579 X rp sig rk check (by omega) (by omega)
            · by_cases h36091 : k<36091
              · exact block35835 X rp sig rk check (by omega) (by omega)
              · by_cases h36347 : k<36347
                · exact block36091 X rp sig rk check (by omega) (by omega)
                · exact block36347 X phase rp sig rk check (by omega) (by omega)
      · by_cases h39163 : k<39163
        · by_cases h37883 : k<37883
          · by_cases h37115 : k<37115
            · by_cases h36859 : k<36859
              · exact block36603 X rp sig rk check (by omega) (by omega)
              · exact block36859 X rp sig rk check (by omega) (by omega)
            · by_cases h37371 : k<37371
              · exact block37115 X rp sig rk check (by omega) (by omega)
              · by_cases h37627 : k<37627
                · exact block37371 X rp sig rk check (by omega) (by omega)
                · exact block37627 X rp sig rk check (by omega) (by omega)
          · by_cases h38395 : k<38395
            · by_cases h38139 : k<38139
              · exact block37883 X rp sig rk check (by omega) (by omega)
              · exact block38139 X rp sig rk check (by omega) (by omega)
            · by_cases h38651 : k<38651
              · exact block38395 X rp sig rk check (by omega) (by omega)
              · by_cases h38907 : k<38907
                · exact block38651 X rp sig rk check (by omega) (by omega)
                · exact block38907 X rp sig rk check (by omega) (by omega)
        · by_cases h40443 : k<40443
          · by_cases h39675 : k<39675
            · by_cases h39419 : k<39419
              · exact block39163 X rp sig rk check (by omega) (by omega)
              · exact block39419 check (by omega) (by omega)
            · by_cases h39931 : k<39931
              · exact block39675 check (by omega) (by omega)
              · by_cases h40187 : k<40187
                · exact block39931 X rp sig rk check (by omega) (by omega)
                · exact block40187 X rp sig rk check (by omega) (by omega)
          · by_cases h41211 : k<41211
            · by_cases h40699 : k<40699
              · exact block40443 check (by omega) (by omega)
              · by_cases h40955 : k<40955
                · exact block40699 X rp sig rk check (by omega) (by omega)
                · exact block40955 check (by omega) (by omega)
            · by_cases h41467 : k<41467
              · exact block41211 X rp sig rk check (by omega) (by omega)
              · by_cases h41723 : k<41723
                · exact block41467 X rp sig rk check (by omega) (by omega)
                · exact block41723 check (by omega) (by omega)


/-- The first numerical candidate is actually a binary divisor when 41947 divides the exponent.
The conditional forces four additional ordinary primes in the support. -/
theorem endpoint_chain {n a : ℕ} (X : TwoData n a 5 29) (idx : 41947∣a) :
    ∀ p∈({31,127,991,7927,2013457}:Finset ℕ), p∣n := by
  have root : Signal n 2 2013457 := X.seed idx (by decide) (by decide +kernel)
  have pair : Signal n 2013457 127 := X.step root Terminals.p2013457 (by decide) (by decide) (by decide) (by decide)
  have child : Signal n 2013457 7927 := X.step root Terminals.p2013457 (by decide) (by decide) (by decide) (by decide)
  have thenext : Signal n 7927 991 := X.step child Terminals.p7927 (by decide) (by decide) (by decide) (by decide)
  have last : Signal n 991 31 := X.step thenext Terminals.p991 (by decide) (by decide) (by decide) (by decide)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact X.actual last Terminals.p31 (by decide)
  · exact X.actual pair Terminals.p127 (by decide)
  · exact X.actual thenext Terminals.p991 (by decide)
  · exact X.actual child Terminals.p7927 (by decide)
  · exact X.actual root Terminals.p2013457 (by decide)

/-- Direct use with the assumptions of the fixed-pair reduction. -/
theorem source_minimum {n r : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5)
    (a5 : ¬5∣padicValNat 2 n) (rp : r.Prime) (source : r∣2^padicValNat 2 n+1) :
    r=17 ∨ 2013457≤r := by
  by_cases h17 : r=17
  · exact Or.inl h17
  exact Or.inr (binary_prime_floor
    (⟨perfect,rfl,ha,support,e3,by decide,uniq,fun _ => a5⟩ : TwoData n (padicValNat 2 n) 5 29)
    phase rp h17 source)



end OMA.Fresh0510.FixedCutoff


/- A prime of the required size occurs in the support as soon as a exceeds four. -/
namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

set_option maxRecDepth 4096

theorem exists_large_source {n a : ℕ} (X : TwoData n a 5 29)
    (phase : padicValNat 2 (n.factorization 17)=1) (low : 5≤a) :
    ∃r : ℕ,r.Prime ∧ 2013457≤r ∧ r∣2^a+1 ∧ r∣n := by
  have ha := X.residue
  have rex : a=4*(a/4) := by omega
  have od : Odd (a/4) := Nat.odd_iff.mpr (by omega)
  have index : ¬17∣a/4 := fun h => index17 X (rex ▸ dvd_mul_of_dvd_right h 4)
  have lin : 2^a=16^(a/4) := by
    conv_lhs => rw [rex,pow_mul]
    rfl
  have base : 17∣16^(a/4)+1 := by simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 16 1
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have mult := padicValNat.pow_add_pow (p:=17) (x:=16) (y:=1) (by decide : Odd (17:ℕ))
    (by decide) (by decide) od
  rw [one_pow,show padicValNat 17 (16+1)=1 by decide +kernel,padicValNat.eq_zero_of_not_dvd index,add_zero] at mult
  rw [←lin] at base mult
  obtain ⟨v,hv⟩ := base
  have big : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) low
  obtain ⟨r,rp,rv⟩ := Nat.exists_prime_and_dvd (by omega : v≠1)
  have r17 : r≠17 := by
    rintro rfl
    have dv : 17^2∣2^a+1 := by rw [hv,pow_two]; exact Nat.mul_dvd_mul_left 17 rv
    have two := (Nat.pow_dvd_iff_le_padicValNat (by decide : (17:ℕ)≠1) (by positivity : 2^a+1≠0)).mp dv
    omega
  have src : r∣2^a+1 := hv ▸ dvd_mul_of_dvd_right rv 17
  have floor := binary_prime_floor X phase rp r17 src
  exact ⟨r,rp,floor,src,X.actual (supplied X src) rp (by omega)⟩

end OMA.Fresh0510.FixedCutoff

#print axioms OMA.Fresh0510.FixedCutoff.source_minimum
#print axioms OMA.Fresh0510.FixedCutoff.endpoint_chain
#print axioms OMA.Fresh0510.FixedCutoff.exists_large_source
