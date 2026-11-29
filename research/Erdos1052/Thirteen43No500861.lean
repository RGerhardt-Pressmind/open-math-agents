import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
# The exponent 500861 in the 773 balance

The divisor 1001723 of the binary seed forces the chain 13913, 83477, 1001723.
After cancellation the only odd scalar remaining is 3. At each minimum prime q,
the odd part of q+1 must divide the residual scalar. The finite tables bound
the product of all deeper leaves and leave ten possible prefix states in total.
The theorem on the unmodified input equation is `OMA.Terminal773.no500861`.
-/
namespace OMA.Terminal773
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def ds : List ℕ → List ℕ
  | [] => [1]
  | f::fs => ds fs ++ (ds fs).map (f*·)

theorem covered {fs : List ℕ} (hp : ∀f∈fs,f.Prime) {d : ℕ} (dv : d∣fs.prod) : d∈ds fs := by
  induction fs generalizing d with
  | nil =>
    have h : d=1 := Nat.eq_one_of_dvd_one (by simpa using dv)
    simp [ds,h]
  | cons f fs ih =>
    obtain ⟨u,v,fu,rv,uv⟩ := exists_dvd_and_dvd_of_dvd_mul (show d∣f*fs.prod from dv)
    have vm := ih (fun z m=>hp z (List.mem_cons_of_mem _ m)) rv
    rcases (Nat.dvd_prime (hp f (by simp))).mp fu with e|e
    · simpa [ds,uv,e] using (Or.inl vm : v∈ds fs ∨ v∈(ds fs).map (f*·))
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨v,vm,by rw [uv,e]⟩

structure Row where
  d : ℕ
  lower : ℕ
  weight : ℕ
  composite : Array ℕ
  deriving Inhabited

structure Cert where
  factors : List ℕ
  prev : ℕ
  lo : ℕ
  cut : ℕ
  nexts : List ℕ
  mers : Finset ℕ
  rows : List Row
  deriving Inhabited

def tail : ℕ := 4294967295
def scale : ℕ := 1000000000000000000

def Cert.lookup (s : Cert) (d : ℕ) : Row := (s.rows.find? (fun row=>row.d==d)).getD default
def bweight (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
def Cert.price (s : Cert) (d : ℕ) : ℚ := ((s.lookup d).weight:ℚ)/(scale:ℚ)
def Cert.mersMass (s : Cert) : ℚ := (∏q∈s.mers,bweight q)*(((tail:ℚ)+1)/((tail:ℚ)-3))
def Cert.foot (s : Cert) : ℚ := s.price s.factors.prod * s.mersMass

def ChainClass (s : Cert) (d q : ℕ) : Prop :=
    q<s.lo ∨ (q<s.cut ∧ q∈s.nexts) ∨
      (s.cut≤q ∧ (if d=1 then tail≤q ∨ q∈s.mers else (s.lookup d).lower≤q))
instance (s : Cert) (d q : ℕ) : Decidable (ChainClass s d q) := by unfold ChainClass;infer_instance

def Cert.testRow (s : Cert) (d k : ℕ) : Bool :=
  let q:=2^k*d-1
  let w:=(s.lookup d).composite[k]?.getD 0
  decide (ChainClass s d q ∨ (1<w ∧ w<q ∧ w∣q))

def Cert.valid (s : Cert) : Bool :=
  decide (s.cut≤tail ∧ ∀q∈s.mers,2≤q) &&
  (ds s.factors).all (fun n =>
    decide (scale≤(s.lookup n).weight ∧ 2≤(s.lookup n).lower ∧ (s.lookup n).lower≤tail) &&
    (List.range 32).all (s.testRow n) &&
    (ds s.factors).all (fun d => decide (1<d → d∣n →
      ((s.lookup d).lower+1)*(s.lookup (n/d)).weight≤((s.lookup d).lower-1)*(s.lookup n).weight)))

private theorem both {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

theorem certTop {s : Cert} (valid : s.valid=true) :
    s.cut≤tail ∧ ∀q∈s.mers,2≤q := of_decide_eq_true (both valid).1

private theorem rowFacts {s : Cert} (valid : s.valid=true) {n : ℕ} (m : n∈ds s.factors) :
    (scale≤(s.lookup n).weight ∧ 2≤(s.lookup n).lower ∧ (s.lookup n).lower≤tail) ∧
    (∀k<32,s.testRow n k=true) ∧
    (∀d∈ds s.factors,1<d → d∣n →
      ((s.lookup d).lower+1)*(s.lookup (n/d)).weight≤((s.lookup d).lower-1)*(s.lookup n).weight) := by
  have h := List.all_eq_true.mp (both valid).2 n m
  obtain ⟨bc,g⟩:=both h
  obtain ⟨a,b⟩:=both bc
  exact ⟨of_decide_eq_true a,fun k d=>List.all_eq_true.mp b k (List.mem_range.mpr d),
    fun d md=>of_decide_eq_true (List.all_eq_true.mp g d md)⟩

theorem class_ok {s : Cert} (hs : s.valid=true) (hp : ∀f∈s.factors,f.Prime)
    {d k q : ℕ} (dpos : 0<d) (dG : d∣s.factors.prod) (eq : q+1=2^k*d) (prime : q.Prime) :
    ChainClass s d q := by
  have h:=rowFacts hs (covered hp dG)
  by_cases small : k<32
  · have one := of_decide_eq_true (h.2.1 k small)
    rw [show 2^k*d-1=q by omega] at one
    rcases one with val|⟨gt,low,dv⟩
    · exact val
    · rcases (Nat.dvd_prime prime).mp dv with e|e <;> omega
  · have big : (2:ℕ)^32≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have mult := Nat.mul_le_mul_left (2^k) (show 1≤d by omega)
    rw [Nat.mul_one,←eq] at mult
    have high : tail≤q := by unfold tail;norm_num at big;omega
    refine Or.inr (Or.inr ⟨(certTop hs).1.trans high,?_⟩)
    split
    · exact Or.inl high
    · exact h.1.2.2.trans high

theorem price_one {s : Cert} (hs : s.valid=true) {d : ℕ} (m : d∈ds s.factors) :
    1 ≤ s.price d := by
  have z := (rowFacts hs m).1.1
  have pos : (0:ℚ)<scale := by decide
  rw [Cert.price,le_div_iff₀ pos,one_mul]
  exact_mod_cast z

private theorem price_rule {s : Cert} (hs : s.valid=true) (hp : ∀f∈s.factors,f.Prime)
    {q e d : ℕ} (dg : d∣s.factors.prod) (ed : e∣d) (one : 1<e) (low : (s.lookup e).lower≤q) :
    bweight q*s.price (d/e) ≤ s.price d := by
  have key := rowFacts hs (covered hp dg)
  have em:=covered hp (ed.trans dg)
  have lb:=(rowFacts hs em).1.2.1
  have nu:=key.2.2 e em one ed
  have nu' : (((s.lookup e).lower:ℚ)+1)*((s.lookup (d/e)).weight:ℚ)≤
      (((s.lookup e).lower:ℚ)-1)*((s.lookup d).weight:ℚ) := by
    have old : (((s.lookup e).lower+1)*(s.lookup (d/e)).weight:ℕ) ≤ (((s.lookup e).lower-1)*(s.lookup d).weight:ℕ) := nu
    have zz : (((s.lookup e).lower+1 : ℕ):ℚ)*((s.lookup (d/e)).weight:ℚ) ≤ (((s.lookup e).lower-1 : ℕ):ℚ)*((s.lookup d).weight:ℚ) := by exact_mod_cast old
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1≤(s.lookup e).lower by omega)] using zz
  have qq : (1:ℚ)<(s.lookup e).lower := by exact_mod_cast (show 1<(s.lookup e).lower by omega)
  have positive : (0:ℚ)<(s.lookup e).lower-1 := sub_pos.mpr qq
  have factor : bweight (s.lookup e).lower*s.price (d/e) ≤ s.price d := by
    unfold bweight Cert.price
    have sp : (0:ℚ)<scale := by decide
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos positive sp) sp]
    nlinarith only [mul_le_mul_of_nonneg_right nu' sp.le]
  have nonnegative : 0 ≤ s.price (d/e) := by unfold Cert.price;positivity
  have decrease := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti lb low
  exact (mul_le_mul_of_nonneg_right decrease nonnegative).trans factor

theorem spend {s : Cert} (hs : s.valid=true) (hp : ∀f∈s.factors,f.Prime) (e : ℕ → ℕ)
    {S : Finset ℕ} {d : ℕ} (dg : d∣s.factors.prod) (paid : (∏q∈S,e q)∣d)
    (good : ∀q∈S,1<e q ∧ (s.lookup (e q)).lower≤q) :
    (∏q∈S,bweight q) ≤ s.price d := by
  induction S using Finset.induction_on generalizing d with
  | empty => simpa using price_one hs (covered hp dg)
  | @insert a T outside ih =>
    rw [prod_insert outside] at paid ⊢
    have ea := (good a (mem_insert_self _ _)).1
    have ed := (dvd_mul_right (e a) (∏q∈T,e q)).trans paid
    have ee := Nat.mul_div_cancel' ed
    have old : (∏q∈T,e q)∣d/e a := by
      apply (Nat.mul_dvd_mul_iff_left (by omega : 0<e a)).mp
      rwa [ee]
    have part : d/e a∣d := ⟨e a,(Nat.div_mul_cancel ed).symm⟩
    have m := ih (part.trans dg) old (fun q h=>good q (mem_insert_of_mem h))
    have low := (good a (mem_insert_self _ _)).2
    have lb := (rowFacts hs (covered hp (ed.trans dg))).1.2.1
    have aa : (1:ℚ)<a := by exact_mod_cast (show 1<a by omega)
    exact (mul_le_mul_of_nonneg_left m (by unfold bweight;positivity)).trans
      (price_rule hs hp dg ed ea low)

end OMA.Terminal773

/- A product bound and exact prefix split for residual supports of the fixed final index. -/
namespace OMA.Terminal773
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

def D : ℕ := (2^500861+1)/(3*1001723)
def Balance (b g : ℕ) (Y : Finset ℕ) :=
  D*2^b*(∏q∈Y,(q+1))=2^(500861+1)*g*(∏q∈Y,q)
def Support (Y : Finset ℕ) :=
  ∀q∈Y,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠1001723
def dep (q : ℕ) : ℕ := (q+1)/2^(q+1).factorization 2

private theorem depForm (q : ℕ) : q+1=2^(q+1).factorization 2*dep q :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

private theorem commute_scale (c h g z : ℕ) : c*(h*g*z)=h*(c*g)*z := by ring
private theorem collect_factors (e d h q z : ℕ) : (e*d)*(h*(q*z))=e*(h*(d*q)*z) := by ring
private theorem move_middle (a b c : ℕ) : a*b*c=b*(a*c) := by ring

private theorem source_div : 3*1001723∣2^500861+1 := by decide +kernel
private theorem source_eq : 3*1001723*D=2^500861+1 := by unfold D;exact Nat.mul_div_cancel' source_div

theorem lift {b g : ℕ} {Y : Finset ℕ} (eq : Balance b g Y) :
    (2^(500861)+1)*2^b*(∏q∈Y,(q+1))=2^(500861+1)*(3*1001723*g)*(∏q∈Y,q) := by
  have src : 3*1001723*D=2^500861+1 := source_eq
  calc (2^(500861)+1)*2^b*(∏q∈Y,(q+1))=3*1001723*(D*2^b*(∏q∈Y,(q+1))) := by rw [←src];ring
       _ = 3*1001723*(2^(500861+1)*g*(∏q∈Y,q)) := by rw [eq]
       _ = _ := commute_scale _ _ _ _

theorem member_light {b g x : ℕ} {Y : Finset ℕ} (eq : Balance b g Y) (xm : x∈Y) :
    2^b*(x+1)<2*(3*1001723*g)*x := by
  have raw:=lift eq
  let N := 2^(500861)
  let K := 3*1001723*g
  have pos : 0<2^b*(∏q∈Y,(q+1)) := Nat.mul_pos (by positivity) (Finset.prod_pos (fun q _=>Nat.succ_pos q))
  have strict : N*(2^b*(∏q∈Y,(q+1)))<N*(2*K*(∏q∈Y,q)) := by
    calc N*(2^b*(∏q∈Y,(q+1))) < (N+1)*(2^b*(∏q∈Y,(q+1))) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos
         _ = (2^(500861)+1)*2^b*(∏q∈Y,(q+1)) := (Nat.mul_assoc (N+1) (2^b) _).symm
         _ = _ := raw
         _ = _ := by dsimp only [N,K];rw [pow_succ];simp only [Nat.mul_assoc]
  have small:=Nat.lt_of_mul_lt_mul_left strict
  by_contra! huge
  have other : (∏q∈Y.erase x,q)≤∏q∈Y.erase x,(q+1) := prod_le_prod' (fun q _=>Nat.le_succ q)
  have mono := Nat.mul_le_mul huge other
  rw [←mul_prod_erase Y (fun q : ℕ=>q+1) xm,←mul_prod_erase Y (fun q : ℕ=>q) xm] at small
  change 2^b*((x+1)*(∏q∈Y.erase x,(q+1)))<2*(3*1001723*g)*(x*(∏q∈Y.erase x,q)) at small
  rw [←mul_assoc,←mul_assoc] at small
  exact (not_le_of_gt small) mono

private theorem paid_prod {b g : ℕ} {Y L : Finset ℕ} (eq : Balance b g Y) (pr : Support Y)
    (sub : L⊆Y) (dis : ∀q∈L,∀r∈Y,¬r∣q+1) : (∏q∈L,dep q)∣g := by
  let E:=∏q∈L,dep q
  have left : E∣∏q∈Y,(q+1) := (Finset.prod_dvd_prod_of_dvd dep (fun q : ℕ=>q+1)
    (fun q (_ : q∈L)=>Nat.ordCompl_dvd _ _)).trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have rd := dvd_mul_of_dvd_right left (D*2^b)
  rw [eq,mul_right_comm (2^(500861+1)) g (∏q∈Y,q)] at rd
  have two : E.Coprime 2 := Nat.coprime_prod_left_iff.mpr (fun q _=>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q))).symm)
  have all : E.Coprime (∏q∈Y,q) := Nat.coprime_prod_left_iff.mpr (fun q qm=>
    Nat.coprime_prod_right_iff.mpr (fun z zm=>((pr z zm).1.coprime_iff_not_dvd.mpr
      (fun h=>dis q qm z zm (h.trans (Nat.ordCompl_dvd (q+1) 2)))).symm))
  exact ((two.pow_right _).mul_right all).dvd_of_dvd_mul_left rd

theorem step {b g q e k : ℕ} {Y : Finset ℕ} (eq : Balance b g Y) (mem : q∈Y)
    (form : q+1=2^k*e) (ep : 0<e) (div : e∣g) : Balance (b+k) ((g/e)*q) (Y.erase q) := by
  unfold Balance at eq ⊢
  rw [←mul_prod_erase Y (fun q:ℕ=>q+1) mem,←mul_prod_erase Y (fun q:ℕ=>q) mem] at eq
  apply Nat.eq_of_mul_eq_mul_left ep
  calc e*(D*2^(b+k)*(∏x∈Y.erase q,(x+1)))=D*2^b*((q+1)*(∏x∈Y.erase q,(x+1))) := by rw [form,pow_add];ring
       _ = _ := eq
       _ = (e*(g/e))*(2^(500861+1)*(q*(∏x∈Y.erase q,x))) := by rw [Nat.mul_div_cancel' div];exact move_middle _ _ _
       _ = _ := collect_factors _ _ _ _ _

private theorem pure_cap {s : Cert} (hs : s.valid=true) {M : Finset ℕ} (pr : ∀q∈M,q.Prime)
    (rep : ∀q∈M,∃k,q+1=2^k) (allowed : ∀q∈M,tail≤q ∨ q∈s.mers) :
    (∏q∈M,bweight q) ≤ s.mersMass := by
  classical
  let A:=M.filter (·<tail)
  let T:=M.filter (fun q=>¬q<tail)
  have ma : A⊆s.mers := by
    intro q h;obtain ⟨qm,low⟩:=mem_filter.mp h
    exact (allowed q qm).resolve_left (by omega)
  have hβ {q : ℕ} (hq : 2≤q) : 1≤bweight q := by
    have hi : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    unfold bweight;rw [le_div_iff₀ (sub_pos.mpr hi)];linarith
  have ca : (∏q∈A,bweight q)≤∏q∈s.mers,bweight q := by
    apply prod_le_prod_of_subset_of_one_le ma
    · intro q m;exact zero_le_one.trans (hβ ((certTop hs).2 q (ma m)))
    · intro q m _;exact hβ ((certTop hs).2 q m)
  have gap (q : ℕ) (m : q∈T) (z : ℕ) (zm : z∈T) (lt : q<z) : 2*q+1≤z := by
    obtain ⟨i,hi⟩:=rep q (mem_filter.mp m).1
    obtain ⟨j,hj⟩:=rep z (mem_filter.mp zm).1
    have ij : i<j := by by_contra! bad;have:=Nat.pow_le_pow_right (by decide : 0<2) bad;omega
    have go:=Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
    rw [pow_succ,←hi,←hj] at go;omega
  have bound:=tail_bound T.card T tail rfl (by decide) (fun q m=>by have:=(mem_filter.mp m).2;omega) gap
  rw [←prod_filter_mul_prod_filter_not M (·<tail) bweight]
  have tpos : 0≤∏q∈T,bweight q := prod_nonneg (fun q m=>zero_le_one.trans (hβ (pr q (mem_filter.mp m).1).two_le))
  exact mul_le_mul ca bound tpos (prod_nonneg (fun q m=>zero_le_one.trans (hβ ((certTop hs).2 q m))))

private theorem cap {s : Cert} (hs : s.valid=true) (hp : ∀f∈s.factors,f.Prime) (hcut : s.lo ≤ s.cut)
    {b : ℕ} {Y L : Finset ℕ} (eq : Balance b s.factors.prod Y) (pr : Support Y) (sub : L⊆Y)
    (dis : ∀q∈L,∀r∈Y,¬r∣q+1) (large : ∀q∈Y,s.cut≤q) :
    (∏q∈L,bweight q) ≤ s.foot := by
  classical
  let C:=L.filter (fun q=>1<dep q)
  let M:=L.filter (fun q=>¬1<dep q)
  have cY : C⊆Y := (filter_subset _ _).trans sub
  have mY : M⊆Y := (filter_subset _ _).trans sub
  have paid:=paid_prod eq pr cY (fun q m=>dis q (mem_filter.mp m).1)
  have shape (q : ℕ) (m : q∈L) : ChainClass s (dep q) q := by
    have g:=paid_prod eq pr sub dis
    have dg := (dvd_prod_of_mem dep m).trans g
    exact class_ok hs hp (Nat.ordCompl_pos 2 (Nat.succ_ne_zero _)) dg (depForm q) (pr q (sub m)).1
  have qualify (q : ℕ) (m : q∈L) :
      if dep q=1 then tail≤q ∨ q∈s.mers else (s.lookup (dep q)).lower≤q := by
    rcases shape q m with lo|⟨sm,_⟩|⟨_,g⟩
    · exact (not_lt_of_ge (hcut.trans (large q (sub m))) lo).elim
    · exact (not_lt_of_ge (large q (sub m)) sm).elim
    · exact g
  have ccap := spend hs hp dep (d:=s.factors.prod) dvd_rfl paid (fun q m=>⟨(mem_filter.mp m).2, by
    have m' := qualify q (mem_filter.mp m).1
    simpa only [if_neg (show dep q≠1 by have:=(mem_filter.mp m).2;omega)] using m'⟩)
  have one (q : ℕ) (m : q∈M) : dep q=1 := by
    have pos : 0<dep q := Nat.ordCompl_pos 2 (Nat.succ_ne_zero _)
    have no:=(mem_filter.mp m).2;omega
  have mcap:=pure_cap hs (fun q m=>(pr q (mY m)).1) (fun q m=>⟨_,by simpa only [one q m,mul_one] using depForm q⟩)
    (fun q m=>by simpa only [if_pos (one q m)] using qualify q (mem_filter.mp m).1)
  have non (q : ℕ) (m : q∈M) : 0≤bweight q := by
    have hi : (1:ℚ)<q := by exact_mod_cast (pr q (mY m)).1.one_lt
    unfold bweight;positivity
  have factor:=prod_filter_mul_prod_filter_not L (fun q=>1<dep q) bweight
  change (∏q∈C,bweight q)*(∏q∈M,bweight q)=_ at factor
  rw [←factor]
  exact mul_le_mul ccap mcap (prod_nonneg non) (by unfold Cert.price;positivity)

theorem split {s : Cert} (hs : s.valid=true) (hp : ∀f∈s.factors,f.Prime)
    (fsmall : ∀f∈s.factors,f<s.lo) (hcut : s.lo ≤ s.cut)
    {b : ℕ} {Y : Finset ℕ} (eq : Balance b s.factors.prod Y) (pr : Support Y)
    (prev : ∀q∈Y,s.prev<q)
    (lower : ∀q : ℕ,s.prev<q → 2^b*(q+1)<2*(3*1001723*s.factors.prod)*q → s.lo≤q)
    (gap : (1+1/(2:ℚ)^100)*(((2^b:ℕ):ℚ)/((3*1001723*s.factors.prod:ℕ):ℚ))*s.foot<2) :
    ∃q∈Y,q∈s.nexts ∧ ∀x∈Y.erase q,q<x := by
  classical
  have low (q : ℕ) (m : q∈Y) := lower q (prev q m) (member_light eq m)
  by_cases high : ∀q∈Y,s.cut≤q
  · let N:=insert 3 (insert 1001723 s.factors.toFinset)
    have excluded (q : ℕ) (m : q∈Y) : q∉N := by
      simp only [N,mem_insert,List.mem_toFinset]
      intro h
      rcases h with h|h|h
      · exact (pr q m).2.2.1 h
      · exact (pr q m).2.2.2 h
      · have := fsmall q h;have:=low q m;omega
    have group (c : ℕ) (cp : c.Prime) (d : c∣3*1001723*s.factors.prod) : c∈N := by
      simp only [N,mem_insert,List.mem_toFinset]
      rcases cp.dvd_mul.mp d with left|fs
      · rcases cp.dvd_mul.mp left with a|a
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq cp (by decide)).mp a)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq cp (by norm_num1)).mp a))
      · obtain ⟨f,m,h⟩ := (Prime.dvd_prod_iff cp.prime).mp fs
        exact Or.inr (Or.inr (((Nat.prime_dvd_prime_iff_eq cp (hp _ m)).mp h) ▸ m))
    have gpos : 0<s.factors.prod := List.prod_pos (fun f m=>(hp f m).pos)
    obtain ⟨L,sub,leaves,total⟩:=master_gen (N:=N) (fun q m=>⟨(pr q m).1,(pr q m).2.1⟩)
      group (by positivity) (lift eq) bweight (fun q m=>⟨one_add_le_B (pr q m).1.two_le,le_rfl⟩)
      (by intro _ _ _ _ _ _ h;exact (h rfl).elim)
    have bound:=cap hs hp hcut eq pr sub (fun q mq r mr d=>excluded r mr (leaves q mq r (pr r mr).1 (pr r mr).2.1 d)) high
    have scale : 1+1/(2:ℚ)^(500861)≤1+1/(2:ℚ)^100 := by
      have e : (2:ℚ)^100≤2^(500861) := pow_le_pow_right₀ (by norm_num) (by decide)
      gcongr
    have positive (q : ℕ) (m : q∈L) : 0≤bweight q := by
      have hh : (1:ℚ)<q := by exact_mod_cast (pr q (sub m)).1.one_lt
      unfold bweight;positivity
    have upper:=mul_le_mul (mul_le_mul_of_nonneg_right scale (by positivity :
        0≤(((2^b:ℕ):ℚ)/((3*1001723*s.factors.prod:ℕ):ℚ)))) bound
      (prod_nonneg positive) (by positivity)
    exact (not_le_of_gt gap (total.trans upper)).elim
  · push Not at high
    obtain ⟨z,zm,zlt⟩:=high
    have some : Y.Nonempty:=⟨z,zm⟩
    let q:=Y.min' some
    have qm:=Y.min'_mem some
    have min (x : ℕ) (m : x∈Y) : q≤x:=Y.min'_le x m
    have dis (t : ℕ) (tm : t∈({q}:Finset ℕ)) (x : ℕ) (xm : x∈Y) (dv : x∣t+1) : False := by
      obtain rfl:=mem_singleton.mp tm
      have h:=two_mul_le (pr _ xm).1 (pr _ xm).2.1 (pr _ qm).1 (pr _ qm).2.1 dv
      have k:=min x xm;have size:=(pr _ xm).1.two_le;omega
    have pay:=paid_prod eq pr (singleton_subset_iff.mpr qm) dis
    have dv : dep q∣s.factors.prod := by simpa only [prod_singleton] using pay
    have hh:=class_ok hs hp (Nat.ordCompl_pos 2 (Nat.succ_ne_zero _)) dv (depForm q) (pr q qm).1
    have ub:=(min z zm).trans_lt zlt
    refine ⟨q,qm,?_,?_⟩
    · rcases hh with h|⟨_,m⟩|⟨h,_⟩
      · exact (not_lt_of_ge (low q qm) h).elim
      · exact m
      · omega
    · intro x m
      have h:=min x (mem_of_mem_erase m);have ne:=ne_of_mem_erase m;omega

end OMA.Terminal773

/- Certified ten-state census at exponent 500861. -/
namespace OMA.Terminal773
open Finset
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem erase_as {b g q e k b' g' : ℕ} {Y : Finset ℕ}
    (hb : b+k=b') (hg : (g/e)*q=g') (eq : Balance b g Y) (mem : q∈Y)
    (form : q+1=2^k*e) (pos : 0<e) (div : e∣g) : Balance b' g' (Y.erase q) := by
  subst b';subst g'
  exact @step b g q e k Y eq mem form pos div

private def caseRoota : Cert := ⟨[23],23,34,34,[],{127,8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨23,367,1005464480874316940,#[0,3,7,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRoota {Y : Finset ℕ} (eq : Balance 27 23 Y) (pr : Support Y)
    (prev : ∀q∈Y,23<q) : False := by
  have primes : ∀f∈caseRoota.factors,f.Prime := by
    intro f m
    change f∈[23] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl; norm_num1
  have bound : ∀q : ℕ,caseRoota.prev<q → 2^27*(q+1)<2*(3*1001723*caseRoota.factors.prod)*q → caseRoota.lo ≤ q := by
    intro q previous light
    change 23<q at previous
    change 134217728*(q+1)<138237774*q at light
    change 34≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRoota) (b:=27) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[] at good
  exact (List.not_mem_nil good).elim

private def caseRootbaaa : Cert := ⟨[47,487],487,1044,1044,[],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,0,0,0,0,0,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨47,770047,1000002597247437167,#[0,0,0,0,0,3,31,3,53,3,17,3,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨487,15583,1000128353228083687,#[0,0,3,5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨22889,4294967295,1000130950808885946,#[2,3,5,3,11,3,5,3,1381,3,5,3,53,3,5,3,13,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbaaa {Y : Finset ℕ} (eq : Balance 37 22889 Y) (pr : Support Y)
    (prev : ∀q∈Y,487<q) : False := by
  have primes : ∀f∈caseRootbaaa.factors,f.Prime := by
    intro f m
    change f∈[47,487] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbaaa.prev<q → 2^37*(q+1)<2*(3*1001723*caseRootbaaa.factors.prod)*q → caseRootbaaa.lo ≤ q := by
    intro q previous light
    change 487<q at previous
    change 137438953472*(q+1)<137570626482*q at light
    change 1044≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbaaa) (b:=37) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[] at good
  exact (List.not_mem_nil good).elim

private def caseRootbaab : Cert := ⟨[61,751],751,752,752,[],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,0,0,0,0,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨61,1951,1001025641025641026,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨751,6007,1000333000333000334,#[0,19,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨45811,91621,1001358982897444437,#[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbaab {Y : Finset ℕ} (eq : Balance 38 45811 Y) (pr : Support Y)
    (prev : ∀q∈Y,751<q) : False := by
  have primes : ∀f∈caseRootbaab.factors,f.Prime := by
    intro f m
    change f∈[61,751] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbaab.prev<q → 2^38*(q+1)<2*(3*1001723*caseRootbaab.factors.prod)*q → caseRootbaab.lo ≤ q := by
    intro q previous light
    change 751<q at previous
    change 274877906944*(q+1)<275339594118*q at light
    change 752≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbaab) (b:=38) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[] at good
  exact (List.not_mem_nil good).elim

private def caseRootbaa : Cert := ⟨[47,61],61,332,752,[487,751],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,0,0,0,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨47,770047,1000002597247437167,#[0,0,0,3,0,3,31,3,53,3,17,3,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨61,1951,1001025641025641026,#[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨2867,11467,1001028240936921718,#[2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbaa {Y : Finset ℕ} (eq : Balance 34 2867 Y) (pr : Support Y)
    (prev : ∀q∈Y,61<q) : False := by
  have primes : ∀f∈caseRootbaa.factors,f.Prime := by
    intro f m
    change f∈[47,61] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbaa.prev<q → 2^34*(q+1)<2*(3*1001723*caseRootbaa.factors.prod)*q → caseRootbaa.lo ≤ q := by
    intro q previous light
    change 61<q at previous
    change 17179869184*(q+1)<17231639046*q at light
    change 332≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbaa) (b:=34) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[487,751] at good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl
  · exact closeRootbaaa (Y:=Y.erase 487)
      (@erase_as 34 2867 487 61 3 37 22889 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next
  · exact closeRootbaab (Y:=Y.erase 751)
      (@erase_as 34 2867 751 47 4 38 45811 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next

private def caseRootbab : Cert := ⟨[31,47,127],127,128,128,[],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,0,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨31,991,1002020202020202021,#[0,0,0,13,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨47,751,1002666666666666667,#[0,0,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨127,4261412863,1000000000469327912,#[0,11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,113,3,5,3,7,3,5,3,0,0,0,0,0,0,0]⟩,
   ⟨1457,5827,1004692255892255894,#[2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨3937,7873,1002020202490478071,#[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨5969,4294967295,1002666667137246120,#[2,3,5,3,43,3,5,3,37,3,5,3,23,3,5,3,44357,3,5,3,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨185039,2960623,1004692256363786013,#[2,3,5,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbab {Y : Finset ℕ} (eq : Balance 40 185039 Y) (pr : Support Y)
    (prev : ∀q∈Y,127<q) : False := by
  have primes : ∀f∈caseRootbab.factors,f.Prime := by
    intro f m
    change f∈[31,47,127] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbab.prev<q → 2^40*(q+1)<2*(3*1001723*caseRootbab.factors.prod)*q → caseRootbab.lo ≤ q := by
    intro q previous light
    change 127<q at previous
    change 1099511627776*(q+1)<1112146933182*q at light
    change 128≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbab) (b:=40) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[] at good
  exact (List.not_mem_nil good).elim

private def caseRootba : Cert := ⟨[31,47],47,52,128,[61,127],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨31,991,1002020202020202021,#[0,0,3,13,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨47,751,1002666666666666667,#[0,3,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨1457,5827,1004692255892255894,#[2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootba {Y : Finset ℕ} (eq : Balance 33 1457 Y) (pr : Support Y)
    (prev : ∀q∈Y,47<q) : False := by
  have primes : ∀f∈caseRootba.factors,f.Prime := by
    intro f m
    change f∈[31,47] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootba.prev<q → 2^33*(q+1)<2*(3*1001723*caseRootba.factors.prod)*q → caseRootba.lo ≤ q := by
    intro q previous light
    change 47<q at previous
    change 8589934592*(q+1)<8757062466*q at light
    change 52≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootba) (b:=33) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[61,127] at good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl
  · exact closeRootbaa (Y:=Y.erase 61)
      (@erase_as 33 1457 61 31 1 34 2867 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next
  · exact closeRootbab (Y:=Y.erase 127)
      (@erase_as 33 1457 127 1 7 40 185039 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next

private def caseRootbba : Cert := ⟨[3,61,127],127,128,128,[],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,0,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨3,191,1010526315789473685,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨61,487,1004115226337448560,#[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨127,4261412863,1000000000469327912,#[0,11,3,5,3,17,3,5,3,7,3,5,3,17,3,5,3,113,3,5,3,7,3,5,3,0,0,0,0,0,0,0]⟩,
   ⟨183,2927,1014684860298895388,#[2,5,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨381,761,1010526316263741891,#[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨7747,15493,1004115226808707863,#[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨23241,743711,1014684860775115315,#[2,53,13,7,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbba {Y : Finset ℕ} (eq : Balance 37 23241 Y) (pr : Support Y)
    (prev : ∀q∈Y,127<q) : False := by
  have primes : ∀f∈caseRootbba.factors,f.Prime := by
    intro f m
    change f∈[3,61,127] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbba.prev<q → 2^37*(q+1)<2*(3*1001723*caseRootbba.factors.prod)*q → caseRootbba.lo ≤ q := by
    intro q previous light
    change 127<q at previous
    change 137438953472*(q+1)<139686265458*q at light
    change 128≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbba) (b:=37) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[] at good
  exact (List.not_mem_nil good).elim

private def caseRootbb : Cert := ⟨[3,61],61,62,128,[127],{8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨3,191,1010526315789473685,#[0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨61,487,1004115226337448560,#[0,11,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨183,2927,1014684860298895388,#[2,5,17,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootbb {Y : Finset ℕ} (eq : Balance 30 183 Y) (pr : Support Y)
    (prev : ∀q∈Y,61<q) : False := by
  have primes : ∀f∈caseRootbb.factors,f.Prime := by
    intro f m
    change f∈[3,61] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootbb.prev<q → 2^30*(q+1)<2*(3*1001723*caseRootbb.factors.prod)*q → caseRootbb.lo ≤ q := by
    intro q previous light
    change 61<q at previous
    change 1073741824*(q+1)<1099891854*q at light
    change 62≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootbb) (b:=30) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[127] at good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl
  · exact closeRootbba (Y:=Y.erase 127)
      (@erase_as 30 183 127 1 7 37 23241 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next

private def caseRootb : Cert := ⟨[3,31],31,32,62,[47,61],{127,8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,0,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨3,191,1010526315789473685,#[0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨31,991,1002020202020202021,#[0,0,3,13,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩,
   ⟨93,743,1012567783094098885,#[2,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRootb {Y : Finset ℕ} (eq : Balance 29 93 Y) (pr : Support Y)
    (prev : ∀q∈Y,31<q) : False := by
  have primes : ∀f∈caseRootb.factors,f.Prime := by
    intro f m
    change f∈[3,31] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> norm_num1
  have bound : ∀q : ℕ,caseRootb.prev<q → 2^29*(q+1)<2*(3*1001723*caseRootb.factors.prod)*q → caseRootb.lo ≤ q := by
    intro q previous light
    change 31<q at previous
    change 536870912*(q+1)<558961434*q at light
    change 32≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRootb) (b:=29) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[47,61] at good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl
  · exact closeRootba (Y:=Y.erase 47)
      (@erase_as 29 93 47 3 4 33 1457 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next
  · exact closeRootbb (Y:=Y.erase 61)
      (@erase_as 29 93 61 31 1 30 183 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next

private def caseRoot : Cert := ⟨[3],0,14,32,[23,31],{127,8191,131071,524287,2147483647},
  [⟨1,2,1000000000000000000,#[0,0,0,0,3,0,3,0,3,7,3,23,3,0,3,7,3,0,3,0,3,7,3,47,3,31,3,7,3,233,3,0]⟩,
   ⟨3,47,1043478260869565218,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩]⟩

private theorem closeRoot {Y : Finset ℕ} (eq : Balance 24 3 Y) (pr : Support Y)
    (prev : ∀q∈Y,0<q) : False := by
  have primes : ∀f∈caseRoot.factors,f.Prime := by
    intro f m
    change f∈[3] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl; norm_num1
  have bound : ∀q : ℕ,caseRoot.prev<q → 2^24*(q+1)<2*(3*1001723*caseRoot.factors.prod)*q → caseRoot.lo ≤ q := by
    intro q previous light
    change 0<q at previous
    change 16777216*(q+1)<18031014*q at light
    change 14≤q
    omega
  obtain ⟨q,mem,good,next⟩ := split (s:=caseRoot) (b:=24) (by decide +kernel) primes (by decide +kernel)
    (by decide) eq pr prev bound (by decide +kernel)
  change q∈[23,31] at good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at good
  rcases good with rfl|rfl
  · exact closeRoota (Y:=Y.erase 23)
      (@erase_as 24 3 23 3 3 27 23 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next
  · exact closeRootb (Y:=Y.erase 31)
      (@erase_as 24 3 31 1 5 29 93 Y (by decide) (by decide) eq mem (by decide) (by decide) (by decide))
      (fun x m=>pr x (mem_of_mem_erase m)) next

end OMA.Terminal773

namespace OMA.Terminal773
open Finset

private abbrev original (a : ℕ) (V : Finset ℕ) :=
  (2^a+1)*2^20*(∏q∈V,(q+1))=2^(a+1)*(3^6*773)*(∏q∈V,q)

private theorem forced {a r : ℕ} {V : Finset ℕ} (pr : ∀q∈V,q.Prime) (eq : original a V)
    (rp : r.Prime) (large : 773<r) (hit : r∣(2^a+1)*2^20*(∏q∈V,(q+1))) : r∈V := by
  rw [eq] at hit
  rcases rp.dvd_mul.mp hit with left|right
  · rcases rp.dvd_mul.mp left with two|odd
    · have := Nat.le_of_dvd (by decide : 0<2) (rp.dvd_of_dvd_pow two)
      omega
    rcases rp.dvd_mul.mp odd with three|base
    · have := Nat.le_of_dvd (by decide : 0<3) (rp.dvd_of_dvd_pow three)
      omega
    · have := Nat.le_of_dvd (by decide : 0<773) base
      omega
  · obtain ⟨q,m,d⟩ := (rp.prime.dvd_finsetProd_iff (fun q : ℕ=>q)).mp right
    exact ((Nat.prime_dvd_prime_iff_eq rp (pr q m)).mp d) ▸ m

private def block : Finset ℕ := {13913,83477,1001723}

private theorem present {V : Finset ℕ} (pr : ∀q∈V,q.Prime) (eq : original 500861 V) : block⊆V := by
  have root : 1001723∣2^500861+1 := (dvd_mul_left 1001723 3).trans source_div
  have endmem : 1001723∈V := forced pr eq (by norm_num1) (by decide) ((root.mul_right _).mul_right _)
  have edge {r q : ℕ} (rp : r.Prime) (large : 773<r) (qm : q∈V) (d : r∣q+1) : r∈V :=
    forced pr eq rp large (dvd_mul_of_dvd_right (d.trans (dvd_prod_of_mem (fun y:ℕ=>y+1) qm)) _)
  have mid : 83477∈V := edge (by norm_num1) (by decide) endmem (by decide)
  have first : 13913∈V := edge (by norm_num1) (by decide) mid (by decide)
  simp only [block,insert_subset_iff,singleton_subset_iff]
  exact ⟨first,mid,endmem⟩

private theorem cancel_block {u d h tn td zn zd : ℕ}
    (src : (3*1001723)*d=u) (ratio : (3*1001723)*tn=(2^4*3^5*773)*td) (pos : 0<td)
    (eq : u*2^20*(zn*tn)=h*(3^6*773)*(zd*td)) : d*2^24*zn=h*3*zd := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<3^5*773) pos)
  calc (3^5*773*td)*(d*2^24*zn)=((2^4*3^5*773)*td)*(d*2^20*zn) := by ring
       _ = ((3*1001723)*tn)*(d*2^20*zn) := by rw [ratio]
       _ = ((3*1001723)*d)*2^20*(zn*tn) := by ring
       _ = h*(3^6*773)*(zd*td) := by rw [src,eq]
       _ = _ := by ring

private theorem residual_of {V : Finset ℕ} (pr : ∀q∈V,q.Prime) (eq : original 500861 V) :
    Balance 24 3 (V\block) := by
  have sub:=present pr eq
  have plus:=prod_sdiff (f:=fun y : ℕ=>y+1) sub
  have base:=prod_sdiff (f:=fun y : ℕ=>y) sub
  apply cancel_block (u:=2^500861+1) (tn:=∏q∈block,(q+1)) (td:=∏q∈block,q) source_eq
    (by decide +kernel) (prod_pos (fun q m=>(pr q (sub m)).pos))
  rw [plus,base]
  exact eq

/-- Exclude this exponent from the raw 773 equation, before choosing a path or a small prime. -/
theorem no500861 {a : ℕ} {V : Finset ℕ} (pr : ∀q∈V,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : (2^a+1)*2^20*(∏q∈V,(q+1))=2^(a+1)*(3^6*773)*(∏q∈V,q)) : a≠500861 := by
  rintro rfl
  have rest:=residual_of (fun q m=>(pr q m).1) eq
  have support : Support (V\block) := by
    intro q m
    have a:=pr q (mem_sdiff.mp m).1
    exact ⟨a.1,a.2.1,a.2.2,fun e=>(mem_sdiff.mp m).2 (by simp [e,block])⟩
  exact closeRoot rest support (fun q m=>(support q m).1.pos)

end OMA.Terminal773
#print axioms OMA.Terminal773.no500861
