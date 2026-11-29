import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2

/-! # Separation of the admissible allocations in the fixed 991 residual equations -/

open scoped BigOperators

namespace OMA.Weight257.Allocations991

def blocks : Finset (ℕ×ℕ) := {(0,1),(5,19),(11,1783),(10,991),
  (16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}

def anchor (w : ℕ×ℕ) : ℚ := (2 : ℚ)^w.1 / w.2

def width : ℚ := 33572107 / 33554432

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j : ℕ).log2

def Fits (j : ℕ) (w : ℕ×ℕ) : Prop :=
  w∈blocks ∧ anchor w < phase j ∧ phase j < width * anchor w

private theorem numerator_lt {b c t : ℕ} {X : Finset ℕ} (hc : 0<c)
    (pos : ∀p∈X,0<p) (h : (b+1)*c*(∏p∈X,(p+1))=t*(∏p∈X,p)) : b*c<t := by
  have hp : 0<∏p∈X,p := Finset.prod_pos pos
  have hle : (∏p∈X,p)≤∏p∈X,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have strict : b*c*(∏p∈X,p)<t*(∏p∈X,p) := calc
    _ < (b+1)*c*(∏p∈X,p) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hc) hp
    _ ≤ (b+1)*c*(∏p∈X,(p+1)) := Nat.mul_le_mul_left _ hle
    _ = _ := h
  exact Nat.lt_of_mul_lt_mul_right strict

/-- The two raw equations put the same phase strictly between the endpoints of a narrow
interval allocated to w. Its common relative width is 33572107/33554432. -/
theorem of_balances {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j : ℕ).log2 ≤ a) (je : j≤e) (wm : w∈blocks)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j : ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j : ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) : Fits j w := by
  let d := (257^j : ℕ).log2
  change d ≤ a at da
  have row : ∀z∈blocks, z.1≤26 ∧ 0<z.2 ∧ z.2∣33572107 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := row w wm
  have hb := numerator_lt (by positivity) up binary
  have hc := numerator_lt (by positivity) vp odd
  have one : 2^d*2^w.1 < 257^j*w.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-d))
    calc
      _ = 2^a*2^w.1 := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel da]
      _ < 2^(a-d)*257^j*w.2 := hb
      _ = _ := by rw [mul_assoc]
  have two : 257^j*2^(26-w.1) < 2^(d+1)*(33572107/w.2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=257^(e-j))
    calc
      _ = 257^e*2^(26-w.1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel je]
      _ < 2^(d+1)*257^(e-j)*(33572107/w.2) := hc
      _ = _ := by ring
  have lo : (2 : ℚ)^d*2^w.1 < 257^j*(w.2:ℚ) := by exact_mod_cast one
  have hi : (257 : ℚ)^j*2^(26-w.1) < 2^(d+1)*((33572107/w.2 : ℕ):ℚ) := by exact_mod_cast two
  have pow26 : (2 : ℚ)^(26-w.1)*2^w.1 = 2^26 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((33572107/w.2 : ℕ):ℚ)*(w.2:ℚ)=33572107 := by exact_mod_cast Nat.div_mul_cancel wd
  have wpos : (0 : ℚ) < w.2 := by exact_mod_cast wp
  have hip : (257:ℚ)^j*(w.2:ℚ)*2^26 < (2:ℚ)^d*2^w.1*(2*33572107) := calc
    _ = ((257:ℚ)^j*2^(26-w.1))*((w.2:ℚ)*2^w.1) := by rw [←pow26]; ring
    _ < ((2:ℚ)^(d+1)*((33572107/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
      mul_lt_mul_of_pos_right hi (by positivity)
    _ = (2:ℚ)^d*2^w.1*(2*(((33572107/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
    _ = _ := by rw [divD]
  refine ⟨wm, ?_, ?_⟩
  · change (2:ℚ)^w.1/w.2 < 257^j/2^d
    exact (div_lt_div_iff₀ wpos (by positivity)).2 (by linarith only [lo])
  · change (257:ℚ)^j/2^d < (33572107/33554432)*((2:ℚ)^w.1/w.2)
    field_simp
    norm_num at hip
    linarith only [hip]

theorem unique_block {j : ℕ} {w v : ℕ×ℕ} (hw : Fits j w) (hv : Fits j v) : w=v := by
  have separate : ∀w∈blocks, ∀v∈blocks, w=v ∨ width*anchor w≤anchor v ∨ width*anchor v≤anchor w := by
    decide +kernel
  rcases separate w hw.1 v hv.1 with eq|le|le
  · exact eq
  · exact ((not_lt_of_ge le) (lt_trans hv.2.1 hw.2.2)).elim
  · exact ((not_lt_of_ge le) (lt_trans hw.2.1 hv.2.2)).elim

end OMA.Weight257.Allocations991


/- # Dyadic normalization of the index increases -/

namespace OMA.Weight257.Allocations991

def growth (j : ℕ) : ℚ := (257/256 : ℚ)^j

def level (j : ℕ) : ℕ := (257^j : ℕ).log2 - 8*j

theorem growth_mono {j k : ℕ} (le : j≤k) : growth j≤growth k :=
  pow_le_pow_right₀ (by norm_num) le

theorem phase_bounds (j : ℕ) : 1≤phase j ∧ phase j<2 := by
  have lo : (2:ℕ)^(257^j : ℕ).log2 ≤ 257^j := (Nat.le_log2 (by positivity)).mp le_rfl
  have up : (257:ℕ)^j < 2^((257^j : ℕ).log2+1) := Nat.lt_log2_self
  rw [pow_succ] at up
  unfold phase
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast lo
  · apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast up

theorem phase_scale (j : ℕ) : phase j * 2^(level j)=growth j := by
  have bot : 8*j ≤ (257^j : ℕ).log2 := by
    apply (Nat.le_log2 (by positivity)).mpr
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have eq : (257^j : ℕ).log2=8*j+level j := by unfold level; omega
  unfold phase growth
  rw [eq,pow_add,pow_mul,div_pow]
  norm_num
  field_simp

theorem level_of_range {j b : ℕ} (lo : (2:ℚ)^b≤growth j) (up : growth j < (2:ℚ)^(b+1)) :
    level j=b := by
  have bounds := phase_bounds j
  rw [←phase_scale] at lo up
  have lowpart := mul_le_mul_of_nonneg_right bounds.1 (by positivity : (0:ℚ)≤2^(level j))
  have highpart := mul_lt_mul_of_pos_right bounds.2 (by positivity : (0:ℚ)<2^(level j))
  rw [one_mul] at lowpart
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have hp : (2:ℚ)^(level j+1)≤2^b := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hp
    linarith only [lo,highpart,hp]
  · have hp : (2:ℚ)^(b+1)≤2^(level j) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [up,lowpart,hp]

theorem level_small {j : ℕ} (small : j≤1000) : level j≤5 := by
  have limit : growth 1000 < 64 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^6 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

end OMA.Weight257.Allocations991


/- # Exact dyadic windows through 2000 for the 991 allocation -/

namespace OMA.Weight257.Allocations991

private theorem level2000 {j : ℕ} (small : j≤2000) : level j≤11 := by
  have limit : growth 2000 < 4096 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^12 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

def choices2000 : Finset (ℕ×(ℕ×ℕ)) := {
  (320,15,18829), (364,10,991), (569,11,1783), (845,5,19), (889,0,1), (933,21,1766953), (1209,15,18829), (1253,10,991), (1458,11,1783), (1600,26,33572107), (1778,0,1)}

private def windows : List (ℕ×(ℕ×ℕ)×ℕ) := [
  (0,(0,1),1), (0,(5,19),134), (0,(11,1783),36), (0,(10,991),9),
  (0,(16,33877),170), (0,(15,18829),143), (0,(21,1766953),44), (0,(26,33572107),178),
  (1,(0,1),178), (1,(5,19),312), (1,(11,1783),214), (1,(10,991),187),
  (1,(16,33877),348), (1,(15,18829),320), (1,(21,1766953),222), (1,(26,33572107),356),
  (2,(0,1),356), (2,(5,19),490), (2,(11,1783),392), (2,(10,991),364),
  (2,(16,33877),525), (2,(15,18829),498), (2,(21,1766953),400), (2,(26,33572107),534),
  (3,(0,1),534), (3,(5,19),668), (3,(11,1783),569), (3,(10,991),542),
  (3,(16,33877),703), (3,(15,18829),676), (3,(21,1766953),578), (3,(26,33572107),712),
  (4,(0,1),712), (4,(5,19),845), (4,(11,1783),747), (4,(10,991),720),
  (4,(16,33877),881), (4,(15,18829),854), (4,(21,1766953),756), (4,(26,33572107),889),
  (5,(0,1),889), (5,(5,19),1023), (5,(11,1783),925), (5,(10,991),898),
  (5,(16,33877),1059), (5,(15,18829),1032), (5,(21,1766953),933), (5,(26,33572107),1067),
  (6,(0,1),1067), (6,(5,19),1201), (6,(11,1783),1103), (6,(10,991),1076),
  (6,(16,33877),1237), (6,(15,18829),1209), (6,(21,1766953),1111), (6,(26,33572107),1245),
  (7,(0,1),1245), (7,(5,19),1379), (7,(11,1783),1281), (7,(10,991),1253),
  (7,(16,33877),1414), (7,(15,18829),1387), (7,(21,1766953),1289), (7,(26,33572107),1423),
  (8,(0,1),1423), (8,(5,19),1557), (8,(11,1783),1458), (8,(10,991),1431),
  (8,(16,33877),1592), (8,(15,18829),1565), (8,(21,1766953),1467), (8,(26,33572107),1600),
  (9,(0,1),1601), (9,(5,19),1734), (9,(11,1783),1636), (9,(10,991),1609),
  (9,(16,33877),1770), (9,(15,18829),1743), (9,(21,1766953),1645), (9,(26,33572107),1778),
  (10,(0,1),1778), (10,(5,19),1912), (10,(11,1783),1814), (10,(10,991),1787),
  (10,(16,33877),1948), (10,(15,18829),1921), (10,(21,1766953),1822), (10,(26,33572107),1956),
  (11,(0,1),1956), (11,(5,19),2090), (11,(11,1783),1992), (11,(10,991),1965),
  (11,(16,33877),2125), (11,(15,18829),2098), (11,(21,1766953),2000), (11,(26,33572107),2134)]

private def lowerTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  257^t*w.2≤2^(b+w.1)*256^t

private def upperTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  2^(b+w.1)*33572107*256^t≤257^t*w.2*33554432

private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (lowerTest b w t) := by unfold lowerTest; infer_instance
private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (upperTest b w t) := by unfold upperTest; infer_instance

private theorem cover : ∀ b∈Finset.range 12, ∀w∈blocks,
    ∃ row∈windows, row.1=b ∧ row.2.1=w := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 640000 in
private theorem checked : ∀r∈windows,
    lowerTest r.1 r.2.1 (r.2.2-1) ∧ upperTest r.1 r.2.1 (r.2.2+1) ∧
    (r.2.2<320 ∨ 2000<r.2.2 ∨ (r.2.2,r.2.1)∈choices2000 ∨ upperTest r.1 r.2.1 r.2.2) := by
  decide +kernel

private theorem below {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : lowerTest b w t) :
    growth t≤(2:ℚ)^b * anchor w := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold lowerTest at test
  rw [pow_add] at test
  have h : (257:ℚ)^t*w.2 ≤ 2^b*2^w.1*256^t := by exact_mod_cast test
  unfold growth anchor
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ quad den]
  exact h

private theorem above {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : upperTest b w t) :
    (2:ℚ)^b*(width*anchor w) ≤ growth t := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold upperTest at test
  rw [pow_add] at test
  have h : (2:ℚ)^b*2^w.1*33572107*256^t ≤ 257^t*w.2*33554432 := by exact_mod_cast test
  unfold growth anchor width
  rw [div_pow]
  field_simp
  linarith only [h]

theorem allocations2000 {j : ℕ} {w : ℕ×ℕ} (lower : 320≤j) (upper : j≤2000)
    (hw : Fits j w) : (j,w)∈choices2000 := by
  let b := level j
  have bl : b∈Finset.range 12 := Finset.mem_range.mpr (by have := level2000 upper; omega)
  obtain ⟨⟨z,v,c⟩,mem,rfl,rfl⟩ := cover b bl w hw.1
  obtain ⟨cl,cu,last⟩ := checked _ mem
  change lowerTest _ _ (c-1) at cl
  change upperTest _ _ (c+1) at cu
  change c<320 ∨ 2000<c ∨ (c,_)∈choices2000 ∨ upperTest _ _ c at last
  have positive : ∀x∈blocks,0<x.2 := by decide +kernel
  have pv := positive _ hw.1
  have bp : (0:ℚ)<2^(level j) := by positivity
  have low := mul_lt_mul_of_pos_right hw.2.1 bp
  have high := mul_lt_mul_of_pos_right hw.2.2 bp
  rw [phase_scale] at low high
  have forced : j=c := by
    rcases lt_trichotomy j c with jl|eq|jg
    · have h := (growth_mono (by omega : j≤c-1)).trans (below pv cl)
      linarith only [low,h]
    · exact eq
    · have h := (above pv cu).trans (growth_mono (by omega : c+1≤j))
      linarith only [high,h]
  subst c
  rcases last with early|late|pair|outside
  · omega
  · omega
  · exact pair
  · have h := above pv outside
    linarith only [high,h]

end OMA.Weight257.Allocations991


/- # Recover both original 257 source equations from a 991 residual record -/

open scoped BigOperators
namespace OMA.Weight257.Allocations991

def fixed : Finset ℕ := {3,5,7,19,31,223,991,1783}

def picked (w : ℕ×ℕ) : Finset ℕ :=
  (if 19∣w.2 then {3,5,19} else ∅) ∪
  (if 1783∣w.2 then {7,223,1783} else ∅) ∪
  (if 991∣w.2 then {31,991} else ∅)

private theorem partition_data :
    ∀w∈blocks, picked w⊆fixed ∧ 0<w.2 ∧ 0<33572107/w.2 ∧
    (∏p∈picked w,(p+1))*w.2=2^w.1*(∏p∈picked w,p) ∧
    (∏p∈fixed\picked w,(p+1))*(33572107/w.2)=2^(26-w.1)*(∏p∈fixed\picked w,p) := by
  decide +kernel

private theorem attach {s c h t : ℕ} {U B : Finset ℕ} (cp : 0<c) (dis : Disjoint U B)
    (balance : s*2^h*(∏p∈U,(p+1))=t*c*(∏p∈U,p))
    (block : (∏p∈B,(p+1))*c=2^h*(∏p∈B,p)) :
    s*(∏p∈U∪B,(p+1))=t*(∏p∈U∪B,p) := by
  rw [Finset.prod_union dis,Finset.prod_union dis]
  apply Nat.eq_of_mul_eq_mul_left cp
  calc
    _ = s*(∏p∈U,(p+1))*((∏p∈B,(p+1))*c) := by ring
    _ = s*(∏p∈U,(p+1))*(2^h*(∏p∈B,p)) := by rw [block]
    _ = (s*2^h*(∏p∈U,(p+1)))*(∏p∈B,p) := by ring
    _ = (t*c*(∏p∈U,p))*(∏p∈B,p) := by rw [balance]
    _ = _ := by ring

/-- The eight possible allocations put complete prime chains on the two sides. -/
theorem restore {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (wm : w∈blocks) (uv : Disjoint U V) (off991 : 991∉U∪V) (off1783 : 1783∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*(∏p∈X,p) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(∏p∈Y,p) := by
  obtain ⟨sub,wp,dp,bc,cc⟩ := partition_data w wm
  let B := picked w
  let C := fixed\B
  have cert : ∀p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 ∧ (p<607 ∨ p=991 ∨ p=1783) := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have away (p : ℕ) (mp : p∈U∪V) (mf : p∈fixed) : False := by
    have m := (pr p mp).1
    rcases (cert p mf).2.2.2 with small|rfl|rfl
    · omega
    · exact off991 mp
    · exact off1783 mp
  have csub (p : ℕ) (mc : p∈C) : p∈fixed := (Finset.mem_sdiff.mp mc).1
  have dub : Disjoint U B := Finset.disjoint_left.mpr (fun p pu pb =>
    away p (Finset.mem_union_left V pu) (sub pb))
  have dvc : Disjoint V C := Finset.disjoint_left.mpr (fun p pv pc =>
    away p (Finset.mem_union_right U pv) (csub p pc))
  have dxy : Disjoint (U∪B) (V∪C) := by
    apply Finset.disjoint_left.mpr
    intro p px py
    rcases Finset.mem_union.mp px with pu|pb <;> rcases Finset.mem_union.mp py with pv|pc
    · exact Finset.disjoint_left.mp uv pu pv
    · exact away p (Finset.mem_union_left V pu) (csub p pc)
    · exact away p (Finset.mem_union_right U pv) (sub pb)
    · exact (Finset.mem_sdiff.mp pc).2 pb
  have pfix (p : ℕ) (mp : p∈fixed) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨a,b,c,_⟩ := cert p mp
    exact ⟨a,b,c⟩
  have pbig (p : ℕ) (mp : p∈U∪V) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨b,a⟩ := pr p mp
    exact ⟨a,by omega,by omega⟩
  refine ⟨U∪B,V∪C,dxy,?_,?_,?_,attach wp dub binary bc,attach dp dvc odd cc⟩
  · by_cases mp : 5∈B
    · exact Or.inl (Finset.mem_union_right U mp)
    · exact Or.inr (Finset.mem_union_right V (Finset.mem_sdiff.mpr ⟨by decide,mp⟩))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_left V m))
      (fun m => pfix p (sub m))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_right U m))
      (fun m => pfix p (csub p m))

end OMA.Weight257.Allocations991

#print axioms OMA.Weight257.Allocations991.allocations2000
#print axioms OMA.Weight257.Allocations991.restore
