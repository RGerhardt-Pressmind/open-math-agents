import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2

/-! # Separation of the admissible allocations in the fixed 607 residual equations -/

open scoped BigOperators

namespace OMA.Weight257.Allocations607

def blocks : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),
  (18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def anchor (w : ℕ×ℕ) : ℚ := (2 : ℚ)^w.1 / w.2

def width : ℚ := 4196191 / 4194304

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
interval allocated to w. Its common relative width is 4196191/4194304. -/
theorem of_balances {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j : ℕ).log2 ≤ a) (je : j≤e) (wm : w∈blocks)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j : ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j : ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) : Fits j w := by
  let d := (257^j : ℕ).log2
  change d ≤ a at da
  have row : ∀z∈blocks, z.1≤23 ∧ 0<z.2 ∧ z.2∣4196191 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := row w wm
  have hb := numerator_lt (by positivity) up binary
  have hc := numerator_lt (by positivity) vp odd
  have one : 2^d*2^w.1 < 257^j*w.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-d))
    calc
      _ = 2^a*2^w.1 := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel da]
      _ < 2^(a-d)*257^j*w.2 := hb
      _ = _ := by rw [mul_assoc]
  have two : 257^j*2^(23-w.1) < 2^(d+1)*(4196191/w.2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=257^(e-j))
    calc
      _ = 257^e*2^(23-w.1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel je]
      _ < 2^(d+1)*257^(e-j)*(4196191/w.2) := hc
      _ = _ := by ring
  have lo : (2 : ℚ)^d*2^w.1 < 257^j*(w.2:ℚ) := by exact_mod_cast one
  have hi : (257 : ℚ)^j*2^(23-w.1) < 2^(d+1)*((4196191/w.2 : ℕ):ℚ) := by exact_mod_cast two
  have pow23 : (2 : ℚ)^(23-w.1)*2^w.1 = 2^23 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((4196191/w.2 : ℕ):ℚ)*(w.2:ℚ)=4196191 := by exact_mod_cast Nat.div_mul_cancel wd
  have wpos : (0 : ℚ) < w.2 := by exact_mod_cast wp
  have hip : (257:ℚ)^j*(w.2:ℚ)*2^23 < (2:ℚ)^d*2^w.1*(2*4196191) := calc
    _ = ((257:ℚ)^j*2^(23-w.1))*((w.2:ℚ)*2^w.1) := by rw [←pow23]; ring
    _ < ((2:ℚ)^(d+1)*((4196191/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
      mul_lt_mul_of_pos_right hi (by positivity)
    _ = (2:ℚ)^d*2^w.1*(2*(((4196191/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
    _ = _ := by rw [divD]
  refine ⟨wm, ?_, ?_⟩
  · change (2:ℚ)^w.1/w.2 < 257^j/2^d
    exact (div_lt_div_iff₀ wpos (by positivity)).2 (by linarith only [lo])
  · change (257:ℚ)^j/2^d < (4196191/4194304)*((2:ℚ)^w.1/w.2)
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

end OMA.Weight257.Allocations607

/- # Gaps between the indices of two residual balances in the 607 branch -/

open scoped BigOperators

namespace OMA.Weight257.Allocations607

theorem phase_pos (j : ℕ) : 0 < phase j := by unfold phase; positivity

/-- Multiplication of two normalized powers of 257 requires at most one extra factor of two. -/
theorem phase_add (j k : ℕ) :
    ∃ c : ℕ, (c=1 ∨ c=2) ∧ phase (j+k)*c=phase j*phase k := by
  let d := (257^j : ℕ).log2
  let e := (257^k : ℕ).log2
  let b := (257^(j+k) : ℕ).log2
  have dlow : 2^d ≤ 257^j := (Nat.le_log2 (by positivity)).mp le_rfl
  have elow : 2^e ≤ 257^k := (Nat.le_log2 (by positivity)).mp le_rfl
  have dhigh : (257:ℕ)^j < 2^(d+1) := Nat.lt_log2_self
  have ehigh : (257:ℕ)^k < 2^(e+1) := Nat.lt_log2_self
  have low : d+e ≤ b := by
    apply (Nat.le_log2 (by positivity)).mpr
    simpa [pow_add] using Nat.mul_le_mul dlow elow
  have high : b < d+e+2 := by
    apply (Nat.log2_lt (by positivity)).mpr
    rw [show d+e+2=(d+1)+(e+1) by omega, pow_add 257, pow_add 2]
    exact Nat.mul_lt_mul_of_lt_of_le dhigh ehigh.le (by positivity)
  rcases (show b=d+e ∨ b=d+e+1 by omega) with be|be
  · refine ⟨1,Or.inl rfl,?_⟩
    change ((257:ℚ)^(j+k)/2^b)*1=(257^j/2^d)*(257^k/2^e)
    rw [be,pow_add,pow_add]
    field_simp
  · refine ⟨2,Or.inr rfl,?_⟩
    change ((257:ℚ)^(j+k)/2^b)*2=(257^j/2^d)*(257^k/2^e)
    rw [be,pow_succ,pow_add,pow_add]
    field_simp

def overlap (k c : ℕ) (w v : ℕ×ℕ) : Prop :=
  anchor w * phase k < (c:ℚ) * (width * anchor v) ∧
  (c:ℚ)*anchor v < (width*anchor w) * phase k

instance (k c : ℕ) (w v : ℕ×ℕ) : Decidable (overlap k c w v) := by
  unfold overlap
  infer_instance

theorem overlap_of_fits {j k : ℕ} {w v : ℕ×ℕ}
    (h : Fits j w) (g : Fits (j+k) v) :
    ∃c∈({1,2}:Finset ℕ), overlap k c w v := by
  obtain ⟨c,hc,eq⟩ := phase_add j k
  have cp : (0:ℚ)<c := by rcases hc with rfl|rfl <;> norm_num
  have cm : c ∈ ({1,2}:Finset ℕ) := by simpa using hc
  refine ⟨c,cm,?_,?_⟩
  · calc
      _ < phase j * phase k := mul_lt_mul_of_pos_right h.2.1 (phase_pos k)
      _ = (c:ℚ) * phase (j+k) := by rw [←eq, mul_comm]
      _ < _ := mul_lt_mul_of_pos_left g.2.2 cp
  · calc
      _ < (c:ℚ) * phase (j+k) := mul_lt_mul_of_pos_left g.2.1 cp
      _ = phase j * phase k := by simpa [mul_comm] using eq
      _ < _ := mul_lt_mul_of_pos_right h.2.2 (phase_pos k)

def short (k : ℕ) (w v : ℕ×ℕ) : Prop :=
  (k=71 ∧ w=(15,607*31) ∧ v=(8,223)) ∨
  (k=79 ∧ ((w=(10,607) ∧ v=(8,223)) ∨ (w=(15,607*31) ∧ v=(13,223*31))))

instance (k : ℕ) (w v : ℕ×ℕ) : Decidable (short k w v) := by unfold short; infer_instance

/- At positive distance at most 100, exactly three transitions survive the two interval bounds. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem short_table :
    ∀k : Fin 101, 0<k.val → ∀w∈blocks, ∀v∈blocks, ∀c∈({1,2}:Finset ℕ),
      overlap k.val c w v → short k.val w v := by decide +kernel

theorem short_gap {j k : ℕ} {w v : ℕ×ℕ} (pos : 0<k) (le : k≤100)
    (h : Fits j w) (g : Fits (j+k) v) : short k w v := by
  obtain ⟨c,cm,ol⟩ := overlap_of_fits h g
  exact short_table ⟨k,by omega⟩ pos w h.1 v g.1 c cm ol

theorem index_gap {j k : ℕ} {w v : ℕ×ℕ} (pos : 0<k)
    (h : Fits j w) (g : Fits (j+k) v) : 71 ≤ k := by
  by_contra! sm
  rcases short_gap pos (by omega) h g with x | x <;> omega

end OMA.Weight257.Allocations607

/- # Dyadic normalization of the index increases -/

namespace OMA.Weight257.Allocations607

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

end OMA.Weight257.Allocations607

/- # A fixed block allocation cannot recur within the next 888 index values -/

namespace OMA.Weight257.Allocations607

private theorem anchor_pos {w : ℕ×ℕ} (wm : w∈blocks) : 0 < anchor w := by
  have den : ∀x∈blocks, 0<x.2 := by decide +kernel
  have h : (0:ℚ)<w.2 := by exact_mod_cast den w wm
  unfold anchor
  positivity

private theorem central_interval {t b lo hi : ℕ} (hl : lo≤t) (hu : t≤hi)
    (left : (2:ℚ)^b * width ≤ growth lo)
    (right : growth hi * width ≤ (2:ℚ)^(b+1)) :
    width ≤ phase t ∧ phase t*width≤2 := by
  have wc : (1:ℚ)<width := by norm_num [width]
  have bp : (0:ℚ)<2^b := by positivity
  have gp : 0<growth t := by unfold growth; positivity
  have l := left.trans (growth_mono hl)
  have r := (mul_le_mul_of_nonneg_right (growth_mono hu) (by linarith : 0≤width)).trans right
  have lower : (2:ℚ)^b ≤ growth t := by nlinarith only [wc,bp,l]
  have upper : growth t < (2:ℚ)^(b+1) := by nlinarith only [gp,wc,r]
  have scale := phase_scale t
  rw [level_of_range lower upper] at scale
  rw [←scale] at l r
  rw [pow_succ] at r
  constructor
  · exact (mul_le_mul_iff_left₀ bp).mp (by simpa only [mul_comm] using l)
  · apply (mul_le_mul_iff_right₀ bp).mp
    calc
      2^b * (phase t * width) = phase t * 2^b * width := by ring
      _ ≤ 2^b * 2 := by simpa only [mul_comm] using r

private theorem centered {k : ℕ} (low : 0<k) (up : k≤888) :
    width≤phase k ∧ phase k*width≤2 := by
  by_cases t0 : k≤177
  · apply central_interval (b:=0) (lo:=1) (hi:=177) <;> first | omega | decide +kernel
  by_cases t1 : k≤355
  · apply central_interval (b:=1) (lo:=178) (hi:=355) <;> first | omega | decide +kernel
  by_cases t2 : k≤533
  · apply central_interval (b:=2) (lo:=356) (hi:=533) <;> first | omega | decide +kernel
  by_cases t3 : k≤711
  · apply central_interval (b:=3) (lo:=534) (hi:=711) <;> first | omega | decide +kernel
  apply central_interval (b:=4) (lo:=712) (hi:=888) <;> first | omega | decide +kernel

theorem same_allocation_gap {j k : ℕ} {w : ℕ×ℕ} (pos : 0<k)
    (h : Fits j w) (g : Fits (j+k) w) : 889 ≤ k := by
  by_contra! sm
  obtain ⟨c,cm,first,second⟩ := overlap_of_fits h g
  obtain ⟨lo,hi⟩ := centered pos (by omega : k≤888)
  have wp := anchor_pos h.1
  rcases Finset.mem_insert.mp cm with eq|eq
  · subst c
    push_cast at first
    have step := mul_le_mul_of_nonneg_right lo wp.le
    nlinarith only [first,step]
  · obtain rfl := Finset.mem_singleton.mp eq
    push_cast at second
    have step := mul_le_mul_of_nonneg_right hi wp.le
    nlinarith only [second,step]

end OMA.Weight257.Allocations607

/- # Exact dyadic windows for the small 607 indices -/

namespace OMA.Weight257.Allocations607

def first_pairs : Finset (ℕ×(ℕ×ℕ)) := {
  (391,8,223), (577,13,223*31), (703,18,607*223), (889,0,1)}

def six_pairs : Finset (ℕ×(ℕ×ℕ)) := insert (186,5,31) (insert (312,10,607) first_pairs)

private def windows : List (ℕ×(ℕ×ℕ)×ℕ) := [
  (0,(0,1),1), (0,(10,607),135), (0,(8,223),36), (0,(5,31),9),
  (0,(18,135361),170), (0,(15,18817),143), (0,(13,6913),44), (0,(23,4196191),178),
  (1,(0,1),178), (1,(10,607),312), (1,(8,223),214), (1,(5,31),186),
  (1,(18,135361),348), (1,(15,18817),321), (1,(13,6913),222), (1,(23,4196191),356),
  (2,(0,1),356), (2,(10,607),490), (2,(8,223),391), (2,(5,31),364),
  (2,(18,135361),526), (2,(15,18817),498), (2,(13,6913),400), (2,(23,4196191),534),
  (3,(0,1),534), (3,(10,607),668), (3,(8,223),569), (3,(5,31),542),
  (3,(18,135361),703), (3,(15,18817),676), (3,(13,6913),577), (3,(23,4196191),712),
  (4,(0,1),712), (4,(10,607),846), (4,(8,223),747), (4,(5,31),720),
  (4,(18,135361),881), (4,(15,18817),854), (4,(13,6913),755), (4,(23,4196191),889),
  (5,(0,1),889), (5,(10,607),1024), (5,(8,223),925), (5,(5,31),898),
  (5,(18,135361),1059), (5,(15,18817),1032), (5,(13,6913),933), (5,(23,4196191),1067)]

private def lowerTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  257^t*w.2≤2^(b+w.1)*256^t

private def upperTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  2^(b+w.1)*4196191*256^t≤257^t*w.2*4194304

private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (lowerTest b w t) := by unfold lowerTest; infer_instance
private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (upperTest b w t) := by unfold upperTest; infer_instance

private theorem cover : ∀ b∈Finset.range 6, ∀w∈blocks,
    ∃ row∈windows, row.1=b ∧ row.2.1=w := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 640000 in
private theorem checked : ∀r∈windows,
    lowerTest r.1 r.2.1 (r.2.2-1) ∧ upperTest r.1 r.2.1 (r.2.2+1) ∧
    (r.2.2<186 ∨ 1000<r.2.2 ∨ (r.2.2,r.2.1)∈six_pairs ∨ upperTest r.1 r.2.1 r.2.2) := by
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
  have h : (2:ℚ)^b*2^w.1*4196191*256^t ≤ 257^t*w.2*4194304 := by exact_mod_cast test
  unfold growth anchor width
  rw [div_pow]
  field_simp
  linarith only [h]

theorem six_allocations {j : ℕ} {w : ℕ×ℕ} (lower : 186≤j) (upper : j≤1000)
    (hw : Fits j w) : (j,w)∈six_pairs := by
  let b := level j
  have bl : b∈Finset.range 6 := Finset.mem_range.mpr (by have := level_small upper; omega)
  obtain ⟨⟨z,v,c⟩,mem,rfl,rfl⟩ := cover b bl w hw.1
  obtain ⟨cl,cu,last⟩ := checked _ mem
  change lowerTest _ _ (c-1) at cl
  change upperTest _ _ (c+1) at cu
  change c<186 ∨ 1000<c ∨ (c,_)∈six_pairs ∨ upperTest _ _ c at last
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

theorem first_allocations {j : ℕ} {w : ℕ×ℕ} (lower : 391≤j) (upper : j≤1000)
    (hw : Fits j w) : (j,w)∈first_pairs := by
  have six := six_allocations (by omega : 186≤j) upper hw
  simp only [six_pairs,Finset.mem_insert,Prod.mk.injEq] at six
  rcases six with h|h|h
  · omega
  · omega
  · exact h

end OMA.Weight257.Allocations607

/- # Recover both original 257 source equations from a 607 residual record -/

open scoped BigOperators
namespace OMA.Weight257.Allocations607

def fixed : Finset ℕ := {3,5,7,19,31,223,607}

def picked (w : ℕ×ℕ) : Finset ℕ :=
  (if 607∣w.2 then {3,5,19,607} else ∅) ∪
  (if 223∣w.2 then {7,223} else ∅) ∪
  (if 31∣w.2 then {31} else ∅)

private theorem partition_data :
    ∀w∈blocks, picked w⊆fixed ∧ 0<w.2 ∧ 0<4196191/w.2 ∧
    (∏p∈picked w,(p+1))*w.2=2^w.1*(∏p∈picked w,p) ∧
    (∏p∈fixed\picked w,(p+1))*(4196191/w.2)=2^(23-w.1)*(∏p∈fixed\picked w,p) := by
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
    (wm : w∈blocks) (uv : Disjoint U V) (off : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) :
    ∃ X Y : Finset ℕ, Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*(∏p∈X,p) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(∏p∈Y,p) := by
  obtain ⟨sub,wp,dp,bc,cc⟩ := partition_data w wm
  let B := picked w
  let C := fixed\B
  have cert : ∀p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 ∧ p≤607 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have away (p : ℕ) (mp : p∈U∪V) (mf : p∈fixed) : False := by
    have m := (pr p mp).1
    have n := (cert p mf).2.2.2
    have eq : p=607 := by omega
    exact off (eq ▸ mp)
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

end OMA.Weight257.Allocations607

#print axioms OMA.Weight257.Allocations607.index_gap
#print axioms OMA.Weight257.Allocations607.same_allocation_gap
#print axioms OMA.Weight257.Allocations607.six_allocations
#print axioms OMA.Weight257.Allocations607.restore
