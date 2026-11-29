import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
/-! # The 991 companion in Erdős 1052

In the 991 branch, the odd-source support reconstructs the fixed record and both exponents.
Its shifted primes have exact valuation budgets. The 7927 edge consumes the 991 charge.
A unique incoming edge to 7927 is classified up to 129860113.
The two source equations are used together only for the assertion about both colours.
The finite modular sieves cover 2-adic valuations 10 and 19 and exclude 20, 21 and 24.

The reconstruction and Lucas routines adapt the earlier 607 source certificates.
The sparse coefficient argument uses the prime-forest descent from the accepted reduction.
All arithmetic tables below are checked by the Lean kernel. -/

set_option Elab.async false

/- In the 991 branch, the odd companion support determines the two exponents, the allocation of its three distinguished primes, and every ordinary successor budget. -/

/- The odd companion support determines both exponents and the complete 991 allocation. -/
namespace OMA.Weight257Companion991
open Finset

def records : Finset (ℕ×ℕ) :=
  {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}

def weight (V : Finset ℕ) (p : ℕ) : ℕ := ∑r∈V,(r+1).factorization p

def removedCost (V : Finset ℕ) : ℕ := 5*weight V 19+10*weight V 991+11*weight V 1783

def recordOf (V : Finset ℕ) : ℕ×ℕ :=
  (26-removedCost V,33572107/(19^weight V 19*991^weight V 991*1783^weight V 1783))

def indexOf (V : Finset ℕ) : ℕ := Nat.log 257 (2^(weight V 2+removedCost V+1))

abbrev Companion (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
    (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1)) =
      2^((257^j).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)

private theorem numeric {w : ℕ×ℕ} (wr : w∈records) :
    let G := 33572107/w.2
    0<G ∧ G.factorization 2=0 ∧ G.factorization 257=0 ∧
    26-w.1=5*G.factorization 19+10*G.factorization 991+11*G.factorization 1783 ∧
    w.1=26-(5*G.factorization 19+10*G.factorization 991+11*G.factorization 1783) ∧
    w.2=33572107/(19^G.factorization 19*991^G.factorization 991*1783^G.factorization 1783) := by
  revert w
  decide +kernel

private theorem source_dyadic (e : ℕ) : (257^e+1).factorization 2=1 := by
  have mod4 : 257^e %4=1 := by simpa [Nat.ModEq] using (show 257 ≡ 1 [MOD 4] by decide).pow e
  let z := 257^e/4
  have split : 257^e+1=2*(2*z+1) := by dsimp [z]; omega
  rw [split,Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (show ¬2∣2*z+1 by omega)]

private theorem source_odd {e q : ℕ} (ev : Even e) (hq : q∈({19,991,1783}:Finset ℕ)) :
    (257^e+1).factorization q=0 := by
  have table : ∀t:Fin q,(t.val*t.val+1)%q≠0 := by
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> decide +kernel
  apply Nat.factorization_eq_zero_of_not_dvd
  intro bad
  obtain ⟨m,hm⟩ := ev
  rw [hm,pow_add,Nat.dvd_iff_mod_eq_zero] at bad
  have p : 0<q := by simp only [mem_insert,mem_singleton] at hq; omega
  exact table ⟨(257^m)%q,Nat.mod_lt _ p⟩
    (Eq.trans (((Nat.mod_modEq (257^m) q).mul (Nat.mod_modEq _ _)).add_right 1) bad)

private theorem valuation {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (offQ : q∉V) :
    (257^e+1).factorization q + (2^(26-w.1)).factorization q + weight V q =
    (2^((257^j).log2+1)).factorization q + (257^(e-j)).factorization q + (33572107/w.2).factorization q := by
  have nz (r : ℕ) (h : r∈V) := (pr r h).1.ne_zero
  have pl (r : ℕ) (_ : r∈V) : r+1≠0 := by omega
  have off (r : ℕ) (h : r∈V) : r.factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    have same := (Nat.prime_dvd_prime_iff_eq qp (pr r h).1).mp dvd
    exact offQ (same.symm ▸ h)
  have gn : 33572107/w.2≠0 := (numeric wr).1.ne'
  have v := congrArg (fun n:ℕ => n.factorization q) eq
  change (((257^e+1)*2^(26-w.1))*(∏r∈V,(r+1))).factorization q =
     (((2^((257^j).log2+1)*257^(e-j))*(33572107/w.2))*(∏r∈V,r)).factorization q at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr pl),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply pl,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gn) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) gn,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,sum_eq_zero off,add_zero] at v
  exact v

private theorem pow_off {p b : ℕ} (pp : p.Prime) (off : ¬p∣b) (n : ℕ) : (b^n).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h => off (pp.dvd_of_dvd_pow h))

private theorem index_recover (j : ℕ) : Nat.log 257 (2^((257^j).log2+1))=j := by
  rw [Nat.log2_eq_log_two]
  have hp : 0<257^j := by positivity
  have lo := Nat.pow_log_le_self 2 hp.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (257^j)
  apply Nat.log_eq_of_pow_le_of_lt_pow hi.le
  rw [pow_succ 2,pow_succ 257]
  omega

private theorem fixed_charge {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈records) (eq : Companion j e V w)
    (qs : q∈({19,991,1783}:Finset ℕ)) : weight V q=(33572107/w.2).factorization q := by
  have data : q.Prime ∧ ¬q∣2 ∧ ¬q∣257 := by
    simp only [mem_insert,mem_singleton] at qs
    rcases qs with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨qp,off2,off257⟩ := data
  have missing : q∉V := by
    intro m
    obtain ⟨_,floor,h991,h1783⟩ := pr q m
    simp only [mem_insert,mem_singleton] at qs
    omega
  have v := valuation pr wr eq qp missing
  rw [source_odd ev qs,pow_off qp off2,pow_off qp off2,pow_off qp off257] at v
  omega

/-- Each of the three end primes occurs exactly once among the shifted elements of V
precisely when its factor is absent from the binary record. -/
theorem endpoint_weight {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈records) (eq : Companion j e V w)
    (qs : q∈({19,991,1783}:Finset ℕ)) : weight V q = (if q∣w.2 then 0 else 1) := by
  have tab : ∀w∈records,∀q∈({19,991,1783}:Finset ℕ),
      (33572107/w.2).factorization q = (if q∣w.2 then 0 else 1) := by decide +kernel
  exact (fixed_charge ev pr wr eq qs).trans (tab w wr q qs)

/-- Reconstruction from V uses only the odd source equation. The first coordinate of w is
the complement of the three charges 5, 10, 11; the two exponents are explicit functions of V. -/
theorem reconstruct {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e) (ep : 0<e) (je : j≤e)
    (pr : ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783) (wr : w∈records) (eq : Companion j e V w) :
    w=recordOf V ∧ (257^j).log2=weight V 2+removedCost V ∧ j=indexOf V ∧ e=indexOf V+weight V 257 := by
  have h (q : ℕ) := @fixed_charge j e q V w ev pr wr eq
  have n := numeric wr
  obtain ⟨_,g2,g257,gcost,wu,wv⟩ := n
  have c : removedCost V=26-w.1 := by
    rw [removedCost,h 19 (by decide),h 991 (by decide),h 1783 (by decide),←gcost]
  have wval : w=recordOf V := by
    apply Prod.ext
    · simpa only [recordOf,removedCost,h 19 (by decide),h 991 (by decide),h 1783 (by decide)] using wu
    · simpa only [recordOf,h 19 (by decide),h 991 (by decide),h 1783 (by decide)] using wv
  have v2 := valuation pr wr eq Nat.prime_two (fun h => by have := (pr _ h).2.1; omega)
  rw [source_dyadic,Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow_self Nat.prime_two,
    pow_off Nat.prime_two (by decide),g2] at v2
  have d : (257^j).log2=weight V 2+removedCost V := by omega
  have ji : j=indexOf V := by unfold indexOf; rw [←d,index_recover]
  have v257 := valuation pr wr eq (by norm_num : Nat.Prime 257) (fun h => by have := (pr _ h).2.1; omega)
  have seed : (257^e+1).factorization 257=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun bad => (by decide : ¬257∣1) ((Nat.dvd_add_right (dvd_pow_self 257 ep.ne')).mp bad))
  rw [seed,pow_off (by norm_num : Nat.Prime 257) (by decide),pow_off (by norm_num : Nat.Prime 257) (by decide),
      Nat.factorization_pow_self (by norm_num : Nat.Prime 257),g257] at v257
  exact ⟨wval,d,ji,by omega⟩

end OMA.Weight257Companion991

namespace OMA.Weight257Companion991

namespace Pratt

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

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

namespace SeedPrime
private theorem p2 : Nat.Prime 2 := by decide +kernel

private theorem p3 : Nat.Prime 3 := by decide +kernel

private theorem p23 : Nat.Prime 23 := by decide +kernel

theorem p1130497 : Nat.Prime 1130497 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23]
  refine Pratt.certify (p:=1130497) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1130497) (g:=5) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=23 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=1130496) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=153649) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p23,?_⟩
      rw [Pratt.binary_pow (p:=1130497) (g:=5) (r:=28724) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p13 : Nat.Prime 13 := by decide +kernel

theorem p79873 : Nat.Prime 79873 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
  refine Pratt.certify (p:=79873) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=79873) (g:=7) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=79872) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=66111) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=79873) (g:=7) (r:=6104) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p39937 : Nat.Prime 39937 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
  refine Pratt.certify (p:=39937) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=39937) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=39936) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=4517) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p13,?_⟩
      rw [Pratt.binary_pow (p:=39937) (g:=5) (r:=28906) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p19 : Nat.Prime 19 := by decide +kernel

theorem p2101249 : Nat.Prime 2101249 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
  refine Pratt.certify (p:=2101249) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2101249) (g:=7) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=19 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=2101248) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=631757) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p19,?_⟩
      rw [Pratt.binary_pow (p:=2101249) (g:=7) (r:=1591741) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p5 : Nat.Prime 5 := by decide +kernel

private theorem p29 : Nat.Prime 29 := by decide +kernel

private theorem p1907 : Nat.Prime 1907 := by decide +kernel

theorem p3397816321 : Nat.Prime 3397816321 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 29, 1907]
  refine Pratt.certify (p:=3397816321) (g:=31) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3397816321) (g:=31) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=1907 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=3397816320) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=1871809148) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=2773160004) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p29,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=610745130) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p1907,?_⟩
      rw [Pratt.binary_pow (p:=3397816321) (g:=31) (r:=2375115783) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p7 : Nat.Prime 7 := by decide +kernel

private theorem p17 : Nat.Prime 17 := by decide +kernel

theorem p5117953 : Nat.Prime 5117953 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 17]
  refine Pratt.certify (p:=5117953) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5117953) (g:=5) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=5117952) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=2966896) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=2074142) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p17,?_⟩
      rw [Pratt.binary_pow (p:=5117953) (g:=5) (r:=4109717) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p2717908993 : Nat.Prime 2717908993 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3]
  refine Pratt.certify (p:=2717908993) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2717908993) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=2717908993) (g:=5) (r:=2717908992) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=2717908993) (g:=5) (r:=863931983) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p269 : Nat.Prime 269 := by decide +kernel

private theorem p277 : Nat.Prime 277 := by decide +kernel

theorem p149027 : Nat.Prime 149027 := by
  let fs : List ℕ := [2, 269, 277]
  refine Pratt.certify (p:=149027) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=149027) (g:=2) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=269 ∨ q=277 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=149027) (g:=2) (r:=149026) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p269,?_⟩
      rw [Pratt.binary_pow (p:=149027) (g:=2) (r:=39830) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p277,?_⟩
      rw [Pratt.binary_pow (p:=149027) (g:=2) (r:=130140) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p7451351 : Nat.Prime 7451351 := by
  let fs : List ℕ := [2, 5, 5, 149027]
  refine Pratt.certify (p:=7451351) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=7451351) (g:=13) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=5 ∨ q=149027 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=7451351) (g:=13) (r:=7451350) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p5,?_⟩
      rw [Pratt.binary_pow (p:=7451351) (g:=13) (r:=5779363) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p149027,?_⟩
      rw [Pratt.binary_pow (p:=7451351) (g:=13) (r:=1825317) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p14902703 : Nat.Prime 14902703 := by
  let fs : List ℕ := [2, 7451351]
  refine Pratt.certify (p:=14902703) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=14902703) (g:=5) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=7451351 := by decide +kernel
    rcases cases q hq with rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=14902703) (g:=5) (r:=14902702) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p7451351,?_⟩
      rw [Pratt.binary_pow (p:=14902703) (g:=5) (r:=25) 2 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p89416219 : Nat.Prime 89416219 := by
  let fs : List ℕ := [2, 3, 14902703]
  refine Pratt.certify (p:=89416219) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=89416219) (g:=2) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=14902703 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=89416219) (g:=2) (r:=89416218) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=89416219) (g:=2) (r:=89270645) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p14902703,?_⟩
      rw [Pratt.binary_pow (p:=89416219) (g:=2) (r:=64) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem p43 : Nat.Prime 43 := by decide +kernel

theorem p22447 : Nat.Prime 22447 := by
  let fs : List ℕ := [2, 3, 3, 29, 43]
  refine Pratt.certify (p:=22447) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=22447) (g:=3) (r:=1) 15 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=29 ∨ q=43 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=22447) (g:=3) (r:=22446) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=22447) (g:=3) (r:=22187) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p29,?_⟩
      rw [Pratt.binary_pow (p:=22447) (g:=3) (r:=11803) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p43,?_⟩
      rw [Pratt.binary_pow (p:=22447) (g:=3) (r:=3227) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

theorem p134683 : Nat.Prime 134683 := by
  let fs : List ℕ := [2, 3, 22447]
  refine Pratt.certify (p:=134683) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=134683) (g:=5) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=22447 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨p2,?_⟩
      rw [Pratt.binary_pow (p:=134683) (g:=5) (r:=134682) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p3,?_⟩
      rw [Pratt.binary_pow (p:=134683) (g:=5) (r:=62346) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨p22447,?_⟩
      rw [Pratt.binary_pow (p:=134683) (g:=5) (r:=15625) 3 (by decide +kernel) (by decide +kernel)]
      decide +kernel

end SeedPrime
end OMA.Weight257Companion991

/- An exponent sieve for the 991 companion. Only the odd component is used. -/
namespace OMA.Weight257Companion991
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

abbrev Admissible (V : Finset ℕ) := ∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1

private theorem lift_prime {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*33572107)
    (dv : p∣(257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))) : p∈V := by
  have gr : 33572107/w.2∣33572107 := by
    have h : ∀w∈records,33572107/w.2∣33572107 := by decide +kernel
    exact h w wr
  rw [eq] at dv
  rcases (pp.dvd_mul).mp dv with dv|dp
  · rcases (pp.dvd_mul).mp dv with dv|dg
    · rcases (pp.dvd_mul).mp dv with db|dz
      · exact (off ((pp.dvd_of_dvd_pow db).trans (by decide : 2∣2*257*33572107))).elim
      · exact (off ((pp.dvd_of_dvd_pow dz).trans (by decide : 257∣2*257*33572107))).elim
    · exact (off ((dg.trans gr).trans (by decide : 33572107∣2*257*33572107))).elim
  · obtain ⟨r,mem,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    exact (Nat.prime_dvd_prime_iff_eq pp (ok r mem).2.1).mp dr ▸ mem

theorem lift_seed {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*33572107) (dv : p∣257^e+1) : p∈V :=
  lift_prime ok wr eq pp off ((dv.mul_right _).mul_right _)

theorem lift_child {j e p c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cp : c.Prime) (off : ¬c∣2*257*33572107) (pm : p∈V) (dv : c∣p+1) : c∈V :=
  lift_prime ok wr eq cp off ((dv.trans (dvd_prod_of_mem (fun x=>x+1) pm)).mul_left _)

private theorem no_bad_divisor {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cop : q.Coprime (2*257*33572107)) (rem : q%3=2) : ¬q∣257^e+1 := by
  intro dv
  obtain ⟨p,pp,pq,h3⟩ := exists_prime_mod3 q rem
  have off := pp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pq)
  have m := lift_seed ok wr eq pp off (pq.trans dv)
  exact (ok p m).2.2.1 (by omega)

private def squares (b q : ℕ) : ℕ → ℕ
  | 0 => b%q
  | k+1 => let x := squares b q k; (x*x)%q

private theorem squares_eq (b q k : ℕ) : b^(2^k)%q=squares b q k := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

private theorem witness {t m q : ℕ} (h : (squares (257^m) q t + 1)%q=0) :
    q∣257^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

private theorem lift_index {b e q : ℕ} (dv : b∣e) (hit : q∣257^b+1)
    (reject : ¬q∣257^e+1) : 2*b∣e := by
  obtain ⟨k,hk⟩ := dv
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨s,hs⟩ := ev
    exact ⟨s,by rw [hk,hs]; ring⟩
  · apply (reject _).elim
    rw [hk,pow_mul]
    exact hit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^b) 1)

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

/-- The first surviving dyadic class has seven forbidden divisors in its odd part.
Above the previously known gap at valuations 11--18, valuations 20, 21 and 24 are excluded. -/
theorem excluded_exponents {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    (e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
    (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e) := by
  have tiny {p : ℕ} (sm : p<607) : p∉V := fun h => (not_le_of_gt sm) (ok p h).1
  have five {p : ℕ} (dv : 5∣p+1) : p∉V := fun h => (ok p h).2.2.2.1 dv
  have three {p : ℕ} (dv : 3∣p+1) : p∉V := fun h => (ok p h).2.2.1 dv
  have no3 : ¬1130497∣257^e+1 := fun h => tiny (p:=37) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p1130497 (by decide) h) (by decide))
  have no13 : ¬79873∣257^e+1 := fun h => tiny (p:=263) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_child ok wr eq (p:=39937) (c:=1051)
      (by decide +kernel) (by decide) (lift_child ok wr eq (p:=79873) (c:=39937) SeedPrime.p39937 (by decide)
      (lift_seed ok wr eq SeedPrime.p79873 (by decide) h) (by decide)) (by decide)) (by decide))
  have no19 : ¬2101249∣257^e+1 := fun h => five (p:=2101249) (by decide)
    (lift_seed ok wr eq SeedPrime.p2101249 (by decide) h)
  have no29 : ¬3397816321∣257^e+1 := fun h => five (p:=89416219) (by decide)
    (lift_child ok wr eq SeedPrime.p89416219 (by decide) (lift_seed ok wr eq SeedPrime.p3397816321 (by decide) h) (by decide))
  have no49 : ¬5117953∣257^e+1 := fun h => tiny (p:=11) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_child ok wr eq SeedPrime.p134683 (by decide)
      (lift_seed ok wr eq SeedPrime.p5117953 (by decide) h) (by decide)) (by decide))
  have nod24 : ¬2717908993∣257^e+1 := fun h => three (p:=281) (by decide)
    (lift_child ok wr eq (by decide +kernel) (by decide) (lift_seed ok wr eq SeedPrime.p2717908993 (by decide) h) (by decide))
  constructor
  · intro h10 m hm dm
    have kill (n q : ℕ) (cop : (2^10).Coprime n) (hit : q∣257^(2^10*n)+1) (ban : ¬q∣257^e+1) (de : n∣e) : False := by
      have d := lift_index (cop.mul_dvd_of_dvd_of_dvd (by omega) de) hit ban
      have core : 2048∣2*(2^10*n) := ⟨n,by ring⟩
      have := core.trans d
      omega
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact kill 3 _ (by decide) (witness (by decide +kernel)) no3 dm
    · exact kill 13 _ (by decide) (witness (by decide +kernel)) no13 dm
    · exact kill 17 526661633 (by decide) (witness (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide)) dm
    · exact kill 19 _ (by decide) (witness (by decide +kernel)) no19 dm
    · exact kill 23 188417 (by decide) (witness (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide)) dm
    · exact kill 29 _ (by decide) (witness (by decide +kernel)) no29 dm
    · exact kill 49 _ (by decide) (witness (by decide +kernel)) no49 dm
  constructor
  · intro d20
    have d21 : 2^21∣e := lift_index (b:=2^20*1) d20
      (witness (q:=715128833) (t:=20) (m:=1) (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide))
    exact lift_index (b:=2^21*1) d21
      (witness (q:=10410262529) (t:=21) (m:=1) (by decide +kernel)) (no_bad_divisor ok wr eq (by decide) (by decide))
  · intro d24
    exact lift_index (b:=2^24*1) d24 (witness (q:=2717908993) (t:=24) (m:=1) (by decide +kernel)) nod24

private theorem checked_row_exclusion {j e t : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (rows : List (ℕ×ℕ)) (ms : Finset ℕ)
    (cover : ∀m∈ms,∃r∈rows,r.1=m)
    (checked : ∀r∈rows, (2^t).Coprime r.1 ∧ r.2.Coprime (2*257*33572107) ∧ r.2%3=2 ∧
       (squares (257^r.1) r.2 t+1)%r.2=0)
    (multiple : 2^t∣e) (nex : ¬2*2^t∣e) : ∀m∈ms, ¬m∣e := by
  intro m hm dm
  obtain ⟨r,hr,rm⟩ := cover _ hm
  obtain ⟨cop,good,mod3,hit⟩ := checked _ hr
  rw [←rm] at dm
  have next := lift_index (cop.mul_dvd_of_dvd_of_dvd multiple dm) (witness hit) (no_bad_divisor ok wr eq good mod3)
  exact nex ((show 2*2^t∣2*(2^t*r.1) from ⟨r.1,by ring⟩).trans next)

/-- Explicit witnesses for the odd parts of the first two surviving 2-adic phases. -/
theorem further_exponents {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    (e%2048=1024 → ∀m∈({59,71,77,97,109,113,121,127}:Finset ℕ), ¬m∣e) ∧
    (e%1048576=524288 → ∀m∈({13,19,25,35,41,47,49,59,67,73,83,109,113,131}:Finset ℕ), ¬m∣e) := by
  constructor
  · intro phase
    exact checked_row_exclusion (t:=10) ok wr eq [(59,120833),(71,2243645441),(77,141137921),(97,340695041),(109,1785857),(113,925697),(121,495617),(127,520193)] _
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · intro phase
    exact checked_row_exclusion (t:=19) ok wr eq [(13,13631489),(19,166595657729),(25,104857601),(35,3596615681),(41,1451310972929),(47,1133510657),(49,4367319041),(59,447229198337),(67,70254593),(73,2710036283393),(83,4351590401),(109,61490593793),(113,30096228353),(131,2747269121)] _
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)

end OMA.Weight257Companion991

/- The odd companion has a separate exact budget for every ordinary prime. -/
namespace OMA.Weight257Companion991
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

abbrev Support (V : Finset ℕ) := ∀r∈V,r.Prime ∧ 607≤r ∧ r≠991 ∧ r≠1783

private theorem off_powers {p b : ℕ} (pp : p.Prime) (off : ¬p∣b) (n : ℕ) : (b^n).factorization p=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h => off (pp.dvd_of_dvd_pow h))

theorem ordinary_budget {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime) (wr : w∈records) (eq : Companion j e V w)
    (qp : q.Prime) (q2 : ¬q∣2) (qz : ¬q∣257) :
    (257^e+1).factorization q+weight V q =
      (33572107/w.2).factorization q + (if q∈V then 1 else 0) := by
  have gn : 33572107/w.2≠0 := by
    have tab : ∀w∈records,33572107/w.2≠0 := by decide +kernel
    exact tab _ wr
  have nz (r : ℕ) (h : r∈V) := (pr r h).ne_zero
  have nz' (r : ℕ) (_ : r∈V) : r+1≠0 := by omega
  have sum : (∑r∈V,r.factorization q)=if q∈V then 1 else 0 := by
    calc _ = ∑r∈V,if r=q then 1 else 0 := by
           apply sum_congr rfl
           intro r hr
           by_cases rq : r=q
           · simp [rq,qp.factorization_self]
           · simp only [if_neg rq]
             exact Nat.factorization_eq_zero_of_not_dvd fun h => rq ((Nat.prime_dvd_prime_iff_eq qp (pr r hr)).mp h).symm
         _ = _ := by simp
  have v := congrArg (fun n:ℕ => n.factorization q) eq
  change (((257^e+1)*2^(26-w.1))*(∏r∈V,(r+1))).factorization q =
     (((2^((257^j).log2+1)*257^(e-j))*(33572107/w.2))*(∏r∈V,r)).factorization q at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz'),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply nz',
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) gn) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) gn,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_prod_apply nz,sum] at v
  rw [off_powers qp q2,off_powers qp q2,off_powers qp qz] at v
  simpa only [weight,Nat.add_zero,Nat.zero_add] using v

theorem nonsquare_seed {e q : ℕ} (ev : Even e) (qp : q.Prime) (res : q%4=3) :
    ¬q∣257^e+1 := by
  let : Fact q.Prime := ⟨qp⟩
  obtain ⟨k,hk⟩ := ev
  intro h
  have z := (ZMod.natCast_eq_zero_iff (257^e+1) q).mpr h
  rw [hk,pow_add] at z
  push_cast at z
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one (y:=(257:ZMod q)^k)
    (by rw [pow_two]; exact eq_neg_of_add_eq_zero_left z)) res

private theorem unique_at_one {V : Finset ℕ} {q : ℕ} (qp : q.Prime) (cost : weight V q=1) :
    ∃!p, p∈V ∧ q∣p+1 := by
  have some : ∃p∈V,0<(p+1).factorization q := by
    by_contra! none
    have z : weight V q=0 := sum_eq_zero (fun p hp => by have := none p hp; omega)
    omega
  obtain ⟨p,hp,large⟩ := some
  have part := sum_erase_add V (fun p:ℕ => (p+1).factorization q) hp
  change _ = weight V q at part
  have empty : (∑r∈V.erase p,(r+1).factorization q)=0 := by omega
  refine ⟨p,⟨hp,Nat.dvd_of_factorization_pos large.ne'⟩,?_⟩
  rintro r ⟨hr,dv⟩
  by_contra neq
  have n := Finset.sum_eq_zero_iff.mp empty r (mem_erase.mpr ⟨neq,hr⟩)
  have := qp.factorization_pos_of_dvd (by omega : r+1≠0) dv
  omega

theorem ordinary_parent {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈V,r.Prime) (wr : w∈records) (eq : Companion j e V w) (ev : Even e)
    (mem : q∈V) (off : ¬q∣2*257*33572107) (res : q%4=3) :
    ∃!p, p∈V ∧ q∣p+1 := by
  have qp := pr q mem
  have h := ordinary_budget pr wr eq qp
    (fun d => off (d.trans (by decide : 2∣2*257*33572107)))
    (fun d => off (d.trans (by decide : 257∣2*257*33572107)))
  have gdvd : ∀w∈records,33572107/w.2∣33572107 := by decide +kernel
  have g : ¬q∣33572107/w.2 := fun d => off ((d.trans (gdvd _ wr)).trans (by decide))
  rw [if_pos mem,Nat.factorization_eq_zero_of_not_dvd g,
    Nat.factorization_eq_zero_of_not_dvd (nonsquare_seed ev qp res)] at h
  exact unique_at_one qp (by omega)

theorem spent_991 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : Support V) (wr : w∈records) (eq : Companion j e V w) (mem : 7927∈V) :
    ¬991∣w.2 ∧ ∀r∈V, 991∣r+1 ↔ r=7927 := by
  have h := endpoint_weight ev pr wr eq (q:=991) (by decide)
  have p := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 991)
    (fun r _ => Nat.zero_le _) mem
  change (7927+1 : ℕ).factorization 991≤weight V 991 at p
  rw [show (7927+1 : ℕ).factorization 991=1 by decide +kernel] at p
  have no : ¬991∣w.2 := by intro yes; rw [if_pos yes] at h; omega
  rw [if_neg no] at h
  obtain ⟨s,_,only⟩ := unique_at_one (by decide : Nat.Prime 991) h
  refine ⟨no,?_⟩
  intro r mr
  constructor
  · intro dv
    exact (only r ⟨mr,dv⟩).trans (only _ ⟨mem,by decide⟩).symm
  · rintro rfl
    decide

end OMA.Weight257Companion991

/- When 7927 is present in either residual component, exactly that component contains the uniquely available 991 edge. -/
namespace OMA.Weight257Companion991
open Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

abbrev Binary (j a : ℕ) (U : Finset ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p)

private theorem binary_budget {j a : ℕ} {U : Finset ℕ} {w : ℕ×ℕ}
    (pr : ∀r∈U,r.Prime) (off : 991∉U) (wr : w∈records) (eq : Binary j a U w) :
    weight U 991 ≤ (if 991∣w.2 then 1 else 0) := by
  have qp : Nat.Prime 991 := by decide +kernel
  have tab : ∀w∈records,0<w.2 ∧ w.2.factorization 991=if 991∣w.2 then 1 else 0 := by decide +kernel
  have npos (p : ℕ) (m : p∈U) := (pr p m).ne_zero
  have spos (p : ℕ) (_ : p∈U) : p+1≠0 := by omega
  have v := congrArg (fun n:ℕ => n.factorization 991) eq
  have s0 : (∑r∈U,r.factorization 991)=0 := sum_eq_zero (fun r m =>
    Nat.factorization_eq_zero_of_not_dvd fun dv => off (((Nat.prime_dvd_prime_iff_eq qp (pr r m)).mp dv).symm ▸ m))
  have noz {b:ℕ} (hb : ¬991∣b) (n:ℕ) : (b^n).factorization 991=0 :=
    Nat.factorization_eq_zero_of_not_dvd fun dv => hb (qp.dvd_of_dvd_pow dv)
  have ok := tab _ wr
  change (((2^a+1)*2^w.1)*(∏p∈U,(p+1))).factorization 991 =
    (((2^(a-(257^j:ℕ).log2)*257^j)*w.2)*(∏p∈U,p)).factorization 991 at v
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr spos),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply spos,
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity) ok.1.ne') (prod_ne_zero_iff.mpr npos),Finsupp.add_apply,
    Nat.factorization_mul (by positivity) ok.1.ne',Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_prod_apply npos,s0,
    noz (b:=2) (by decide),noz (b:=2) (by decide),noz (b:=257) (by decide),ok.2] at v
  change (∑r∈U,(r+1).factorization 991)≤_
  omega

private theorem one_edge {S : Finset ℕ} (m : 7927∈S) (cap : weight S 991≤1) :
    ∀r∈S,991∣r+1 ↔ r=7927 := by
  have rem := sum_erase_add S (fun r:ℕ => (r+1).factorization 991) m
  change _ = weight S 991 at rem
  rw [show (7927+1:ℕ).factorization 991=1 by decide +kernel] at rem
  have zero : (∑r∈S.erase 7927,(r+1).factorization 991)=0 := by omega
  intro r mr
  constructor
  · intro dv
    by_contra ne
    have na := sum_eq_zero_iff.mp zero r (mem_erase.mpr ⟨ne,mr⟩)
    have := (by decide : Nat.Prime 991).factorization_pos_of_dvd (by omega : r+1≠0) dv
    omega
  · rintro rfl
    decide

theorem allocation_7927 {j e a : ℕ} {V U : Finset ℕ} {w : ℕ×ℕ} (ev : Even e)
    (pr : Support V) (pu : ∀r∈U,r.Prime) (off : 991∉U) (wr : w∈records)
    (eq : Companion j e V w) (bin : Binary j a U w) (has : 7927∈U∪V) :
    (7927∈U ↔ 991∣w.2) ∧ (7927∈V ↔ ¬991∣w.2) ∧
    (∀r∈U∪V,991∣r+1 ↔ r=7927) := by
  have b := binary_budget pu off wr bin
  have o := endpoint_weight ev pr wr eq (q:=991) (by decide)
  have upper {S : Finset ℕ} {p : ℕ} (m : p∈S) (dv : 991∣p+1) : 0<weight S 991 := by
    have le := single_le_sum (s:=S) (f:=fun n:ℕ => (n+1).factorization 991) (fun _ _ => Nat.zero_le _) m
    have pos := (by decide : Nat.Prime 991).factorization_pos_of_dvd (by omega : p+1≠0) dv
    exact pos.trans_le le
  have bu (m : 7927∈U) : 991∣w.2 := by
    by_contra n
    rw [if_neg n] at b
    have := upper m (by decide)
    omega
  have ov (m : 7927∈V) : ¬991∣w.2 := (spent_991 ev pr wr eq m).1
  have side := mem_union.mp has
  refine ⟨⟨bu,fun dv => side.resolve_right (fun m => ov m dv)⟩,
    ⟨ov,fun nd => side.resolve_left (fun m => nd (bu m))⟩,?_⟩
  intro r mr
  constructor
  · intro dv
    rcases side with mu|mv
    · have w1 := bu mu
      rw [if_pos w1] at b o
      exact (mem_union.mp mr).elim (fun m => ((one_edge mu b) _ m).mp dv)
        (fun m => by have := upper m dv; omega)
    · have w0 := ov mv
      rw [if_neg w0] at b o
      exact (mem_union.mp mr).elim (fun m => by have := upper m dv; omega)
        (fun m => ((one_edge mv o.le) _ m).mp dv)
  · rintro rfl
    decide

end OMA.Weight257Companion991

/- Forced incoming edges at 7927 use the exact 19-budget and four successive sparse coefficient windows. -/
namespace OMA.Weight257Companion991
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

private theorem smooth {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t<limit → d*t∈K) {k : ℕ}
    (pos : 0<k) (bound : k<limit) (factors : ∀d : ℕ,d.Prime → d∣k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0<t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t<k := Nat.div_lt_self pos dp.one_lt
    have td : t∣k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

private def fI : List ℕ := [2, 19, 257, 991, 1783]
private def kI : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096]
private theorem smoothI {t : ℕ} (pos : 0<t) (bound : t<4112) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fI) : t∈kI :=
  smooth (F:=fI) (by decide +kernel) (by decide +kernel) pos bound fac

private def fII : List ℕ := [2, 19, 257, 991, 1783]
private def kII : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4112, 4864, 4883, 5776, 6859, 7132, 7928, 8192]
private theorem smoothII {t : ℕ} (pos : 0<t) (bound : t<8193) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fII) : t∈kII :=
  smooth (F:=fII) (by decide +kernel) (by decide +kernel) pos bound fac

private def fIII : List ℕ := [2, 19, 257, 991, 1783, 4111, 7927, 8191]
private def kIII : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4111, 4112, 4864, 4883, 5776, 6859, 7132, 7927, 7928, 8191, 8192, 8222, 8224, 9728, 9766, 11552, 13718, 14264, 15854, 15856, 16382]
private theorem smoothIII {t : ℕ} (pos : 0<t) (bound : t<16384) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fIII) : t∈kIII :=
  smooth (F:=fIII) (by decide +kernel) (by decide +kernel) pos bound fac

private def fIV : List ℕ := [2, 19, 257, 991, 1783, 4111, 7927, 8191, 8221, 16381]
private def kIV : List ℕ := [1, 2, 4, 8, 16, 19, 32, 38, 64, 76, 128, 152, 256, 257, 304, 361, 512, 514, 608, 722, 991, 1024, 1028, 1216, 1444, 1783, 1982, 2048, 2056, 2432, 2888, 3566, 3964, 4096, 4111, 4112, 4864, 4883, 5776, 6859, 7132, 7927, 7928, 8191, 8192, 8221, 8222, 8224, 9728, 9766, 11552, 13718, 14264, 15854, 15856, 16381, 16382]
private theorem smoothIV {t : ℕ} (pos : 0<t) (bound : t<16383) (fac : ∀q : ℕ,q.Prime → q∣t → q∈fIV) : t∈kIV :=
  smooth (F:=fIV) (by decide +kernel) (by decide +kernel) pos bound fac

private theorem ordinary_factor {j e r q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (m : r∈V) (qp : q.Prime) (dv : q∣r+1) :
    q∈fI ∨ (q∈V ∧ 2*q≤r+1) := by
  by_cases h : q∈fI
  · exact Or.inl h
  have off : ¬q∣2*257*33572107 := by
    intro dv
    rw [show 2*257*33572107=2*257*19*991*1783 by decide] at dv
    rcases qp.dvd_mul.mp dv with v|v
    · rcases qp.dvd_mul.mp v with v|v
      · rcases qp.dvd_mul.mp v with v|v
        · rcases qp.dvd_mul.mp v with v|v
          · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 2)).mp v) ▸ (by decide))
          · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 257)).mp v) ▸ (by decide))
        · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 19)).mp v) ▸ (by decide))
      · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 991)).mp v) ▸ (by decide))
    · exact h (((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 1783)).mp v) ▸ (by decide))
  have rp := ok r m
  exact Or.inr ⟨lift_child ok wr eq qp off m dv,two_mul_le qp (fun z => h (z ▸ (by decide)))
    rp.2.1 (by have := rp.1; omega) dv⟩

theorem no19square {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ev : Even e) (pr : Support V) (wr : w∈records) (eq : Companion j e V w) (p : ℕ) (hm : p∈V) :
    ¬19^2∣p+1 := by
  have h := endpoint_weight ev pr wr eq (q:=19) (by decide)
  have cap : weight V 19≤1 := h ▸ (by split <;> decide)
  have le := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 19) (fun _ _ => Nat.zero_le _) hm
  change (p+1).factorization 19≤weight V 19 at le
  intro d
  have big := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 19) (by omega : p+1≠0)).mp d
  omega

theorem small_support {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (ev : Even e) (pr : Support V) (wr : w∈records) (eq : Companion j e V w) (off : 607∉V) :
    (∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ)) := by
  have init : ∀p∈V,4111≤p := by
    intro p mp
    let a := V.min' ⟨p,mp⟩
    have ma : a∈V := min'_mem _ _
    have ap : a≤p := min'_le _ _ mp
    by_contra! small
    have k := smoothI (t:=a+1) (by omega) (by omega) (by
      intro q qp dv
      obtain yes|⟨mq,low⟩ := ordinary_factor ok wr eq ma qp dv
      · exact yes
      · have low' : a≤q := min'_le _ _ mq
        have qp' := qp.two_le
        omega)
    have tab : ∀t∈kI, t-1<607 ∨ t-1=607 ∨ 19^2∣t ∨ ¬(t-1).Prime := by decide +kernel
    have choices := tab _ k
    simp only [Nat.add_sub_cancel] at choices
    obtain h|h|h|h := choices
    · exact (not_le_of_gt h) (ok _ ma).1
    · exact off (h ▸ ma)
    · exact no19square ev pr wr eq a ma h
    · exact h (ok _ ma).2.1
  have stage : ∀p∈V,p<8192 → p∈([4111,7927,8191]:List ℕ) := by
    intro p mp sp
    have k := smoothII (t:=p+1) (by omega) (by omega) (by
      intro q qp dv
      obtain yes|⟨mq,low⟩ := ordinary_factor ok wr eq mp qp dv
      · exact yes
      · have := init q mq
        omega)
    have tab : ∀t∈kII, t-1<4111 ∨ t-1∈([4111,7927,8191]:List ℕ) ∨ ¬(t-1).Prime := by decide +kernel
    have choices := tab _ k
    simp only [Nat.add_sub_cancel] at choices
    exact (choices.resolve_left (by have := init _ mp; omega)).resolve_right (by simpa using (ok _ mp).2.1)
  refine ⟨init,?_⟩
  intro p mp sp
  have k := smoothIII (t:=p+1) (by omega) (by omega) (by
    intro q qp dv
    obtain yes|⟨mq,low⟩ := ordinary_factor ok wr eq mp qp dv
    · exact (by decide : ∀q∈fI,q∈fIII) _ yes
    · exact (by decide : ∀q∈([4111,7927,8191]:List ℕ),q∈fIII) _ (stage _ mq (by omega)))
  have tab : ∀t∈kIII, t-1<4111 ∨ 19^2∣t ∨ t-1∈([4111,7927,8191,8221,16381]:List ℕ) ∨ ¬(t-1).Prime := by decide +kernel
  have choices := tab _ k
  simp only [Nat.add_sub_cancel] at choices
  exact ((choices.resolve_left (by have := init _ mp; omega)).resolve_left (no19square ev pr wr eq p mp)).resolve_right
    (by simpa using (ok _ mp).2.1)

theorem incoming_7927 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (ev : Even e) (pr : Support V) (wr : w∈records) (eq : Companion j e V w) (off : 607∉V)
    (mem : 7927∈V) : ∃!r, r∈V ∧ 7927∣r+1 ∧
      ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r) := by
  obtain ⟨r,⟨mr,dv⟩,only⟩ := ordinary_parent (fun p m => (pr p m).1) wr eq ev mem (by decide) (by decide)
  refine ⟨r,⟨mr,dv,?_⟩,fun s h => only s ⟨h.1,h.2.1⟩⟩
  by_cases big : 129860113<r
  · exact Or.inr (Or.inr big)
  have data := small_support ok ev pr wr eq off
  obtain ⟨t,ht⟩ := dv
  have cap : t<16383 := by omega
  have pos : 0<t := by omega
  have k := smoothIV pos cap (by
    intro q qp dt
    have d : q∣r+1 := ht ▸ dt.trans (dvd_mul_left _ _)
    obtain yes|⟨mq,_⟩ := ordinary_factor ok wr eq mr qp d
    · exact (by decide : ∀q∈fI,q∈fIV) _ yes
    · have := Nat.le_of_dvd pos dt
      exact (by decide : ∀q∈([4111,7927,8191,8221,16381]:List ℕ),q∈fIV) _ (data.2 _ mq (by omega)))
  have tab : ∀t∈kIV, t=2432 ∨ t=16382 ∨ 19^2∣7927*t ∨ 7927*t-1<607 ∨ ¬(7927*t-1).Prime := by
    let ds : List ℕ := [2, 3, 5, 7, 11, 13, 29, 47, 83, 409, 1367, 2677]
    have checked : ∀t∈kIV, t=2432 ∨ t=16382 ∨ 19^2∣7927*t ∨ 7927*t-1<607 ∨
        ∃d∈ds, 1<d ∧ d<7927*t-1 ∧ d∣7927*t-1 := by decide +kernel
    intro t ht
    rcases checked t ht with h|h|h|h|⟨d,_,h1,h2,hd⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      intro pp
      rcases (Nat.dvd_prime pp).mp hd with h|h <;> omega
  have possibilities := tab _ k
  obtain h|h|h|h|h := possibilities
  · have rr : r=19278463 := by omega
    refine Or.inl ⟨rr,?_⟩
    intro used
    have z := endpoint_weight ev pr wr eq (q:=19) (by decide)
    rw [if_pos used] at z
    have one := single_le_sum (s:=V) (f:=fun n:ℕ => (n+1).factorization 19) (fun _ _ => Nat.zero_le _) mr
    change (r+1).factorization 19≤weight V 19 at one
    rw [rr,show (19278463+1:ℕ).factorization 19=1 by decide +kernel] at one
    omega
  · have rr : r=129860113 := by omega
    refine Or.inr (Or.inl ⟨rr,?_⟩)
    exact lift_child ok wr eq (by decide +kernel) (by decide) mr (by rw [rr]; decide)
  · exact (no19square ev pr wr eq r mr (ht ▸ h)).elim
  · have := (ok _ mr).1
    omega
  · exact (h ((by omega : 7927*t-1=r) ▸ (ok _ mr).2.1)).elim

end OMA.Weight257Companion991

#print axioms OMA.Weight257Companion991.reconstruct
#print axioms OMA.Weight257Companion991.ordinary_budget
#print axioms OMA.Weight257Companion991.spent_991
#print axioms OMA.Weight257Companion991.allocation_7927
#print axioms OMA.Weight257Companion991.small_support
#print axioms OMA.Weight257Companion991.incoming_7927
#print axioms OMA.Weight257Companion991.excluded_exponents
#print axioms OMA.Weight257Companion991.further_exponents
