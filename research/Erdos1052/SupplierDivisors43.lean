import SupplierQuotient43

/-! An Egyptian-fraction factorization of the variable-supplier balance. -/
namespace OMA.SupplierQuotient43
open Finset Thirteen43Other

def numerator (V : Finset ℕ) := 2^18 * ∏p∈V,(p+1)
def denominator (V : Finset ℕ) := 43*3^8 * ∏p∈V,p

/-- The unclipped balance is symmetric in the power of two and the prime q. -/
theorem symmetric_iff {a q : ℕ} {V : Finset ℕ} (edge : 43 ∣ q+1) :
    balance a q V ↔ numerator V*(2^a+1)*(q+1)=denominator V*(2^a)*q := by
  have sh : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  have left : 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)))=2*(numerator V*(2^a+1)*(q+1)) := by
    calc
      _ = (2^a+1)*2^19*(∏p∈V,(p+1))*(43*((q+1)/43)) := by ring
      _ = _ := by rw [sh]; unfold numerator; ring
  have right : 43*(2^(a+1)*(3^8*q)*(∏p∈V,p))=2*(denominator V*2^a*q) := by
    unfold denominator
    rw [pow_succ (2:ℕ) a]
    ring
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ))
    rw [←left,←right,h]
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (43:ℕ))
    rw [left,right,h]

theorem symmetric_balance {a q : ℕ} {V : Finset ℕ} (edge : 43 ∣ q+1)
    (actual : balance a q V) :
    numerator V*(2^a+1)*(q+1)=denominator V*(2^a)*q := (symmetric_iff edge).mp actual

/-- Divide the numerator and power of two by a common positive c. The new
divisors have fixed product even as the exponent and supplier vary. -/
theorem scaled_factor_pair {c t R y q : ℕ} (tp : 0 < t) (yp : 0 < y) (qp : 0 < q)
    (balance : t*(c*y+1)*(q+1)=R*y*q) :
    let d:=R-c*t
    c*t < R ∧ ∃u v : ℕ,0 < u ∧ 0 < v ∧ u*v=t*R ∧ d*y=t+u ∧ d*q=c*t+v := by
  let d:=R-c*t
  have grow : (c*t)*(y*q)<R*(y*q) := by nlinarith only [balance,tp,Nat.zero_le (t*c*y),Nat.zero_le (t*q)]
  have lt : c*t < R := (Nat.mul_lt_mul_right (Nat.mul_pos yp qp)).mp grow
  have dsum : d+c*t=R := Nat.sub_add_cancel lt.le
  have residual : d*y*q=c*t*y+t*q+t := by
    nlinarith only [balance,congrArg (fun z:ℕ => z*y*q) dsum]
  have lowY : t < d*y := by
    by_contra! neg
    nlinarith only [Nat.mul_le_mul_right q neg,residual,tp,Nat.zero_le (c*t*y)]
  have lowQ : c*t < d*q := by
    by_contra! neg
    nlinarith only [Nat.mul_le_mul_right y neg,residual,tp,Nat.zero_le (t*q)]
  refine ⟨lt,d*y-t,d*q-c*t,by omega,by omega,?_,?_,?_⟩
  rotate_left
  · change d*y=t+(d*y-t)
    omega
  · change d*q=c*t+(d*q-c*t)
    omega
  have hh : (d:ℤ)*y*q=(c:ℤ)*t*y+(t:ℤ)*q+t := by exact_mod_cast residual
  have hr : (d:ℤ)+(c:ℤ)*t=R := by exact_mod_cast dsum
  zify [lowY.le,lowQ.le]
  linear_combination (d:ℤ)*hh+(t:ℤ)*hr

/-- For a fixed V every candidate is reconstructed from a divisor of a
single odd integer. All powers of two have been discarded from that integer. -/
theorem support_divisors (V : Finset ℕ) (prime : ∀p∈V,p.Prime ∧ p≠2) :
    ∃v w : ℕ,Odd w ∧ numerator V=2^v*w ∧ Odd (w*denominator V) ∧
      ∀a q : ℕ,q.Prime → 1031 ≤ q → 43 ∣ q+1 → balance a q V →
        ∃u z : ℕ,u ∈ (w*denominator V).divisors ∧ z ∈ (w*denominator V).divisors ∧
          u*z=w*denominator V ∧ (denominator V-numerator V)*(2^a)=2^v*(w+u) ∧
          (denominator V-numerator V)*q=numerator V+z := by
  have headpos : 0 < numerator V := Nat.mul_pos (by decide)
    (prod_pos (fun p _ => Nat.succ_pos p))
  obtain ⟨v,w,wo,factor⟩ := Nat.exists_eq_two_pow_mul_odd headpos.ne'
  have nonzero : 0 < w := by obtain ⟨i,hi⟩ := wo;omega
  have dodd : Odd (denominator V) := by
    unfold denominator
    exact (by decide : Odd (43*3^8:ℕ)).mul (V.prod_induction (fun x=>x) Odd (fun _ _ hx hy => hx.mul hy) (by decide : Odd (1:ℕ)) (fun p m => (prime p m).1.odd_of_ne_two (prime p m).2))
  have dp : 0 < denominator V := by obtain ⟨i,hi⟩ := dodd;omega
  refine ⟨v,w,wo,factor,wo.mul dodd,?_⟩
  intro a q qp qs edge actual
  have raw := symmetric_balance edge actual
  have multiple : 2^v ∣ denominator V*2^a*q := raw ▸
    (show 2^v ∣ numerator V*(2^a+1)*(q+1) from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨w,factor⟩ _) _)
  have qo := qp.odd_of_ne_two (by omega : q≠2)
  have co : (2^v).Coprime (denominator V*q) := (Nat.coprime_two_left.mpr (dodd.mul qo)).pow_left _
  have dy : 2^v ∣ 2^a := co.dvd_of_dvd_mul_left (by convert multiple using 1; ring)
  obtain ⟨y,yEq⟩ := dy
  have ypos : 0 < y := by
    by_contra! zero
    have zy : y=0 := by omega
    have impossible := yEq.trans (by rw [zy,mul_zero])
    exact (pow_ne_zero a (by decide : (2:ℕ)≠0)) impossible
  have divided : w*(2^v*y+1)*(q+1)=denominator V*y*q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^v)
    rw [factor,yEq] at raw
    calc
      2^v*(w*(2^v*y+1)*(q+1)) = 2^v*w*(2^v*y+1)*(q+1) := by ring
      _ = denominator V*(2^v*y)*q := raw
      _ = _ := by ring
  obtain ⟨_,u,z,up,zp,prod,hu,hz⟩ := scaled_factor_pair nonzero ypos qp.pos divided
  have nz := (Nat.mul_pos nonzero dp).ne'
  refine ⟨u,z,Nat.mem_divisors.mpr ⟨prod ▸ dvd_mul_right _ _,nz⟩,
    Nat.mem_divisors.mpr ⟨prod ▸ dvd_mul_left _ _,nz⟩,prod,?_,?_⟩
  · rw [factor,yEq]
    calc
      (denominator V-2^v*w)*(2^v*y)=2^v*((denominator V-2^v*w)*y) := by ring
      _=_ := by rw [hu]
  · simpa only [factor] using hz


/-- A complementary divisor pair recovers the original symmetric equation. -/
theorem of_divisor_pair {A R X q c w u z : ℕ} (factor : A=c*w) (lt : A<R)
    (hu : (R-A)*X=c*(w+u)) (hz : (R-A)*q=A+z) (product : u*z=w*R) :
    A*(X+1)*(q+1)=R*X*q := by
  let d:=R-A
  have dp : 0<d := Nat.sub_pos_of_lt lt
  have sum : d+A=R := Nat.sub_add_cancel lt.le
  have hx : d*X=A+c*u := by
    calc
      d*X = c*(w+u) := hu
      _ = _ := by rw [factor]; ring
  have hq : d*q=A+z := hz
  have core : c*u*q=A*(X+1) := by
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      d*(c*u*q)=c*u*(d*q) := by ring
      _=c*u*(A+z) := by rw [hq]
      _=A*(c*u)+c*(u*z) := by ring
      _=A*(c*u)+A*R := by rw [product,factor]; ring
      _=A*(d*X+d) := by rw [hx,←sum]; ring
      _=d*(A*(X+1)) := by ring
  calc
    A*(X+1)*(q+1)=A*(X*q)+(A*q+A*(X+1)) := by ring
    _=A*(X*q)+(A*q+c*u*q) := by rw [core]
    _=A*(X*q)+(d*X)*q := by rw [hx]; ring
    _=R*X*q := by rw [←sum]; ring

/-- The divisor test is necessary and sufficient at every fixed finite support. -/
theorem fixed_support_iff (V : Finset ℕ) (prime : ∀p∈V,p.Prime ∧ p≠2) :
    ∃v w : ℕ,Odd w ∧ numerator V=2^v*w ∧ Odd (w*denominator V) ∧
      ∀a q : ℕ,q.Prime → 1031≤q → 43∣q+1 →
        (balance a q V ↔ numerator V<denominator V ∧
          ∃u z : ℕ,u∈(w*denominator V).divisors ∧ z∈(w*denominator V).divisors ∧
          u*z=w*denominator V ∧ (denominator V-numerator V)*(2^a)=2^v*(w+u) ∧
          (denominator V-numerator V)*q=numerator V+z) := by
  obtain ⟨v,w,odd,factor,oddProduct,forward⟩ := support_divisors V prime
  refine ⟨v,w,odd,factor,oddProduct,?_⟩
  intro a q qp floor edge
  constructor
  · intro h
    have witness := forward a q qp floor edge h
    refine ⟨?_,witness⟩
    obtain ⟨u,z,_,zm,_,_,hz⟩ := witness
    by_contra! le
    rw [Nat.sub_eq_zero_of_le le,zero_mul] at hz
    have zp := Nat.pos_of_mem_divisors zm
    omega
  · rintro ⟨lt,u,z,_,_,prod,hu,hz⟩
    exact (symmetric_iff edge).mpr (of_divisor_pair factor lt hu hz prod)

end OMA.SupplierQuotient43
#print axioms OMA.SupplierQuotient43.symmetric_balance
#print axioms OMA.SupplierQuotient43.scaled_factor_pair
#print axioms OMA.SupplierQuotient43.support_divisors

#print axioms OMA.SupplierQuotient43.of_divisor_pair
#print axioms OMA.SupplierQuotient43.fixed_support_iff
