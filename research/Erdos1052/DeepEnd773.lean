import PhysicalSinks773

/-! Every terminal of a deep binary source is one modulo four times its forced binary index. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

theorem deep_endpoint_period {a r K : ℕ} (k3 : 3≤K) (deep : 2^K∣a)
    (rp : r.Prime) (r2 : r≠2) (seed : r∣2^a+1) : 2^(K+2)∣r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  obtain ⟨d,ex⟩ := deep
  let x := (2:ZMod r)^d
  have xp : x≠0 := pow_ne_zero _ two
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : x^(2^K)= -1 := by
    change ((2:ZMod r)^d)^(2^K)= -1
    rw [←pow_mul,Nat.mul_comm d,←ex]
    linear_combination z
  have ord : orderOf x=2*(2^K) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [Nat.mul_comm 2,pow_mul,minus];norm_num
    · intro p pp dv
      have div : p∣2 := by
        rcases pp.dvd_mul.mp dv with yes|da
        · exact yes
        · exact pp.dvd_of_dvd_pow da
      have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp div
      subst p
      rw [Nat.mul_div_cancel_left _ (by decide : 0<2),minus]
      intro bad
      exact two (by linear_combination -bad)
  have whole := ZMod.orderOf_dvd_card_sub_one xp
  rw [ord] at whole
  have eight : 8∣r-1 := ((pow_dvd_pow 2 k3).trans (dvd_mul_left (2^K) 2)).trans whole
  have rb := rp.two_le
  have r8 : r%8=1 := by omega
  obtain ⟨w,wv⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (.inl r8)
  have w0 : w≠0 := by rintro rfl;exact two (by simpa using wv)
  have half : 2*((r-1)/2)=r-1 := by omega
  have squared : x=(w^d)^2 := by
    dsimp only [x]
    calc
      (2:ZMod r)^d = (w^2)^d := by rw [wv,pow_two]
      _ = (w^d)^2 := by simp only [←pow_mul,Nat.mul_comm 2 d]
  have root : x^((r-1)/2)=1 := by
    rw [squared,←pow_mul,half]
    exact ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ w0)
  have dh := orderOf_dvd_of_pow_eq_one root
  rw [ord] at dh
  have both := Nat.mul_dvd_mul_left 2 dh
  simpa only [half,pow_add,pow_two,show 2*(2*2^K)=2^K*(2*2) by ring] using both

end OMA.Thirteen43Sinks773
