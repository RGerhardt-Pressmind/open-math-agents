import Terminal47Cert

namespace OMA.Eleven47.Terminal127

def attainable (r p : ℕ) : Prop :=
  r≤2000000 ∧ p.Prime ∧ 53≤p ∧ 32*p∣r-1 ∧ r∣2^(8*p)+1 ∧
    ∃S : Finset ℕ,(∀q∈S,127<q ∧ q.Prime) ∧
      (∀q∈S,∀c : ℕ,c.Prime → c≤127 → c∣q+1 → c∈small) ∧ Walk S 127 r

private theorem from_encoded {r e : ℕ} (hr : 1<r) (low : e<2^20)
    (encoded : Pow.modPow r 2 20 e=r-1) : r∣2^e+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mod_eq_of_lt hr,←Pow.modPow_correct _ _ _ _ (by omega) low,encoded,
    Nat.sub_add_cancel (show 1≤r by omega),Nat.mod_self]

private theorem from_factors {S : Finset ℕ}
    (test : ∀q∈S,∀c∈(q+1).primeFactors,c≤127 → c∈small)
    (q : ℕ) (qm : q∈S) (c : ℕ) (cp : c.Prime) (bound : c≤127) (cd : c∣q+1) : c∈small :=
  test q qm c (Nat.mem_primeFactors.mpr ⟨cp,cd,by omega⟩) bound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem attainable_iff {r p : ℕ} :
    attainable r p ↔ (r=1149857 ∧ p=35933) ∨ (r=1293857 ∧ p=40433) := by
  constructor
  · rintro ⟨cap,pr,lo,dv,src,S,data,sh,w⟩
    exact terminal_pairs data sh w cap pr lo dv src
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨by decide,by norm_num,by decide,by decide,
        from_encoded (by decide) (by decide) (by decide +kernel),
        {1149857},?_,from_factors (by decide +kernel),?_⟩
      · intro q qm
        obtain rfl := Finset.mem_singleton.mp qm
        exact ⟨by decide,by norm_num⟩
      · exact Relation.ReflTransGen.single ⟨by decide,by decide⟩
    · refine ⟨by decide,by norm_num,by decide,by decide,
        from_encoded (by decide) (by decide) (by decide +kernel),
        {71881,1293857},?_,from_factors (by decide +kernel),?_⟩
      · intro q qm
        rcases Finset.mem_insert.mp qm with rfl|mem
        · exact ⟨by decide,by norm_num⟩
        · obtain rfl := Finset.mem_singleton.mp mem
          exact ⟨by decide,by norm_num⟩
      · have first : Walk ({71881,1293857} : Finset ℕ) 127 71881 :=
          Relation.ReflTransGen.single ⟨by decide,by decide⟩
        exact first.tail ⟨by decide,by decide⟩

end OMA.Eleven47.Terminal127

