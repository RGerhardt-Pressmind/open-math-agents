import Erdos1052ElevenCensus

/-! The q = 47 starting profiles and their least residual primes. The census and forest lemmas are by @kaleidoKurt. -/


/- Restore the H4 balance after the first two residual primes 31 and 47.
The forest and the census of @kaleidoKurt supply the verified transition. -/
namespace OMA.FortySeven
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenCensusReplay

def along (parts ps : List ℕ) : Node := ps.foldl after (start true parts)
theorem restore {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let T := insert 37 (insert 31 (insert 47 R))
    InitialPrime T ∧ ElevenPartitionStart.balance a T ∧
    (∀ p∈T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧
    (∃! p, p∈T ∧ 19∣p+1) ∧ (∑ p∈T,cost p) = 5 := by
  dsimp only
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · obtain ⟨_,pp,p2,off⟩ := pr p hp
      refine ⟨pp,p2,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at off ⊢
      tauto
  · unfold ElevenPartitionStart.balance
    simp only [prod_insert h37,prod_insert h31,prod_insert h47]
    calc
      _ = 19*((2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · decide
    · decide
    · decide
    · exact ⟨(unused p hp).1,(unused p hp).2.2⟩
  · refine ⟨37,⟨by simp,by decide⟩,?_⟩
    rintro p ⟨hp,hd⟩
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · rfl
    · exact ((by decide : ¬19∣31+1) hd).elim
    · exact ((by decide : ¬19∣47+1) hd).elim
    · exact ((unused p hp).2.1 hd).elim
  · simp only [sum_insert h37,sum_insert h31,sum_insert h47,cost,
      show (37+1 : ℕ).factorization 3=0 by decide +kernel,
      show (31+1 : ℕ).factorization 3=0 by decide +kernel,
      show (47+1 : ℕ).factorization 3=1 by decide +kernel,zero_add]
    simpa only [show (47+1 : ℕ).factorization 3=1 by decide +kernel,Nat.add_comm] using budget

theorem live_from_h4 {a : ℕ} {R : Finset ℕ}
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    profile∈jobs true ∧ Realizes true a (along profile [31,47]) R := by
  let T := insert 37 (insert 31 (insert 47 R))
  have absent {x : ℕ} (hx : x≤47) : x∉R := fun h => (not_lt_of_ge hx) (pr x h).1
  have h47 : 47∉R := absent (by decide)
  have h31 : 31∉insert 47 R := by simp [absent (by decide : 31≤47)]
  have h37 : 37∉insert 31 (insert 47 R) := by simp [absent (by decide : 37≤47)]
  obtain ⟨prT,balT,noT,_,sumT⟩ := restore pr bal unused budget
  obtain ⟨hj,r⟩ := present_start (T:=T) prT balT (fun p hp => (noT p hp).2) sumT (by simp [T])
  have e37 : T.erase 37 = insert 31 (insert 47 R) := erase_insert h37
  rw [e37] at hj r
  have l31 (p : ℕ) (hp : p∈insert 31 (insert 47 R)) : 31≤p := by
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|hr
    · decide
    · decide
    · have := (pr p hr).1; omega
  have r31 := after_realizes r (mem_insert_self 31 _) l31 (by decide)
  rw [erase_insert h31] at r31
  have l47 (p : ℕ) (hp : p∈insert 47 R) : 47≤p := by
    rcases mem_insert.mp hp with rfl|hr
    · exact le_rfl
    · exact (pr p hr).1.le
  have r47 := after_realizes r31 (mem_insert_self 47 _) l47 (by decide)
  rw [erase_insert h47] at r47
  exact ⟨hj,r47⟩

end OMA.FortySeven


/- Possible ordered pairs immediately after 31 and 47. Numerical search
only selects cut points; all omitted branches are evaluated by the kernel
against the original census of @kaleidoKurt (d2b15779). -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
set_option Elab.async false

def splitPrimes (present : Bool) (s : Node) : Option (List ℕ) :=
  let N := 2^s.twos
  let D := s.denominator
  if 2*D≤N then some [] else
  if threshold*(2*D-N)≤N then none else
  let hi := ceiling s
  let lo := floor s
  if hi+1 ≥ 2^128 then none else
  if hi<lo then some [] else
  let ps := choices present s lo hi
  match ps with
  | [] => some []
  | first::_ =>
    let v := cap ps s first hi
    if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then some [] else some ps

theorem run_split (present : Bool) (fuel : ℕ) (s : Node) :
    run present (fuel+1) s =
      match splitPrimes present s with
      | none => false
      | some ps => ps.all (fun p => run present fuel (after s p)) := by
  cases h : choices present s (floor s) (ceiling s) with
  | nil =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl
  | cons c cs =>
    simp only [run,splitPrimes,h]
    split_ifs <;> rfl

theorem join_verified {present : Bool} {fuel : ℕ} {s : Node} {ps : List ℕ}
    (cut : splitPrimes present s=some ps)
    (children : ∀ p∈ps, run present fuel (after s p)=true) :
    run present (fuel+1) s=true := by
  rw [run_split,cut]
  exact List.all_eq_true.mpr children


def safeWindow (s : Node) : Prop := 2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (safeWindow s) := by unfold safeWindow; infer_instance


def Begins (S : Finset ℕ) : List ℕ → Prop
  | [] => True
  | p::ps => p∈S ∧ (∀ q∈S,p≤q) ∧ Begins (S.erase p) ps

theorem next_kept {a : ℕ} {s : Node} {S : Finset ℕ} (r : Realizes true a s S) (ha : 262≤a)
    {ps good : List ℕ} (window : safeWindow s)
    (tab : choices true s (floor s) (ceiling s)=ps)
    (rest : ∀ q∈ps, q∈good ∨ ∃ fuel, run true fuel (after s q)=true) :
    ∃ p∈good, p∈S ∧ (∀ q∈S,p≤q) ∧ Realizes true a (after s p) (S.erase p) := by
  obtain ⟨upper,gap,lim⟩:=window
  obtain ⟨p,choice,hp,least,short⟩:=next_live r ha upper gap lim
  have child:=after_realizes r hp least short
  rcases rest p (tab ▸ choice) with hk|⟨fuel,dead⟩
  · exact ⟨p,hk,hp,least,child⟩
  · exact (ElevenReplayCap.closed_of_replay ha fuel _ _ dead child).elim





private theorem closed_p4_1_n61_73 : run true 10 (along [4,1] [31,47,61,73])=true := by decide +kernel
private theorem closed_p4_1_n61_127 : run true 10 (along [4,1] [31,47,61,127])=true := by decide +kernel
private theorem closed_p4_1_n61 : run true 11 (along [4,1] [31,47,61])=true := by
  apply join_verified (ps:=[73,127]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact closed_p4_1_n61_73
  · exact closed_p4_1_n61_127
private theorem closed_p4_1_n73 : run true 11 (along [4,1] [31,47,73])=true := by decide +kernel
private theorem closed_p4_1_n127 : run true 11 (along [4,1] [31,47,127])=true := by decide +kernel
private theorem closed_p4_1_nroot : run true 12 (along [4,1] [31,47])=true := by
  apply join_verified (ps:=[61,73,127]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p4_1_n61
  · exact closed_p4_1_n73
  · exact closed_p4_1_n127
private theorem closed_p3_1_1_n73_107_127 : run true 3 (along [3,1,1] [31,47,73,107,127])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107_191 : run true 3 (along [3,1,1] [31,47,73,107,191])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107_281 : run true 3 (along [3,1,1] [31,47,73,107,281])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107_383 : run true 3 (along [3,1,1] [31,47,73,107,383])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107_563 : run true 3 (along [3,1,1] [31,47,73,107,563])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107_641 : run true 3 (along [3,1,1] [31,47,73,107,641])=true := by decide +kernel
private theorem closed_p3_1_1_n73_107 : run true 4 (along [3,1,1] [31,47,73,107])=true := by
  apply join_verified (ps:=[127,191,281,383,563,641]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n73_107_127
  · exact closed_p3_1_1_n73_107_191
  · exact closed_p3_1_1_n73_107_281
  · exact closed_p3_1_1_n73_107_383
  · exact closed_p3_1_1_n73_107_563
  · exact closed_p3_1_1_n73_107_641
private theorem closed_p3_1_1_n73_127 : run true 4 (along [3,1,1] [31,47,73,127])=true := by decide +kernel
private theorem closed_p3_1_1_n73_191 : run true 4 (along [3,1,1] [31,47,73,191])=true := by decide +kernel
private theorem closed_p3_1_1_n73_281 : run true 4 (along [3,1,1] [31,47,73,281])=true := by decide +kernel
private theorem closed_p3_1_1_n73_383 : run true 4 (along [3,1,1] [31,47,73,383])=true := by decide +kernel
private theorem closed_p3_1_1_n73_431 : run true 4 (along [3,1,1] [31,47,73,431])=true := by decide +kernel
private theorem closed_p3_1_1_n73 : run true 5 (along [3,1,1] [31,47,73])=true := by
  apply join_verified (ps:=[107,127,191,281,383,431]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n73_107
  · exact closed_p3_1_1_n73_127
  · exact closed_p3_1_1_n73_191
  · exact closed_p3_1_1_n73_281
  · exact closed_p3_1_1_n73_383
  · exact closed_p3_1_1_n73_431
private theorem closed_p3_1_1_n107 : run true 3 (along [3,1,1] [31,47,107])=true := by decide +kernel
private theorem closed_p3_1_1_n127 : run true 1 (along [3,1,1] [31,47,127])=true := by decide +kernel
private theorem closed_p3_1_1_n191 : run true 1 (along [3,1,1] [31,47,191])=true := by decide +kernel
private theorem closed_p3_1_1_n281 : run true 1 (along [3,1,1] [31,47,281])=true := by decide +kernel
private theorem kept_p3_1_1_nroot {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [3,1,1] [31,47]) R) :
    ∃q∈([53,61] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [3,1,1] [31,47]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[53,61,73,107,127,191,281]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p3_1_1_n73⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n107⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n127⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n191⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n281⟩
private theorem closed_p3_1_1_n53_127_191 : run true 5 (along [3,1,1] [31,47,53,127,191])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_281 : run true 4 (along [3,1,1] [31,47,53,127,211,281])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_383 : run true 4 (along [3,1,1] [31,47,53,127,211,383])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_443 : run true 3 (along [3,1,1] [31,47,53,127,211,421,443])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_563 : run true 3 (along [3,1,1] [31,47,53,127,211,421,563])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_743 : run true 3 (along [3,1,1] [31,47,53,127,211,421,743])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_751 : run true 3 (along [3,1,1] [31,47,53,127,211,421,751])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_761 : run true 3 (along [3,1,1] [31,47,53,127,211,421,761])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_887 : run true 3 (along [3,1,1] [31,47,53,127,211,421,887])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_991 : run true 3 (along [3,1,1] [31,47,53,127,211,421,991])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_1487 : run true 3 (along [3,1,1] [31,47,53,127,211,421,1487])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421_1523 : run true 3 (along [3,1,1] [31,47,53,127,211,421,1523])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_421 : run true 4 (along [3,1,1] [31,47,53,127,211,421])=true := by
  apply join_verified (ps:=[443,563,743,751,761,887,991,1487,1523]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n53_127_211_421_443
  · exact closed_p3_1_1_n53_127_211_421_563
  · exact closed_p3_1_1_n53_127_211_421_743
  · exact closed_p3_1_1_n53_127_211_421_751
  · exact closed_p3_1_1_n53_127_211_421_761
  · exact closed_p3_1_1_n53_127_211_421_887
  · exact closed_p3_1_1_n53_127_211_421_991
  · exact closed_p3_1_1_n53_127_211_421_1487
  · exact closed_p3_1_1_n53_127_211_421_1523
private theorem closed_p3_1_1_n53_127_211_443 : run true 4 (along [3,1,1] [31,47,53,127,211,443])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_563 : run true 4 (along [3,1,1] [31,47,53,127,211,563])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_743 : run true 4 (along [3,1,1] [31,47,53,127,211,743])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_751 : run true 4 (along [3,1,1] [31,47,53,127,211,751])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_761 : run true 4 (along [3,1,1] [31,47,53,127,211,761])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_887 : run true 4 (along [3,1,1] [31,47,53,127,211,887])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211_991 : run true 4 (along [3,1,1] [31,47,53,127,211,991])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_211 : run true 5 (along [3,1,1] [31,47,53,127,211])=true := by
  apply join_verified (ps:=[281,383,421,443,563,743,751,761,887,991]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n53_127_211_281
  · exact closed_p3_1_1_n53_127_211_383
  · exact closed_p3_1_1_n53_127_211_421
  · exact closed_p3_1_1_n53_127_211_443
  · exact closed_p3_1_1_n53_127_211_563
  · exact closed_p3_1_1_n53_127_211_743
  · exact closed_p3_1_1_n53_127_211_751
  · exact closed_p3_1_1_n53_127_211_761
  · exact closed_p3_1_1_n53_127_211_887
  · exact closed_p3_1_1_n53_127_211_991
private theorem closed_p3_1_1_n53_127_281 : run true 5 (along [3,1,1] [31,47,53,127,281])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_317 : run true 5 (along [3,1,1] [31,47,53,127,317])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_383 : run true 5 (along [3,1,1] [31,47,53,127,383])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_443 : run true 5 (along [3,1,1] [31,47,53,127,443])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_563 : run true 5 (along [3,1,1] [31,47,53,127,563])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_743 : run true 5 (along [3,1,1] [31,47,53,127,743])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_751 : run true 5 (along [3,1,1] [31,47,53,127,751])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_761 : run true 5 (along [3,1,1] [31,47,53,127,761])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127_887 : run true 5 (along [3,1,1] [31,47,53,127,887])=true := by decide +kernel
private theorem closed_p3_1_1_n53_127 : run true 6 (along [3,1,1] [31,47,53,127])=true := by
  apply join_verified (ps:=[191,211,281,317,383,443,563,743,751,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n53_127_191
  · exact closed_p3_1_1_n53_127_211
  · exact closed_p3_1_1_n53_127_281
  · exact closed_p3_1_1_n53_127_317
  · exact closed_p3_1_1_n53_127_383
  · exact closed_p3_1_1_n53_127_443
  · exact closed_p3_1_1_n53_127_563
  · exact closed_p3_1_1_n53_127_743
  · exact closed_p3_1_1_n53_127_751
  · exact closed_p3_1_1_n53_127_761
  · exact closed_p3_1_1_n53_127_887
private theorem closed_p3_1_1_n53_191 : run true 2 (along [3,1,1] [31,47,53,191])=true := by decide +kernel
private theorem closed_p3_1_1_n53_211 : run true 2 (along [3,1,1] [31,47,53,211])=true := by decide +kernel
private theorem closed_p3_1_1_n53_281 : run true 1 (along [3,1,1] [31,47,53,281])=true := by decide +kernel
private theorem closed_p3_1_1_n53_317 : run true 1 (along [3,1,1] [31,47,53,317])=true := by decide +kernel
private theorem closed_p3_1_1_n53_383 : run true 1 (along [3,1,1] [31,47,53,383])=true := by decide +kernel
private theorem closed_p3_1_1_n53_443 : run true 1 (along [3,1,1] [31,47,53,443])=true := by decide +kernel
private theorem kept_p3_1_1_n53 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [3,1,1] [31,47,53]) R) :
    ∃q∈([61,73] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [3,1,1] [31,47,53]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[61,73,127,191,211,281,317,383,443]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p3_1_1_n53_127⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_191⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_211⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_281⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_317⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_383⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n53_443⟩
private theorem closed_p3_1_1_n61_107_127_191 : run true 3 (along [3,1,1] [31,47,61,107,127,191])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_281 : run true 3 (along [3,1,1] [31,47,61,107,127,281])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_383 : run true 3 (along [3,1,1] [31,47,61,107,127,383])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_443 : run true 3 (along [3,1,1] [31,47,61,107,127,443])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_487 : run true 3 (along [3,1,1] [31,47,61,107,127,487])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_563 : run true 3 (along [3,1,1] [31,47,61,107,127,563])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_641 : run true 3 (along [3,1,1] [31,47,61,107,127,641])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_751 : run true 3 (along [3,1,1] [31,47,61,107,127,751])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_761 : run true 3 (along [3,1,1] [31,47,61,107,127,761])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_887 : run true 3 (along [3,1,1] [31,47,61,107,127,887])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127_1283 : run true 3 (along [3,1,1] [31,47,61,107,127,1283])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_127 : run true 4 (along [3,1,1] [31,47,61,107,127])=true := by
  apply join_verified (ps:=[191,281,383,443,487,563,641,751,761,887,1283]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n61_107_127_191
  · exact closed_p3_1_1_n61_107_127_281
  · exact closed_p3_1_1_n61_107_127_383
  · exact closed_p3_1_1_n61_107_127_443
  · exact closed_p3_1_1_n61_107_127_487
  · exact closed_p3_1_1_n61_107_127_563
  · exact closed_p3_1_1_n61_107_127_641
  · exact closed_p3_1_1_n61_107_127_751
  · exact closed_p3_1_1_n61_107_127_761
  · exact closed_p3_1_1_n61_107_127_887
  · exact closed_p3_1_1_n61_107_127_1283
private theorem closed_p3_1_1_n61_107_191 : run true 4 (along [3,1,1] [31,47,61,107,191])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_281 : run true 4 (along [3,1,1] [31,47,61,107,281])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_383 : run true 4 (along [3,1,1] [31,47,61,107,383])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_443 : run true 4 (along [3,1,1] [31,47,61,107,443])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_487 : run true 4 (along [3,1,1] [31,47,61,107,487])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_563 : run true 4 (along [3,1,1] [31,47,61,107,563])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_641 : run true 4 (along [3,1,1] [31,47,61,107,641])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107_751 : run true 4 (along [3,1,1] [31,47,61,107,751])=true := by decide +kernel
private theorem closed_p3_1_1_n61_107 : run true 5 (along [3,1,1] [31,47,61,107])=true := by
  apply join_verified (ps:=[127,191,281,383,443,487,563,641,751]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n61_107_127
  · exact closed_p3_1_1_n61_107_191
  · exact closed_p3_1_1_n61_107_281
  · exact closed_p3_1_1_n61_107_383
  · exact closed_p3_1_1_n61_107_443
  · exact closed_p3_1_1_n61_107_487
  · exact closed_p3_1_1_n61_107_563
  · exact closed_p3_1_1_n61_107_641
  · exact closed_p3_1_1_n61_107_751
private theorem closed_p3_1_1_n61_127_191 : run true 3 (along [3,1,1] [31,47,61,127,191])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_281 : run true 3 (along [3,1,1] [31,47,61,127,281])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_383 : run true 3 (along [3,1,1] [31,47,61,127,383])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_431 : run true 3 (along [3,1,1] [31,47,61,127,431])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_443 : run true 3 (along [3,1,1] [31,47,61,127,443])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_487 : run true 3 (along [3,1,1] [31,47,61,127,487])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_563 : run true 3 (along [3,1,1] [31,47,61,127,563])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_751 : run true 3 (along [3,1,1] [31,47,61,127,751])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127_761 : run true 3 (along [3,1,1] [31,47,61,127,761])=true := by decide +kernel
private theorem closed_p3_1_1_n61_127 : run true 4 (along [3,1,1] [31,47,61,127])=true := by
  apply join_verified (ps:=[191,281,383,431,443,487,563,751,761]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p3_1_1_n61_127_191
  · exact closed_p3_1_1_n61_127_281
  · exact closed_p3_1_1_n61_127_383
  · exact closed_p3_1_1_n61_127_431
  · exact closed_p3_1_1_n61_127_443
  · exact closed_p3_1_1_n61_127_487
  · exact closed_p3_1_1_n61_127_563
  · exact closed_p3_1_1_n61_127_751
  · exact closed_p3_1_1_n61_127_761
private theorem closed_p3_1_1_n61_191 : run true 1 (along [3,1,1] [31,47,61,191])=true := by decide +kernel
private theorem closed_p3_1_1_n61_281 : run true 1 (along [3,1,1] [31,47,61,281])=true := by decide +kernel
private theorem closed_p3_1_1_n61_383 : run true 1 (along [3,1,1] [31,47,61,383])=true := by decide +kernel
private theorem closed_p3_1_1_n61_431 : run true 1 (along [3,1,1] [31,47,61,431])=true := by decide +kernel
private theorem closed_p3_1_1_n61_443 : run true 1 (along [3,1,1] [31,47,61,443])=true := by decide +kernel
private theorem closed_p3_1_1_n61_487 : run true 1 (along [3,1,1] [31,47,61,487])=true := by decide +kernel
private theorem kept_p3_1_1_n61 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [3,1,1] [31,47,61]) R) :
    ∃q∈([73] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [3,1,1] [31,47,61]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[73,107,127,191,281,383,431,443,487]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p3_1_1_n61_107⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_127⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_191⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_281⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_383⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_431⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_443⟩
  · exact Or.inr ⟨_,closed_p3_1_1_n61_487⟩
private theorem closed_p2_2_1_n71_73_127_283 : run true 5 (along [2,2,1] [31,47,71,73,127,283])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127_557 : run true 5 (along [2,2,1] [31,47,71,73,127,557])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127_751 : run true 5 (along [2,2,1] [31,47,71,73,127,751])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127_991 : run true 5 (along [2,2,1] [31,47,71,73,127,991])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127_1151 : run true 5 (along [2,2,1] [31,47,71,73,127,1151])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127_1277 : run true 5 (along [2,2,1] [31,47,71,73,127,1277])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_127 : run true 6 (along [2,2,1] [31,47,71,73,127])=true := by
  apply join_verified (ps:=[283,557,751,991,1151,1277]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_2_1_n71_73_127_283
  · exact closed_p2_2_1_n71_73_127_557
  · exact closed_p2_2_1_n71_73_127_751
  · exact closed_p2_2_1_n71_73_127_991
  · exact closed_p2_2_1_n71_73_127_1151
  · exact closed_p2_2_1_n71_73_127_1277
private theorem closed_p2_2_1_n71_73_283 : run true 6 (along [2,2,1] [31,47,71,73,283])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_557 : run true 6 (along [2,2,1] [31,47,71,73,557])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73_751 : run true 6 (along [2,2,1] [31,47,71,73,751])=true := by decide +kernel
private theorem closed_p2_2_1_n71_73 : run true 7 (along [2,2,1] [31,47,71,73])=true := by
  apply join_verified (ps:=[127,283,557,751]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_2_1_n71_73_127
  · exact closed_p2_2_1_n71_73_283
  · exact closed_p2_2_1_n71_73_557
  · exact closed_p2_2_1_n71_73_751
private theorem closed_p2_2_1_n71_127 : run true 7 (along [2,2,1] [31,47,71,127])=true := by decide +kernel
private theorem closed_p2_2_1_n71_283 : run true 7 (along [2,2,1] [31,47,71,283])=true := by decide +kernel
private theorem closed_p2_2_1_n71 : run true 8 (along [2,2,1] [31,47,71])=true := by
  apply join_verified (ps:=[73,127,283]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p2_2_1_n71_73
  · exact closed_p2_2_1_n71_127
  · exact closed_p2_2_1_n71_283
private theorem closed_p2_2_1_n73 : run true 2 (along [2,2,1] [31,47,73])=true := by decide +kernel
private theorem closed_p2_2_1_n127 : run true 1 (along [2,2,1] [31,47,127])=true := by decide +kernel
private theorem kept_p2_2_1_nroot {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,2,1] [31,47]) R) :
    ∃q∈([61] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,2,1] [31,47]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[61,71,73,127]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_2_1_n71⟩
  · exact Or.inr ⟨_,closed_p2_2_1_n73⟩
  · exact Or.inr ⟨_,closed_p2_2_1_n127⟩
private theorem closed_p2_2_1_n61_73_127 : run true 4 (along [2,2,1] [31,47,61,73,127])=true := by decide +kernel
private theorem closed_p2_2_1_n61_73_487 : run true 4 (along [2,2,1] [31,47,61,73,487])=true := by decide +kernel
private theorem closed_p2_2_1_n61_73_751 : run true 4 (along [2,2,1] [31,47,61,73,751])=true := by decide +kernel
private theorem closed_p2_2_1_n61_73 : run true 5 (along [2,2,1] [31,47,61,73])=true := by
  apply join_verified (ps:=[127,487,751]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p2_2_1_n61_73_127
  · exact closed_p2_2_1_n61_73_487
  · exact closed_p2_2_1_n61_73_751
private theorem closed_p2_2_1_n61_127 : run true 1 (along [2,2,1] [31,47,61,127])=true := by decide +kernel
private theorem closed_p2_2_1_n61_487 : run true 1 (along [2,2,1] [31,47,61,487])=true := by decide +kernel
private theorem kept_p2_2_1_n61 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,2,1] [31,47,61]) R) :
    ∃q∈([71] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,2,1] [31,47,61]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[71,73,127,487]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_2_1_n61_73⟩
  · exact Or.inr ⟨_,closed_p2_2_1_n61_127⟩
  · exact Or.inr ⟨_,closed_p2_2_1_n61_487⟩
private theorem closed_p2_1_1_1_n73_127_191 : run true 2 (along [2,1,1,1] [31,47,73,127,191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_281 : run true 2 (along [2,1,1,1] [31,47,73,127,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_383 : run true 2 (along [2,1,1,1] [31,47,73,127,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_557 : run true 2 (along [2,1,1,1] [31,47,73,127,557])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_563 : run true 2 (along [2,1,1,1] [31,47,73,127,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_743 : run true 2 (along [2,1,1,1] [31,47,73,127,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_751 : run true 2 (along [2,1,1,1] [31,47,73,127,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127_761 : run true 2 (along [2,1,1,1] [31,47,73,127,761])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_127 : run true 3 (along [2,1,1,1] [31,47,73,127])=true := by
  apply join_verified (ps:=[191,281,383,557,563,743,751,761]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n73_127_191
  · exact closed_p2_1_1_1_n73_127_281
  · exact closed_p2_1_1_1_n73_127_383
  · exact closed_p2_1_1_1_n73_127_557
  · exact closed_p2_1_1_1_n73_127_563
  · exact closed_p2_1_1_1_n73_127_743
  · exact closed_p2_1_1_1_n73_127_751
  · exact closed_p2_1_1_1_n73_127_761
private theorem closed_p2_1_1_1_n73_191 : run true 3 (along [2,1,1,1] [31,47,73,191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_281 : run true 3 (along [2,1,1,1] [31,47,73,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73_383 : run true 3 (along [2,1,1,1] [31,47,73,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n73 : run true 4 (along [2,1,1,1] [31,47,73])=true := by
  apply join_verified (ps:=[127,191,281,383]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n73_127
  · exact closed_p2_1_1_1_n73_191
  · exact closed_p2_1_1_1_n73_281
  · exact closed_p2_1_1_1_n73_383
private theorem closed_p2_1_1_1_n127 : run true 2 (along [2,1,1,1] [31,47,127])=true := by decide +kernel
private theorem closed_p2_1_1_1_n191 : run true 1 (along [2,1,1,1] [31,47,191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n281 : run true 1 (along [2,1,1,1] [31,47,281])=true := by decide +kernel
private theorem kept_p2_1_1_1_nroot {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47]) R) :
    ∃q∈([61,71] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[61,71,73,127,191,281]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n73⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n127⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n191⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n281⟩
private theorem closed_p2_1_1_1_n61_127_191_281 : run true 3 (along [2,1,1,1] [31,47,61,127,191,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_383 : run true 3 (along [2,1,1,1] [31,47,61,127,191,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_443 : run true 3 (along [2,1,1,1] [31,47,61,127,191,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_487 : run true 3 (along [2,1,1,1] [31,47,61,127,191,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_563 : run true 3 (along [2,1,1,1] [31,47,61,127,191,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_751 : run true 3 (along [2,1,1,1] [31,47,61,127,191,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_761 : run true 3 (along [2,1,1,1] [31,47,61,127,191,761])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_887 : run true 3 (along [2,1,1,1] [31,47,61,127,191,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_1097 : run true 3 (along [2,1,1,1] [31,47,61,127,191,1097])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191_1151 : run true 3 (along [2,1,1,1] [31,47,61,127,191,1151])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_191 : run true 4 (along [2,1,1,1] [31,47,61,127,191])=true := by
  apply join_verified (ps:=[281,383,443,487,563,751,761,887,1097,1151]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_127_191_281
  · exact closed_p2_1_1_1_n61_127_191_383
  · exact closed_p2_1_1_1_n61_127_191_443
  · exact closed_p2_1_1_1_n61_127_191_487
  · exact closed_p2_1_1_1_n61_127_191_563
  · exact closed_p2_1_1_1_n61_127_191_751
  · exact closed_p2_1_1_1_n61_127_191_761
  · exact closed_p2_1_1_1_n61_127_191_887
  · exact closed_p2_1_1_1_n61_127_191_1097
  · exact closed_p2_1_1_1_n61_127_191_1151
private theorem closed_p2_1_1_1_n61_127_281 : run true 4 (along [2,1,1,1] [31,47,61,127,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_383 : run true 4 (along [2,1,1,1] [31,47,61,127,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_443 : run true 4 (along [2,1,1,1] [31,47,61,127,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_487 : run true 4 (along [2,1,1,1] [31,47,61,127,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_563 : run true 4 (along [2,1,1,1] [31,47,61,127,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_751 : run true 4 (along [2,1,1,1] [31,47,61,127,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_761 : run true 4 (along [2,1,1,1] [31,47,61,127,761])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127_887 : run true 4 (along [2,1,1,1] [31,47,61,127,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_127 : run true 5 (along [2,1,1,1] [31,47,61,127])=true := by
  apply join_verified (ps:=[191,281,383,443,487,563,751,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_127_191
  · exact closed_p2_1_1_1_n61_127_281
  · exact closed_p2_1_1_1_n61_127_383
  · exact closed_p2_1_1_1_n61_127_443
  · exact closed_p2_1_1_1_n61_127_487
  · exact closed_p2_1_1_1_n61_127_563
  · exact closed_p2_1_1_1_n61_127_751
  · exact closed_p2_1_1_1_n61_127_761
  · exact closed_p2_1_1_1_n61_127_887
private theorem closed_p2_1_1_1_n61_191 : run true 2 (along [2,1,1,1] [31,47,61,191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_281 : run true 1 (along [2,1,1,1] [31,47,61,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_383 : run true 1 (along [2,1,1,1] [31,47,61,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_443 : run true 1 (along [2,1,1,1] [31,47,61,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_487 : run true 1 (along [2,1,1,1] [31,47,61,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_563 : run true 1 (along [2,1,1,1] [31,47,61,563])=true := by decide +kernel
private theorem kept_p2_1_1_1_n61 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47,61]) R) :
    ∃q∈([71,73] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47,61]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[71,73,127,191,281,383,443,487,563]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_127⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_191⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_281⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_383⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_443⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_487⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_563⟩
private theorem closed_p2_1_1_1_n71_127_191_281 : run true 3 (along [2,1,1,1] [31,47,71,127,191,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_283 : run true 3 (along [2,1,1,1] [31,47,71,127,191,283])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_383 : run true 3 (along [2,1,1,1] [31,47,71,127,191,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_443 : run true 3 (along [2,1,1,1] [31,47,71,127,191,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_563 : run true 3 (along [2,1,1,1] [31,47,71,127,191,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_743 : run true 3 (along [2,1,1,1] [31,47,71,127,191,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_751 : run true 3 (along [2,1,1,1] [31,47,71,127,191,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_761 : run true 3 (along [2,1,1,1] [31,47,71,127,191,761])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_887 : run true 3 (along [2,1,1,1] [31,47,71,127,191,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191_991 : run true 3 (along [2,1,1,1] [31,47,71,127,191,991])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_191 : run true 4 (along [2,1,1,1] [31,47,71,127,191])=true := by
  apply join_verified (ps:=[281,283,383,443,563,743,751,761,887,991]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n71_127_191_281
  · exact closed_p2_1_1_1_n71_127_191_283
  · exact closed_p2_1_1_1_n71_127_191_383
  · exact closed_p2_1_1_1_n71_127_191_443
  · exact closed_p2_1_1_1_n71_127_191_563
  · exact closed_p2_1_1_1_n71_127_191_743
  · exact closed_p2_1_1_1_n71_127_191_751
  · exact closed_p2_1_1_1_n71_127_191_761
  · exact closed_p2_1_1_1_n71_127_191_887
  · exact closed_p2_1_1_1_n71_127_191_991
private theorem closed_p2_1_1_1_n71_127_281 : run true 4 (along [2,1,1,1] [31,47,71,127,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_283 : run true 4 (along [2,1,1,1] [31,47,71,127,283])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_383 : run true 4 (along [2,1,1,1] [31,47,71,127,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_443 : run true 4 (along [2,1,1,1] [31,47,71,127,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_563 : run true 4 (along [2,1,1,1] [31,47,71,127,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_743 : run true 4 (along [2,1,1,1] [31,47,71,127,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_751 : run true 4 (along [2,1,1,1] [31,47,71,127,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127_761 : run true 4 (along [2,1,1,1] [31,47,71,127,761])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_127 : run true 5 (along [2,1,1,1] [31,47,71,127])=true := by
  apply join_verified (ps:=[191,281,283,383,443,563,743,751,761]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n71_127_191
  · exact closed_p2_1_1_1_n71_127_281
  · exact closed_p2_1_1_1_n71_127_283
  · exact closed_p2_1_1_1_n71_127_383
  · exact closed_p2_1_1_1_n71_127_443
  · exact closed_p2_1_1_1_n71_127_563
  · exact closed_p2_1_1_1_n71_127_743
  · exact closed_p2_1_1_1_n71_127_751
  · exact closed_p2_1_1_1_n71_127_761
private theorem closed_p2_1_1_1_n71_191 : run true 3 (along [2,1,1,1] [31,47,71,191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_281 : run true 1 (along [2,1,1,1] [31,47,71,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_283 : run true 1 (along [2,1,1,1] [31,47,71,283])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_383 : run true 1 (along [2,1,1,1] [31,47,71,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_443 : run true 1 (along [2,1,1,1] [31,47,71,443])=true := by decide +kernel
private theorem kept_p2_1_1_1_n71 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47,71]) R) :
    ∃q∈([73] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47,71]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[73,127,191,281,283,383,443]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_127⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_191⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_281⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_283⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_383⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_443⟩
private theorem closed_p1_1_1_1_1_n73_127_191_281 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_383 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_563 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_743 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,743])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_751 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_761 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191_991 : run true 3 (along [1,1,1,1,1] [31,47,73,127,191,991])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_191 : run true 4 (along [1,1,1,1,1] [31,47,73,127,191])=true := by
  apply join_verified (ps:=[281,383,563,743,751,761,991]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n73_127_191_281
  · exact closed_p1_1_1_1_1_n73_127_191_383
  · exact closed_p1_1_1_1_1_n73_127_191_563
  · exact closed_p1_1_1_1_1_n73_127_191_743
  · exact closed_p1_1_1_1_1_n73_127_191_751
  · exact closed_p1_1_1_1_1_n73_127_191_761
  · exact closed_p1_1_1_1_1_n73_127_191_991
private theorem closed_p1_1_1_1_1_n73_127_281 : run true 4 (along [1,1,1,1,1] [31,47,73,127,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_383 : run true 4 (along [1,1,1,1,1] [31,47,73,127,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_563 : run true 4 (along [1,1,1,1,1] [31,47,73,127,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_743 : run true 4 (along [1,1,1,1,1] [31,47,73,127,743])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_751 : run true 4 (along [1,1,1,1,1] [31,47,73,127,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127_761 : run true 4 (along [1,1,1,1,1] [31,47,73,127,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_127 : run true 5 (along [1,1,1,1,1] [31,47,73,127])=true := by
  apply join_verified (ps:=[191,281,383,563,743,751,761]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n73_127_191
  · exact closed_p1_1_1_1_1_n73_127_281
  · exact closed_p1_1_1_1_1_n73_127_383
  · exact closed_p1_1_1_1_1_n73_127_563
  · exact closed_p1_1_1_1_1_n73_127_743
  · exact closed_p1_1_1_1_1_n73_127_751
  · exact closed_p1_1_1_1_1_n73_127_761
private theorem closed_p1_1_1_1_1_n73_191 : run true 5 (along [1,1,1,1,1] [31,47,73,191])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_281 : run true 5 (along [1,1,1,1,1] [31,47,73,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_383 : run true 5 (along [1,1,1,1,1] [31,47,73,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73_563 : run true 5 (along [1,1,1,1,1] [31,47,73,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n73 : run true 6 (along [1,1,1,1,1] [31,47,73])=true := by
  apply join_verified (ps:=[127,191,281,383,563]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n73_127
  · exact closed_p1_1_1_1_1_n73_191
  · exact closed_p1_1_1_1_1_n73_281
  · exact closed_p1_1_1_1_1_n73_383
  · exact closed_p1_1_1_1_1_n73_563
private theorem closed_p1_1_1_1_1_n127 : run true 3 (along [1,1,1,1,1] [31,47,127])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n191 : run true 1 (along [1,1,1,1,1] [31,47,191])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n281 : run true 1 (along [1,1,1,1,1] [31,47,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n383 : run true 1 (along [1,1,1,1,1] [31,47,383])=true := by decide +kernel
private theorem kept_p1_1_1_1_1_nroot {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [1,1,1,1,1] [31,47]) R) :
    ∃q∈([61] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [1,1,1,1,1] [31,47]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[61,73,127,191,281,383]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n73⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n127⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n191⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n281⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n383⟩
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_443 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_487 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_761 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_887 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_1123 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,1123])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_1523 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,1523])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_1531 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,1531])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383_1951 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,281,383,1951])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_383 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,383])=true := by
  apply join_verified (ps:=[443,487,761,887,1123,1523,1531,1951]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_443
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_487
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_761
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_887
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_1123
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_1523
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_1531
  · exact closed_p1_1_1_1_1_n61_127_191_281_383_1951
private theorem closed_p1_1_1_1_1_n61_127_191_281_443 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_487 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_761 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_887 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_1123 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,1123])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281_1523 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,281,1523])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_281 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,281])=true := by
  apply join_verified (ps:=[383,443,487,761,887,1123,1523]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_281_383
  · exact closed_p1_1_1_1_1_n61_127_191_281_443
  · exact closed_p1_1_1_1_1_n61_127_191_281_487
  · exact closed_p1_1_1_1_1_n61_127_191_281_761
  · exact closed_p1_1_1_1_1_n61_127_191_281_887
  · exact closed_p1_1_1_1_1_n61_127_191_281_1123
  · exact closed_p1_1_1_1_1_n61_127_191_281_1523
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_487 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_563 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_751 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_761 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_1523 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,1523])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443_1531 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,443,1531])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_443 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,443])=true := by
  apply join_verified (ps:=[487,563,751,761,1523,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_487
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_563
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_751
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_761
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_1523
  · exact closed_p1_1_1_1_1_n61_127_191_383_443_1531
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_563 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_751 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_761 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_887 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_1523 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,1523])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487_1531 : run true 4 (along [1,1,1,1,1] [31,47,61,127,191,383,487,1531])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_487 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,487])=true := by
  apply join_verified (ps:=[563,751,761,887,1523,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_563
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_751
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_761
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_887
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_1523
  · exact closed_p1_1_1_1_1_n61_127_191_383_487_1531
private theorem closed_p1_1_1_1_1_n61_127_191_383_563 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_751 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_761 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_887 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_1523 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,1523])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383_1531 : run true 5 (along [1,1,1,1,1] [31,47,61,127,191,383,1531])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_383 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,383])=true := by
  apply join_verified (ps:=[443,487,563,751,761,887,1523,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_383_443
  · exact closed_p1_1_1_1_1_n61_127_191_383_487
  · exact closed_p1_1_1_1_1_n61_127_191_383_563
  · exact closed_p1_1_1_1_1_n61_127_191_383_751
  · exact closed_p1_1_1_1_1_n61_127_191_383_761
  · exact closed_p1_1_1_1_1_n61_127_191_383_887
  · exact closed_p1_1_1_1_1_n61_127_191_383_1523
  · exact closed_p1_1_1_1_1_n61_127_191_383_1531
private theorem closed_p1_1_1_1_1_n61_127_191_443 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_487 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_563 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_751 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_761 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191_887 : run true 6 (along [1,1,1,1,1] [31,47,61,127,191,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_191 : run true 7 (along [1,1,1,1,1] [31,47,61,127,191])=true := by
  apply join_verified (ps:=[281,383,443,487,563,751,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191_281
  · exact closed_p1_1_1_1_1_n61_127_191_383
  · exact closed_p1_1_1_1_1_n61_127_191_443
  · exact closed_p1_1_1_1_1_n61_127_191_487
  · exact closed_p1_1_1_1_1_n61_127_191_563
  · exact closed_p1_1_1_1_1_n61_127_191_751
  · exact closed_p1_1_1_1_1_n61_127_191_761
  · exact closed_p1_1_1_1_1_n61_127_191_887
private theorem closed_p1_1_1_1_1_n61_127_281_383 : run true 6 (along [1,1,1,1,1] [31,47,61,127,281,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_281_443 : run true 6 (along [1,1,1,1,1] [31,47,61,127,281,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_281_487 : run true 6 (along [1,1,1,1,1] [31,47,61,127,281,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_281_761 : run true 6 (along [1,1,1,1,1] [31,47,61,127,281,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_281_887 : run true 6 (along [1,1,1,1,1] [31,47,61,127,281,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_281 : run true 7 (along [1,1,1,1,1] [31,47,61,127,281])=true := by
  apply join_verified (ps:=[383,443,487,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_281_383
  · exact closed_p1_1_1_1_1_n61_127_281_443
  · exact closed_p1_1_1_1_1_n61_127_281_487
  · exact closed_p1_1_1_1_1_n61_127_281_761
  · exact closed_p1_1_1_1_1_n61_127_281_887
private theorem closed_p1_1_1_1_1_n61_127_383_443 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383_487 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383_563 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383_751 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383_761 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383_887 : run true 6 (along [1,1,1,1,1] [31,47,61,127,383,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_383 : run true 7 (along [1,1,1,1,1] [31,47,61,127,383])=true := by
  apply join_verified (ps:=[443,487,563,751,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_383_443
  · exact closed_p1_1_1_1_1_n61_127_383_487
  · exact closed_p1_1_1_1_1_n61_127_383_563
  · exact closed_p1_1_1_1_1_n61_127_383_751
  · exact closed_p1_1_1_1_1_n61_127_383_761
  · exact closed_p1_1_1_1_1_n61_127_383_887
private theorem closed_p1_1_1_1_1_n61_127_443 : run true 7 (along [1,1,1,1,1] [31,47,61,127,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_487 : run true 7 (along [1,1,1,1,1] [31,47,61,127,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_563 : run true 7 (along [1,1,1,1,1] [31,47,61,127,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_751 : run true 7 (along [1,1,1,1,1] [31,47,61,127,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_761 : run true 7 (along [1,1,1,1,1] [31,47,61,127,761])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127_887 : run true 7 (along [1,1,1,1,1] [31,47,61,127,887])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_127 : run true 8 (along [1,1,1,1,1] [31,47,61,127])=true := by
  apply join_verified (ps:=[191,281,383,443,487,563,751,761,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_127_191
  · exact closed_p1_1_1_1_1_n61_127_281
  · exact closed_p1_1_1_1_1_n61_127_383
  · exact closed_p1_1_1_1_1_n61_127_443
  · exact closed_p1_1_1_1_1_n61_127_487
  · exact closed_p1_1_1_1_1_n61_127_563
  · exact closed_p1_1_1_1_1_n61_127_751
  · exact closed_p1_1_1_1_1_n61_127_761
  · exact closed_p1_1_1_1_1_n61_127_887
private theorem closed_p1_1_1_1_1_n61_191_281 : run true 3 (along [1,1,1,1,1] [31,47,61,191,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191_383 : run true 3 (along [1,1,1,1,1] [31,47,61,191,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191_443 : run true 3 (along [1,1,1,1,1] [31,47,61,191,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191_487 : run true 3 (along [1,1,1,1,1] [31,47,61,191,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191_563 : run true 3 (along [1,1,1,1,1] [31,47,61,191,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191_751 : run true 3 (along [1,1,1,1,1] [31,47,61,191,751])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_191 : run true 4 (along [1,1,1,1,1] [31,47,61,191])=true := by
  apply join_verified (ps:=[281,383,443,487,563,751]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p1_1_1_1_1_n61_191_281
  · exact closed_p1_1_1_1_1_n61_191_383
  · exact closed_p1_1_1_1_1_n61_191_443
  · exact closed_p1_1_1_1_1_n61_191_487
  · exact closed_p1_1_1_1_1_n61_191_563
  · exact closed_p1_1_1_1_1_n61_191_751
private theorem closed_p1_1_1_1_1_n61_281 : run true 1 (along [1,1,1,1,1] [31,47,61,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_383 : run true 1 (along [1,1,1,1,1] [31,47,61,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_443 : run true 1 (along [1,1,1,1,1] [31,47,61,443])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_487 : run true 1 (along [1,1,1,1,1] [31,47,61,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_563 : run true 1 (along [1,1,1,1,1] [31,47,61,563])=true := by decide +kernel
private theorem kept_p1_1_1_1_1_n61 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [1,1,1,1,1] [31,47,61]) R) :
    ∃q∈([73] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [1,1,1,1,1] [31,47,61]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[73,127,191,281,383,443,487,563]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_127⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_191⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_281⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_383⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_443⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_487⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_563⟩
def stems : List ℕ → List (ℕ×ℕ)
  | [3,1,1] => [(53,61),(53,73),(61,73)]
  | [2,2,1] => [(61,71)]
  | [2,1,1,1] => [(61,71),(61,73),(71,73)]
  | [1,1,1,1,1] => [(61,73)]
  | _ => []
/-- The first two members of R, in increasing order. -/
def FirstTwo (R : Finset ℕ) (i j : ℕ) := i∈R ∧ (∀p∈R,i≤p) ∧ j∈R.erase i ∧ (∀p∈R.erase i,j≤p)

theorem profiles_and_stems {a : ℕ} {R : Finset ℕ} {parts : List ℕ}
    (ha : 262≤a) (budget : (∑r∈R,cost r)=4) (allowed : parts∈jobs true)
    (real : Realizes true a (along parts [31,47]) R) :
    ∃ij∈stems parts, FirstTwo R ij.1 ij.2 := by
  rw [job_names.1] at allowed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have sum := real.state.total
    rw [budget] at sum
    exact (by decide +kernel : ¬(4 = (along [5] [31,47]).parts.sum)) sum |>.elim
  · exact (ElevenReplayCap.closed_of_replay ha _ _ _ closed_p4_1_nroot real).elim
  · have sum := real.state.total
    rw [budget] at sum
    exact (by decide +kernel : ¬(4 = (along [3,2] [31,47]).parts.sum)) sum |>.elim
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p3_1_1_nroot ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p3_1_1_n53 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact ⟨(53,61),by decide,pm,pl,qm,ql⟩
      · exact ⟨(53,73),by decide,pm,pl,qm,ql⟩
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p3_1_1_n61 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(61,73),by decide,pm,pl,qm,ql⟩
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p2_2_1_nroot ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p2_2_1_n61 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(61,71),by decide,pm,pl,qm,ql⟩
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p2_1_1_1_nroot ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p2_1_1_1_n61 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact ⟨(61,71),by decide,pm,pl,qm,ql⟩
      · exact ⟨(61,73),by decide,pm,pl,qm,ql⟩
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p2_1_1_1_n71 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(71,73),by decide,pm,pl,qm,ql⟩
  · obtain ⟨p,hp,pm,pl,next⟩ := kept_p1_1_1_1_1_nroot ha real
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · obtain ⟨q,hq,qm,ql,_⟩ := kept_p1_1_1_1_1_n61 ha next
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl
      · exact ⟨(61,73),by decide,pm,pl,qm,ql⟩
theorem stems_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    ∃ij∈stems profile, FirstTwo R ij.1 ij.2 := by
  have b : (∑r∈R,cost r)=4 := by
    change (∑r∈R,cost r)+cost 47=5 at budget
    rw [show cost 47=1 by decide +kernel] at budget
    omega
  obtain ⟨jobs,run⟩ := live_from_h4 pr bal unused budget
  exact profiles_and_stems ha b jobs run

end OMA.FortySeven


#print axioms OMA.FortySeven.stems_from_h4
