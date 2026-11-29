import FortySevenH4Remaining


/-!
# The first three residual primes of the q = 47 branch

The two remaining profiles from `remaining_profiles_from_h4` admit exactly
four and two possible ordered triples of leading residual primes, respectively.
Two further subtrees are excluded by finite interval certificates. Each
possible triple contains 73 or 127.
-/



/- Third residual primes in the two large ternary profiles. -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000
private theorem closed_p2_1_1_1_n61_71_283_383_443_487_751 : run true 6 (along [2,1,1,1] [31,47,61,71,283,383,443,487,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_443_487_1531 : run true 6 (along [2,1,1,1] [31,47,61,71,283,383,443,487,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_443_487 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,443,487])=true := by
  apply join_verified (ps:=[751,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact closed_p2_1_1_1_n61_71_283_383_443_487_751
  · exact closed_p2_1_1_1_n61_71_283_383_443_487_1531
private theorem closed_p2_1_1_1_n61_71_283_383_443_751 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,443,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_443_1531 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,443,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_443_1951 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,443,1951])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_443 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,443])=true := by
  apply join_verified (ps:=[487,751,1531,1951]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_71_283_383_443_487
  · exact closed_p2_1_1_1_n61_71_283_383_443_751
  · exact closed_p2_1_1_1_n61_71_283_383_443_1531
  · exact closed_p2_1_1_1_n61_71_283_383_443_1951
private theorem closed_p2_1_1_1_n61_71_283_383_487_563 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487_751 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487_887 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487_1531 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487_1697 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,1697])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487_2297 : run true 7 (along [2,1,1,1] [31,47,61,71,283,383,487,2297])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_487 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,487])=true := by
  apply join_verified (ps:=[563,751,887,1531,1697,2297]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_71_283_383_487_563
  · exact closed_p2_1_1_1_n61_71_283_383_487_751
  · exact closed_p2_1_1_1_n61_71_283_383_487_887
  · exact closed_p2_1_1_1_n61_71_283_383_487_1531
  · exact closed_p2_1_1_1_n61_71_283_383_487_1697
  · exact closed_p2_1_1_1_n61_71_283_383_487_2297
private theorem closed_p2_1_1_1_n61_71_283_383_563 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_751 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_887 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_1531 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_1697 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,1697])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383_1951 : run true 8 (along [2,1,1,1] [31,47,61,71,283,383,1951])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_383 : run true 9 (along [2,1,1,1] [31,47,61,71,283,383])=true := by
  apply join_verified (ps:=[443,487,563,751,887,1531,1697,1951]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_71_283_383_443
  · exact closed_p2_1_1_1_n61_71_283_383_487
  · exact closed_p2_1_1_1_n61_71_283_383_563
  · exact closed_p2_1_1_1_n61_71_283_383_751
  · exact closed_p2_1_1_1_n61_71_283_383_887
  · exact closed_p2_1_1_1_n61_71_283_383_1531
  · exact closed_p2_1_1_1_n61_71_283_383_1697
  · exact closed_p2_1_1_1_n61_71_283_383_1951
private theorem closed_p2_1_1_1_n61_71_283_443 : run true 9 (along [2,1,1,1] [31,47,61,71,283,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_487 : run true 9 (along [2,1,1,1] [31,47,61,71,283,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_563 : run true 9 (along [2,1,1,1] [31,47,61,71,283,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_751 : run true 9 (along [2,1,1,1] [31,47,61,71,283,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283_887 : run true 9 (along [2,1,1,1] [31,47,61,71,283,887])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_283 : run true 10 (along [2,1,1,1] [31,47,61,71,283])=true := by
  apply join_verified (ps:=[383,443,487,563,751,887]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_71_283_383
  · exact closed_p2_1_1_1_n61_71_283_443
  · exact closed_p2_1_1_1_n61_71_283_487
  · exact closed_p2_1_1_1_n61_71_283_563
  · exact closed_p2_1_1_1_n61_71_283_751
  · exact closed_p2_1_1_1_n61_71_283_887
private theorem closed_p2_1_1_1_n61_71_383 : run true 4 (along [2,1,1,1] [31,47,61,71,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_443 : run true 2 (along [2,1,1,1] [31,47,61,71,443])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_487 : run true 2 (along [2,1,1,1] [31,47,61,71,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_563 : run true 1 (along [2,1,1,1] [31,47,61,71,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_751 : run true 1 (along [2,1,1,1] [31,47,61,71,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_71_887 : run true 1 (along [2,1,1,1] [31,47,61,71,887])=true := by decide +kernel
private theorem kept_p2_1_1_1_n61_71 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47,61,71]) R) :
    ∃q∈([73,127,191,281] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47,61,71]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[73,127,191,281,283,383,443,487,563,751,887]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_283⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_383⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_443⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_487⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_563⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_751⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_71_887⟩
private theorem closed_p2_1_1_1_n61_73_191_281 : run true 15 (along [2,1,1,1] [31,47,61,73,191,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_9343 : run true 5 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,8191,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_12241 : run true 5 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,8191,12241])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_15583 : run true 5 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,8191,15583])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_16381 : run true 5 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,8191,16381])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191 : run true 6 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,8191])=true := by
  apply join_verified (ps:=[9343,12241,15583,16381]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_9343
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_12241
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_15583
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191_16381
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_9343 : run true 6 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_12241 : run true 6 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,12241])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_15583 : run true 6 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121,15583])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,6121])=true := by
  apply join_verified (ps:=[8191,9343,12241,15583]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_9343
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_12241
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121_15583
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_8191 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_9343 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_15583 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007,15583])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6007])=true := by
  apply join_verified (ps:=[6121,8191,9343,15583]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_6121
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_9343
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007_15583
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_8191 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6121,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_9343 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6121,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_12241 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6121,12241])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_15583 : run true 7 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6121,15583])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,6121])=true := by
  apply join_verified (ps:=[8191,9343,12241,15583]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_9343
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_12241
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121_15583
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_8191 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_9343 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_15583 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603,15583])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603 : run true 9 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,4603])=true := by
  apply join_verified (ps:=[6007,6121,8191,9343,15583]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6007
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_6121
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_9343
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603_15583
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_6121 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,6007,6121])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_8191 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,6007,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_9343 : run true 8 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,6007,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007 : run true 9 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,6007])=true := by
  apply join_verified (ps:=[6121,8191,9343]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_6121
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007_9343
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6121 : run true 9 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,6121])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_8191 : run true 9 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_9343 : run true 9 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061 : run true 10 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,3061])=true := by
  apply join_verified (ps:=[4603,6007,6121,8191,9343]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_4603
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6007
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_6121
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061_9343
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_4603 : run true 10 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,4603])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_6007 : run true 10 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,6007])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_8191 : run true 10 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,8191])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_9343 : run true 10 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531,9343])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531 : run true 11 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,1531])=true := by
  apply join_verified (ps:=[3061,4603,6007,8191,9343]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_3061
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_4603
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_6007
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_8191
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531_9343
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_4603 : run true 11 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,4603])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151_6007 : run true 11 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151,6007])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1151 : run true 12 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1151])=true := by
  apply join_verified (ps:=[1531,4603,6007]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_1531
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_4603
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151_6007
private theorem closed_p2_1_1_1_n61_73_191_383_487_751_1531 : run true 12 (along [2,1,1,1] [31,47,61,73,191,383,487,751,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_751 : run true 13 (along [2,1,1,1] [31,47,61,73,191,383,487,751])=true := by
  apply join_verified (ps:=[1151,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1151
  · exact closed_p2_1_1_1_n61_73_191_383_487_751_1531
private theorem closed_p2_1_1_1_n61_73_191_383_487_1151 : run true 13 (along [2,1,1,1] [31,47,61,73,191,383,487,1151])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487_1531 : run true 13 (along [2,1,1,1] [31,47,61,73,191,383,487,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_487 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,487])=true := by
  apply join_verified (ps:=[751,1151,1531]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487_751
  · exact closed_p2_1_1_1_n61_73_191_383_487_1151
  · exact closed_p2_1_1_1_n61_73_191_383_487_1531
private theorem closed_p2_1_1_1_n61_73_191_383_751 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_1097 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,1097])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_1151 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,1151])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_1531 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,1531])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383_1951 : run true 14 (along [2,1,1,1] [31,47,61,73,191,383,1951])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_383 : run true 15 (along [2,1,1,1] [31,47,61,73,191,383])=true := by
  apply join_verified (ps:=[487,751,1097,1151,1531,1951]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_383_487
  · exact closed_p2_1_1_1_n61_73_191_383_751
  · exact closed_p2_1_1_1_n61_73_191_383_1097
  · exact closed_p2_1_1_1_n61_73_191_383_1151
  · exact closed_p2_1_1_1_n61_73_191_383_1531
  · exact closed_p2_1_1_1_n61_73_191_383_1951
private theorem closed_p2_1_1_1_n61_73_191_487 : run true 15 (along [2,1,1,1] [31,47,61,73,191,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_563 : run true 15 (along [2,1,1,1] [31,47,61,73,191,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_751 : run true 15 (along [2,1,1,1] [31,47,61,73,191,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_1097 : run true 15 (along [2,1,1,1] [31,47,61,73,191,1097])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191_1151 : run true 15 (along [2,1,1,1] [31,47,61,73,191,1151])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_191 : run true 16 (along [2,1,1,1] [31,47,61,73,191])=true := by
  apply join_verified (ps:=[281,383,487,563,751,1097,1151]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_191_281
  · exact closed_p2_1_1_1_n61_73_191_383
  · exact closed_p2_1_1_1_n61_73_191_487
  · exact closed_p2_1_1_1_n61_73_191_563
  · exact closed_p2_1_1_1_n61_73_191_751
  · exact closed_p2_1_1_1_n61_73_191_1097
  · exact closed_p2_1_1_1_n61_73_191_1151
private theorem closed_p2_1_1_1_n61_73_281_383 : run true 4 (along [2,1,1,1] [31,47,61,73,281,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_281_487 : run true 4 (along [2,1,1,1] [31,47,61,73,281,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_281_1097 : run true 4 (along [2,1,1,1] [31,47,61,73,281,1097])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_281_1123 : run true 4 (along [2,1,1,1] [31,47,61,73,281,1123])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_281_1151 : run true 4 (along [2,1,1,1] [31,47,61,73,281,1151])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_281 : run true 5 (along [2,1,1,1] [31,47,61,73,281])=true := by
  apply join_verified (ps:=[383,487,1097,1123,1151]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n61_73_281_383
  · exact closed_p2_1_1_1_n61_73_281_487
  · exact closed_p2_1_1_1_n61_73_281_1097
  · exact closed_p2_1_1_1_n61_73_281_1123
  · exact closed_p2_1_1_1_n61_73_281_1151
private theorem closed_p2_1_1_1_n61_73_383 : run true 3 (along [2,1,1,1] [31,47,61,73,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_487 : run true 1 (along [2,1,1,1] [31,47,61,73,487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_563 : run true 1 (along [2,1,1,1] [31,47,61,73,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_751 : run true 1 (along [2,1,1,1] [31,47,61,73,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n61_73_1097 : run true 1 (along [2,1,1,1] [31,47,61,73,1097])=true := by decide +kernel
private theorem kept_p2_1_1_1_n61_73 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47,61,73]) R) :
    ∃q∈([127] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47,61,73]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[127,191,281,383,487,563,751,1097]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_191⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_281⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_383⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_487⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_563⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_751⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n61_73_1097⟩
private theorem closed_p2_1_1_1_n71_73_191_281 : run true 6 (along [2,1,1,1] [31,47,71,73,191,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_383 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_563 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_743 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_751 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_991 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,991])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_1487 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,1487])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283_1697 : run true 5 (along [2,1,1,1] [31,47,71,73,191,283,1697])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_283 : run true 6 (along [2,1,1,1] [31,47,71,73,191,283])=true := by
  apply join_verified (ps:=[383,563,743,751,991,1487,1697]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n71_73_191_283_383
  · exact closed_p2_1_1_1_n71_73_191_283_563
  · exact closed_p2_1_1_1_n71_73_191_283_743
  · exact closed_p2_1_1_1_n71_73_191_283_751
  · exact closed_p2_1_1_1_n71_73_191_283_991
  · exact closed_p2_1_1_1_n71_73_191_283_1487
  · exact closed_p2_1_1_1_n71_73_191_283_1697
private theorem closed_p2_1_1_1_n71_73_191_383 : run true 6 (along [2,1,1,1] [31,47,71,73,191,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_563 : run true 6 (along [2,1,1,1] [31,47,71,73,191,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_743 : run true 6 (along [2,1,1,1] [31,47,71,73,191,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_751 : run true 6 (along [2,1,1,1] [31,47,71,73,191,751])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191_991 : run true 6 (along [2,1,1,1] [31,47,71,73,191,991])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_191 : run true 7 (along [2,1,1,1] [31,47,71,73,191])=true := by
  apply join_verified (ps:=[281,283,383,563,743,751,991]) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_p2_1_1_1_n71_73_191_281
  · exact closed_p2_1_1_1_n71_73_191_283
  · exact closed_p2_1_1_1_n71_73_191_383
  · exact closed_p2_1_1_1_n71_73_191_563
  · exact closed_p2_1_1_1_n71_73_191_743
  · exact closed_p2_1_1_1_n71_73_191_751
  · exact closed_p2_1_1_1_n71_73_191_991
private theorem closed_p2_1_1_1_n71_73_281 : run true 4 (along [2,1,1,1] [31,47,71,73,281])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_283 : run true 3 (along [2,1,1,1] [31,47,71,73,283])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_383 : run true 1 (along [2,1,1,1] [31,47,71,73,383])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_563 : run true 1 (along [2,1,1,1] [31,47,71,73,563])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_743 : run true 1 (along [2,1,1,1] [31,47,71,73,743])=true := by decide +kernel
private theorem closed_p2_1_1_1_n71_73_751 : run true 1 (along [2,1,1,1] [31,47,71,73,751])=true := by decide +kernel
private theorem kept_p2_1_1_1_n71_73 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [2,1,1,1] [31,47,71,73]) R) :
    ∃q∈([127] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [2,1,1,1] [31,47,71,73]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[127,191,281,283,383,563,743,751]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_191⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_281⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_283⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_383⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_563⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_743⟩
  · exact Or.inr ⟨_,closed_p2_1_1_1_n71_73_751⟩
private theorem closed_p1_1_1_1_1_n61_73_281 : run true 4 (along [1,1,1,1,1] [31,47,61,73,281])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_73_383 : run true 3 (along [1,1,1,1,1] [31,47,61,73,383])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_73_487 : run true 1 (along [1,1,1,1,1] [31,47,61,73,487])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_73_563 : run true 1 (along [1,1,1,1,1] [31,47,61,73,563])=true := by decide +kernel
private theorem closed_p1_1_1_1_1_n61_73_751 : run true 1 (along [1,1,1,1,1] [31,47,61,73,751])=true := by decide +kernel
private theorem kept_p1_1_1_1_1_n61_73 {a : ℕ} {R : Finset ℕ} (ha : 262≤a) (r : Realizes true a (along [1,1,1,1,1] [31,47,61,73]) R) :
    ∃q∈([127,191] : List ℕ), q∈R ∧ (∀p∈R,q≤p) ∧ Realizes true a (after (along [1,1,1,1,1] [31,47,61,73]) q) (R.erase q) := by
  apply next_kept r ha (ps:=[127,191,281,383,487,563,751]) (by decide +kernel) (by decide +kernel)
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_73_281⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_73_383⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_73_487⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_73_563⟩
  · exact Or.inr ⟨_,closed_p1_1_1_1_1_n61_73_751⟩
def thirdChoices : List ℕ → ℕ → ℕ → List ℕ
  | [2,1,1,1],61,71 => [73,127,191,281]
  | [2,1,1,1],61,73 => [127]
  | [2,1,1,1],71,73 => [127]
  | [1,1,1,1,1],61,73 => [127,191]
  | _,_,_ => []

private theorem get_third {a i j : ℕ} {R : Finset ℕ} {s : Node} {L : List ℕ}
    (real : Realizes true a s R) (two : FirstTwo R i j)
    (hi : i+1<2^128) (hj : j+1<2^128)
    (step : ∀ S, Realizes true a (after (after s i) j) S →
      ∃p∈L,p∈S ∧ (∀t∈S,p≤t) ∧ Realizes true a (after (after (after s i) j) p) (S.erase p)) :
    ∃p∈L,Begins R [i,j,p] := by
  obtain ⟨im,il,jm,jl⟩ := two
  have mid := after_realizes real im il hi
  have rest := after_realizes mid jm jl hj
  obtain ⟨p,hp,pm,pl,_⟩:=step _ rest
  exact ⟨p,hp,im,il,jm,jl,pm,pl,trivial⟩

theorem three_for_remaining {a : ℕ} {R : Finset ℕ} {parts : List ℕ} (ha : 262≤a)
    (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (r : Realizes true a (along parts [31,47]) R)
    (order : ∃ij∈stems parts, FirstTwo R ij.1 ij.2) :
    ∃i j p, p∈thirdChoices parts i j ∧ Begins R [i,j,p] := by
  obtain ⟨⟨i,j⟩,mem,two⟩:=order
  rcases shape with rfl|rfl
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have low := get_third r two (by decide) (by decide) (L:=[73,127,191,281]) (fun _ next => kept_p2_1_1_1_n61_71 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,71,p,hp,st⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127]) (fun _ next => kept_p2_1_1_1_n61_73 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,73,p,hp,st⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127]) (fun _ next => kept_p2_1_1_1_n71_73 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨71,73,p,hp,st⟩
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩
    · have low := get_third r two (by decide) (by decide) (L:=[127,191]) (fun _ next => kept_p1_1_1_1_1_n61_73 ha next)
      obtain ⟨p,hp,st⟩:=low
      exact ⟨61,73,p,hp,st⟩
end OMA.FortySeven

namespace OMA.FortySeven191
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
def s40 : Node := ⟨[47,61,191,283,443],[],17643483891301,45,563⟩
private def k40 : List Node := []
private def d40 : Table := #[[⟨590756460276030336161,20521,[15607,16381],[3,0,0,3]⟩,⟨72122629749240671,15527,[],[]⟩,⟨73856850618827831273,16913,[15607,16381],[3,0,0]⟩]]
#time private theorem w40 : replay k40 2 s40 (.wnd 15606 [751,1951,6007,8191,11467] [3,23,3,0,41,47,3,19,3,0,3,3,7,3,19,3,5,3,31,3,5,7,3,5,3,17,3,0,3,37,0,3,31,3,53,3,0] d40 (k40.map fun t => (t,.exit)))=true := by decide +kernel
theorem x40 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s40 U) : False := by
  apply replay_sound ha k40 _ 2 w40 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s39 : Node := ⟨[15607,83101,216211,262111],[],18889559761756958364479,75,499423⟩
private def k39 : List Node := []
private def d39 : Table := #[[]]
#time private theorem w39 : replay k39 2 s39 (.wnd 8182546302 [499423,524221,524287,1048573,1729687,3459373,16777183,27675007,55350013,63926143,2147477503,2147483647] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,9241,5,5,3,7,3,5,3,5,3,83,3,5,3,17,0,3,5,3,4951,3,5,3,5,3,19,3,5,3,17,3,5,3,7,3,5,3,10007,3,5,3,29,0,3,5,3,13,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,0,3,0,3,5,3,0,3,5,3,7,3,5,3,59,17,3,41,3,1447,3,29,3,17,3,43,3,37,5,3,7,3,5,3,0,3,5,3,13,3,5,0,3,13,3,137,3,761,3,41,3,5197,3,71,3,3,0,3,7,3,0,3,13,3,7,3,4153,3,25717,11,3,89,3,7,3,53,3,19,3,7,3,13,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,19,3061,419,3] d39 (k39.map fun t => (t,.exit)))=true := by decide +kernel
theorem x39 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s39 U) : False := by
  apply replay_sound ha k39 _ 2 w39 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s38 : Node := ⟨[8191,15607,83101,216211],[],590300994649409013599,70,499423⟩
private def k38 : List Node := []
private def d38 : Table := #[[],[],[],[],[],[⟨20282458022394510444429342983567,23458228,[2096893,3459373],[7,3,47,3,0,3,5,5,3,7,3,0,3,5,3,7,3,5,89,3,7,3]⟩,⟨2535308718560028200304744543851,4721182,[2096893],[7,3,5,3,0,3,7,3,89]⟩,⟨10141238682654570256318374538373,4190493,[2096893,3459373],[7,0,0,3,7,89]⟩,⟨1267655568212877410588651054969,3572311,[2096893],[7,0,3,3,89]⟩,⟨158456854434638503472584449551,4190350,[3459373],[7,0,5,7,89,3]⟩,⟨19807118255596316255086010603,3572206,[],[7,5,3,89,3]⟩,⟨79228502775651592278392523269,3259845,[],[7,3,89,3]⟩,⟨9903568572595161100305156857,2873081,[],[7,3,89,3]⟩,⟨19342914630068207406093179,2286483,[2096893],[7,0]⟩,⟨2417865726620872557566087,2059601,[],[]⟩,⟨151116664681084200596987,1934854,[],[]⟩,⟨633828082318017240908425835303,3189413,[2096893],[7,5,0,89]⟩,⟨79228556094866195834305084259,2818229,[2096893],[7,5,0,89]⟩,⟨316914343392654879711909286157,2620156,[2096893],[7,0,3]⟩,⟨39614315826660721967264377121,2364334,[2096893],[7,0,3]⟩,⟨4951786616077759982412955559,2620100,[],[7,5,3]⟩,⟨618973684862514757616544227,2364289,[],[7,5,3]⟩,⟨2475895669241493484859271821,2223289,[],[7,3,3]⟩]]
#time private theorem w38 : replay k38 2 s38 (.wnd 2096892 [499423,524287,1048447,1048573,1729687] [0,3,0,5,3,3,0,11,3,0,3,5,3,0] d38 (k38.map fun t => (t,.exit)))=true := by decide +kernel
theorem x38 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s38 U) : False := by
  apply replay_sound ha k38 _ 2 w38 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s37 : Node := ⟨[8191,15607,83101,131071,216211],[],77371341669692688821434529,87,499423⟩
private def k37 : List Node := []
private def d37 : Table := #[[],[⟨2535301568268191697786713602319,96501061,[67108351],[3,0,3]⟩,⟨1267650807036543661039233783941,85814304,[67108351],[3,0,3]⟩,⟨9903522287823744416648341793,70254094,[67108351],[3,0]⟩,⟨316912655646155863798861639319,793826979,[],[3,7,3,233,3,5,3,5,3,0,3,19,3,7,7,3,5,3,7,3,7,3]⟩,⟨39614083136370448445688286847,295118066,[],[3,7,3,229,3,5,3,3,19,7,3,3,7,7]⟩]]
#time private theorem w37 : replay k37 2 s37 (.wnd 67108350 [1048447,1729687,2096893,3459373,4194271,27675007,33554167,55350013] [3,7,3,47,3,31,17,0,7,3,0,3,5,3,7,3,5,3,7,3,5,0,3,5,3,13,0,3,5,3,29,3,0,3,7,3,0,3,13,3,0,3,71,3,3,89,3,7,3,53,3,5,3,59,3,5,3,0,3,7,3,1531,3,11] d37 (k37.map fun t => (t,.exit)))=true := by decide +kernel
theorem x37 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s37 U) : False := by
  apply replay_sound ha k37 _ 2 w37 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s36 : Node := ⟨[191,283,15607,83101,262111],[],4722411782019642249817,73,499423⟩
private def k36 : List Node := []
private def d36 : Table := #[[],[⟨649037818739084788521484899570139,58387864,[4636663],[47,3,31,7,3,5,0,3,5,3,3,1447,3,3,5,3,3,7,3,53,3,5,3,11,3]⟩,⟨324519218855776895380258459392841,7805666,[4636663],[0,3,3]⟩,⟨316913544226040092879846763239,5670760,[],[3,3]⟩,⟨324519528419350336984124879604649,5326756,[4636663],[0,3]⟩,⟨20282472447326006800757704045651,5163919,[4636663],[0]⟩]]
#time private theorem w36 : replay k36 2 s36 (.wnd 4636662 [499423,524221,524287,579583,1048573] [0,3,7,3,5,3,5,3,0,3,5,17,3,41,5,3,7,0,3,13,3,11,3,89,0,3,5,3,0,3,5,5,3,7,47,3,13] d36 (k36.map fun t => (t,.exit)))=true := by decide +kernel
theorem x36 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s36 U) : False := by
  apply replay_sound ha k36 _ 2 w36 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s35 : Node := ⟨[191,283,15607,83101,131071,262111],[],618971234681096529325764007,90,499423⟩
private def k35 : List Node := []
private def d35 : Table := #[[],[⟨5192296860235133391677175612950981,171009609264,[10892214271,68718952447],[3,7,3,31,3,223,3,11,3,0,3,3,17,3,5,3,13,3,13,3,131,3,0,13,3,61,3,0,3,151,3,3,0,3,7,3,0,3,1117,3,19]⟩,⟨162259276988661019710449904395861,14246869039,[10892214271],[3,7,13,3,3,17,3,13,13,3,3,0]⟩],[⟨348449143907192944254535844702824911985067,30947131383,[10892214271],[3,7,3,0,3,5,13,3,7,3,17,3,3,13,3,13,3,61,3,0,3,1117]⟩,⟨680564737268803742582167799360222498237,2780306333,[],[]⟩,⟨664614001456795382553756546610812187,2983394302,[],[]⟩],[⟨11692013130298621781828903846902909402788609490523,5910393201,[],[3,0,11,5,3,3]⟩,⟨11417981576297807474327412948369214723709122573,5931397018,[],[3,0,11,5,3,3,3,3,5,5]⟩,⟨91343852734366914479307143407876809834968550323,3642957459,[],[]⟩,⟨89202981215128312161922940433783191506512373,3813851467,[],[5,11]⟩],[⟨5444517888009147564805136719582623859109,4412566131,[],[3,5,3]⟩,⟨5316912001750766987017439648223414259,4570959056,[],[3,5,3,3,5,5]⟩,⟨42535296071740896697644162972234642509,2882024017,[],[]⟩,⟨41538375083667546159397105962587659,3085646123,[],[]⟩,⟨1461501644009607480447602902936054877245443830339,3501281738,[],[]⟩,⟨1427247699695702261059301282265912444970805989,3675451427,[],[5]⟩]]
#time private theorem w35 : replay k35 2 s35 (.wnd 3204439086 [524221,524287,579583,1048573,4194271,4636663,16777183,33554167,47694991,55350271,67108351,188140663,400504843,442802167,536866807,593492863,1073733343,1186985983,1312175911,1526239711,2147477503,2147483647,2261391871,3052479487] [0,3,7,3,47,3,31,3,7,3,233,3,0,17,7,5,5,5,3,29,3,1619,3,5,3,3313,5,3,11,3,31,3,0,3,7,7,3,0,3,19,2017,3,7,3,0,3,17,3,5,3,0,3,5,3,19,3,5,3,17,5,3,13,3,5,3,0,3,5,7,3,0,3,229,3,7,3,31,5,3,7,3,5,3,13,3,5,3,0,5,3,0,3,5,3,7,3,5,3,0,3,0,3,5,3,0,3,5,3,7,3,5,3,17,3,41,3,1447,3,29,3,17,3,43,3,0,3,13,3,137,3,761,3,41,3,5197,3,71,3,13,3,0,3,71,3,0,3,11,3,8941,3,11,3,89,3,7,3,53,3,19,3,7,3,13,3,5,3,59,3,5,3,7,3,5,3,89,419,0,3,5,3,167,3,5,3,14401,3,5,3,31,11,5,11,3,73,53,3,0,3,17,3,11,3,5,3,7,3,5,3,167,3,5,5,3,2459,3,5,3,5,3,0,3,5,3,59,11,3,13,3,19,3,191,3,0,5,3,7,3,5,3,11,3,5,3,17,3,3,3,23,3,7,3,3,13,3,43,3,7,3,11,3,0,3,5,3,3,1487,3,5,3,109,3,37,3,5,3,17,3,3,113,3,5,3,7,3,3,11,3,0,3,7,3,47,3,0,47,3,13,3,19,3,0,3,53,3,23,3,3] d35 (k35.map fun t => (t,.exit)))=true := by decide +kernel
theorem x35 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s35 U) : False := by
  apply replay_sound ha k35 _ 2 w35 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s34 : Node := ⟨[191,283,8191,15607,83101,131071],[],19342924880195267164320967,85,499423⟩
private def k34 : List Node := []
private def d34 : Table := #[[],[⟨47890485652326484628841371007337535542055778180415529,2864929554132,[1099503239167],[3,7,3,0,461,3,1063,3,5,3,13,3,1511,3,5,3,41,3,17,3,3,5,3,17,11,3,0,3,5,3]⟩,⟨5846006550036908800682429838835770935434548032681,131132036212,[68718952447],[3,7,5,3,3,0]⟩,⟨50216813883373962848599005943873778762610099059376229369733,12889108245404,[1099500093463,1099503239167,8796067856383],[3,7,3,0,3,431,461,3,1063,3,7,3,5,3,13,3,5,3,5,3,7,3,5,3,41,3,17,3,0,3,11,3,5,3,17,3,5,3,13,3,5,3,0,211,11,3,0,3,311,3,5,3,17,3,5,3,0,3,5,3]⟩,⟨6129982164211509849384555855363531548785226040408402437,147521929952,[68718952447,137422045183],[3,223,7,17,3,3,3,3,5,0,0,3]⟩,⟨24519928660889902905640515182550345463336073685392672693,62731483295,[],[]⟩],[],[⟨365375409368310910924912961811927665950006100699,164282050118,[68718952447],[3,223,3,5,3,3,3,13,0,3,3,19]⟩,⟨44601490406598076209063827554324045899550811,74828203088,[68718952447],[3,5,0]⟩,⟨383123885253786492159012540320035620143159947384147823,184814778252,[68718952447],[3,223,3,17,3,3,3,13,3,5,0,3,3,23,5,19,3]⟩,⟨46768052404589046666735920672429896530411458078447,84181203965,[68718952447],[3,17,3,3,0]⟩,⟨3213876089145099577485493385966077941682161334582515658602503,92246873672,[68718952447],[3,7,17,5,3,0]⟩]]
#time private theorem w34 : replay k34 2 s34 (.wnd 68718952446 [499423,524287,579583,1048447,1048573,2096893,4194271,4636663,16777183,33554167,47694991,55350271,63926143,67108351,188140663,442802167,536866807,593421001,593492863,1073733343,1186985983,1312175911,1526239711,1770992491,2147205121,2147477503,2147483647,2261391871,3052479487,3204439087,4747365751,6104946751,6408105007,8182546303,8588877823,10497405031,10892214271,16253225983,20994814591,21781769311,25632420031,48164009983] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,7,3,31,139,34961,163,5,3,17,3,139,3,5,3,7,5,3,7,151,3,5,13,3,7,367,3,11,97,3,5,3,157,3,5,3,7,3,43,3,9241,3,5,3,5,3,29,3,11,3,67,3,373,23,3,17,3,7,17,3,11,3,4111,7,3,1259,3,271,5,3,7,3,5,5,3,17,3,5,3,5,3,11,3,5,3,2251,3,6089,3,147163,3,29,3,5,3,59,3,5,1619,3,5,3,571,3,5,5,3,11,3,5,3,7,3,31,3,0,3,7,3,761,3,11,3,5,3,7,3,5,3,0,3,5,3,7,3,0,3,19,3,7,3,246839,3,2017,3,7,3,0,3,13,3,7,3,17,3,5,3,0,3,5,3,17,3,5,5,3,19,3,5,3,17,3,5,3,33773,5,3,13,3,5,3,0,3,5,3,17,3,5,7,3,0,3,229,3,7,3,31,3,43,3,7,3,5,3,7,3,5,3,13,3,5,3,21407,3,5,3,7,5,3,7,3,5,3,13,3,5,3,0,3,5,3,7,0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,5,3,0,3,5,3,7,3,5,3,0,3,5,3,17,3,0,3,5,3,0,3,5,3,7,3,5,3,59,3,5,3,5,3,7,3,5,3,0,3,5,3,13,3,5,3,7,3,5,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,3,61,3,11,3,89,3,7,3,53,3,19,3,7,3,13,3,0,3,7,1117,3,0,3,5,3,59,3,5,3,7,3,5,3,89,3,5,3,16661,3,7,7,3,7,3,109,3,7,3,13,7,3,149,83,3,5,3,11,419,3,5,3,7,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,3,7,3,11,7,5,3,5,3,7,11,3,5,5,3,1117,1447,3,5,3,5,3,7,3,0,3,13,3,53,3,7,3,13,3,0,3,7,3,5,3,281,3,5,3,977,0,3,5,3,167,3,5,3,14401,3,5,3,31,3,5,3,11,5,439,5,3,5,3,11,3,10739,3,11,11,3,0,3,7,5,3,619,3,5,61,3,0,3,67,3,11,3,73,3,701,3,821,0,3,17,3,11,3,29,53,3,0,3,11,3,0,3,17,3,11,3,9257,3,109,3,13,3,88177,3,19,3,11,3,5,3,2459,3,5,3,4691,3,5,3,5,3,0,3,5,3,59,3,5,3,0,11,3,13,3,19,3,191,3,0,3,11,3,89,5,3,41,3,5,3,19,3,5,3,773,3,5,3,5,3,7,3,5,3,11,3,5,3,17,3,5,3,7,3,5,3,1181,3,7,3,11,3,7,3,11,3,3,31,3,11,3,11,3,449,3,37,3,23,3,5,3,7,3,7,3,0,3,0,3,3,7,3,0,3,43,3,7,3,7,3,23,3,11,3,7,3,13,3,43,3,7,3,31,3,3,7,3,11,3,13,3,7,3,3,7,3,47,3,0,3,7,3,3,37,3,5,3,17,3,5,3,19,3,3,113,3,5,3,7,3,5,3,0,3,5,3,11,3,0,3,7,3,47,3,0,3,7,3,17,3,7,3,5,3,11369,3,5,3,61,3,5,3,7,3,3,47,3,13,3,19,3,0,3,53,3,23,3,37,3,13,3,509,3,3,3,3,103,3,3,23,3,3,37,3,5,3,1619,3,0,3,3041,3,13,3] d34 (k34.map fun t => (t,.exit)))=true := by decide +kernel
theorem x34 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s34 U) : False := by
  apply replay_sound ha k34 _ 2 w34 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s33 : Node := ⟨[37,15607,143743,216211,262111],[],1208937962080679260765289,81,499423⟩
private def k33 : List Node := []
private def d33 : Table := #[[],[⟨309487229469864694594502921,1952032,[1729687],[0]⟩,⟨38685937325316785958171521,1740944,[1729687],[0]⟩,⟨9671495286232669077187889,1526001,[],[]⟩],[],[⟨618973278191002819664283131,2659353,[1729687],[7,5,3,3,0,3]⟩,⟨77371727056914402111237731,2282346,[1729687],[7,3,3,0]⟩,⟨19342953673993750801425779,1926588,[1729687],[0]⟩,⟨2417871311848399200177179,1720677,[],[]⟩],[],[⟨324519643102926295313328009902597,4766022,[1729687],[7,3,5,3,3,5,3,41,3,7,0,3,3]⟩,⟨40564990663488481139694496272797,3785458,[1729687],[7,3,3,3,0,3,3,3]⟩,⟨324519952666904432405041711381733,3711430,[1729687],[7,5,5,3,13,0,3,3]⟩,⟨40565029359019398202517786289533,3088439,[1729687],[7,5,3,13,0,3,3]⟩,⟨10141259152877161626427117394573,2985411,[1729687],[7,5,3,3,0,5,3,3]⟩,⟨1267658496475061671463292646373,2568631,[1729687],[7,3,3,0,3,5,3,3]⟩,⟨10141268826770848512274136332397,2534331,[1729687],[7,5,5,13,0,5,3,3]⟩,⟨1267659705712824094498441382597,2227511,[1729687],[7,5,13,0,5]⟩],[],[⟨649038667232574399623836355522063,26628672,[1729687,9199543],[7,3,47,3,5,3,0,3,5,3,7,3,3,41,3,1447,3,7,3,5,0,3,7,3,3,7,3,5,7]⟩,⟨81129903955249905364986881307863,4888438,[1729687],[7,3,5,3,3,41,3,7,0,3,3,5,3,7]⟩,⟨162260131077066951134868152942327,3039122,[1729687],[7,5,3,3,13,0,3]⟩,⟨20282534022478361759651872230527,2608293,[1729687],[7,3,3,13,0,3,3]⟩,⟨20282498962800649259103433363367,3631638,[1729687],[7,5,5,3,0,3,5,3,3]⟩,⟨2535314575078811494527385115567,3032987,[1729687],[7,5,3,0,3,5,3,3]⟩,⟨5070639249133067372471606760143,2201742,[1729687],[7,3,13,0,5]⟩,⟨633830457325393087588851073943,1966430,[1729687],[0]⟩]]
#time private theorem w33 : replay k33 2 s33 (.wnd 1729686 [499423,524221,524287,1048573,1149943] [0,3,0,17,5,0,3,3,3,0,0,3,3,5,223] d33 (k33.map fun t => (t,.exit)))=true := by decide +kernel
theorem x33 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s33 U) : False := by
  apply replay_sound ha k33 _ 2 w33 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s32 : Node := ⟨[37,15607,131071,143743,216211,262111],[],158456707627876711387767194519,98,499423⟩
private def k32 : List Node := []
private def d32 : Table := #[[],[⟨21778074128380303818248027225742923369891,131716901,[],[]⟩],[⟨85070593653404146090501322372284094039,619284101,[],[3,233,3,7,3,83,5,3,13,3,11,3]⟩,⟨664614023313811672525846615259319479,366014983,[],[3,3,5,13,3,5,11]⟩,⟨41538379296678108426113611148966129,131319977,[],[]⟩],[⟨5316912357855158745112196749207559573,198648774,[],[13]⟩,⟨41538378445530445125715916210985653,162565380,[],[13]⟩,⟨42535299019671227730346821207207044921,215740420,[],[3,3,0]⟩,⟨332307028789477625245949853219941081,178161318,[147829207],[3,0,3,0]⟩,⟨348449169374031709334645880055150845876113,217381712,[],[13]⟩],[⟨42535297595180606676346159668692741021,344203689,[],[3,3,5,5,13,3,11]⟩,⟨332307017660644474172653089679093181,248594367,[],[5,13]⟩,⟨5316912535916491683545280445542680273,153896830,[],[]⟩,⟨41538379836634630468339605534378353,133769417,[],[]⟩,⟨43556147469838525615692814248221319083369,154730196,[],[]⟩],[⟨10633824523590678356794048020555014207,267128139,[],[3,3,13]⟩,⟨83076755390126186042307508597376927,205723959,[],[13]⟩,⟨332307024469825577644821536201516633,182274405,[],[13]⟩,⟨2596148669282201171813380107640313,151432677,[],[]⟩],[⟨21267649894074900490735971269549718419,173479267,[],[3,3,0]⟩,⟨166153517396608286343582952898508659,148322438,[147829207],[0]⟩,⟨174224587834704088941375498376982495842907,174538938,[],[13]⟩]]
#time private theorem w32 : replay k32 2 s32 (.wnd 147829206 [499423,524221,524287,1048573,1149943,1729687,3459373,4194271,9199543,16777183,19396213,27675007,33554167,55350013,63926143,67108351,127996837] [0,3,7,3,47,3,31,3,7,31,5,5,17,3,0,3,5,3,5,3,19,5,3,23,3,7,3,0,3,229,5,3,7,3,5,0,3,5,3,13,3,5,3,0,3,5,3,7,5,3,7,3,5,3,13,0,3,5,3,0,3,5,3,17,3,41,3,1447,3,29,3,5,3,7,3,5,3,0,3,0,3,13,3,137,3,761,3,41,3,0,3,7,3,0,3,13,3,0,3,5,3,23,3,5,3,3,13,3,0,3,71,3,0,3,0,3,5,3,59,3,5,3,7,3,5,3,7,3,5,3,61,0,761,29,73,3,151,3,31,3,0,3,5,7,3,5,3,191,3,61,3,19,3,5,3,223,3,7,3,311,3,3637] d32 (k32.map fun t => (t,.exit)))=true := by decide +kernel
theorem x32 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s32 U) : False := by
  apply replay_sound ha k32 _ 2 w32 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s31 : Node := ⟨[37,8191,15607,131071,143743,216211],[],4951791005260893831152454839,93,499423⟩
private def k31 : List Node := []
private def d31 : Table := #[[],[],[⟨47890485737803634452205873282169413965226014292627009,10053445543,[],[7,3,3,3,3,3]⟩,⟨22300745248843161250021790402099119670374847,7091908647,[],[]⟩,⟨187072209978423740434565843896047298613670138172931,8416815080,[8182546303,8191795231],[0,0]⟩,⟨2993155353319951399017147709406436784387224743190047,813084655145,[],[3,223,3,7,17,3,5,3,7,3,5,3,3,7,3,0,3,7,3,5,7,3,5,3,0,3,5,3,29,3,5,3,0,13,3,29]⟩,⟨44601490409389392890729272762075255004510489,57885736541,[37844276983],[7,3,31,5,3,0,761,3,11,3,5,3,3,5,3,3,5,3,3,5,3]⟩,⟨1393796575588056805825421826556259119391201,32800381559,[],[7,3,3,5,761,3,3,5,3,5,3,5,3,5]⟩,⟨5986310712599610701581742781381819565713443440068347,17687045843,[8191795231],[7,3,3,5,3,59,0,3,3,5,3,5,3,7,3]⟩,⟨2787593153951318867287161596430922468260101,10786357393,[8191795231],[7,3,0,3,3,3,3]⟩]]
#time private theorem w31 : replay k31 2 s31 (.wnd 8182546302 [499423,524287,1048447,1048573,1149943,1729687,2096893,3459373,4194271,9199543,16777183,27675007,33554167,55350013,63926143,67108351,77585077,127996837,147829207,155170303,255993601,310377607,536866807,1073733343,1361532511,2147205121,2147477503,2147483647,4486794001,4730534623,4730544127,4966041727] [0,3,7,3,47,3,31,3,7,3,233,3,0,3,9241,5,11,1741,3,5,3,29,3,5,13,3,5,3,11,3,131,3,5,3,7,3,5,71,3,5,3,0,13,3,5,3,102559,61,3,5,3,13,3,31,3,0,3,7,3,5,3,7,3,5,3,5,3,83,3,5,3,17,17,3,5,3,0,3,5,0,3,5,3,4951,3,5,3,5,3,19,3,5,3,17,3,5,3,23,3,5,3,163,3,5,7,3,0,3,229,3,7,3,31,3,5,3,7,3,5,3,10007,3,5,3,29,5,3,7,3,5,3,13,3,5,3,21407,0,3,5,3,13,3,5,3,7,3,5,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,7,3,5,3,13,3,5,3,0,3,0,3,5,3,29,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,7,3,5,3,59,5,3,7,3,5,3,0,3,5,3,13,3,5,3,0,3,7,3,0,3,13,3,7,3,4153,3,25717,3,0,3,5,3,23,3,5,3,11,3,5,3,19,3,13,3,0,3,71,3,0,3,11,3,8941,3,13,0,3,5,3,59,3,5,3,7,3,5,3,89,3,3061,0,83,3,3,0,3,7,3,1531,3,11,3,7,3,19,3,33601,5,67,3,5,3,0,3,7,3,5,3,281,3,3,5,3,7,3,5,3,61,3,5,3,29,3,5,31,7,131,7297,15601,3,8233,3,67,3,677,19,3,18143,3,13,3,5,3,17,0,3,367,3,7,11,3,79,3,7,3,0,3,17,3,7,3,761,3,7,3,0,3,17,29,3,0,3,7,3,0,0,3,23,3,7,3,13,73,3,67,3,7,3,13,3,31,3,0,3,7,3,41,3,7,3,5,3,9181,3,5,3,11,191,3,61,3,6203,3,47,3,11,3,19,3,5,3,157,3,5,3,11,3,223,3,7,3,311,3,3637,3,7,3,347,3,0,11,3,5,3,7,3,5,3,0,3,5,3,17,3] d31 (k31.map fun t => (t,.exit)))=true := by decide +kernel
theorem x31 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s31 U) : False := by
  apply replay_sound ha k31 _ 2 w31 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s30 : Node := ⟨[37,1123,15607,131071,216211,262111],[],1237951640539751827139148059,91,499423⟩
private def k30 : List Node := []
private def d30 : Table := #[[],[⟨2535313140200124312976789472441,2972794,[1729687],[7,11,3,3,0,3]⟩,⟨79228595218113420436571183561,2929621,[1729687],[7,3,3,0,3,29,3,3]⟩,⟨79228694271395871140553705569,2085919,[1729687],[0,5]⟩,⟨2475898558074209943782257649,2143694,[1729687],[7,3,0,3,5]⟩],[],[⟨1267658988272111921877718110131,2115778,[1729687],[7,3,13,0,3]⟩,⟨39614373176990099107151582051,2171248,[1729687],[7,3,13,0,3]⟩,⟨39614422703725801103965068779,1624273,[],[]⟩,⟨1237951640539751827139148059,1707336,[],[]⟩],[],[⟨2658460905359064951231011067485876693,138501280,[1729687,4194271,27675007,63926143,67108351],[7,3,47,3,31,3,7,11,3,53,3,7,3,5,3,7,3,5,3,13,3,41,3,1447,3,29,3,3,7,3,5,3,0,3,0,3,7,3,0,3,13,3,0,3,71,3,0,3]⟩,⟨83076965773642843607436755660108453,27687576,[1729687,4194271,27675007],[7,3,47,3,5,3,7,3,3,41,3,1447,3,7,3,5,0,3,7,3,0,3,0,3,71,29,3,5,3,3,7,3,5,7,19,3,3,67,3,1061]⟩,⟨664617127984220743185503194806251597,3397306,[1729687],[7,11,3,3,13,0,3]⟩,⟨20769300869844608090591181498772637,3295678,[1729687],[7,3,3,13,0,3,29,3,3]⟩,⟨83077069638240382789463820709603037,4155132,[1729687],[7,11,5,3,0,3,3,5,3]⟩,⟨2596160378735548543381593249784877,3910710,[1729687],[7,5,3,0,3,3,5,29,3,3,3]⟩,⟨20769326836068289083394534014935573,2383822,[1729687],[7,3,13,0,3,5]⟩,⟨649041951763664866195302518408933,2411578,[1729687],[7,3,13,0,3,5,29,3]⟩],[],[⟨1329231720336102575677662022137674567,22840564,[1729687,4194271,16777183],[7,3,47,3,11,3,53,3,3,5,3,0,3,41,3,1447,3,7,3,5,0,3,7,3,3,0,3,71]⟩,⟨41538522501119030860428596115646007,20258192,[1729687,4194271,16777183],[7,3,47,3,3,5,3,0,3,41,3,1447,3,7,3,5,0,3,7,3,3,0,3,71,29,3,5,3,3,7,3,5,7,19,3,3,67,3]⟩,⟨1329232988309453214259084511894393063,4259916,[1729687,4194271],[7,3,11,5,3,3,7,13,3,0,3,3,0]⟩,⟨41538562125316039191083255845963223,3992877,[1729687],[7,5,3,13,0,3,3,29,3,3]⟩,⟨41538574433467327092667480631654303,3330328,[1729687],[7,11,3,3,0,3,5]⟩,⟨1298081427317053308795768516021263,3239498,[1729687],[7,3,3,0,3,5,29,3,3,3]⟩,⟨41538614057713874440987964064802367,2778627,[1729687],[7,11,5,13,0,3,5]⟩,⟨1298082665575689192638777897669807,2764840,[1729687],[7,5,13,0,3,5,29,3,3,3]⟩]]
#time private theorem w30 : replay k30 2 s30 (.wnd 1729686 [499423,524221,524287,1048573,1329631] [0,3,0,17,5,0,3,3,3,13,0,3,5,3,3,5,223,3,0] d30 (k30.map fun t => (t,.exit)))=true := by decide +kernel
theorem x30 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s30 U) : False := by
  apply replay_sound ha k30 _ 2 w30 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s29 : Node := ⟨[37,1123,8191,15607,131071,216211],[],38686136360782673051099579,86,499423⟩
private def k29 : List Node := []
private def d29 : Table := #[[],[],[],[],[],[⟨5316947167017337288897811916486300551,2417903,[1729687,2096893],[7,5,0,3,0,3]⟩,⟨166154723932231861088522291479306871,2442537,[1729687,2096893],[7,5,0,3,0,3,29,3]⟩,⟨2658476118833899704822045881649492269,2113335,[1729687,2096893],[7,0,3,3,0,3]⟩,⟨83077441195088988324626026640788349,2162668,[1729687,2096893],[7,0,3,3,0,3]⟩,⟨41538689361540459110820077131165703,2113303,[1729687],[7,5,3,0,3,3]⟩,⟨1298085018822039811431656621180663,2162638,[1729687],[7,5,3,0,3,3]⟩,⟨20769364488017489183713986321283757,1876887,[1729687],[0]⟩,⟨649043128387962294104529636895997,1940317,[1729687],[0]⟩,⟨5070650462120746279846812683987,1477058,[],[]⟩,⟨158457946115560729761802269827,1563969,[],[]⟩,⟨166154931662417596041488178519214559,1856236,[1729687],[0]⟩,⟨5192345519550246296242999227343439,1920681,[1729687],[0]⟩,⟨83077545060280909555942898254392821,1671322,[],[]⟩,⟨2596175235685488735565719636025541,1743284,[1729687],[0]⟩,⟨1298086641715663766671877233900127,1671302,[],[]⟩,⟨40565238062234969829210638850767,1743264,[1729687],[0]⟩]]
#time private theorem w29 : replay k29 2 s29 (.wnd 1729686 [499423,524287,1048447,1048573,1329631] [0,3,0,5,3,3,13,0,3,3,0,5,3,3,5,223,11,3,3,0] d29 (k29.map fun t => (t,.exit)))=true := by decide +kernel
theorem x29 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s29 U) : False := by
  apply replay_sound ha k29 _ 2 w29 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s28 : Node := ⟨[37,191,283,15607,143743,262111],[],302235888388412042320447,79,499423⟩
private def k28 : List Node := []
private def d28 : Table := #[[],[⟨20282569797527059838276664440449,2279029,[1149943],[7,5,3,3,0,3,3,3,5,13,71]⟩,⟨39614439123911713115881995313,1771138,[1149943],[5,0,3,5]⟩,⟨5070656957865339359211430730521,1672966,[1149943],[0,3,3,5,13]⟩,⟨633831575297903426345971054441,1818111,[1149943],[0,3,3,3,5,223,13,71]⟩,⟨1237953701385178709429822617,1449798,[1149943],[5,0,5,223]⟩,⟨158458347215495384432060196289,1410480,[1149943],[0,3,5,223,13]⟩],[],[⟨10141294570274143642293438386731,2033492,[1149943],[3,0,3,3,3,5,13,71]⟩,⟨10141304244201615695041852182859,1835672,[1149943],[0,3,3,3,5,13,71]⟩,⟨19807257346057527333923947483,1462348,[1149943],[5,0,5]⟩,⟨316916089884263559798554918179,1658367,[1149943],[0,3,3,5,223,13]⟩,⟨316916392195102380452078072131,1524396,[1149943],[0,3,5,223,13]⟩,⟨618978031448130801145624147,1236133,[1149943],[5,0,5,223]⟩],[],[⟨41538631275477476757059731471338349,2916048,[1149943],[7,5,5,3,3,3,0,3,3,5,3,71]⟩,⟨19343021227446310212333013,1487114,[1149943],[0,3,5,13]⟩,⟨10384687532192462833320984654019621,1992477,[1149943],[5,0,3,5,71]⟩,⟨1298084826522560994882957390975541,2201827,[1149943],[7,5,5,3,0,5,3,5,223,71]⟩,⟨604470623693251138781917,1253783,[1149943],[0,3,5,223]⟩,⟨324522135173846153340235847158189,1630987,[1149943],[5,0,3,5,223]⟩],[],[⟨20769335444958300334386423676666831,2525817,[1149943],[7,5,3,3,3,3,0,3,3,5,3,71]⟩,⟨20769355257127579609114635384091759,2227637,[1149943],[7,5,5,3,13,0,3,5,71]⟩,⟨9671529063023381009278183,1263159,[1149943],[0,3,5]⟩,⟨649043032238131190030833410399079,1971804,[1149943],[5,0,3,5,223,71]⟩,⟨649043651369660858549670548692231,1785254,[1149943],[5,0,3,5,223]⟩,⟨302235888388412042320447,1090740,[],[]⟩]]
#time private theorem w28 : replay k28 2 s28 (.wnd 1149942 [499423,524221,524287,579583,1048573] [0,3,0,17,5,0,3,3,0,3,0,5,47,3,3,3] d28 (k28.map fun t => (t,.exit)))=true := by decide +kernel
theorem x28 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s28 U) : False := by
  apply replay_sound ha k28 _ 2 w28 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s27 : Node := ⟨[283,524221,1149943,16777183,33554167,63926143,115785727],[],182687704789536489919086774220448262424199690753,158,1757114431⟩
private def k27 : List Node := []
private def d27 : Table := #[[⟨1645504557419639369316441862685648333201769080732595443798985671,334338908351,[274842779647],[3,11,5,79,3,0,3,7,3,41]⟩,⟨6427752177436740881922203174155549365374924021204948441822789,288686069106,[274842779647],[3,5,79,3,0]⟩]]
#time private theorem w27 : replay k27 2 s27 (.wnd 274842779646 [2147483647,8182546303,10413883807,37681332223,41655535231] [0,3,7,3,31,3,223,37,3,5,3,86837,3,5,3,5,3,7,3,5,9241,3,5,3,17,3,3,1613,3,5,3,7,3,5,5,3,0,3,5,3,11,3,3,5,3,17,3,5,3,17,3,5,3,33773,3,5,13,3,5,3,0,3,5,3,37,3,73,3,17,3,31,3,5,3,11,3,5,41,3,617,439,3,17,11,3,43,3,10739,3,11,3,7,103,3,0,3,0,3,11,3,5,3,127,3,5,3] d27 (k27.map fun t => (t,.exit)))=true := by decide +kernel
theorem x27 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s27 U) : False := by
  apply replay_sound ha k27 _ 2 w27 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s26 : Node := ⟨[191,1149943,4194271,16777183,63926143,310339423,593492863],[],46768052429550148902506389273027070262262925183191,166,1757114431⟩
private def k26 : List Node := []
private def d26 : Table := #[[]]
#time private theorem w26 : replay k26 2 s26 (.wnd 820332299262 [2147483647,8182546303,37681332223,137437872127,781433172031] [0,3,7,3,31,3,223,3,7,11,3,5,3,11,3,5,3,7,3,5,3,9241,3,5,3,17,3,5,3,3,11,3,5,3,37,3,5,3,31,3,5,3,10837,3,5,3,7,5,3,0,3,5,3,11,3,5,17,3,5,3,33773,3,5,3,17,31,3,43,3,7,3,0,3,19,13,3,5,3,0,3,5,3,7,5,3,7,3,5,3,17,3,3,89,3,11,3,3,7,3,852211,3,0,3,31,3,11,3,73,3,23,3,5,3,7,3,5,3,19,3,7,3,433,3,11,3] d26 (k26.map fun t => (t,.exit)))=true := by decide +kernel
theorem x26 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s26 U) : False := by
  apply replay_sound ha k26 _ 2 w26 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s25 : Node := ⟨[37,191,283,143743,499423,524221,1048573,33554167],[],680564734175379152832528190837787300983,130,1757114431⟩
private def k25 : List Node := []
private def d25 : Table := #[[],[⟨11150372599270572413286883981375865579501443,33912051338386,[19292858875903],[3,3,5,5,5,17,3,0,13,3,7,3,5,3,3,13,3,17,3,11,3,479,3,41,3]⟩,⟨98079714615452142059408710570436888817442951179754950781,50075978723464,[19292858875903],[3,7,5,3,3,5,3,17,3,5,3,17,3,0,3,0,3,13,3,7,7,3,5,5,3,3,13,3,13,3,11,3,479,3,41,3]⟩,⟨11692013098652755315769856492002358284391991669111,38043631913274,[19292858875903],[3,7,3,5,17,3,5,3,3,5,17,3,0,5,3,3,0,13,3,3,17,7,3,5,3,3,13,3,13,3,11,17,3,3,479,3,41,3]⟩],[⟨11417981541651326310245559793970092307065227413,43827877256189,[19292858875903],[3,7,7,3,3,5,3,5,3,17,3,3,0,3,7,3,5]⟩,⟨178405961588301973734494446761038878066636397,43827771965514,[19292858875903],[3,7,7,3,3,5,3,5,3,17,3,0,3,0,3,13,3,7,7,3,5]⟩,⟨100433627766207689665904671747640134482395208287206696529771,309064518341888,[19292858875903,70359751589887],[3,7,3,2351,3,5,3,19,3,5,7,3,5,3,89,3,5,3,23,3,17,3,5,3,19,17,3,0,3,0,3,0,3,5,3,11,7,3,5,3,53,3]⟩,⟨11972621413018597087873640510462957758599319054388801,49880961099578,[19292858875903],[3,7,7,3,3,5,3,17,3,3,5,17,3,5,3,3,0,3,3,17,3,7,3,5]⟩]]
#time private theorem w25 : replay k25 2 s25 (.wnd 9199372606470 [2147477503,2147483647,3204439087,4063327123,4966041727,5206946431,6104946751,7410286591,9461069311,28113830911,29641061563,32767361023,41835665863,102529240063,112455323647,224910647293,226714714111,237098867647,237128492437,274842779647,301450057477,334685326903,449821294591,574308482311,602900114953,635655159511,1149921576091,1405389809023,1640672812291,1813717712887,2424784715701,2810428462591,3793581882367,3794036771023,3995306090011,4823200919623,4861864581631,6562658198527,6562691249167,8388444422143,8773754222647,8796067856383] [0,3,7,3,31,3,223,3,7,3,13367,3,431,2399,5,7,67,10979,3089,3,62141,3,5,3,5701,3,31,3,7,5,3,0,7,3,13,3,7,3,107,3,5,3,13,3,0,3,5,3,13,3,5,3,7,7,3,5,3,23,17,3,5,3,439,7,3,0,3,73,5,3,47,3,5,0,3,5,3,7,3,5,3,97,3,5,3,5,3,0,3,5,3,48197,5,3,17,3,5,3,53,3,5,3,7,3,5,3,5843,3,233,3,47,3,17,3,1229,3,313,3,7,3,29,3,229,3,7,23,3,7,3,73,3,13,3,7,3,13,3,7,3,577,3,80177,3,7,3,17,3,7,3,13,3,337,3,7,3,53,3,5,3,109,3,5,3,41,3,5,3,29,3,5,3,941,3,5,3,7,97,3,5,3,168409,3,5,3,101749,3,5,9241,3,5,3,17,3,5,3,7,3,5,3,5,3,29,3,5,3,1511,3,5,3,11,3,3,5,3,17,3,5,3,79,3,5,3,17,3,0,3,5,3,7,3,5,3,13,3,5,3,0,3,37,3,73,3,17,3,0,3,1423,3,41,3,5,3,17,3,3,5,3,7,3,5,3,41,3,5,3,13,3,269,3,7,3,5,3,13,3,5,3,19,3,5,3,29,3,5,3,13,3,5,0,3,37,3,11,5,3,13,3,5,3,11,3,0,3,263,3,23,31,3,5,3,11,3,5,3,149,3,5,3,5,5,3,5,3,5,3,11,3,11,3,1237,3,349,23,3,31,13,3,2339,11,3,43,3,7,3,18289,3,0,73,3,701,3,821,3,13,3,11,3,368399,3,3,5,3,127,3,5,3,41,3,5,3,7,3,19,3,11,3,9679,3,1129,3,13,3,53,3,0,3,7,3,28351,3,13,3,7,3,47,5,3,7,3,5,3,17,3,5,3,3209,3,3,7,3,7,3,7,3,7,3,3,11,3,3,11,3,3,6397,3,3,7,3,59,3,0,3,0,3,11,3,293,3,13,3,2143,3,0,0,3,43,3,7,3,56957,3,11,3,7,3,3,19,3,5,3,0,3,5,3,11,3,5,3,0,3,7,3,34061,3,2237,3,7,3,59,3,733,3,0,3,0,3,0,3,2207,3,97,37,3,13,3,509,3,0,3,2083,3,19,3,3,41,3,5,3,59,3,5,3,3,7,3,83,3,129461,3,7,3,5,3,47,3,5,3,37,3,5,3,67,3,5,3,7,3,5,3,5,3,7,3,5,3,1439,3,5,3,73,7,13,29,3,0,3,2609,3,0,8501,3,5,23,3,5,3,47,3,5,3,7,149,3,5,3,7,254911,3,5,3,7,31,3,29,3,128467,7,3,23,3,491,0,3,139,3,4079,3,198571,3,0,3,7,3,367,3,25469,3,31,3,15601,3,1759,3,47,3,13,3,16451,3,1021,3,3,0,3,19,3,7,3,245899,3,971,3,7,5,3,13,3,5,3,31,3,5,3,642701,3,41,3,0,3,7,3,17,3,96323,3,7,3,11,3,401,3,523,3,46993,3,157,3,11,3,1051,5,3,13,3,80449,3,197033,3,11,3,29,3,43,7,3,5,3,5,3,29,3,5,3,0,3,5,11,3,661,3,7,3,269,3,0,3,5,3,0,3,5,3,40771,3,5,3,5,3,139,3,5,3,47,3,5,3,7,3,3,0,3,7,3,23,3,11,3,7,3,5861,3,5,3,0,3,3,0,3,5,3,344479,3,5,3,7,3,11,3,352853,3,0,3,61,3,0,3,3,23,3,5,3,11,3,5,3,7,3,0,3,5,3,19,3,5,3,1301,3,5,3,17,3,5,3,0,3,5,3,17,3,5,3,0,3,31,3,3169,3,3,0,3,3,0,3,7] d25 (k25.map fun t => (t,.exit)))=true := by decide +kernel
theorem x25 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s25 U) : False := by
  apply replay_sound ha k25 _ 2 w25 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s24 : Node := ⟨[37,191,283,15607,131071,143743,262111],[],39614360126957554798983308737,96,499423⟩
private def k24 : List Node := [s25,s26,s27]
private def d24 : Table := #[[],[⟨11417981618929161642580576878859916107094530963,2659416750,[2147483647],[0,5,3,5,17,13,31,103,3]⟩,⟨356811925923845927289177036900123902237279947,2337743915,[2147483647],[0,5,3,17,3]⟩,⟨356811926166411066223763244891373658179086877,2386764834,[2147483647],[0,5,5,17,13,3,31,3,3,61,17]⟩,⟨11150372703085021647427979041111931443431013,2148026170,[2147483647],[0,5,3,17,3,3,61,17]⟩,⟨365375410221496264329537493369724843150194379791,29599349340,[2147483647,8182546303],[0,3,7,3,31,3,5,3,5,3,0,3,17,3,5,3,5,3,17,3,31,3,43,3,13,3,5,3,5,3,7,3,3,3,31,3,3,11,3,449,3,23,3,5,3,19,3,7,3]⟩,⟨1461501643132807222891690210281369058612781884819,20152026876,[2147483647,7410286591,8182546303,19864184671],[0,3,7,3,3,11,3,5,5,3,0,3,17,3,5,3,31,3,43,3,13,3,5,3,71,3,13,3,5,3,7,3,31,23,3,5,19,3,7,109,3,5,3,5,3,7,131,3,97,3,677,3,0,3,17,3,5,3,17,3,3,2683,3,5,61,3,0,3,3,3,0,3]⟩,⟨365375411130481539164139444271735474654470399799,3658315199,[2147483647],[0,1741,5,17,5,31,71,5,3,11,23,109]⟩,⟨1427247700846554177494859169109093049079980679,3155845592,[2147483647,3052479487],[0,3,17,3,5,31,89,3,0]⟩,⟨44601490723314163581845710845426221000360041,2734166555,[2147483647],[0,17,3,5,31,3,89,3,3,3,0,3,5,3,61,283]⟩],[],[],[],[⟨5575186317489576832257748332720394462038617,19981715968,[2147477503,2147483647,4730534623],[0,3,7,3,3,5,3,571,3,0,3,5,31,3,43,3,0,3,5,3,3,37,3,73,3,19,3,5]⟩,⟨696898293728922237351476777952601791809771,1776997061,[],[19]⟩,⟨22300745384883433206694381032052678366975739,1914711811,[],[3]⟩,⟨696898294400409564674025975707033657065781,1805870677,[],[3]⟩,⟨1393796580389355327223720041956233004008307,16274378136,[2147477503,2147483647,4965421303,8182546303],[0,3,7,3,0,3,17,3,7,5,3,0,31,3,43,0,3,5,31,3,5,5,3,619,73,3,701]⟩,⟨43556143207342495975603028157033132347453,12987706028,[2147477503,2147483647,4966041727,8182546303],[0,3,7,17,3,5,3,0,31,3,43,0,3,5,3,37,3,31,3,5,5,3,619,73,3,701,3,5,3,3,5,3,11,131,3,3,17,3,3,0,3,5,3,13,3,13,3,11]⟩,⟨348449146838974783277515709047261809528449,1791550437,[],[]⟩,⟨10889035775915848527304219434426168416213,22760689932,[2147483647,9461069311,20827765351],[0,3,7,3,3313,3,5,3,5,3,13,31,3,43,3,3,59,3,5,3,5,3,7,31,3,5,3,13,3,0,5,3,619,3,3,0,3,109,3,19,3,11,3,5,3,7,0,3,0,3,3,17,3,5,13,3,19,3,41,3,0,3,3,13,3,0,11,3,5,3]⟩,⟨89202981296144792313769472311616932032881789,2842996620,[2147483647],[0,5,17,31,13,3]⟩,⟨730750820190053456222214454035985172087745663377,30675581292,[2147483647,4965421303],[0,3,7,3,5,3,17,3,3,0,3,5,3,5,3,571,3,17,3,5,3,13,3,5,3,3,5,3,7]⟩,⟨22835963152206986468713371137751163673936459513,21208345772,[2147483647,4965421303],[0,3,7,3,3,0,3,5,3,5,3,571,3,5,3,17,17,3,5,3,13,3,5,3,3,5,3,7]⟩,⟨22835963167731155287841932346839317088795209983,19472657372,[2147483647,9461069311],[0,3,7,3,5,3,17,3,3,5,3,571,17,3,5,3,13,3,5,3,3,37,3,73,3,5,3,7,3,5,3,3,677,3,3,17,3,5,3,13,41,3,0,3]⟩,⟨713623849656217852621143076087326430137122327,3888678212,[2147483647],[0,3,5,3,17,13,3,3,3,0,3,3,5,41]⟩,⟨91343852810121543105646184867244480923449115459,3064329489,[2147483647],[0,1741,5,19,17,3,3]⟩,⟨2854495402974775225606969653310276444245362171,2600484105,[2147483647],[0,19,3,17,3,3]⟩,⟨45671926401720226612143139573895347259190614921,3107865199,[2147483647],[0,1741,5,5,17,31]⟩,⟨1427247701382995583310012878278283402863344049,2631770114,[2147483647],[0,5,3,17,31]⟩,⟨22835963154841673578306181275138434273754251833,22980768980,[2147483647,4730544127,19864184671],[0,3,7,3,3,11,3,5,3313,3,5,17,3,5,3,3,5,3,13,31,3,43,3,89,3,5,3,3,5,3,7,3,677,3,0,0,3,0,3,3,17,3,5,3,0,3,7]⟩,⟨748288846745041260668062072575336117623538205422569,1419967103,[],[]⟩],[],[⟨87112286284482703515228042852795290539219,17781925968,[2147483647,4965421303,6104946751],[0,3,7,3,3,0,3,3,5,3,31,3,43,3,3,59,3,5,3,5,3,7,31,3,5,13,3,5,3,619,3,0,3,3,19,3,5,3,7,3,31,3,23,3,5,3,13,3,3,0,3,3,37,3,13]⟩,⟨2722258950776030860353170651376256148701,3533445646,[2147483647],[0,3,31,3,3,3,31,5,3,3,3,5,3,23,3,3,3,3,3,0,3,13,5,41,3,61,17]⟩,⟨22300745379717785239764654706139507750963653,2215462798,[2147483647],[0,17,31,3,3]⟩,⟨11417981628939029265958861713885181736970884017,2354456300,[2147483647],[0,5,5,17,3,3]⟩,⟨356811926236654290811076229265993471926363673,2098780982,[],[5,3]⟩,⟨46768052545900263885292449701878535669153780062399,22254109344,[2147483647,8182546303],[0,3,7,3,1741,3,0,3,3,11,3,5,5,3,0,3,17,3,5,3,31,3,43,3,71,3,13,3,5,3,7,3,31,23,3,5,109,3,5]⟩,⟨182687705400541070698050329742825129415676155279,17915970112,[2147483647,3052479487,4965421303],[0,3,7,3,3,0,3,3,11,3,17,3,5,3,3,5,3,31,3,43,3,89,3,5,3,5,3,7,3,31,3,31,3,23,3,5,0,3,7]⟩,⟨5708990802964904672312813278412116290697513441,3552458999,[2147483647,3052479487],[0,3,17,3,31,3,89,5,3,23,3,0,3,3,0,3,5,3,61,283,3]⟩],[],[],[],[⟨696898291260033777885255724292496519559121,2929719880,[2147477503,2147483647],[0,3,19,31,0,3,3]⟩,⟨2787593179405775878691517343684037196430307,1507344474,[],[]⟩,⟨713623846440473064117239433078145285104276107,522005893716,[37681332223,274842779647],[7,3,31,3,223,3,3,5,3,7,3,5,3,0,3,13,3,7,3,17,3,5,3,79,5,3,0,3,5,3,5,3,0,3,5,3,3,73,3,17,3,0]⟩,⟨91343852730042602312707756579269005761298269001,3682652159,[2147483647],[0,5,3,19,3,17,13,3]⟩,⟨2854495400472308323497021444789147203784435569,3032586194,[2147483647],[0,3,19,3,17,13,3]⟩,⟨2854495402412829430270457462691735639856852679,3022245178,[2147483647],[0,5,19,17,13,3,3,3,3,3,5,41]⟩,⟨89202981408478326118079565747037406828120351,2613556474,[2147483647],[0,19,3,17,13,3,3,3,0,3,5,41]⟩,⟨1427247701102022685662307757400209212184718101,3059822113,[2147483647],[0,5,5,17,13,31,103,3,3,3,3]⟩,⟨44601490700976912134972770513285723437373469,2641610563,[2147483647],[0,5,3,17,13,31,103,3,0,3]⟩,⟨187072211631703773962000606730570381892530900677879,1639906866,[],[]⟩,⟨178405962447803957397563302104489162281717633,3735994189,[2147483647],[0,3313,17,3,5,31,89,3,3,0,3,3,3]⟩],[],[⟨11417981606213672929230579484616049213408514219,3536840657,[2147483647],[0,5,17,5,31,13,71,5,3,23,19,109,3,3,3,3,3,3,61]⟩],[],[],[],[⟨5575186337240684463382704267655525963033667,2371913248,[2147483647],[0,3,31,3,3,3]⟩,⟨348449144536077969395647852568889282443771,27564556044,[2147483647,8182546303],[0,3,7,3,5,3,59,3,17,3,7,5,3,0,3,31,3,43,3,3,37,3,73,31,3,5,3,5,3,619,3,3,5,3,127]⟩,⟨178405962660982110071320688488143009229325459,2993564085,[2147477503,2147483647],[0,3,5,31,0,3,3,31,5,73,3,3]⟩,⟨730750820830684981118954965812154080902213278043,21599542068,[2147483647],[0,3,7,3,1741,3,0,5,3,17,3,3,5,3,571,17,3,5,3,3,37,3,73,3,5,3,7]⟩,⟨22835963172226721640381490684824815634252288467,4108510163,[2147483647],[0,1741,3,5,3,17,3,3,5]⟩]]
#time private theorem w24 : replay k24 2 s24 (.wnd 1757114430 [499423,524221,524287,579583,1048573,1149943,4194271,4636663,9199543,16777183,19396213,21444607,33554167,47694991,55350271,63926143,67108351,109819651,115785727,147829207,310339423,310377607,400504843,442802167,536866807,593492863,620677663,1073733343,1186985983,1312175911,1361532511,1526239711] [0,3,7,3,47,3,31,3,7,3,233,3,5,5,29,1619,5,3,13,3,5,3,71,3,5,709,3,5,7,3,11,3,31,3,0,3,5,3,7,3,7,3,0,3,2017,3,7,3,0,17,3,5,3,0,19,3,5,3,7,3,5,3,13,3,5,3,5,3,19,3,5,3,5,3,23,3,5,3,163,5,3,13,3,5,3,0,3,7,3,0,3,229,3,7,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,5,3,0,3,5,3,7,3,5,3,0,0,3,5,3,0,3,5,3,7,3,5,17,3,41,3,1447,3,29,3,17,3,43,5,3,7,3,5,3,0,3,5,3,13,0,3,13,3,137,3,761,3,41,3,5197,3,3,0,3,5,3,23,3,5,3,11,3,5,3,13,3,0,3,71,3,0,3,11,3,8941,0,3,5,3,59,3,5,3,7,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,3,13,3,11,3,53,3,0,17,3,11,5,3,7,13,3,88177,5,3,167,3,13,3,7,3,19,5,3,2459,3,5,11,3,13,3,19,3,191,3,5,3,7,3,5,3,11,3,5,3,17,3,3,3,97,3,3,7,3,3,13,3,3,7,3,11,3,0,3,5,3,7,3,47,3,1487,3,5,3,3,0,3,557,3,3,37,3,5,3,17,3,11,3,0,3,7,3,47,3,47,3,13,3,19,3,0,3,53,3,23,3,3,5,3,7,3,5,3,61,3,5,3,29,7,23,67,19,3,5953,3,6271,13,3,5,761,3,7,3,0,29,3,0,3,7,3539,3,7,3,61,3,73,3,67,3,7,3,151,3,5,3,0,3,31,3,0,3,7,3,0,3,5,3,0,3,5,191,3,61,3,6203,3,47,3,19,3,5,3,157,3,5,3,223,3,7,3,311,3,3637,3,7,3,347,3,13,3,1051,3,0,3,23,3,11,3,19,293,3,5,3,71,3,7,3,1129,3,0,3,7,3,3,5,3,3,17,3,5,3,29,3,5,3] d24 (k24.map fun t => (t,.exit)))=true := by decide +kernel
theorem x24 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s24 U) : False := by
  apply replay_sound ha k24 _ 2 w24 r
  intro n hn
  simp only [k24,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact x25 ha
  · exact x26 ha
  · exact x27 ha
def s23 : Node := ⟨[37,191,283,8191,15607,131071,143743],[],1237953476961704512052040097,91,499423⟩
private def k23 : List Node := []
private def d23 : Table := #[[],[⟨10889080514502126658598206490337817189171,4864126,[4636663],[0,7,3]⟩],[],[⟨2787599294451604938844324508789284077731353,9073280,[4636663],[47,7,7,5,0,3,3,7,7]⟩,⟨87112498721009279309626025045000729173753,8187680,[4636663],[0,3,3,7,7]⟩,⟨348450214821392928801079477736633955931153,6506435,[4636663],[0,3,7]⟩,⟨10889071809345364801388915553243543213553,6038101,[4636663],[0,7]⟩,⟨2787600623525321435176165181558287937889433,7459753,[4636663],[0,3,7,7]⟩,⟨87112540254572822268750671216053125395833,6850550,[4636663],[0,3,7]⟩,⟨348450380955751962537732315160606206617233,5632758,[4636663],[0,7]⟩,⟨10889077001045322412830051343944112363633,5278329,[4636663],[0,7]⟩,⟨1361134816462532886045560059538266985053,5089518,[],[3,7]⟩,⟨42535473155778596067559202198365387453,4798390,[],[3]⟩,⟨174225221668391945528880649371960299200963,5362387,[4636663],[0,7]⟩,⟨5444539475226517478821925334302959531363,5040194,[4636663],[0,7]⟩],[],[],[],[⟨5575195930114263510724044374402032966479307,11578230,[4636663,9199543],[47,7,3,0,7,0,3,3,3,7,3,7]⟩,⟨174224914354844174974414199797115842764907,10173977,[4636663,9199543],[47,3,0,7,0,3,3,3,3,7,3,19,7]⟩,⟨696900097293878548608066930717149828035507,7701237,[4636663],[0,3,7,7]⟩,⟨21778133232784899984909878421310293281107,7053666,[4636663],[0,3,7]⟩,⟨1393800976460531215825578537440509512701107,6333226,[4636663],[0,3,7]⟩,⟨43556290899099816628318581341278382426707,5888644,[4636663],[0,7]⟩,⟨174225273565182046898338557395724100137307,4965795,[4636663],[0,7]⟩,⟨5444541097001594810877058982696862822907,4688263,[4636663],[0]⟩,⟨2722268334686035604106581038359950739607,5792482,[],[3,7,1051]⟩,⟨85070905741577826674970139811871265207,5418335,[],[3,7,1051]⟩,⟨87112652377856442896188947262489626230977,4754461,[4636663],[0]⟩],[],[⟨21778140259691807076632258999732963021209,6332996,[4636663],[0,3,7,7,3]⟩,⟨680567045376434866831749026077237068409,5888445,[4636663],[0,7,3]⟩,⟨2722269899767970607774777363224625310609,4965654,[4636663],[0,7,3]⟩,⟨85070954650399956400444283112658877809,4688138,[4636663],[0]⟩]]
#time private theorem w23 : replay k23 2 s23 (.wnd 4636662 [499423,524287,579583,1048447,1048573,1149943,2096893,4194271] [0,3,7,3,5,5,3,5,3,0,3,5,3,0,3,5,5,3,7,3,0,3,5,3,13,3,0,0,3,5,3,3,0,3,7,0,3,5,5,5,3,7,3,47,3,13,3,5,3,223,3,7,11,3,5,3,13,3,3,71,3,3] d23 (k23.map fun t => (t,.exit)))=true := by decide +kernel
theorem x23 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s23 U) : False := by
  apply replay_sound ha k23 _ 2 w23 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s22 : Node := ⟨[37,191,283,1123,15607,131071,262111],[],309489341551055244702408157,89,499423⟩
private def k22 : List Node := []
private def d22 : Table := #[[],[⟨20769324634862003957295266578242193,2724826,[1048573],[3,7,19,3,0,3,3,3,3,3,5,3,71]⟩,⟨10384678655355125202227208170902561,9780924,[1048573,1329631,2542471,4194271],[3,7,3,47,0,3,5,3,3,41,3,3,7,3,3,0,3,3,29,3,5,3,5,3,167,3,0,3,3,7,3,3,263,3,3,13,3,5,3,7,3,19,0,3,67,13,3,1051,71,3,7,3,17]⟩,⟨20282617880526594154167294714673,1752895,[1329631],[3,5,3,3,3,5,0]⟩,⟨649042694421945516649227659692537,2091025,[1048573],[3,19,0,5,3,5,223,71]⟩,⟨324521857772123909053367662128649,1964352,[1048573,1329631],[3,0,3,3,3,3,3,3,5,223,0,13,71]⟩,⟨633833077894647533181469352857,1466872,[1329631],[3,5,3,5,223,0]⟩],[],[⟨40565158379265012586620681324403,2152812,[1329631],[3,7,5,3,3,3,3,3,3,5,0,71]⟩,⟨10384682127134004015960100068653563,2114289,[1048573],[3,7,19,0,3,3,13,3,3,5,71]⟩,⟨5192349232544646669784262288011051,1982798,[1048573,1329631],[3,0,3,3,3,3,3,3,5,0,13,71]⟩,⟨1267663737603572625688822848427,1736874,[1329631],[3,5,3,3,3,5,223,0]⟩,⟨324521966265431108853795843946867,1711712,[1048573],[3,19,0,3,5,223]⟩,⟨162261238413778101079291465409059,1654391,[1048573,1329631],[3,0,3,3,3,3,5,223,0,13]⟩],[],[⟨21267785191189715654001597149527275661,12395748,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,41,3,3,7,3,3,0,3,3,29,3,5,3,7,3,3,263,3,5,3,7,3,19,0,3,67,3,71,3,7]⟩,⟨19807247036707002111362860549,1535386,[],[3,19,5]⟩,⟨9903639099471561701480796373,1500740,[1329631],[3,3,3,3,5,0,13]⟩,⟨664619617996964281204515864733246549,9460608,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,41,3,3,0,3,5,3,59,3,29,3,5,3,7,3,3,3,263,3,5,3,7,223,3,7,3,0,3,67,71,3,7]⟩,⟨618977709280281809111795341,1287922,[],[3,19,5,223]⟩,⟨309489341551055244702408157,1286049,[],[3,3,3,3,5,223]⟩],[],[⟨39614418505249994673328285039,1879421,[],[3,19,3,5,71]⟩,⟨19807240414801673896600923103,1784561,[1329631],[3,3,3,3,3,3,3,5,0,13]⟩,⟨10633912880727646469305908444071763151,9567776,[1048573,1329631,4194271,4636663],[3,7,3,47,5,3,0,3,0,3,5,3,3,7,3,13,3,137,3,0,3,3,29,3,5,3,7,3,3,263,3,5,3,7,0,3,67,71,3,7]⟩,⟨1237953057050709852903519751,1521557,[],[3,19,5,223]⟩,⟨618977502345325955160756727,1488982,[1329631],[3,3,3,3,5,223,0,13]⟩,⟨332310442910151071229113022601337959,1929815,[1048573,1329631],[3,5,0,3,3,3,5,223,0,71]⟩]]
#time private theorem w22 : replay k22 2 s22 (.wnd 1048572 [499423,524221,524287,579583,635617] [0,17,5,0,3,3,13,0,3,5,0,0,5,83,47,3,3,3,3] d22 (k22.map fun t => (t,.exit)))=true := by decide +kernel
theorem x22 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s22 U) : False := by
  apply replay_sound ha k22 _ 2 w22 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s21 : Node := ⟨[37,191,283,1123,8191,15607,131071],[],9671578822119993092077117,84,499423⟩
private def k21 : List Node := []
private def d21 : Table := #[[],[⟨81130703667470903781810903173521,1370899,[1329631],[3,5,3,5,0]⟩,⟨633834226947336558621287588113,1278060,[],[3,5,3,5,3]⟩,⟨2535339566135757454748224983289,1189505,[],[3,5,3,223]⟩,⟨19807359252511561682987037817,1118977,[],[3]⟩],[],[⟨41538847366754028287715200951809051,1582439,[1048573],[3,19,0,3,5]⟩,⟨324522554579375252830782300866203,1460017,[1048573],[3,19,0,5,3]⟩,⟨20769456359381091091160998367402827,1544628,[1048573,1329631],[3,0,3,3,3,5,0,13]⟩,⟨162261532571212962722674334160331,1438655,[1048573,1329631],[3,0,3,3,3,5,3,0,13]⟩,⟨1298091579388474538590275460391059,1345580,[1048573],[3,19,0,5,223]⟩,⟨10141350136698369059754996004627,1256027,[1048573],[3,0,5,223,3]⟩,⟨649046810821409283632811667704643,1337759,[1048573,1329631],[3,0,3,3,3,5,223,0]⟩,⟨5070683045912824818265835440579,1257533,[1048573],[3,0,3,3,5,223,3]⟩],[],[⟨79229214851320037093643750373,1204623,[],[3]⟩,⟨618978831402219114398759269,1123916,[],[3]⟩,⟨39614669750310595325005194421,1211679,[],[3,3,3]⟩,⟨309489902612906600245045813,1138578,[],[3]⟩,⟨2475917921650688532407394157,1046816,[],[]⟩,⟨19343127212191736700995821,985330,[],[]⟩,⟨1237960908474574581541811389,1067762,[],[3]⟩,⟨9671578822119993092077117,1010585,[],[]⟩],[],[⟨42535773233707317731054292992135804527,1782095,[1048573,1329631],[3,5,0,3,3,3,5,0]⟩,⟨332311045343538242309879005709000431,1642505,[1048573,1329631],[3,5,0,3,3,5,3,0]⟩,⟨1329245575110617868677582631813639943,1512284,[1048573,1329631],[3,5,0,3,5,223,0]⟩,⟨10384740960421529140088225095961479,1410556,[1048573,1329631],[3,5,0,3,5,223,3,0]⟩]]
#time private theorem w21 : replay k21 2 s21 (.wnd 1048572 [499423,524287,579583,635617,1048447] [0,5,3,13,0,3,3,0,5,0,0,5,83,47,3,11,3,3,3] d21 (k21.map fun t => (t,.exit)))=true := by decide +kernel
theorem x21 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s21 U) : False := by
  apply replay_sound ha k21 _ 2 w21 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s20 : Node := ⟨[37,191,283,1123,8191,15607],[],73788853538311244227,67,16381⟩
private def k20 : List Node := [s21,s22,s23,s24,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39]
private def d20 : Table := #[[],[⟨147575931214343883577,66828352,[499423,524287,579583,1048447,47694991,55350271],[0,3,7,3,47,3,31,11,3,89,3,7,3,53,0,3,5,3,59,3,5,3,3,0,3,7,3,1531,3,0,3,5,3,167,3,5,5,11,3,13,5,3,41,3,5,3,7,3,5,3,11,3,113,3,11,3,0,3,7,3,5,3,47,3,13,3,19,3,0]⟩,⟨9444907545999530880607,3462448,[499423,524287,579583,1048447,1149943],[0,3,7,3,0,3,0,3,5,3,0,3,0,3,5,5,3,7,3,47,3,13,3,5,3,223,3,11,3,5,3,13,3,3,71]⟩,⟨2361234304697875538467,2959452,[499423,524221,524287,579583,635617,1329631,2542471],[0,3,7,0,3,13,0,3,5,5,3,29,0,3,5,0,3,0,5,3,83,3,47,3,3,5,3,223,3,3,0,3,3,13,3,3,71]⟩,⟨73788853538311244227,628914,[499423,524287,579583],[0,0,3,5,0,3,11]⟩],[⟨37779455449801205691209,4040692,[499423,524287,1048447,1149943,1729687],[0,3,7,3,0,3,3,0,3,0,3,5,3,3,0,3,3,5,3,223,3,11,3,5]⟩,⟨9444893535105033357029,3293996,[499423,524221,524287,1329631,1729687],[0,3,7,0,3,13,3,0,0,3,5,5,3,29,3,5,3,223,3,3,0,3]⟩,⟨295154049032834670149,672569,[499423,524287],[0,0,3,5,3,11,3]⟩]]
#time private theorem w20 : replay k20 2 s20 (.wnd 499422 [83101,131071,143743,216211,262111] [3,0,3,11,5,11,7,3,3,5,3,7,3,0,3,0,3,3,5,3,5,3,131,3,3,3,0,3,5,3,47,0,3,491,3,211,3,11,3,7,3,11] d20 (k20.map fun t => (t,.exit)))=true := by decide +kernel
theorem x20 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s20 U) : False := by
  apply replay_sound ha k20 _ 2 w20 r
  intro n hn
  simp only [k20,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x21 ha
  · exact x22 ha
  · exact x23 ha
  · exact x24 ha
  · exact x28 ha
  · exact x29 ha
  · exact x30 ha
  · exact x31 ha
  · exact x32 ha
  · exact x33 ha
  · exact x34 ha
  · exact x35 ha
  · exact x36 ha
  · exact x37 ha
  · exact x38 ha
  · exact x39 ha
def s19 : Node := ⟨[37,191,283,1123,1951,8191],[],9224197683939593611,64,16381⟩
private def k19 : List Node := []
private def d19 : Table := #[[],[⟨649037178744118371327433815000221,508854460,[55350013,67108351,127860223],[3,7,3,397,3,5,0,3,5,3,3,0,3,0,3,11,53,3,19,3]⟩,⟨664614132044259930310823121831699041,79267115,[67108351],[3,3,3,3,0,53,3]⟩,⟨21267651843536915272176040687621792331,87006987,[],[3,397,3,3,3,53,3,3109]⟩,⟨83076765014250025667573396293479881,87004516,[63918661],[3,17,3,3,53,3,3,3109,0]⟩,⟨664614278568129484632582355543377131,37886536,[],[]⟩,⟨174224605469369503443874229132225827364441,82949660,[],[3,17,397,3,13,3,53]⟩,⟨1329228281156239261058271064241366341,83842025,[67108351],[3,3,7,3,0,53,3,11,3,113,5]⟩,⟨5444519545840053758854468742308521006671,58504602,[],[3]⟩,⟨680565017208131853899523525129072995471,43230874,[],[]⟩],[],[⟨316912694380115534385248740823,100100895,[55350013,67108351],[3,0,3,0,53,3,3]⟩,⟨5070603142157997545694416358233,95769196,[67108351],[3,397,3,3,0,53,3]⟩,⟨10384595936268764156975160088022753,74870947,[63918661],[3,3,3,3,53,3,3109,0]⟩,⟨324518700380276617037595140585153,35388727,[],[]⟩,⟨21778076332713546325827185842421597090033,71848557,[],[3,397,3,3,13,3,53]⟩,⟨85070610675106655547393634357992444683,71846872,[],[3,17,3,13,3,53,3]⟩,⟨680565047657887921517826357799017076433,34698807,[],[]⟩,⟨85070629430162349481572977051519463353,36104317,[],[]⟩],[],[],[],[⟨1361129701854387939971155197939430140107,93000882,[67108351],[3,397,3,3,3,0,53,3]⟩,⟨170141209677652093941341730811208062787,103834932,[],[3,17,397,3,3,53,3,3109]⟩,⟨2722259438663464170114816029971600957207,97359556,[67108351],[3,397,3,7,3,0,53,3,11,3,3,113]⟩,⟨11150375697512470520571302643275459695826117,64780748,[],[3,3]⟩,⟨43556155068635602972144759572211733428967,64779530,[],[3,3]⟩,⟨1393797113696254573497544984084112868323717,46564409,[],[]⟩,⟨5444519975404433805961563662102332406567,46563779,[],[]⟩],[],[⟨2475880514307337295523322379,79548814,[67108351],[3,3,3,0,53,3]⟩,⟨10633826651303555450189606738630445779,63366739,[],[13,53]⟩,⟨10633828995685587060540843467544689489,33829296,[],[]⟩,⟨41538394514613799710776497681712939,33828922,[],[]⟩,⟨89203002921622117509771405877208745366124109,72563738,[],[3,17,397,3,3,3]⟩,⟨11150376577260294633715942171111658076119309,50454258,[],[]⟩]]
#time private theorem w19 : replay k19 2 s19 (.wnd 40857840 [16381,83101,131071,143743,216211,249727,262111,524221,524287,579583,635617,1048447,1048573,1149943,1329631,1729687,2096893,2542471,3459373,3995647,4194271,4636663,9199543,16777183,19396213,20339743,21444607,27675007,31744963,33548287,33554167,36959743] [3,7,3,0,3,0,3,7,3,47,3,31,5,5,5,5,3,5,3,13,7,3,0,2647,3,5,5,3,7,1949,3,7,3,5,3,7,3,0,3,5,3,11,3,53,3,5,3,0,3,5,5,3,7,3,5,0,3,5,3,29,19,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,0,3,17,3,41,3,1447,3,0,3,13,3,137,3,761,19,3,5,3,7,3,5,11,3,0,3,7,3,0,5,3,0,3,5,3,23,3,11,3,13,3,0,3,71,3,7,3,11,3,89,3,7,3,181,3,7,3,19,3,233,3,7,3,0,0,3,7,3,0,3,0,3,7,3,1531,3,3,149,3,0,3,967,3,0,3,19,3,11,3,5,3,0,3,5,3,29,3,5,3,13,5,5,3,5,3,7,3,3,11,3,5,3,0,3,5,3,167,3,5,5,3,1093,5,3,41,3,5,3,7,3,5,3,0,3,0,3,7,3,11,3,5,3,131,3,5,3,7,3,5,3,3,3,7,3,3,7,3,5,3,739,3,5,3,11,3,83,3,263,3,17,3,3,0,3,47,3,13,3,19,3,19,3,5,3,47,3,5,3,7,3,5,3,73,151,0,3,7,3,7,3,191,3,19,3,5,11,3,5,31,3,5,3,7,3,11,3,5,3,7,3,5,59,3,5,3,13,3,5,3,0,0,3,491,3,0,3,67,3,1061,43,3,211,3,11,3,13,3,1051,3,0,5,23,3,7,3,11,3,71,3,7,3,1129,3,3,0,3,17,3,5] d19 (k19.map fun t => (t,.exit)))=true := by decide +kernel
theorem x19 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s19 U) : False := by
  apply replay_sound ha k19 _ 2 w19 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s18 : Node := ⟨[37,61,191,281,283],[],8810302195757,44,563⟩
private def k18 : List Node := [s19,s20]
private def d18 : Table := #[[],[⟨9008528084276797,94912,[83101],[3,7,3,7,3,3,5,3,3,11,3,3,5,19,3,5,0,43,3,211,23,3]⟩,⟨1126138161877621,66174,[],[3,7,3,3,149,3,5,3,11,3,5,19,3,43,3,23,3]⟩,⟨576680069093041489,36814,[16381],[3,7,0,3,3,79,3,5,3,11,3]⟩,⟨70404110498479,23890,[],[3,3,3,3]⟩,⟨288403925535784321,26590,[16381],[3,0,3,3,3,3,19,43,5]⟩,⟨35209855394431,19345,[],[3,3,3,19,5]⟩],[⟨18463640110654906169,17486,[16381],[3,0]⟩]]
#time private theorem w18 : replay k18 2 s18 (.wnd 16380 [1123,1951,4513,8191,15607] [3,23,3,0,5,47,3,0,5,3,13,3,31,3,5,0,3,5,3,7,3,5,3,17,3,0,3,37,3,7,3,5,3,3,0,3] d18 (k18.map fun t => (t,.exit)))=true := by decide +kernel
theorem x18 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s18 U) : False := by
  apply replay_sound ha k18 _ 2 w18 r
  intro n hn
  simp only [k18,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact x19 ha
  · exact x20 ha
def s17 : Node := ⟨[191,283,487,751,887],[],4506562973443499,53,3547⟩
private def k17 : List Node := []
private def d17 : Table := #[[],[],[⟨21267679358785188792430354795026157361,12181490,[],[47,5,7,3,3,5,3,5]⟩,⟨21778105365285912677341332253144362970883,11569622,[],[47,7,3,7,3,7,5,3]⟩,⟨10633849820641395760158742809913929659,7403367,[],[5,3,5]⟩,⟨10889063067282540462004319263422097106177,7172822,[],[7,3]⟩,⟨1361133393044995878140107333810557108731,6241567,[],[3]⟩,⟨1393800703399181227281673888555978680620993,6076898,[],[]⟩],[],[],[⟨44601498748390729248687993444740847772882589,384526556,[33554167,49209343,255311743],[47,3,31,3,7,3,7,3,0,3,229,3,5,3,7,3,5,3,3,7,3,5,3,0,3,11,3,5,3,7,7,3,5,3,13,3,3,1447,3,29,3,17,3,5,3,0,3,5]⟩,⟨696898785550724703116303978875308759510791,25184227,[],[47,3,3,7,3,11,3,5,7,3,3,1447,3,71,3,5,3]⟩,⟨43556187696079535053705451238910466247779,17527564,[],[47,3,7,3,3,7,3,5,7,3,3,1447,3,5,5,3]⟩,⟨1329231112644489175928747620041955727,7676369,[],[7,3,5]⟩,⟨22300770641908126821505877053064350175239391,15776754,[],[47,7,5,3,3,3,11,3,3,3,5]⟩,⟨348449725083549550124538457668277748518829,10788726,[],[47,3,3,3,3,3,3,3]⟩,⟨21778114617307952040250960032057521620001,9088023,[],[47,7,3,3,3,3,3,5]⟩,⟨664616190150844334710273203171297413,5456973,[],[]⟩,⟨42535425524394323760661387852577596193,5248888,[],[]⟩,⟨664616374397132772936461246737526867,4474582,[],[]⟩,⟨87112537272957781128187694465435647828301,6238635,[],[3]⟩],[],[],[⟨22300755820666842026568221847558347354197991,37790291,[33554167],[47,3,31,7,3,0,3,7,3,3,11,3,3,5,3,7,3,5,3,1447,3,3,5,3]⟩,⟨680565954925990681224891228952989637283,10032224,[],[47,3,7,3,7,3,5,3]⟩,⟨42535385463317700028319339968879414127,8545228,[],[47,7,7,3,7,5,3,5]⟩,⟨11150388544192876037799345708682965572535629,12587515,[],[47,7,3,3,3,3,3,3,5]⟩,⟨340283301983059716669563824124859287777,6550475,[],[3]⟩,⟨21267713014169206144681831207044127013,5882137,[],[]⟩,⟨21267718910049030469569807583790873267,4794247,[],[]⟩,⟨43556282365930595004718645563655920575393,5624197,[],[]⟩,⟨2722268497820227499358831319567689215717,5124297,[],[]⟩],[],[],[⟨174224742196119968184470248789120413642311,18411306,[],[47,3,7,3,3,11,3,5,7,3,3,1447,5,3,3,5]⟩,⟨170141497118416796095650796645764349487,9763972,[],[47,3,7,3,7,3,3,5]⟩,⟨87112454175128626962101211195502434553709,9319978,[],[47,7,3,3,3,3,5,3]⟩,⟨85070829689228491268228792102235946853,6435039,[],[3]⟩,⟨11150399180709675175976970012047144207035181,7550652,[],[3,3,3]⟩,⟨5575204907294707635031073350836003878484239,5393139,[],[]⟩],[],[],[⟨10889045835735411985888764426309441335069,19417247,[],[47,3,5,3,3,11,7,3,3,1447,3,71,5,3,3,5]⟩,⟨680565577220371497750193838732359988561,14525129,[],[47,7,5,3,7,3,5,3,5,5]⟩,⟨10633842753313700733286778585120601059,10188367,[],[47,3,7,3,3,5,3,5]⟩,⟨5444528110184233185334414136904629500511,9570976,[],[47,5,3,3,3,3,5,3]⟩,⟨340283113130070020342842965752000882459,8208285,[],[5,5,3,5]⟩,⟨5316926447282716812613642811761436321,6616686,[],[3]⟩,⟨696899913496891556087611430775867430096799,7714558,[],[5,3,3]⟩,⟨43556258192736973905765471592411282243931,6804081,[],[3]⟩,⟨680566893253725396328331126448862581089,5672937,[],[]⟩,⟨348450289057170824793796458813251158787381,5476244,[],[]⟩,⟨21778149865670286988251711425690470700489,5001189,[],[]⟩],[],[],[⟨348449383666072603134680088342206337159869,26140346,[],[47,3,7,3,5,3,3,11,7,3,3,1447,5,3,3,5,3]⟩,⟨5444524491714445811895964752644452811111,14801655,[],[47,3,11,3,5,7,3,3,5,3,5]⟩,⟨340282886975637699325582852827798433859,11777786,[],[47,7,3,7,3,5,3,5]⟩,⟨174224857987125557190269079479130526811711,10960465,[],[47,7,5,3,3,3,5,3]⟩,⟨2722264842016236972896974909967834600909,8295868,[],[3,3,5,3]⟩,⟨170141605747807889833432538469451299521,7252288,[],[3,3]⟩,⟨332308178511245858070616054716463553,4507537,[],[]⟩,⟨22300791914935575709677518927693603176137599,8592577,[],[47,7,5,3,3,7,137,3]⟩,⟨348450057474778772041786865095038264899981,6864151,[],[3]⟩,⟨21778135391766264633545374049650931989889,6133840,[],[]⟩,⟨11150406591344454017125843757224052239002581,5904533,[],[]⟩,⟨174225194891799939591685376354419126555439,5033567,[],[]⟩],[],[],[⟨1393797168196886007927190205114459141633789,42286915,[],[47,3,31,5,3,7,3,7,3,3,11,3,7,3,5,3,1447,3,3,71,3,3,5,3]⟩,⟨87112350210615995505164915946470902744241,24394062,[],[47,3,7,3,5,3,3,7,7,3,3,1447,3,5,5,3]⟩,⟨1361131190023925668852639040094269950979,14225044,[],[47,3,3,5,7,3,3,3,5,5]⟩,⟨696899248714625280679669199062768581672191,13049727,[],[47,5,3,3,3,3,3,3,5]⟩,⟨43556216643832359249586245580257540664379,10641067,[],[47,7,5,3,3,3,3,5]⟩,⟨680566244051748344794061609839185740801,8111584,[],[3,3,3,5]⟩,⟨1329232364553432148193011078021710593,4868128,[],[]⟩,⟨83077048722994007575214044178584517,4445798,[],[]⟩,⟨174225024182735823403171816152851650810079,6933270,[],[5,3]⟩,⟨2722267438824017172531934465197674589101,5762460,[],[]⟩,⟨170141768048344825956853783304268763169,5238824,[],[]⟩,⟨87112595168571016652706813903591007443701,5070636,[],[]⟩],[],[],[⟨87112398556911012677715216438933392112323,13922497,[],[47,3,3,7,3,7,3,3,3,5]⟩,⟨5444526609702826206993929721282561999887,11214310,[],[47,7,3,7,3,7,3,5]⟩,⟨43556240817002921211743271742758082985537,8012299,[],[3,3,7,3]⟩,⟨2722265901011437108895829314489378024453,7034640,[],[7,3]⟩,⟨10633859964424440492793521674406597851,5317205,[],[]⟩,⟨10889073454517189997673908405431911584353,5197230,[],[]⟩],[],[],[⟨2722261593124442637792710747116695057041,18436868,[],[47,3,5,3,3,7,7,3,3,1447,3,71,3,5,5,3]⟩,⟨2787596089201224603877084012241774286213923,17070488,[],[47,3,7,3,3,7,3,11,7,3,3,1447,7,3,3,5]⟩,⟨1361132094641417104236354492699669647579,9326523,[],[47,5,3,3,3,3,3,5]⟩,⟨1393799373833812661486520009123068317795937,8963580,[],[47,7,3,3,3,3,7,3]⟩,⟨5444533303798292268019194066136980353279,6350108,[],[3]⟩,⟨340283437731050060273817831151322837051,5720065,[],[]⟩,⟨5316931519175705309216019239451578369,4898885,[],[]⟩]]
#time private theorem w17 : replay k17 2 s17 (.wnd 5421342 [3547,6007,8191,15583,16381,56767,131071,216211,262111,275641,372067,524221,524287,551281,573763,579583,908287,1048447,1048573,1102567,1729687,1816063,1816543,1994623,2096893,2664547,2709907,3399961,3459373,3633151,4194271,4636663] [3,0,3,7,3,0,3,0,3,7,3,7,7,5,5,5,5,0,7,3,5,3,0,3,11,3,5,3,0,5,3,7,331,3,41,0,3,5,17,3,41,13,3,5,0,3,79,3,0,3,13,3,11,3,0,3,11,3,13,3,0,7,3,5,3,0,3,181,3,7,3,19,3,233,3,5,3,7,3,5,3,0,3,0,3,7,3,0,3,0,3,7,41,3,5,3,19,3,5,3,7,41,3,5,3,13,3,5,3,0,3,0,3,23,3,0,3,13,3,0,3,0,0,3,7,3,97,3,29,3,7,3,37,3,0,3,5,3,0,3,5,3,23,3,5,3,7,1543,3,5,3,43,3,5,3,5,3,11,3,5,3,0,3,5,3,5,0,23,3,3,821,3,5,5,3,43,3,0,3,0,3,223,3,17,3,5,3,131,3,5,3,7,3,3,7,3,0,3,11,3,5,3,3,0,3,5,3,3,0,3,67,3,3,0,3,47,3,13] d17 (k17.map fun t => (t,.exit)))=true := by decide +kernel
theorem x17 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s17 U) : False := by
  apply replay_sound ha k17 _ 2 w17 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s16 : Node := ⟨[37,191,283,487,751],[1],563955456654147,50,3547⟩
private def k16 : List Node := []
private def d16 : Table := #[[],[⟨36079269297901009,10009,[8191],[0,3,3,5,3]⟩,⟨4510659437776537,8946,[8191],[0,3]⟩,⟨18040483317715277,9684,[8191],[0,5,3]⟩,⟨2255435820143861,8686,[8191],[0]⟩,⟨36081828527605661,9527,[8191],[0,3,3]⟩,⟨4510979394744773,8559,[8191],[0,3]⟩],[],[⟨9236804647115017799,11004,[8191],[0,3,5,3]⟩,⟨4510892713876779,9898,[7103,8191],[0,3,5,89,3,0]⟩,⟨1154792790075475007,9875,[8191],[0,3,5,3]⟩,⟨563955456654147,8975,[7103,8191],[0,3,0]⟩]]
#time private theorem w16 : replay k16 2 s16 (.wnd 7102 [4583,5843,6007,6143,6791] [3,0,0,5,5,0,3,0,3,0,5,53] d16 (k16.map fun t => (t,.exit)))=true := by decide +kernel
theorem x16 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s16 U) : False := by
  apply replay_sound ha k16 _ 2 w16 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s15 : Node := ⟨[37,47,191,283,487],[1],35294149750659,46,563⟩
private def k15 : List Node := [s16,s17]
private def d15 : Table := #[[],[⟨563454830416549,62504,[8191,15583,36037],[3,0,3,7,7,3,11,3,5,3,0,3,5,3,5,3,11,3,17,3,5,5,3,19,3,0,43,3,3,23,3]⟩,⟨140926285883837,10452,[8191,9007],[3,0,3,0,5,3,3,5,3,5,3]⟩,⟨1127246654819891,46880,[6007,8191,15583,36037],[3,0,3,7,11,3,19,0,3,7,5,3,0,3,3,17,3,5,3,19,3,0,3,23]⟩,⟨282035232692203,7049,[3547],[3,0,5,3,3,3]⟩,⟨70546728064627,5551,[],[3,5,5]⟩,⟨35294149750659,5146,[4583],[3,5,3,0,13,5,53]⟩]]
#time private theorem w15 : replay k15 2 s15 (.wnd 3546 [563,751,887,1697,2251] [3,23,13,5,37,3,3,19,3,3,0,11,7,3,23,5,3,31,0,5,7,3,5,5,29,0,3,31,0,7,5,3,7,3,0,5,3] d15 (k15.map fun t => (t,.exit)))=true := by decide +kernel
theorem x15 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s15 U) : False := by
  apply replay_sound ha k15 _ 2 w15 r
  intro n hn
  simp only [k15,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact x16 ha
  · exact x17 ha
def s14 : Node := ⟨[37,47,191,283,383,487],[],4505886451500799,53,563⟩
private def k14 : List Node := []
private def d14 : Table := #[[⟨37787410957191321234047,71306,[],[]⟩]]
#time private theorem w14 : replay k14 2 s14 (.wnd 72072 [8191,15583,16381,27823,36037] [23,3,0,3,7,3,5,181,3,5,3,0,3,7,5,3,0,3,5,3,11,3,127,3,31,3,5,3,11,5,3,17,3,5,31,3,53,3,17,3,7,3,3,83,13,3,5,3,5,3,19,3,0,3,11,43,3,3,23,3,3,5,3,0,3] d14 (k14.map fun t => (t,.exit)))=true := by decide +kernel
theorem x14 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s14 U) : False := by
  apply replay_sound ha k14 _ 2 w14 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s13 : Node := ⟨[37,47,71,191,487],[1],8854716015183,44,563⟩
private def k13 : List Node := []
private def d13 : Table := #[[⟨141361459221113,3173,[],[]⟩,⟨1130621806058263,3354,[],[]⟩]]
#time private theorem w13 : replay k13 2 s13 (.wnd 3546 [563,751,887,2251,3407] [3,23,13,5,37,3,19,3,3,0,11,7,3,23,7,3,5,5,29,3,5,3,23,13,0,0,3,31,0,7,5,3,7,3,0,5,3] d13 (k13.map fun t => (t,.exit)))=true := by decide +kernel
theorem x13 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s13 U) : False := by
  apply replay_sound ha k13 _ 2 w13 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s12 : Node := ⟨[37,47,71,191,383,487],[],1130452077938363,51,563⟩
private def k12 : List Node := []
private def d12 : Table := #[[],[⟨2309061690714279461,11480,[8191],[0,3,3,3,7]⟩,⟨1154719463368144001,10277,[8191],[0,3,3,3]⟩,⟨288680760733548173,10257,[8191],[0,3,3,3]⟩,⟨144363961543112393,9286,[8191],[0,3,3]⟩,⟨577548349695076271,8498,[8191],[0,3]⟩,⟨72205561947894503,7809,[],[3]⟩]]
#time private theorem w12 : replay k12 2 s12 (.wnd 6672 [751,1531,3061,6007,6121] [3,23,3,0,0,3,19,3,0,7,3,5,3,0,3,11,7,3,5,3,3,5,3,7,0,3,31,3,3,7,3,5,3,3] d12 (k12.map fun t => (t,.exit)))=true := by decide +kernel
theorem x12 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s12 U) : False := by
  apply replay_sound ha k12 _ 2 w12 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s11 : Node := ⟨[191,283,1531,4513,6007,16381],[],9444772309259489979421,74,249727⟩
private def k11 : List Node := []
private def d11 : Table := #[[],[⟨2722259224295305843507961904124274810227,150750978,[100335583],[3,7,67,397,3,3,19,0,7,3,3]⟩,⟨42535301660974370919709377243781004987,117422640,[100335583],[3,13,3,0,7,3,3]⟩,⟨85070605829841220351191187628316605203,96536716,[],[3,397,7,5]⟩,⟨1329228256133778239551995723418538843,81689055,[],[3,7,5,3]⟩,⟨42535304786684751541296408817639398361,76283108,[],[3,397,3,3,241]⟩,⟨170141220760772926840918606726801147507,72982237,[],[3,3,3]⟩,⟨5192298100534629807153232330832293,66889521,[],[]⟩,⟨1329228353812233456077320625862739129,59402323,[],[]⟩,⟨5316913465687496851804304308117423123,57381365,[],[]⟩,⟨162259325313135075042272991779077,53546602,[],[]⟩,⟨158456326376657966470704997019,1645531023,[],[7,3,233,3,7,3,37,7,3,5,3,13,3,5,3,1381,3,7,3,401,3,5,3,5,3,0,3]⟩],[],[⟨1298074452554443341479891088424451,87294584,[],[3,3,7,3,5]⟩,⟨40564829060183192623843207711139,65872850,[],[]⟩,⟨43556152004432534714769890665973443600429,86740743,[],[3,397,3,3,3,5]⟩,⟨1361129831268331538614233490067505303181,67385525,[],[3,397,5]⟩],[],[⟨713623907817982920317933611877752890088040801,185763964,[100335583],[3,7,13,5,397,3,3,19,0,7,3]⟩,⟨1361129637251861193502920165179003778697,144486685,[100335583],[3,7,397,3,3,19,0,7,3,3,3,3,241,3]⟩,⟨5444518600656525836886304067168106574339,134262841,[100335583],[3,7,5,3,19,0,7,3,1381,3,3,3,3]⟩,⟨22300748448542691067071775969216729023316289,109787894,[100335583],[3,5,397,0,7,5]⟩,⟨42535303699427165428073682252926749033,97728516,[],[3,397,7,5,3,241]⟩,⟨170141216411742541131226243432128331171,92941536,[],[3,7,5,3,3]⟩,⟨340282438281391334860774864934291123957,76296028,[],[3,397,3,3,5]⟩,⟨1361129766037836704390325224159229777959,72994063,[],[3,3,3]⟩,⟨2596149098149798600025570338601023,69863829,[],[3,3,3]⟩,⟨10633826830120158955180441890143577173,59410157,[],[]⟩,⟨42535307723989140026349503417753153351,57388675,[],[]⟩,⟨81129664152895242223417733246047,56737805,[],[]⟩],[],[⟨87112295205051272526638431375717851196649,150302275,[100335583],[3,7,13,397,3,3,19,0,7,3,3]⟩,⟨348449184125746218211620476961147676259363,138004101,[100335583],[3,7,13,5,3,19,0,7,3,1381]⟩,⟨664614100500056477124192219584781211,116590332,[100335583],[3,3,0,7,3,3,3,3,3,3,241,3]⟩,⟨2722259387417465525599481347415772066761,96352516,[],[3,397,7,5]⟩,⟨10889037652968028512743519874852007738307,91145586,[],[3,7,5,3]⟩,⟨20769191878569430292440117404062779,84115500,[],[3,7,5,3,3,241]⟩,⟨348449209731565135919000107570408124564689,84466747,[],[3,397,3,3]⟩,⟨10633826192924156901845509505673689911,76411478,[],[3,397,3,3,5]⟩,⟨166153539269753816531805426085946591,66801035,[],[]⟩,⟨10889038453149917385747345629940769222321,64249700,[],[]⟩,⟨332307088335963638806221321076437079,59480136,[],[]⟩,⟨5192298411665499458878804113081599,53489882,[],[]⟩],[],[⟨649037224760850526809458193295757,77368972,[],[3,3,3]⟩],[],[],[],[⟨11150373761776663036369996655553563067121153,172649264,[100335583],[3,7,5,397,3,3,19,0,7,3,3,401,3,3]⟩,⟨348449200824751171477912378767651930587617,109848288,[100335583],[3,5,397,0,7,5,3,3]⟩,⟨2787593677753507027533165902169170031738893,84482589,[],[3,397,3,3]⟩,⟨5316913194525402138200112389846425621,79004099,[],[3,397,3,3,3,5,241,5]⟩,⟨21267652979855852287261211846652885127,75846091,[],[3,3,3,3,3,5]⟩,⟨87112307622105149532211751600406793466477,64258865,[],[]⟩,⟨166153547232460867288061549101265269,62621542,[],[]⟩,⟨664614195234663961651447622371771303,60620868,[],[]⟩],[],[⟨324518562491784925473740118318779,2351222216,[294294943,593492863,2147483647],[3,7,3,233,3,0,3,5,3,0,3,17,3,7,3,61,5,3,7,3,5,3,3,1381,3,7,3,0,3,5,3,53,3,17,3,5,3,3,67,3,11,3,241,3,2027,3,31,3,5,3,0,3,5]⟩,⟨21778074382871810498914033770731427487673,120157723,[],[3,5,397,3,17,7,3]⟩,⟨680564865029648476209870395021349407897,83003453,[],[3,397,7,5]⟩,⟨162259297235043900709852386563633,111322604,[],[3,397,163,3,3,3]⟩,⟨324518636242366912606750164741917,55013856,[],[]⟩],[],[⟨2658456009909302327262646075446875171,9277322592,[593492863,2147483647,3210739711],[3,233,3,0,3,7,3,7,3,5,3,607,5,3,0,3,5,3,3,7,3,61,3,23,7,3,5,3,59,3,3,7,3,0,3,11,67,3,11,3,0,3,241,3,5,2027,3,31,3,79,3]⟩,⟨664614147213694325342480475188273759,62312626,[],[]⟩],[],[⟨1329228176484283833106111318037184601,117696323,[100335583],[3,67,3,0,7,3,3,3]⟩,⟨41538382991019154884804188200114489,81821417,[],[3,7,5,3]⟩,⟨20769192409456939336365414807669643,66791130,[],[]⟩,⟨649037301481240942168003665053227,53483531,[],[]⟩,⟨1329228196688878568921610266967067439,92627317,[],[3,397,3]⟩],[],[⟨2658456399588813158244697574214386177,104248344,[],[3,397,3,7,3,3,5]⟩,⟨10633825699232366999325801260682893099,98179933,[],[3,3,7,3]⟩,⟨83076767438921068232768144514614753,75087616,[],[3,397,7,5,5]⟩,⟨332307072908094284778054001411300811,71887225,[],[3,5,3]⟩,⟨79228174839664813214698322579,89992570,[],[3,3,3,3,3]⟩]]
#time private theorem w11 : replay k11 2 s11 (.wnd 55350270 [524287,579583,1048573,1169683,3135487,3399961,3447931,4636663,6799921,13599841,16777183,33548287,49209343,54219181,54399391,55166911,55275223] [3,0,3,7,3,47,3,31,5,83,3,0,3,11,5,3,13,7,3,41,3,0,3,41,3,23,3,5,3,5,3,17,3,5,5,3,7,3,5,5,3,0,3,5,3,0,3,5,3,0,3,3,19,3,233,3,7,3,0,3,5,3,7,3,5,3,0,3,239,3,5,3,13,3,5,0,3,11,3,0,3,563,3,23,41,3911,3,5,3,0,3,0,3,5,3,167,3,5,5,3,1093,0,3,17,3,0,13,3,7,3,113,5,3,7,3,5,3,3,5,3,7,3,5,3,11,3,7,3,5,3,7,3,13,3,3,0,3,47,3,0,3,0,3,5,3,13,3,3,47,3,13,3,19,3] d11 (k11.map fun t => (t,.exit)))=true := by decide +kernel
theorem x11 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s11 U) : False := by
  apply replay_sound ha k11 _ 2 w11 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s10 : Node := ⟨[7246663,15990781,16777183,49217527,55350271],[],1361129496707856287607425290432069431581,131,63963007⟩
private def k10 : List Node := []
private def d10 : Table := #[[]]
#time private theorem w10 : replay k10 2 s10 (.wnd 86055495663616 [98435053,442802167,2147483647,1813717680127,7254870720511] [3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,431,3,7,3,17,3,7,89,3,5,3,4547,9241,3,5,3,17,3,5,3,7,3,5,3,17,3,5,1619,3,5,3,571,3,5,3,199,3,5,3,37,3,5,3,83,5,3,103,3,5,3,281,3,5,3,13,3,5,3,373,3,5,3,11,7,3,0,3,19,3,7,3,246839,3,13,3,7,3,0,3,0,3,7,3,0,3,5,3,7,3,5,3,13,3,5,3,11,3,5,3,7,3,5,3,3,19,3,5,3,17,3,5,3,33773,3,5,3,17,3,5,3,47,3,5,3,3,43,3,7,3,47,3,71,3,7,3,48121,3,223,3,7,3,23,3,281,3,3,5,3,7,3,5,3,11,3,5,3,71,3,5,3,7,3,5,3,41] d10 (k10.map fun t => (t,.exit)))=true := by decide +kernel
theorem x10 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s10 U) : False := by
  apply replay_sound ha k10 _ 2 w10 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s9 : Node := ⟨[1566847,3448693,4636663,6152191],[],39614081536565387413703409251,96,63963007⟩
private def k9 : List Node := []
private def d9 : Table := #[[⟨162259276876180070450705723969771,41457267169,[],[3,31,5,3,7,3,5,11,3]⟩]]
#time private theorem w9 : replay k9 2 s9 (.wnd 12599687166 [196870111,441432703,593492863,2147483647,3531461623] [3,233,3,0,3,7,5,9241,3,5,3,11,3,5,3,0,3,7,3,7607,3,89,3,0,3,13,3,1123,3,5,3,0,3,5,3,17,3,0,3,5,3,11,5,3,71,3,5,3] d9 (k9.map fun t => (t,.exit)))=true := by decide +kernel
theorem x9 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s9 U) : False := by
  apply replay_sound ha k9 _ 2 w9 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s8 : Node := ⟨[12241,579583,7995391,42458461],[],618970020809851170018935021,90,63963007⟩
private def k8 : List Node := []
private def d8 : Table := #[[]]
#time private theorem w8 : replay k8 2 s8 (.wnd 151934205822 [1186985983,1604452351,2147483647,6417809407,16374560767] [233,3,0,3,7,3,31,3,223,2389,3,5,131,3,5,3,9241,3,5,3,17,3,89,3,11,3,263,3,5,3,7,3,5,3,3,41,3,13,3,17,3,23,11,3,101,3,0,3,53,3,3,0,3,5,3,17,3,5,3,0,3,0,3,13,3,29,5,3,269,3] d8 (k8.map fun t => (t,.exit)))=true := by decide +kernel
theorem x8 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s8 U) : False := by
  apply replay_sound ha k8 _ 2 w8 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s7 : Node := ⟨[283,524287,1566847,3448693,49217527],[],10141205009058569374733046126449,104,63963007⟩
private def k7 : List Node := []
private def d7 : Table := #[[]]
#time private theorem w7 : replay k7 2 s7 (.wnd 7995229114470 [98435053,441432703,1951960237,2147483647,3531461623] [3,7,3,233,3,0,3,7,3,31,3,223,3,7,3,13367,3,5,3,53,3,5,3,7,3,5,3,29,9241,3,5,3,17,3,5,3,7,3,5,739,3,5,3,5843,3,5,3,631,3,5,5,3,0,3,5,3,11,3,5,3,89,3,5,3,5,3,103,3,5,3,281,3,5,3,13,3,5,3,373,3,0,3,5,3,7,3,5,3,13,3,5,3,11,3,5,3,7,5,3,0,3,5,3,11,3,5,3,47,3,5,3,1163,3,5,3,5,3,71,3,5,3,11,3,5,3,7,3,5,3,17,3,5,3,7,3,5,3,59,3,5,3,20897,3,5,3,7,3,5,59,3,21101,3,19,3,14401,3,5,3,31,3,5,3,11,3,5,3,149,3,5,3,37,3,23,3,31,17,3,547,23,3,7,3,17,13,3,367,3,7,3,43,3,521,3,37,3,8713,3,17,3,59,0,3,233,3,7,3,3671,3,131,3,7,3,97,3,41,3,22751,3,137,3,109,3,19,3,79,3,17,3,11,3,9257,3,109,3,17,3,53,3,11,3,71] d7 (k7.map fun t => (t,.exit)))=true := by decide +kernel
theorem x7 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s7 U) : False := by
  apply replay_sound ha k7 _ 2 w7 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s6 : Node := ⟨[283,391711,3448693,49217527],[],4835703341855157599330351,83,63963007⟩
private def k6 : List Node := []
private def d6 : Table := #[[],[⟨2658455992155019276736886443552010593,63600780816,[51342344191],[7,3,31,3,5,3,3,5,3,11,3,281,3,5,3,37,3,0,3,5,3,11,13,3,11,3,5]⟩,⟨85070591792049808194035184604310863913,16514501745,[],[3,7,0,3,739,3,5,5,3,3,281]⟩,⟨19807040662329183681595725173,7039771024,[],[3,5,3,3,3,3]⟩,⟨41538374950240835149419179955104009,6081588996,[],[3,0,739]⟩,⟨9671406585458663061503189,4066231692,[],[3,3,5]⟩],[],[⟨1237940040134340206566837919,69992846204,[3531461623,51342344191],[3,7,3,31,3,0,3,5,3,11,3,281,3,5,3,37,3,0,3,5,3,11,13,5,3,11,3,5]⟩,⟨39614081304363854927196651479,8387183384,[],[3,739,3,5,3]⟩,⟨42535295917815970887086074674123745931,11299985797,[],[3,7,0,3,5,3,3,11,3,5,3,233]⟩,⟨19342813161007896210265847,4100327111,[],[739]⟩,⟨20769187485760586919061053615850283,5632728308,[],[3,0,3,3,3,5]⟩]]
#time private theorem w6 : replay k6 2 s6 (.wnd 3531461622 [98435053,441432703,802224127,1951960237,2147483647] [7,3,233,3,0,17,3,5,3,5,3,103,3,5,0,3,5,3,7,3,5,3,0,3,5,3,13,3,0,3,44699,14401,3,5,3,31,0,5,3,7,3] d6 (k6.map fun t => (t,.exit)))=true := by decide +kernel
theorem x6 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s6 U) : False := by
  apply replay_sound ha k6 _ 2 w6 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s5 : Node := ⟨[283,12241,1048573,1724347,6152191],[],9903520465462120808432459291,94,63963007⟩
private def k5 : List Node := []
private def d5 : Table := #[[⟨2596148429821547424140792238900341,65590820283,[51342474751],[7,3,31,3,7,3,0,3,0,3,59,3,5,5,3,7,5,3,11,5,3,0,3,19,701,3,821]⟩]]
#time private theorem w5 : replay k5 2 s5 (.wnd 6417809406 [100278271,196870111,1604452351,2147477503,2147483647] [3,7,3,233,3,0,3,9241,5,89,3,7,3,7607,3,89,331,3,191,3,7,3,3,0,3,13,3,1123,3,3,5,3,241,3,5,3,13,3,5,3,0,3,0,3,47,3,0,3,3,14401,3,5,3,31,3,5,11,3,12401,11,3,73,3,5,3,18973,3,5,3] d5 (k5.map fun t => (t,.exit)))=true := by decide +kernel
theorem x5 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s5 U) : False := by
  apply replay_sound ha k5 _ 2 w5 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s4 : Node := ⟨[37,12241,573763,579583,7995391],[],309485017694050134411424991,89,63963007⟩
private def k4 : List Node := []
private def d4 : Table := #[[⟨1427247693478744718869954958685141151944157787,29550221458,[16374560767],[3,5,3,3,3,0,7,0,3]⟩,⟨178405961737651780630880498398494649531309181,16717335087,[16374560767],[0]⟩]]
#time private theorem w4 : replay k4 2 s4 (.wnd 16374560766 [73441663,100278271,169833847,255852511,511705021,1023410041,1186985983,1604452351,2147483647,2744905087,5489810173,6417809407] [3,7,3,233,3,0,3,7,131,5,0,3,9241,3,89,3,11,5,3,7,41,3,31,3,0,3,3833,3,7,0,3,13,3,14303,3,19,3,5,3,79,3,331,3,191,3,7,3,74713,5,3,7,3,5,3,3797,619,3,0,3,11,3,101,3,7,3,5,3,0,3,5,3,0,3,5,3,101,3,5,3,0,3,47,3,0,3,0,3,5,5,61,3,5,3,29,3,5,3,11,7,3,1187,3,3917,3,5,3,11,3,7,3,61,3,0,3,7,3,0,3,7,3,601,3,19,3,107,3,5,3,157,3,5] d4 (k4.map fun t => (t,.exit)))=true := by decide +kernel
theorem x4 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s4 U) : False := by
  apply replay_sound ha k4 _ 2 w4 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s3 : Node := ⟨[37,61,191,283,751,12241],[],288231419191723627,59,249727⟩
private def k3 : List Node := [s4,s5,s6,s7,s8,s9,s10]
private def d3 : Table := #[[],[⟨41538378980372799544963024676335087,161624234,[98435053],[3,7,0,3,43,3,5,3,3,0,3,3]⟩,⟨680564790913747351754102548230318084191,166945767,[98435053],[3,7,7,0,3,19,619,3,3]⟩,⟨20769190789009108318511863981499557,99052147,[98435053],[3,0,619,5,3]⟩,⟨41538376596873814071068645901347443,384482168,[],[3,7,3,13,3,5,3,5,3,3,5,3,13,3,7,3,3,5,3,7,3]⟩,⟨1237940164413509998818157873,138507325,[],[3,7,5,3,3,13,3,3,3]⟩,⟨154742526737087776746417281,85076286,[],[3,3]⟩,⟨1267650651888402458337824933417,343535613,[196870111],[3,7,3,3,0,5,3,3,5,5,3,7,3,0,3,17]⟩,⟨154742536369269134559006137,68864978,[],[3,5]⟩,⟨1237940186899983987654636767,117408186,[73441663,100278271],[3,13,7,0,0,61,3,3,3]⟩,⟨1298074299393097935486261991204261,214407396,[98435053],[3,7,0,3,3,43,3,3,5,3,5]⟩,⟨649037190284757242032483575887671,109518505,[98435053],[3,0,619,3,3]⟩,⟨4835704098582213385067411,70755729,[],[3]⟩],[],[⟨10633826705407440863866631696161156679,54350717,[],[]⟩,⟨2596148562935795261769065701437649,19888444160,[115785727,217633783,310377607,2147477503,2147483647,3204439087,4966041727,7410286591],[3,7,3,233,3,0,3,7,3,13,3,5,3,7,3,5,3,11,3,0,3,5,3,7,3,5,3,5,3,71,3,5,3,11,3,13,3,5,3,0,3,5,3,3,5,3,17,3,5,3,7,3,3,3,31,3,7,3,37,3,7,3,0,3,43,61,3,5,3,29,3,5,3,7,7,3,19,3,131,3,7,3,7,3,41,3,107,3,7,3,29,3,0,3,7,3,0,3,19,0,3,7,3,61,3,0,3,3]⟩,⟨2475880284733863866963823137,168130590,[],[3,7,3,3,3,13,7,3,0,5]⟩,⟨2475880315486966110098800877,125405369,[100278271],[3,17,13,7,0]⟩,⟨2361183669704593548779,55133094,[],[]⟩,⟨590295847818254430917,157582211,[73441663],[3,7,17,3,0,3]⟩],[],[⟨309485075777835475748557123,65691657,[63963007],[0]⟩,⟨1237940157257353184706869209,146909151,[],[3,7,3,19,5,3,13,7,3,3,7]⟩,⟨38685630851149899265103857,2409755760,[84917071,93820927,103716103,115785727,310377607,327030271,487990483,511703623,867843583,1574961151,1765732351,2046820351,2147477503,2147483647],[3,7,3,233,3,0,3,5,3,71,3,3,13,3,5,3,0,7,3,19,3,0,7,5,3,0,3,5,3,31,97,3,11,3,73,5,3,29,3,5,3,5,3,17,3,3,31,3,3,7,3,3,7,3,5,3,41,3,53,3,23,3,3,17,3,0,3,3,11,3,29,3,0,19,3,5,3,5,3,0,3,5,0,3,11,3,53,3,5,3,7,3,5,0,3,5,3,19,3,47,3,5,3,3,5,3,0,3,5,3,11,3,7,3,61,3,5,3,29,7,3,41,3,107,29,3,0,3,7,3,7,3,5,3,23,3,11,3,19,3,53,3,11,3,0,3,7,3,61,0,3,7,3,11,3,29,3,5,3,17,5,3,89,3,5,3,3,5,3,0,3,41,3,0,3,7,7,3,17,3,31,3,0,3,0,3,0,3,5]⟩],[],[⟨2722259419013904654718749611006972547167,78800613,[],[3,13,3]⟩,⟨649037256108359550437255255333813,61068821,[],[]⟩,⟨83076770948972684550229565785990309,62662754,[],[]⟩,⟨316912664796542317139108644547,258011186,[217633783],[3,7,3,5,3,0,3,5,3,13]⟩,⟨316912690572638605285629767893,109507937,[],[3,3,3,3,5,3]⟩,⟨2596149004668278613866049785263927,63166549,[],[]⟩,⟨618970188759127116108691453,51240335,[],[]⟩],[],[⟨10141207045624781268104936516441,54235915,[],[]⟩,⟨20769191540266366409885848583293849,80929564,[],[3,3,3,3]⟩,⟨10384596419544601579891790450399539,61481993,[],[]⟩,⟨633825367890728850681387244523,112220190,[],[3,3,3,5,3]⟩,⟨9671409122048567197849921,45244040,[],[]⟩],[],[⟨2475880555917828872545155931,72614521,[63963007],[3,0]⟩,⟨309485015053875014279173111,828048815,[],[3,7,3,233,3,5,3,5,3,967,3,5,3,7,3,7,3,19,3,19,3,5,3,17,3,7,3,3,7,3,5]⟩,⟨2596148910834749225641801640842549,75474566,[],[3,3,3]⟩,⟨1298074536593800918538839976795239,56445020,[],[]⟩],[],[⟨9903522684417503608697347363,58498504,[],[]⟩,⟨162259320401738462331367622877629,52134471,[],[]⟩,⟨20769188891709009101312109943953953,227987056,[],[3,7,7,3,13,3,3,5,3,13,7,3,61,3,7,29,3,3,7]⟩,⟨316912695260561943788584217311,112172789,[100278271],[3,3,5,3,0,3,3,61,29]⟩],[],[⟨1208925940751483292316579,119758034,[98435053],[3,0,3,3,3]⟩,⟨316912739065281680286311048249,42725861,[],[]⟩,⟨21267651752995223076840856162475359643,77935368,[],[3,3,3]⟩,⟨649037274319033919218728310717561,62182402,[],[]⟩,⟨10633826541494891940022547353612686473,57810141,[],[]⟩,⟨19807043927179345718360017547,72055895,[],[3,5]⟩,⟨20282414138976700984246115849683,62609362,[],[]⟩],[],[⟨340282434290584593809818987615745046311,70713659,[],[3,13,3]⟩,⟨10384596579615453030294703400324797,58043979,[],[]⟩,⟨5316913147133279902204145382669568019,63949479,[],[]⟩,⟨324518632177092962710604835843391,57862177,[],[]⟩,⟨39614089275349712964146697827,59286129,[],[]⟩],[],[],[],[⟨316912711870917976358325432761,61522652,[],[]⟩,⟨38685632220140051470524601,90379875,[],[3,5,5,3]⟩,⟨166153509393852164369108448413954839,267969606,[196870111],[3,7,3,19,3,43,3,3,5,3,0,3,0,3,5,3,53]⟩,⟨83076759892216712262352312027342429,130885461,[],[3,3,619,3,3,3,3,3,3]⟩,⟨20282414111457686447186123571079,71990372,[],[3,3,3]⟩,⟨39614085275879369987719448099,157717154,[93820927],[3,7,7,3,3,13,7,3,11,5,0,61,3,7,29,3,3,5,3,3]⟩,⟨2535301510572327729029727134167,130805382,[98435053,100278271,115785727],[3,0,5,3,0,3,3,61,29,3,0]⟩],[],[⟨9444734469461694592853,62809031,[],[]⟩,⟨5192297943369947568167742570944861,67007577,[],[3]⟩,⟨20282411393497008694920815813179,815899340,[84917071,115785727,310377607],[3,7,3,233,13,3,5,3,3,5,3,71,3,13,3,5,7,3,19,3,3,0,3,5,11,5,3,29,3,5,3,17,3,3,7,3,7,3,5,3,53,3,3,17,3,0,61,3,5,3,7,3,41,29,3,0,3,3,7,3,23,3,11,3,3,53,3,0,3,7,0,3,7,3,3,29,3,5]⟩,⟨2535301473068941782998581450621,130200278,[98435053],[3,0,3,3,5,3]⟩,⟨4951761409463301014794835941,55356908,[],[]⟩,⟨158456368873526964666080585813,43368151,[],[]⟩],[],[⟨664614156895267013615316823739463227,58518453,[],[]⟩,⟨79228168288605203689212207769,878126684,[93820927,511703623],[3,7,3,233,3,5,3,7,3,5,3,71,3,13,3,5,7,3,19,3,3,5,3,17,3,3,7,3,7,3,5,3,11,3,29,19,3,5,5,3,0,0,3,11,3,3,47,3,5,3,5,3,0]⟩,⟨2361183596816848381661,93017003,[73441663],[3,7,0,3,5,5,61,3,3,5]⟩,⟨162259322418978882170848772845501,49827643,[],[]⟩,⟨4951761260028424954195822091,53877815,[],[]⟩],[],[⟨42535299307426750334715558818471395709,172992639,[98435053],[3,7,7,0,3,43,3,5,3]⟩,⟨21267650983707804689804191961429327999,97585239,[],[3,619,5]⟩,⟨2658456511910458185498542052734662981,81745116,[],[3,13,3,3]⟩,⟨633825456869491366714084531159,64694480,[],[3]⟩,⟨1267650705457094601516931863011,144559277,[],[3,7,7,5,3,3,13]⟩,⟨10141205493860295360636021656437,205158682,[196870111],[3,7,3,19,3,0,3,5,3,19,3,5]⟩,⟨1237940324981633667718972357,60662906,[],[]⟩,⟨20282415102473491558466649784487,51639029,[],[]⟩],[],[⟨5070603551931584506644438817423,70485094,[],[3,3,3]⟩,⟨81129642302493115239770373359389,1168568080,[98435053,654060031],[3,7,3,233,3,0,3,5,3,3,19,3,5,3,3,5,3,71,3,19,3,0,3,5,3,17,3,3,11]⟩,⟨162259317523008768349861767030239,55822527,[],[]⟩],[],[⟨151115745664299808229707,99568530,[],[3,3,3]⟩,⟨2535301643455173289678627282817,68676543,[63963007],[3,0]⟩,⟨1329228048143608111946627311431314383,1624765472,[98435053],[3,7,3,233,3,0,3,5,3,7,3,19,3,5,3,3,43,3,7,3,3,5,3,7,3,0,3,5,3,3,5,3,17,3,3,53,3,23]⟩,⟨664614065634128252133842398702860613,156976129,[98435053],[3,7,0,3,19,619,3,3,3,0,3,3]⟩,⟨81129658299299600371770592051861,57120080,[],[]⟩,⟨4951760868668084172882543833,97430872,[],[3,3,3]⟩],[],[⟨5316912521457185091166487266273462997,138276711,[],[3,7,7,3,43,3,3,5,3]⟩,⟨2658456426977899613736609349498154567,85479332,[],[3,619,5]⟩,⟨332307070740610629516197775031559773,74057511,[],[3,13,3]⟩,⟨170141210567038592048822592289437600371,87874528,[],[3,3,3]⟩,⟨5192298089055339558388804823908417,67513520,[],[3,3,5]⟩,⟨85070610603497431146097724369287452881,63104540,[],[]⟩,⟨649037278526356870823098947508517,53072534,[],[]⟩,⟨1208926034572407249243851,78736229,[],[3,3,19,3]⟩,⟨162259309815034600366448275334251,68866874,[],[3,3]⟩,⟨81129659981044034588335444189561,52665874,[],[]⟩],[],[⟨170141190545404751480337754576099763573,336203014,[196870111],[3,7,3,7,3,3,19,3,3,43,3,3,5,3,0]⟩,⟨5192297478043517180481774627695671,134101042,[],[3,3,43,3,3,5,3,3,3]⟩,⟨85070600592679884825083225134404433703,134385983,[],[3,7,7,3,19,619,3,3,3]⟩,⟨2596148901374600457174002728341181,87985068,[],[3,619,5,3]⟩,⟨166153528946229315047346517617248353,90199374,[],[3,3,3,3]⟩,⟨83076769668405898965517626739950283,66688663,[],[619]⟩,⟨20769191674900692836378723236429253,68565209,[],[3,3,3]⟩,⟨10384596486861769002886532956460183,52489266,[],[]⟩,⟨162259290720915794505830446254013,163524241,[],[3,7,3,43,3,3,3,5,3]⟩,⟨81129650433984034622809617460543,94498666,[],[3,619,3]⟩,⟨19807045543840846565699710093,56415696,[],[]⟩],[],[⟨604462930013351217060983,358979612,[196870111],[3,7,3,3,0,5,3,3,13,3,0,3,5]⟩,⟨73786990755005292263,61233311,[],[]⟩,⟨85070611914797795893895243158879092863,59004923,[],[]⟩,⟨4951760566925426479819234867,193341341,[115785727],[3,7,3,3,3,13,3,3,11,19,5,3,47,61,3,7,29,3,0,5,3,17]⟩,⟨4722367082410468902791,94519678,[],[3,17,7,3,5]⟩]]
#time private theorem w3 : replay k3 2 s3 (.wnd 63963006 [391711,499711,524287,573763,579583,783421,905833,1048573,1277461,1566847,1724347,2209663,2554921,3448693,4636663,5109847,5863807,6152191,6267367,7246663,7995391,15990781,16777183,21444607,27204223,27589567,31981567,42458461,49217527,54240223,55350271,60964741] [0,3,7,3,47,3,31,6803,5,19,5,467,0,3,5,3,41,449,3,5,19,3,0,67,3,5,11,3,5,5,3,13,5,3,163,3,11,3,13,3,5,3,7,3,0,3,5,3,7,79,3,5,3,7,0,3,29,3,23,5,3,7,3,5,5,3,0,3,5,3,29,3,0,3,7,3,5,3,0,3,5,3,5,3,7,3,5,3,0,3,5,3,0,3,53,3,317,3,7,3,0,3,577,3,113,3,53,0,3,0,3,13,3,1307,3,29,3,7,3,0,3,89,3,131,3,3,0,3,5,3,167,3,5,5,3,7,3,5,3,43,3,5,3,0,3,3,5,3,7,3,5,3,11,3,11,3,5,3,0,3,5,3,13,3,5,3,47,3,13,3,19,3,0,0,3,991,3,0,3,0,0,7,7,3,31,3,11,3,11,3,23,3,0,3,2381,3,5,3,0,3,5,3,229,5,3,3,43,3,5,3,67,3,5,3,113,3,7,3,29,47,3,5,3,7,3,5,3,7,3539,0,73,7,977,3,0,3,5,3,47,3,5,3,139,3,5,3,17,3,5,11,3,13,3,1051,3,0,3,683,3,83,11,3,71,3,7,3,1129,3,3,41,3,3,17,3,5,5,3,11,3,5,3,109,3,3853,11,3,5,3,0,0,3,0,3,7,3,3,0,3,47,3,0,3] d3 (k3.map fun t => (t,.exit)))=true := by decide +kernel
theorem x3 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s3 U) : False := by
  apply replay_sound ha k3 _ 2 w3 r
  intro n hn
  simp only [k3,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x4 ha
  · exact x5 ha
  · exact x6 ha
  · exact x7 ha
  · exact x8 ha
  · exact x9 ha
  · exact x10 ha
def s2 : Node := ⟨[37,47,61,191,283,383],[],564392348134597,50,563⟩
private def k2 : List Node := [s3,s11]
private def d2 : Table := #[[],[⟨147579537022469664209,369979,[249727],[3,0,47,3]⟩,⟨316919391190689040031574689009,846231,[524287],[3,0,11,11,3,13,3,3,19,13,3,29,3,47,3,3,3]⟩,⟨604483175107833581655817,536914,[524287],[3,0,13,3,3,19,13,29,3,5,3,3,3,47,3,3,11,11]⟩],[],[⟨316927815548412431832620744459,334369,[262111],[3,11,0,3]⟩,⟨604499243491928816811667,266200,[262111],[3,0]⟩],[⟨77374774495493711213745743,351501,[249727],[3,11,0,47,3]⟩,⟨147582478890180309559,276947,[249727],[3,0]⟩,⟨1153001945052994259,172005,[],[]⟩,⟨19807776849978342884517512461,484285,[262111],[3,11,349,0,3,3,3,3,3]⟩,⟨18890610384791177089097,231089,[],[]⟩],[⟨1180645414543875472163,307268,[],[3,13,47]⟩,⟨79232320343730601948322005357,343013,[262111],[3,11,0,3,3]⟩],[⟨75558986122155446860031,942472,[524287],[3,0,11,3,11,3,3,239,13,3,29,3]⟩,⟨144119094976953703,516438,[],[3,3,13,29,3,5,3,3,3]⟩,⟨18447977041628708891,179549,[],[]⟩,⟨37781454227643536830747,239659,[],[]⟩,⟨619005661393252698581296801,312615,[262111],[3,11,0,3,3]⟩],[⟨590327185231620352433,263415,[249727],[3,0]⟩,⟨4951978381999844413249396363,408459,[],[3,11,3,3,13,29,3,3,3]⟩,⟨154751467097374089150324517,345345,[],[3,11,3,3,3,3,3,47,11,5]⟩,⟨79230740948895852097097587307,491653,[262111],[3,11,11,349,0,3,3]⟩,⟨151122497348599941135091,357165,[262111],[3,0,3,3]⟩],[⟨151124076562540093767277,325813,[249727],[3,11,0,3,3,47,3]⟩,⟨295162268619732352199,287695,[],[3,13]⟩],[⟨604501495579765723943203,250664,[],[]⟩,⟨18890933297198001176077,231734,[],[]⟩],[⟨18889833897724298805913,3285496,[524287,573763,579583,2338603],[3,0,3,7,11,3,13,3,3,239,3,5,13,3,661,3,29,3,7,3,3,0,3,5,13,5,5,3,43,3,5,3,7,3,3,0,3,0,3,5,3,47,3]⟩,⟨2417994798823316503052261,236464,[],[]⟩,⟨4612015591395241693,195916,[],[]⟩,⟨75563383699710969461099,219027,[],[]⟩],[⟨2417985790513633311965429,252342,[],[]⟩],[⟨9671949212789181618924857,249528,[],[]⟩,⟨18448005177791988241,204800,[],[]⟩,⟨302252597832618181381463,228732,[],[]⟩,⟨9671848160734274995574767,394231,[],[3,11,13,3,29,3,3,3,47,11]⟩,⟨1237992498758856379586182469,377586,[],[3,11,3,3,47]⟩,⟨2361312236521235348797,292889,[],[3,3,3]⟩],[⟨4835871740610974352549097,2066836,[249727,524287,573763,579583],[3,0,3,11,3,13,349,3,29,0,3,967,3,29,3,7,3,0,3,5,5,3,43,3,5,3,3,739,3,0,3,3,47,3,47,3,5,3,5,3,3,139,3,11,3,13,11,3,71]⟩,⟨4611954668845319669,240341,[],[]⟩],[⟨604493510400224894335499,316070,[249727],[3,11,0,47,3]⟩,⟨1152993999912567187,254472,[249727],[0]⟩],[],[⟨154748375129680302011876573,421787,[],[3,11,13,3,13,47]⟩,⟨295162718790163779349,318803,[],[3,13,3,47]⟩],[⟨19343397497072121357537839,2118440,[249727,524287,1729687],[3,0,3,7,11,3,0,11,3,13,3,349,3,29,0,3,967,3,29,3,7,47,3,5,3,5,3,3,139,3]⟩,⟨36895054898573859607,376782,[249727],[3,0,3,3,47,3,11]⟩,⟨79230214244558855381209590007,3089308,[524287,573763,579583,2338603],[3,0,3,7,11,3,13,3,13,3,97,3,3,19,3,233,13,3,661,29,3,7,3,3,0,3,5,5,5,3,43,3,5,3,3,0,3,0,3,5,3,47,3,47,3,5,3,107,31,3,3,5,3,3,139,3,11,3,13,3,11,3,71]⟩],[⟨19807821914612849618579269181,405647,[],[3,11,3,3,13,29]⟩,⟨37780885031775483617653,309496,[],[3,3,3,3,3]⟩,⟨619003005431527374785503379,337785,[],[3,11,3,3,47,5]⟩,⟨1180669004565266833627,274633,[],[3,3,3]⟩,⟨604487193573680311412117,348499,[262111],[3,0,3]⟩],[⟨38687272714545556723052779,422945,[],[3,11,13,3,13,3,3,47,11]⟩,⟨2417921517274523273886479,553634,[524287],[3,0,11,13,3,3,19,13,29,47,3,3]⟩],[⟨2417998486658373690736111,263458,[],[3,11]⟩,⟨75563498946152187253249,241366,[],[]⟩,⟨151122841167099126569411,297416,[],[3,3,3]⟩,⟨309499556153074838402171587,382984,[],[3,11,3,3,3,47,11]⟩,⟨4722654175458548227949,262652,[],[3,3,3]⟩],[⟨73791679416416916167,188281,[],[]⟩,⟨2306021910511235753,180460,[],[]⟩,⟨38687213710256939135075129,389924,[],[3,11,13,29,47]⟩,⟨73790908444539791377,300258,[],[3,13,3,3]⟩,⟨9445205260956705751739,279981,[],[3,3]⟩],[⟨19343783090614823354207689,358967,[249727],[3,11,0,3,3,47,3,11]⟩,⟨576473713652565761,533718,[524287],[3,0,11,3,13,29]⟩,⟨151125117940041010521389,225309,[],[]⟩,⟨288251819453910757,188197,[],[]⟩,⟨2476011193744964372245032887,302149,[262111],[3,11,0,3]⟩,⟨4722674438993009121631,245370,[],[]⟩]]
#time private theorem w2 : replay k2 2 s2 (.wnd 249726 [751,1531,1951,3061,4513,6007,6121,8191,11467,12241,15607,16381,24481,27823,31231,48991,72223,91621,97927,98047,131071,183487,195967,216211] [3,23,3,0,3,7,3,0,157,7,23,5,13,3,7,3,5,3,103,11,3,151,181,3,7,7,3,5,3,0,3,0,3,17,3,5,3,0,3,7,3,0,3,23,3,13,41,3,5,3,19,5,3,79,3,5,0,3,47,3,7,3,47,3,0,3,149,3,0,3,37,3,0,3,0,19,3,0,3,7,3,97,3,3,0,3,11,3,127,3,0,3,5,3,31,3,5,3,11,3,5,3,7,3,5,3,17,3,5,3,131,5,3,0,3,0,3,37,3,0,3,11,7,7,0,3,3,113,3,5,3,7,3,29,3,5,0,3,31,3,53,3,17,3,11,3,3,3,59,7,3,17,3,83,3,5,13,3,5,3,3,0,3,7,3,0,3,7,3,5,3,19,3,5,3,7,59,277,3,7,3,5,3,11,3,5,43,3,211,3,3,23,3,7,3,0,3,5,3,0,3,3,5,3,0,3,5,3,3] d2 (k2.map fun t => (t,.exit)))=true := by decide +kernel
theorem x2 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s2 U) : False := by
  apply replay_sound ha k2 _ 2 w2 r
  intro n hn
  simp only [k2,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl
  · exact x3 ha
  · exact x11 ha
def s1 : Node := ⟨[37,47,61,191,283],[1],4420827792177,43,563⟩
private def k1 : List Node := []
private def d1 : Table := #[[],[⟨564573272606501,4871,[2251],[3,47,0,3,31,3,5,3,5]⟩,⟨17651957780111,4136,[2251],[3,0,31,5,3,3]⟩,⟨2259295884871131,4824,[4583],[3,37,47,3,5,31,3,5,5,29,0,3,5,53]⟩,⟨70639184509041,4181,[2927],[3,37,3,31,5,5,29,3,0,3,53]⟩,⟨282621491692171,3453,[],[3,5,31,3]⟩,⟨8836448484481,3067,[],[5,31,3]⟩],[⟨18054013061988227,6382,[3547,6007],[3,47,0,3,0,31,3,5,3]⟩,⟨564477087022697,5176,[3547],[3,0,3,31,3,5,3]⟩,⟨141394016762907,3447,[],[37,31,5,5,29,31,5,3]⟩,⟨4420827792177,3106,[2927],[37,31,5,29,0,31,5,3]⟩],[⟨4515930643847243,5129,[],[3,47,3,3,5,3,5]⟩,⟨141195166209473,4321,[],[3,3,3,5,3,3]⟩],[⟨1129878314132419,3978,[3547],[47,0,31,5,31]⟩,⟨35326795060009,3474,[],[31,5,31]⟩]]
#time private theorem w1 : replay k1 2 s1 (.wnd 2250 [563,751,887,1697,1951] [3,23,13,5,3,19,3,5,3,0,7,3,5,3,0,17,7,0,3,0,7,3,7,0,5] d1 (k1.map fun t => (t,.exit)))=true := by decide +kernel
theorem x1 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1 U) : False := by
  apply replay_sound ha k1 _ 2 w1 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s0 : Node := ⟨[37,47,61,71,191],[1],1109112272949,41,192⟩
private def k0 : List Node := [s1,s2,s12,s13,s14,s15,s18,s40]
private def d0 : Table := #[[⟨1109112272949,7400,[563,751,887,1951,2927,3407,4513,4583,6143,6673,7103],[3,23,3,13,5,37,0,7,3,5,3,5,29,0,3,5,3,7,23,13,0,5,3,0,3,17,7,0,5,0,3,31,3,0,7,5,13,0,3,3,7,3,5,0,5,53,0,3,0,3,5]⟩],[⟨17646632626003,18156,[1123,8191,15583],[3,23,3,0,3,7,3,5,3,0,0,3,5,3,7,7,3,5,3,17,3,5,3,7,3,3,7,3,5,3,3,3,7]⟩,⟨2210358501409,10924,[1123,1951,4513,8191],[3,23,3,0,0,3,5,3,7,3,5,3,3,5,3,7,3,3,0,3,37,3,3,7,3,5,3,3,7,0,3]⟩,⟨140858633689567,65120,[8191,15583,28351,41641],[23,3,0,3,7,3,5,3,0,3,5,7,3,19,3,0,3,31,3,5,3,11,3,5,3,17,3,5,3,31,3,53,3,17,3,0,3,83,13,3]⟩],[⟨141596666846489,42208,[751,1531,1951,4513,6673,8191,11467,27823,31231],[3,23,3,0,3,7,3,0,3,11,3,127,7,3,5,3,17,3,3,5,3,7,3,5,3,37,3,0,3,37,3,0,3,3,17,3,0,3,31,3,53,3,7,13,3,0,3,5,3,0,3,3,7,3,5,3,19,3,3,3,23,3,7,3,11,0,3,5,3,3,5,3,0]⟩,⟨35339091844379,12796,[751,6673,8191],[3,23,3,0,7,3,5,3,3,7,3,19,7,3,5,3,17,3,5,3,7,3,0,3,31,3,53,0]⟩,⟨4426457089337,8732,[751,1951,6673,8191],[3,23,3,0,3,7,3,19,7,3,5,3,3,5,3,7,3,0,3,37,3,0,3,31,3,0,3]⟩]]
#time private theorem w0 : replay k0 2 s0 (.wnd 562 [281,283,383,443,487] [3,7,0,3,3,0,5,3,0,5,3,0,5,13,0] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  simp only [k0,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact x1 ha
  · exact x2 ha
  · exact x12 ha
  · exact x13 ha
  · exact x14 ha
  · exact x15 ha
  · exact x18 ha
  · exact x40 ha
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,47,61,71,191],[1],1109112272949,41,192⟩ U) : False := x0 ha U r
end OMA.FortySeven191

namespace OMA.FortySeven281
open ElevenCensusReplay ElevenReplaySound FortySevenLeafHint
open FortySevenLeaf (Table)
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
def s15 : Node := ⟨[37,283,1123,3061,8191,15583],[],1180734805213411121273,71,16381⟩
private def k15 : List Node := []
private def d15 : Table := #[[]]
#time private theorem w15 : replay k15 2 s15 (.wnd 524220 [16381,83101,131071,143743,262111] [3,7,3,0,3,5,11,7,3,181,3,7,3,19,5,3,7,3,5,0,3,7,3,0,47,3,7,3,13,3,5,3,0,3,3,11,3,5,3,19,3,5,3,47,7,3,0,3,491,43,3,211,3,11] d15 (k15.map fun t => (t,.exit)))=true := by decide +kernel
theorem x15 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s15 U) : False := by
  apply replay_sound ha k15 _ 2 w15 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s14 : Node := ⟨[72073,143743,391711,579583,16777183,67108351],[],680564737143802863681677747335263915767,130,85335541⟩
private def k14 : List Node := []
private def d14 : Table := #[[]]
#time private theorem w14 : replay k14 2 s14 (.wnd 51342344190 [536866807,802224127,1186985983,2147483647,37787009023] [3,233,3,0,3,7,3,31,9241,3,5,3,5,3,7,3,5,17,3,5,3,5059,3,29,3,5,3,59,3,3,0,3,7,3,761,3,11,3,5,3,17,3,5,3,33773,5,3,0,3,5,3,17,3,3,0,3,44699,3,37,3,11,3,5,3,19,3,5,3,3,5,3,7,3,5,3,0,11,3] d14 (k14.map fun t => (t,.exit)))=true := by decide +kernel
theorem x14 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s14 U) : False := by
  apply replay_sound ha k14 _ 2 w14 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s13 : Node := ⟨[487,24481,83101,4636663,67108351],[],79228163213101351093323744227,97,85335541⟩
private def k13 : List Node := []
private def d13 : Table := #[[⟨664613998082959459376665080279884669,195370532068,[10892214271],[3,31,3,223,5,3,37,3,59,3,5,3,3,461,3,3259,0,3,7,3,23,7,3,5,3,53,181,3,5,3]⟩]]
#time private theorem w13 : replay k13 2 s13 (.wnd 10892214270 [200548351,536866807,593492863,802193407,2147483647] [7,3,233,3,0,3,7,9241,3,103,3,5,5,3,11,3,29,3,5,3,23,3,29,3,2879,31,3,0,3,7,3,761,5,3,0,3,5,3,17,19,3,7,3,13,3,0,3,0,3,7,3,101,3,3,5,3,19,3,5,3,857,3,3,5,3,7,3,5,3,3,271,3,5,3,7] d13 (k13.map fun t => (t,.exit)))=true := by decide +kernel
theorem x13 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s13 U) : False := by
  apply replay_sound ha k13 _ 2 w13 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s12 : Node := ⟨[487,24481,83101,579583,4194271],[],618970020245404269578394347,90,85335541⟩
private def k12 : List Node := []
private def d12 : Table := #[[⟨166153499479670663346854499617950937,1419210128184,[137437872127,151934205823,261456134143],[223,3,7,3,3,461,3,1063,0,3,5,3,0,3,19,3,7,3,233,2029,3,7,0,3,5,7,5,3,61,3,5,3]⟩]]
#time private theorem w12 : replay k12 2 s12 (.wnd 137437872126 [1186985983,2147483647,4085219953,10892214271,32681759623] [3,0,3,7,3,31,3,5,3,17,3,7,5,3,0,3,5,9241,3,5,3,17,5,3,7,3,5,3,3,31,3,43,3,7,3,0,3,5,3,17,3,5,3,13,3,0,3,7,3,5,3,7,3,22147,3,11,3,5,3,7,101,3,7,3,23,3,3,5,3,7,3,5,3,0,3,5,3,7,3,3,9631,3,7,3,349,3,7,3,5,3,181,3,5,5,3,7,3,5,3,11] d12 (k12.map fun t => (t,.exit)))=true := by decide +kernel
theorem x12 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s12 U) : False := by
  apply replay_sound ha k12 _ 2 w12 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s11 : Node := ⟨[283,1123,1048573,9225343,50138623,67108351],[],2658456007293286242877913470503405011,122,85335541⟩
private def k11 : List Node := []
private def d11 : Table := #[[],[⟨6277101738997460917969067920270557830680524234473661850739,31291805783,[],[3,5,29,3,5,59,3,5,3,13]⟩,⟨2923003277704335840266851596784502932552726551437,15371435085,[],[3]⟩,⟨3064991084922105741443746084431907381052629047315682649,17292842337,[],[3,5,59,3,3]⟩,⟨1427247694856186134880377081833912275213068967,10620260580,[],[]⟩,⟨49039857377447163816502776959159646683092337127333209459,12657493979,[],[3]⟩]]
#time private theorem w11 : replay k11 2 s11 (.wnd 10413965310 [536866807,588775423,1180843903,2147477503,2147483647] [3,233,3,0,3,7,9241,3,5,3,5,3,7,5,3,2447,3,29,3,5,3,3,0,3,7,3,761,3,11,3,5,3,163,5,3,0,3,5,3,3,5,3,0,3,5,3,0,3,5,3,733,67,3,107,3,5,3,31,3,5,43,11,3,73,3,701,3,7,3,29,3] d11 (k11.map fun t => (t,.exit)))=true := by decide +kernel
theorem x11 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s11 U) : False := by
  apply replay_sound ha k11 _ 2 w11 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s10 : Node := ⟨[37,283,487,1123,12241],[],18015523991342627,55,16381⟩
private def k10 : List Node := [s11,s12,s13,s14]
private def d10 : Table := #[[],[⟨154742508581449232587357667,2360693992,[200548351,593492863,802193407,2042610463,2147483647],[7,3,233,3,0,5,3,0,3,3,11,3,0,3,19,3,7,3,3,0,3,0,3,3,5,3,19,3,349,3,5,3,0,3,5,3,7,5,3,271,3,5]⟩,⟨166153533448168411090480344513810287,78247310,[],[]⟩,⟨5316912939373075441323126193962883853,88964271,[],[]⟩,⟨5192296992803524777820592169553339,618735073,[536866807,588775423],[7,3,233,31,3,0,3,5,3,13,3,5,3,5,3,5,3,0,431,3,0,3,5,11,3,11,3,0,3]⟩,⟨10141205215186270873407734847419,392537045,[],[7,3,3,5,13,3,3,11,3,5,5,3,5,431,0,3,3,2459,3,11,0,3]⟩,⟨20769189808297536404114173051299221,139968363,[],[7,31,5,13]⟩,⟨40564824448798725422766665448341,123826723,[],[5]⟩,⟨1329228022041182104826583863176438007,810002771,[802224127],[7,3,233,19,3,5,3,5,3,3,13,3,0,3,11,3,3,11,3,173,3,5]⟩,⟨332307022440608026365078914363104379,226305721,[200555743],[7,19,3,0,229,3,173,0,3,2969]⟩,⟨680564860306419199542285392658950381309,86103486,[],[]⟩,⟨1329228262593170720335638834296513789,79711374,[],[]⟩,⟨10889036254844365263275764963026023319629,339371428,[],[7,3,31,3,3,5,3,5,13,3,3,5,173,3]⟩,⟨21267649252157988495691360222348242509,257867961,[],[7,3,3,5,13,3,3,173]⟩,⟨5444518620889808233941607060298224762877,116125765,[100278271],[0]⟩],[⟨42535299780825022298178712793294468039,173803780,[],[7,3,19,3,1777,3,0,3]⟩],[⟨324518585009120448639421441501193,144917375,[],[7,3,229]⟩],[⟨2535301308255863508123906250409,1505196480,[188140663,200548351,536866807,802193407,886799743],[7,3,233,3,31,3,0,3,3,7,3,5,19,3,7,3,3,0,3,0,3,5,3,19,7,3,3,5,3,7,5,3,271,3,0,3,5,3,17,3,11,3,0,3,5,3,3,5,3,0,3,19,3,271]⟩,⟨4951760441474776900319134889,278645448,[188140663,200548351],[7,3,3,7,3,11,19,3,0,3,5,349,3,3,5,3,0,3,3,0,3,5,3]⟩,⟨1329228255418465619135748389180200289,71674851,[],[]⟩],[⟨10633825726432519564958796682554234953,84579890,[],[]⟩,⟨5316912631060718840065507449082076207,131297791,[],[1777]⟩,⟨332307065558798391788428285772259329,79818467,[],[]⟩],[⟨79228166479199715972844171841,279750924,[],[7,3,3,3,7,3,3,5,173]⟩,⟨41538379768303372950381227728878413,118680487,[],[1777]⟩],[⟨1329228197379107593071210035335370471,105497342,[],[1777]⟩,⟨41538382099258759548834787909960991,80423034,[],[]⟩],[⟨21267651123669437772182855533627608101,106634475,[],[7]⟩,⟨2596148602701094911788501465811761,209567602,[200555743],[7,3,3,0,5,3,173]⟩,⟨1361129679811757380116286536067827970829,102664782,[],[3]⟩,⟨2658456445496728888022025642813757709,93705185,[],[]⟩],[⟨166153529624188464684531646579577423,88171205,[],[]⟩,⟨5192297917151098898436394940810183,68667160,[],[]⟩],[⟨170141203918712445572527738220113788077,133064177,[],[7]⟩,⟨332307065415611277278196040229751347,79990410,[],[]⟩,⟨174224580130473787192903350512779880064539,337197175,[],[7,3,31,3,3,5,3,5,7,3,13,3,3,5]⟩,⟨340282388137973018606298865174925422619,256610707,[],[7,3,3,5,7,13,3,3]⟩],[⟨664614137228835050631827332345305989,76317661,[],[]⟩,⟨40564824653384534462497875627629,119175087,[],[3,3]⟩,⟨79228174331742472952942310509,107269148,[],[3]⟩],[⟨21267649303396939283017642539701898263,248229419,[],[7,31,3,3,3,13,3,173]⟩,⟨41538378164671938202808849010777623,201618554,[],[7,3,3,3,13,3,3,173]⟩,⟨10384595070240281715879723596904731,122788302,[],[3]⟩],[],[⟨5192296966616544059326550826622931,768647597,[588775423],[7,3,233,5,3,11,3,5,3,13,3,5,3,11,3,5,3,0,5,3,0,3,5,11,3,2459,3,0,3,7]⟩,⟨2658456100296072737835552557457136883,391214645,[200555743],[7,3,3,5,19,3,3,0,3,11,173,3,0,3,3,7,2969,3]⟩,⟨43556147669033859299900209488043501122629,148176821,[100278271],[7,3,3,3,13,0]⟩],[⟨1329228024906354546718174585859335421,2921235956,[200555743,1180843903,2147483647],[7,3,233,3,0,3,5,3,0,3,3,0,3,5,3,229,3,7,3,31,3,7,3,5,3,3,11,3,5,3,0,3,5,3,31,5,17,3,11,3,3,7,3,19,3]⟩,⟨83076758086022372617714686887037587,159199197,[],[7,3,3,3,3,173,0]⟩,⟨5192297625781666890075632704803269,94744174,[],[]⟩],[⟨5070603134688092043778193086037,96744136,[],[]⟩,⟨9903521895012781826065902677,87712216,[],[]⟩,⟨40564820428296914036675402796809,465119146,[],[7,3,5,3,11,3,5,3,7,3,11,173,3]⟩]]
#time private theorem w10 : replay k10 2 s10 (.wnd 85335540 [24481,36037,72073,83101,97927,131071,143743,275641,391711,524287,551281,579583,635617,783421,905833,1048573,1102567,1149943,1153183,1329631,1566847,2542471,4194271,4636663,6267367,7246663,9199543,9225343,11922733,12534271,16777183,17500831,20339743,20396941,21333607,21444607,28985503,33554167,47035657,50138623,67108351,70003327] [3,7,3,0,3,0,3,7,3,47,3,31,3,17,5,19,107,3,23,3,5,3,79,3,5,3,89,3,5,3,5,3,7,5,3,23,5,3,41,449,3,5,5,3,13,3,7,3,0,3,1949,3,7,3,12329,79,3,5,3,7,11,3,53,3,7,3,5,3,13,3,5,3,5,3,0,3,5,3,7,3,5,3,13,3,5,3,7,3,5,3,5,3,0,3,5,3,29,3,0,3,7,3,19,3,5,3,0,3,5,5,3,0,3,5,3,7,331,3,41,3,157,3,19,0,3,5,3,0,3,5,0,3,577,3,113,3,53,0,3,79,3,7,3,53,3,5,3,0,3,5,3,23,3,5,11,3,13,3,0,3,71,3,0,7,3,5,3,13,3,5,3,0,7,3,11,3,89,3,7,3,53,3,5,3,7,3,5,3,0,3,5,3,0,3,5,3,0,3,5,3,7,3,5,11,3,151,3,7,3,37,3,0,3,7,0,3,0,3,0,3,0,3,13,3,1307,3,3,5,3,0,3,5,3,29,3,5,3,13,3,2621,5,5,3,3,5,3,23,3,5,3,7,3,5,3,47,1583,7,7,3,41,3,0,3,5,59,3,43,3,0,3,0,3,11,3,5,3,0,3,5,3,167,3,5,3,13,5,17,5,569,3,0,3,19,5,3,487,5,3,7,3,0,3,0,3,7,3,11,3,0,3,0,3,223,3,17,3,11,19,3,5,3,47,3,5,3,7,3,5,3,61,761,601,29,31,7,0,3539,13,3,73,3,977,3,7,3,5,191,3,61,3,19,3,5,3,277,3,7,3,11,3,5,3,23,3,0,3,7,61,3,877,3,7,7,3,5,3,0,3,0,3,5,3,47,3,5,0,3,491,3,0,3,67,3,1061,3,10331,0,3,7,3,29,3,31,3,7,3,41,3,79,3,43,3,211,3,11,3,13,3,1051,3,0,3,5,3,431,3,5,3] d10 (k10.map fun t => (t,.exit)))=true := by decide +kernel
theorem x10 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s10 U) : False := by
  apply replay_sound ha k10 _ 2 w10 r
  intro n hn
  simp only [k10,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact x11 ha
  · exact x12 ha
  · exact x13 ha
  · exact x14 ha
def s9 : Node := ⟨[487,6121,131071,143743,524287,579583,19396213],[],85070591789780106691208621874108175691,127,686143687⟩
private def k9 : List Node := []
private def d9 : Table := #[[],[⟨22835963083984880824753786710717522776774410763,529896107267,[],[223,3,31,3,7,3,5,3,3,7,3,5,3,5,521,3,13,3]⟩,⟨43556142967829113691397531177509226152459,357568872017,[],[223,3,7,5,3,3,7,3,5,3,5,521,3,13,3,3,11,5,3,89,3,7,3]⟩,⟨3064991082030151122060671619674364268046218287917672867,184902000275,[],[223,31,3,3,5,3,3,521,3,5,11]⟩,⟨5846006549977785020346998099843409258439825140131,160856626608,[],[223,3,3,5,3,3,3,5,7,3,5,11]⟩,⟨1496577676769916093257223797866846741107250252717313,167365561897,[],[223,31,3,5,3,3,521]⟩,⟨2854495385726345693392429143328461151966436609,145254960323,[],[223,3,3]⟩]]
#time private theorem w9 : replay k9 2 s9 (.wnd 102693339102 [1526234623,2042610463,2147483647,3209166847,6418333693,8170488607,12209876983,68718952447] [0,3,7,3,31,3,5,3,11,11,3,5,5,3,13,3,0,3,5,3,9241,3,5,3,17,5,3,15017,3,5,5,3,0,3,5,3,7,3,5,3,8627,3,3,5,3,17,3,5,3,59,3,5,3,20897,3,19,3,5,3,29,3,13,3,61,3,0,5,3,3,0,3,21227,3,19,5,3,13,3,271,3,5,3,19,5,3,7,3,5,3,619,3,29,3,7,3,11,3,5,3,7,3,5,47,3,192781,9631,3,7,3,349,3,19,3,0,3,7,3,23,3,199,3,3823,3,0,3,5,3,211,3,0,3,5,3,563,3,5] d9 (k9.map fun t => (t,.exit)))=true := by decide +kernel
theorem x9 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s9 U) : False := by
  apply replay_sound ha k9 _ 2 w9 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s8 : Node := ⟨[37,131071,275641,1048447,1149943,12535807,16777183],[],87112286117089674034591364191194363114299,137,686143687⟩
private def k8 : List Node := []
private def d8 : Table := #[[],[⟨1427247694037660101000198174674406122572491733,17147975772,[],[]⟩,⟨174224572046366460452717837623716897060437,15245581821,[],[]⟩,⟨25108406957995651647166150448358963698349270117873847697273,27476034244,[],[3,5,3,5,3,3,3,61]⟩,⟨3064991084096559395488842889683122974450907753618709497,23329781355,[],[3,5,3,3,3,3,61]⟩,⟨49039857347475847903190250906236170638278419331558999417,22197008953,[],[3,5,5,3,3,3,61]⟩,⟨5986310712058781873599846291804748891139406991761913,19410153203,[],[3,5,3,3,3,61]⟩],[],[⟨3064991083164334469042293923872536697661103568660190251,38511451228,[37681332223],[3,31,5,3,5,3,211,3,0,3,0,3,7,61,3]⟩,⟨374144419375145299591483773002133375794870828173739,30831257251,[],[3,5,211,3,3,3,3,61]⟩,⟨11692013111751370485367961662694311403224049844359,14275801989,[],[]⟩,⟨1427247694471761160511804767975084363681260551,12932351664,[],[]⟩,⟨22835963112447322819213184400205200090298251911,12533474616,[],[]⟩]]
#time private theorem w8 : replay k8 2 s8 (.wnd 14842395486 [927649717,1361532511,2147483647,6418333183,8588877823] [3,0,3,7,5,9241,3,1741,3,56873,13,3,5,3,3,17,3,5,3,5,3,0,3,3,13,3,5,3,5,3,0,3,3947,3,19,8941,3,13,3,29,3,5,3,67,3,677,3,0,3,7,3,0,3,17,3,7,3,13,3,5,3,17,3,3,11,3,5] d8 (k8.map fun t => (t,.exit)))=true := by decide +kernel
theorem x8 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s8 U) : False := by
  apply replay_sound ha k8 _ 2 w8 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s7 : Node := ⟨[37,6121,131071,524221,1102567,1149943],[],5070602405026749379563863977319,103,686143687⟩
private def k7 : List Node := []
private def d7 : Table := #[[],[],[⟨196159429230913213867200939621962168526195488815168527893,39508446287547,[],[431,3,7,5,3,37,7,3,5,3,5,3,5,3,11,3,17,3,73,3,5,7,7,3,17,3,3,727,3,3,13,3]⟩,⟨803469022130196203090962007883711922567908422693994895909121,18337099251227,[10694158974943],[431,3,3,0,7,3,3,5,3,3,17,3,13]⟩,⟨12855504354101382439620142064950107382823069813228948254279193,6981888219144,[],[0,5]⟩,⟨6582018229293921531702586471213186969624663947244184373788005121,11576133733617,[],[431,5,7,3,7,3,5,5]⟩,⟨784637716925133214960263036087354083973813738083599766273,6981851653870,[],[7,5]⟩,⟨822752278663034528913485506318305286008347658780028154747068829,6090682002611,[],[73,3,3,71]⟩,⟨2993155353261082989883752203035796694275428424149451,5667464495506,[],[7]⟩,⟨411376139331585469652259898681228864849562532324466817343340073,5126345660085,[],[]⟩]]
#time private theorem w7 : replay k7 2 s7 (.wnd 5085202481076 [1361532511,1855299583,2147483647,3209166847,6418333693,29684793343,37681332223,68718952447,87138080767,102693339103,237447998833,274842779647,289029118513,334192467967,410770222591,474956693503,635650310143,635655159511,821546712703,1099503239167,2083485126487,2535778407361,3799653548023,5084552631133] [0,3,7,3,31,3,223,3,7,3,13367,3,47,11,7,3,5,3,31,3,5,3,5,3,0,19,3,7,11,3,5,5,3,13,3,13,3,5,3,5,3,53,3,5,3,41,3,5,431,3,5,3,67,31,3,5,3,26627,3,5,3,11,3,5,3,311,5,3,11,3,5,3,73973,5,3,13,3,5,3,0,3,5,0,3,5,3,0,3,5,3,277,3,9241,3,5,3,17,3,5,3,7,3,5,5,3,11933,3,5,3,7,3,5,3,2477,1741,3,56873,3,83,3,23,3,619,3,317,13,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,7355633,3,0,3,3,37,3,73,3,17,3,0,3,1423,3,41,5,3,13,929,3,5,3,13,3,61,3,0,3,11,3,0,3,311,5,3,11,3,5,0,3,5,3,31,17,3,7,3,6337,3,3,0,3,21227,3,19,3,23,3,29,3,13,5,3,1601,3,5,3,37,3,5,19,3,5,3,193,3,5,3,47,17,3,7,3,67,3,18047,3,7,3,619,3,29,3,7,3,11,3,0,3,7,3,29,3,5,3,7,3,5,3,1439,3,5,3,11,7,3,7,3,23,3,11,3,1321,3,101,198571,3,0,3,7,19,3,7,3,1789,3,269,3,5,3,13,3,0,3,17,3,7,3,0,3,19,3,7,3,19,3,16139,3,7,3,41,3,0,3,7,3,3,5,3,13,3,5,3,31,3,5,3,642701,3,3,11,3,5,3,107,3,5,3,0,3,5,0,0,3,5,3,0,3,5,3,0,3,5,3,107,3,0,3,166219,3,13,3,0,3,5,3,7,7,3,5,3,11,3,5] d7 (k7.map fun t => (t,.exit)))=true := by decide +kernel
theorem x7 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s7 U) : False := by
  apply replay_sound ha k7 _ 2 w7 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s6 : Node := ⟨[37,6121,131071,262111,524287,1102567,1149943],[],1329227997182529396957540083774730323,121,686143687⟩
private def k6 : List Node := []
private def d6 : Table := #[[],[⟨374144419157020101958761542618674137221315842295033,16954001673465,[],[3,431,3,5,3,5,3,5,3,317,3,29,3,5]⟩,⟨44601490397138641705733693602802302438753529,8067930170560,[],[3,3,3,5,317,3,3,311,31]⟩,⟨93536104789186638248998291573905137166703146754769,147941912633184,[],[3,7,3,2351,7,3,0,3,3,37,3,3,11,3,5,29,3,0,3,67,3,5,3]⟩,⟨44601490397146606852235889812084123384102129,7315097259452,[],[3,3,3,5,317,3,5,3,13]⟩,⟨392318858462705226846328485973565291773768713771817539257,6049174253901,[],[3,3,41,3,317,3,3,5,1301]⟩,⟨46768052394755129991982692355106437967279934445241,4501348052788,[],[3,41,3,317,5,311,3]⟩,⟨187072209579190702695150263574715933762120409509337,3584062775471,[],[3,317]⟩,⟨22300745198650460860335322062044051304312281,2977459240319,[],[317]⟩],[],[⟨803469022131151043900849115155235406559336444470616183428007,7763425789797,[],[3,3,3,311,5,2477,3,3]⟩,⟨842498333351726531339509801187054629769483983662865695128243132903,4638970587517,[],[3,41,3,5,2477,3,5,1301]⟩,⟨401734511067037210380024491406134521390596748358920126273223,3158232944534,[],[]⟩]]
#time private theorem w6 : replay k6 2 s6 (.wnd 2535778407360 [1361532511,1855299583,2147483647,3209166847,6418333693,29684793343,37681332223,68718952447,87138080767,102693339103,158913486847,205360823167,237477893797,274842779713,289029118513,334192467967,410770222591,474956693503,549686607871,635650310143,635655159511,821546712703,1099503239167,2083485126487] [3,0,3,7,3,31,3,223,3,7,3,13367,7,5,31,5,23,3,5,3,19,3,11,3,5,3,13,5,3,11,7,3,5,131,3,5,29,3,5,5,3,41,3,431,3,5,3,31,3,5,3,26627,5,3,11,3,5,3,5,3,11,3,5,3,5,3,13,3,5,3,0,3,0,3,5,3,0,3,5,3,277,9241,3,5,3,17,3,5,3,7,3,5,3,11933,3,5,3,7,3,5,3,1741,3,56873,3,83,3,23,3,619,3,3,13,3,5,3,0,3,5,3,7,3,5,3,5,3,7,3,5,3,13,3,5,3,7355633,5,3,59,3,5,3,20897,3,5,3,7,3,7,3,7,3,3,71,3,13,3,131,3,28627,3,0,3,61,5,3,2153,163,3,5,0,3,5,3,8941,3,13,3,61,3,0,3,11,3,0,3,5,3,11,3,0,3,5,3,89,3,5,3,13,151,3,11,3,7,3,3,0,3,21227,3,19,3,23,3,29,3,5,3,1601,3,5,3,37,3,19,3,5,3,193,3,5,3,271,3,5,3,19,3,5,3,83,67,3,47,3,7,3,0,3,19,3,619,3,29,3,7,3,11,3,0,3,7,29,3,5,3,7,3,5,3,1439,3,5,7,7,3,23,11,3,1321,3,198571,3,0,3,19,3,7,3,1789,269,3,5,3,13,0,3,17,3,7,3,0,3,19,3,7,19,3,16139,3,7,3,41,3,0,3,7,3,13,3,19,3,7,3,0,3,257,3,5,3,2683,3,5,3,19,3,5,3,41,3,11,3,5,3,107,3,5,3,0,3,0,3,5,3,0,3,5,3,0,3,5,107,3,0,166219,3,13,0,3,126874793,3,7,3,5,3,19417,7,3,5,3,11,3] d6 (k6.map fun t => (t,.exit)))=true := by decide +kernel
theorem x6 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s6 U) : False := by
  apply replay_sound ha k6 _ 2 w6 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s5 : Node := ⟨[37,487,783487,1149943,2096893,4636663,16777183,67108351],[],45671926194390120625110038447371318200411250841,156,686143687⟩
private def k5 : List Node := []
private def d5 : Table := #[[],[],[⟨1606938044265039505804493310363666483712209769019989807652711,19126324204216,[1899824349151,2199006445567],[7,3,0,3,431,3,11,3,0,3,7,3,3,5,3,11,3,5,3,7,3,5,3,17,0,3,0,3,7,3,17,3,5,3,47,3,3,5,3,17,3,5,3,7,3,5,3,13,23]⟩,⟨100433627766992635332459534850403388347248462606897188190343,2243649712833,[2199006445567],[7,3,0,3,5,3,3,5,3,3,7,3,0,3,0,3,5,3,3,7,3,5,3,17,1861]⟩,⟨1606938044273664944334671417910183881620168266722977767944303,1971075818169,[],[7,3,3,5,3,3,5,3,7,0,3,17,3,3,5,3,5,3,17]⟩,⟨784637716939504994021813845282415360236526229551678981219,970491824530,[635655159511],[7,3,3,0,17,3,5,3,7,5,3,1439,3,0,3,0,5,3,47,3,1249,3,19,3,3,59]⟩,⟨55213970777764879549354635630454432702999945429684745541157556716386683,320977004314,[],[11,3,3]⟩,⟨102844034839376915741073447529281549499518385159880555721369347,302414051737,[289031024767],[11,0]⟩,⟨13164036459453122195183957242969364559030026520782572937015956829,268205622771,[],[]⟩,⟨220855883112120274604513351289183904729627117824637389748115980544172131,298006214117,[],[]⟩,⟨411376139359483475740492150958455554981430506496565295264113579,281938612782,[],[]⟩]]
#time private theorem w5 : replay k5 2 s5 (.wnd 289031024766 [2147483647,8169495127,19864184671,21959235967,37681332223,39723540991,59369510911,79456738687,87138080767,167096061193,261455619871,261456134143] [0,3,7,3,31,3,223,3,431,7,7,3,67,3,5,3,7,3,5,229,3,113,29,3,5,3,37,9241,3,5,3,17,3,5,7,3,761,3,11,3,7,3,17,3,5,3,33773,3,5,3,5,3,17,3,5,3,13,3,21407,3,5,3,7,3,5,13,3,5,3,0,3,5,3,17,3,5,3,43,3,3,5,3,7,3,5,3,0,11,3,5,59,3,1171,3,0,857,3,59,3,31,3,7,3,0,3,11,3,7,3,3,53,3,7,3,19,3,1033,13,3,31,3,41,3,167,3,5,3,7,3,5,3,198571,7,3,5,3,307,3,3,677,3,0,3,0,3,3,83,3,0,3,79,3,7,3,31,3,0,3,7,3,17,3,7,3,0,3,3,83,3,109,3,0,3,13,31,3,179,3,7,3,443,0,19,3,7,3,5,5,3,2693,3] d5 (k5.map fun t => (t,.exit)))=true := by decide +kernel
theorem x5 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s5 U) : False := by
  apply replay_sound ha k5 _ 2 w5 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s4 : Node := ⟨[37,283,487,1123,6121,8191],[],73788606002541322517,67,16381⟩
private def k4 : List Node := [s5,s6,s7,s8,s9]
private def d4 : Table := #[[],[⟨340282375982111039055030879013465578851,600862414,[],[]⟩,⟨85070593262867610745981403914856263751,999111128,[],[13,3,3]⟩,⟨365375419928684519259455312542104832531696726151,551720411,[],[]⟩],[⟨85070593987373370830505052362552841877,527654012,[],[]⟩,⟨170141185429226908069956271469079628427,6222281956,[927649717,2147205121,2147483647],[3,0,3,3,17,3,3,5,3,1801,3,997,5,3,19,0,3,13,19,3,0,5,3,0,3,29,3,5,67,3,677,0,3,7,3,5,3,3,11,3,3,11,3,3,17,3]⟩,⟨2787593175678109921573805979419983270907327,1724610114,[],[3,127,3,163,3,5,3]⟩,⟨730750839806886547908781482440639038928278330127,622167563,[],[]⟩],[⟨158456325904253793108327472853,2533201936,[2147483647],[3,0,3,7,3,3947,5,3,0,3,13,3,5,619]⟩,⟨89202982806903297812330572802452907360376953,886365597,[763116337],[3,0,61]⟩,⟨713623865497056837472042943592137552390410403,596423737,[],[]⟩],[⟨85070593796883867865795218080086077629,658616600,[],[]⟩,⟨89202983353286879060161025275780120461231179,557700687,[],[]⟩],[],[⟨11150372919628781644035303260013529935625031,626496876,[],[]⟩,⟨174224576414183138925479897859980743144331,612568640,[],[]⟩,⟨11417981760572637659645975916851991654943004381,1043095483,[],[13,19,7,3,3,137]⟩,⟨89202982654775425410443545017926704508294981,958835269,[],[13,3,3,3,137]⟩],[⟨87112286631135391558792043142095446949957,8968126316,[927649717,2147205121,2147483647,6418333183],[3,0,3,7,3,11,3,3,17,3,5,3,5,3,0,5,3,19,0,3,13,3,19,3,0,3,5,3,0,3,13,29,3,5,67,3,677,0,3,7,3,3,11,3,3,11,3,3,17,3]⟩,⟨680564743910241642976904262077914303457,1081509880,[],[3,3,19,13,3]⟩,⟨680564744835280572531337037340497044607,1114319625,[],[3,29,3,19,13,3,3]⟩,⟨21778071646220388291417925404911403032357,2400811524,[2147477503,2147483647],[3,0,3,7,163,3,5,3,3,0,11,3,19,3,7,7,3,3,11,3,31,61,3,3,73,13,3,271,3]⟩,⟨11417981857831127062589656451427272085667855907,577790240,[],[]⟩],[⟨633825301238712427408410127733,31561700716,[2147483647,10892214271,12835084033,21781769311],[3,0,3,7,3,3,31,3,43,3,3,5,3,7,3,3,5,3,17,3,5,3,13,3,0,3,19,3,0,3,7,7,0,3,7,3,13,3,0]⟩,⟨43556143420532631257696885132558059049033,1341213340,[],[3,29,17,3,163,3]⟩,⟨348449148337178515838704322432175454547333,1058165413,[],[3]⟩,⟨21778072092338022799932326285599058397683,571792452,[],[]⟩],[⟨43556143469889251579155732817606775556859,1382709672,[],[3,7,3,163,3,3,13]⟩,⟨85070593315609312654945278481639860659,751234589,[],[]⟩],[],[⟨43556143664465958667749429386461594091861,1122282399,[],[3,29,3,5,13,3]⟩,⟨11417981699501397649777129746290416266672687761,5786613992,[763116337,1361532511,2042610463,2147483647],[3,0,3,5,3,11,3,17,3,5,3,0,3,13,3,3,5,3,0,3,13,19,3,5,7,3,701,3,53,0,3,13,3,0,3,29,3,5,67,3,677,3,7,3,0,3,17,29,3,83,3,11,3,3,31,3,11]⟩,⟨89202982177656362029426082147889553236766361,1289494739,[763116337],[3,3,3,5,3,3,0,19,701,0,3,29,67,3,3,29,3,3]⟩],[],[⟨44601490467705583063155683886229852006801313,40406570724,[2147483647,6418333183,19861798783,36128751487],[3,0,3,7,3,31,3,11,3,7,3,0,7,3,5,3,0,3,3,17,3,5,3,0,3,5,3,0,3,5,5,3,19,3,5,3,0,3,13,3,61,3,5]⟩,⟨348449147110071936336523095814612744318163,1647985620,[],[3,29,7,163,3,3,13,3]⟩,⟨680564745257214187017129424297190674763,834658340,[],[3]⟩,⟨23384026836145376166765235628594819221776013827713,585652166,[],[]⟩,⟨44601491691325671104443093595148216616464413,551374090,[],[]⟩],[⟨680564750631326642411466579759224758589,567493676,[],[]⟩,⟨10889035796049438270123831343999446475139,3192130164,[2147483647],[3,0,3,13,3,7,163,3,5,3,3,3947,13,3]⟩,⟨22300745363886186584890897274598717686349239,2157846514,[2147483647],[3,0,29,3,127,3,163,3,5,5,3,3]⟩,⟨85070593982287749757575194421578585339,604394935,[],[]⟩,⟨5846006707565973087120558836837347528759475688839,664980730,[],[]⟩,⟨11150372920026907741419749400389528954228939,625719274,[],[]⟩],[],[⟨187072214340711192418737148980554424475980841980041,628503135,[],[]⟩,⟨356811932865986271112138147629784164218631941,589193779,[],[]⟩],[⟨89202983190875478769154137858046230242461567,669928737,[],[]⟩,⟨2722259010997483152461612084452868412617,575911126,[],[]⟩,⟨5444518002376567791549524492541272952767,661738537,[],[]⟩,⟨680564744406181907117482075705129089767,1030738505,[],[17]⟩,⟨91343853790281990354896954351221165234192523867,1128398010,[1073733343],[3,0,5,13,19,3]⟩,⟨713623858938991595329272859432845752111878067,1020595708,[],[13,3]⟩],[⟨42535297076992650301585362390776716043,561579835,[],[]⟩,⟨87112286378366250304283408753204212514543,3120863964,[2147483647],[3,0,7,3,3,17,3,5,1801,3,5,3,0,3]⟩,⟨348449146350657648838563703996494135101093,2125000358,[],[3,29,127,3,163,3,3,19]⟩,⟨5575186406158968012774911477786224101700193,837379806,[],[]⟩,⟨10633824187523060177643022286196768893,769021499,[],[]⟩],[⟨21267648356074133359399647565313465219,803470926,[],[13]⟩,⟨5444517937707861356746337307239014600769,1138121729,[],[3,17,3,3]⟩,⟨5444517945108172774731615382168233100319,1171286662,[],[3,29,17,3,3]⟩,⟨43556143623277574302638585467616000512669,927575869,[],[3]⟩,⟨5846006610997555514070333342754977336924765288719,1706200585,[1073733343],[3,5,127,0,163,5,3,19,7]⟩,⟨45671926725372868961586643389877329466652058119,1471225732,[1073733343],[3,127,0,163,3,5,3,19,7]⟩],[],[],[⟨42535296817854345932959057520980399397,803616647,[],[]⟩],[⟨87112286206134988151101862542554524084123,20319604816,[2147483647,3209166847,13497588487],[3,0,3,7,3,29,3,5,3,59,3,13,3,5,3,163,3,5,3,13,5,3,59,3,5,3,3947,3,19,3,13,3,0,3,0,271,3,83,3,0]⟩,⟨5444517968199527339798493236547550804973,1005507765,[],[13,3]⟩,⟨696898295573031761831990097757364859925523,1545048271,[],[3,5,5,5,11,5,0,19,3,3,3,3]⟩,⟨5444517943337997929574429781538849985323,1349825031,[],[3,3,5,5,11,5,0,19,3,3,3,3]⟩],[⟨81129638907927550477164935020799,2302385764,[2147483647],[3,0,3,5,5,3,3,5,0,3,3]⟩,⟨43556143374962465465094539517055356316349,1703564840,[],[3,127,3,163,3,3,19]⟩,⟨5444517941140650668997135184061683132649,1237291402,[],[3,29,163,3,19,13,3]⟩,⟨10633824255543204986367481704283344449,514663431,[],[]⟩,⟨166153504024175459485290446493498599,584139849,[],[]⟩,⟨174224572845242069505086291193460662799949,3194431485,[2147477503,2147483647],[3,0,29,3,163,3,5,3,3,0,11,3,19,3,7,7,3,3,11,3,31,61,3,3,73,13,3,271,3]⟩,⟨5444517922439534801670491038019454295349,1684809914,[],[3,3,163,5,3,11,0]⟩,⟨696898302067955166390220216101396318922649,762999152,[],[]⟩,⟨1329228025916281583404708967755041749,705830883,[],[]⟩,⟨91343854692506527709253323931394323149927082299,619457523,[],[]⟩]]
#time private theorem w4 : replay k4 2 s4 (.wnd 686143686 [83101,131071,143743,262111,275641,452953,524221,524287,551281,579583,635617,783487,1048447,1048573,1102567,1149943,1329631,2096893,2542471,4194271,4636663,9199543,12535807,16777183,17500831,19396213,20339743,21444607,33554167,47035657,67108351,70003327,77585077,94071463,115956223,155170303,162717943,170192767,188140663,188142631,282255871,310339423,310377607,340385791,401096887,443453641,510591253,512743927,536866807,588775423,593421001,593492863,620677663,647530783,680771071] [3,0,3,0,3,7,3,47,3,31,3,7,3,233,7,13,5,17,11,5,23,3,5,3,5,3,5,3,5,3,61,3,5,433,3,5,31,3,0,7,3,5,17,3,5,3,19,3,5,3,5,3,0,3,5,5,3,13,3,5,79,3,11,3,743,5,3,19,3,5,7,3,5,3,13,5,3,23,3,5,3,5,3,13,3,5,3,0,7,3,0,3,229,3,7,1949,3,7,3,12329,3,11,3,5,3,7,3,5,3,13,3,11,3,53,3,7,3,0,3,0,5,3,0,3,5,3,7,3,5,7,3,5,3,13,3,5,3,241,5,3,7,3,5,3,13,3,5,0,3,5,3,29,3,5,3,7,373,3,5,3,17,3,5,3,97,19,3,5,3,0,3,5,3,13,3,5,3,0,3,5,3,7,3,5,3,331,3,41,3,157,3,19,3,0,3,0,3,5,3,0,3,5,3,7,3,17,3,41,3,1447,3,29,3,17,3,5,3,19,3,5,3,7,3,5,3,0,3,79,3,7,3,53,3,41,3,7,0,3,13,3,137,3,761,3,41,3,5197,5,3,0,3,5,3,23,3,5,3,11,3,11,3,13,3,0,3,71,3,0,3,11,3,7,3,11,3,89,3,7,3,53,3,19,3,7,7,3,0,3,0,3,7,3,1531,3,11,3,7,3,23,3,13,3,0,3,379,3,0,3,233,3,11813,3,2971,3,0,3,0,3,5,3,29,3,5,3,13,3,5,3,0,5,5,11,3,5,3,5,3,5,3,11,3,5,3,5,3,199,3,5,3,5,3,23,3,5,3,7,3,5,3,47,3,5,3,97,181,47,7,0,31,229,3,23,3,71,3,11,349,3,5,1583,3,5,3,7,3,5,3,11,3,5,23,3,5,3,37,3,5,59,3,43,3,0,3,0,3,1447,3,3,5,3,0,3,5,3,167,3,5,3,14401,3,5,13,4327,11,0,0,5417,53,3,5,3,17,3,5,3,29,3,5,3,8369,5,3,167,13,3,7,3,5,3,2459,3,5,3,0,3,5,3,41,3,5,3,19,3,5,3,11,3,5,3,13,3,0,3,0,3,7,3,11,3,5503,3,7,0,3,0,3,223,3,17,3,11,3,19,3,5,3,5,3,47,3,5,3,7,3,5,3,61,3,5,3,19,5953,13,3,113,3,11,3,79,7,3,5,761,3,7,3,601,3,7,3,29,3,0,3,0,3,23,3,13,3,23,3,0,3,0,3,3539,3,7,3,13,3,5,3,71,73,3,67,3,7,151,3,5,3,0,23,3,7,3,179,7,3,5,3,67,3,0,3,5,3,0,3,191,3,61,3,6203,3,47,19,3,5,3,157,3,5,11,3,5,3,1019,3,5,11,3,5,3,7,3,5,3,0,3,5,0,3,5,3,43,3,5,3,0,3,5,0,3,491,3,0,3,67,3,1061,3,10331,3,0,3,11,7,3,7,3,29,3,31,3,7,3,41,3,43,3,7,71,3,53,3,79,3,5,3,0,211,3,11,3,13,3,1051,3,0,3,23,3,11,113,3,7,3,0,5,3,0,3,5,431,3,5,3,31,3,5] d4 (k4.map fun t => (t,.exit)))=true := by decide +kernel
theorem x4 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s4 U) : False := by
  apply replay_sound ha k4 _ 2 w4 r
  intro n hn
  simp only [k4,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact x5 ha
  · exact x6 ha
  · exact x7 ha
  · exact x8 ha
  · exact x9 ha
def s3 : Node := ⟨[37,283,487,1123,6121],[],9008497863818987,54,16381⟩
private def k3 : List Node := []
private def d3 : Table := #[[]]
#time private theorem w3 : replay k3 2 s3 (.wnd 275640 [36037,72073,83101,131071,143743] [3,7,3,0,3,11,7,5,0,3,3,23,3,13,3,5,3,0,3,5,3,23,3,11,3,5,19,3,5,3,0,3,0,3,7,43,3,211,3] d3 (k3.map fun t => (t,.exit)))=true := by decide +kernel
theorem x3 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s3 U) : False := by
  apply replay_sound ha k3 _ 2 w3 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s2 : Node := ⟨[37,283,487,1123,3061,8191],[],36900330497268254897,66,16381⟩
private def k2 : List Node := []
private def d2 : Table := #[[],[],[⟨38688533467936827908552039,212924,[143743],[5,3,0,5]⟩,⟨295172337648578464409,169138,[143743],[5,0,5]⟩,⟨19344535132213720357699691,179740,[143743],[3,0,5]⟩,⟨147588216556017123221,144858,[143743],[3,0]⟩,⟨19344839141624254413937367,152772,[],[5]⟩,⟨147590535981447111977,124600,[],[]⟩,⟨9672535964352166582273517,154158,[143743],[0,5,3,7]⟩,⟨73796156009736452627,128626,[],[]⟩]]
#time private theorem w2 : replay k2 2 s2 (.wnd 143742 [16381,36037,72073,83101,131071] [3,7,3,0,0,181,3,7,0,3,7,3,47,3,7,3,5,3,3,5,3,3,11,3,19,3,5,0,0,3,43,3,211] d2 (k2.map fun t => (t,.exit)))=true := by decide +kernel
theorem x2 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s2 U) : False := by
  apply replay_sound ha k2 _ 2 w2 r
  intro n hn
  exact (List.not_mem_nil hn).elim
def s1 : Node := ⟨[37,283,487,1123,1531],[],2253228268176257,52,1951⟩
private def k1 : List Node := [s2,s3,s4,s10,s15]
private def d1 : Table := #[[],[],[⟨288253433699982083,700088,[83101,131071,143743,452953,524287,579583,635617],[3,7,3,0,3,0,5,3,7,3,5,3,23,3,13,3,3,5,3,0,3,5,3,11,3,5,3,0,0,19,3,5,3,47,3,0,0,3,491,3,43,3,211,3,11,3]⟩,⟨144150263119693703,57538,[],[3,7,5,47,3,3,5,3,11,19,3,43,3]⟩,⟨4504984800057167,45534,[36037],[3,7,47,3,5,3,3,11,19,3,0,43,3]⟩,⟨590560270101840060983,35731,[16381],[3,7,5,0,3,3,3,3,19,43]⟩,⟨18456192744631721087,31254,[16381],[3,0,3,3,3,3,19,43]⟩,⟨72098677829549513,24570,[],[3,3,3,3,19,43]⟩,⟨2253228268176257,22085,[],[3,3,3,19,43]⟩]]
#time private theorem w1 : replay k1 2 s1 (.wnd 16380 [3061,6121,8191,12241,15583] [23,3,0,0,0,3,0,3,37,5,3,13,5,3,0,31,3,5,3,5,3] d1 (k1.map fun t => (t,.exit)))=true := by decide +kernel
theorem x1 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s1 U) : False := by
  apply replay_sound ha k1 _ 2 w1 r
  intro n hn
  simp only [k1,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact x2 ha
  · exact x3 ha
  · exact x4 ha
  · exact x10 ha
  · exact x15 ha
def s0 : Node := ⟨[37,61,71,281],[1],34717672797,36,282⟩
private def k0 : List Node := [s1]
private def d0 : Table := #[[],[⟨141044234473847,6439,[],[23,3,5,3,11,31,3,3,5,3,5]⟩,⟨4409187486551,4751,[],[23,3,5,3,31,3,3,5]⟩,⟨35281894431697,4343,[3547],[23,3,5,0,5,31]⟩,⟨8825217290473,3638,[],[23,3,5,3]⟩,⟨1105806996977,2109,[1951],[23,0]⟩,⟨276600425993,1928,[],[]⟩],[⟨563675001117901,10886,[8191],[23,3,0,5,3,13,5,3,3,11,31,3,5,3,5,3]⟩,⟨17666731628141,3319,[1951],[23,3,31,3,0,3]⟩,⟨17621058887533,7325,[],[23,3,5,3,5,3,19,31,3]⟩,⟨552280157453,2627,[1951],[23,31,3,0]⟩,⟨4419292731691,2498,[1951],[23,5,31,0]⟩,⟨1105417360819,2248,[1951],[23,5,0]⟩,⟨35385655998739,2463,[],[23,3,3,3]⟩,⟨1106191913587,1989,[],[]⟩,⟨8851641359189,1914,[],[]⟩],[⟨70807290829927,2262,[1951],[23,5,0]⟩],[⟨70604055581503,4202,[1951],[23,3,5,3,31,0,3,3]⟩,⟨2207155219999,3259,[1951],[23,5,31,0]⟩,⟨1104785126427,2934,[],[23,23,31,3,3]⟩,⟨141416696393537,2916,[],[23,5,3,3]⟩,⟨4420831028321,2330,[],[23,5,3]⟩],[⟨553034377923,2363,[1951],[23,5,31,0]⟩],[⟨8828327992259,3288,[],[23,31,3]⟩,⟨2208268974731,2868,[],[23,3,3]⟩],[⟨282231877533371,20888,[1951,3061,4513,8191],[23,3,0,3,0,3,37,5,3,13,3,31,3,5,3,0,3,37,3,3,5,3,19,0,3,5]⟩,⟨565297551379909,3373,[3061],[23,0,5,3,3]⟩,⟨17717585684069,1980,[1951],[0]⟩],[⟨4415208886041,3603,[],[23,37,5,23,31,5,3,53]⟩,⟨138381709881,2056,[1951],[23,0]⟩,⟨17713384969211,2048,[1951],[23,0]⟩],[⟨70620799275937,3924,[1951,3061],[23,0,31,3,0,3,3]⟩,⟨141450233248223,2780,[],[23,3,3,3]⟩],[⟨563808676186579,36772,[3061,8191,15583,36037],[23,3,0,3,7,0,3,37,3,5,3,0,3,31,3,5,3,11,3,5,3,7,3,3,5,3,19,0,43,3]⟩]]
#time private theorem w0 : replay k0 2 s0 (.wnd 1950 [283,383,443,487,887,1123,1531,1697] [7,3,0,13,5,3,7,3,3,7,3,0,5,3,0,3,0,5,0,3,5,5,23,13,0,3,5,17,7,5,3,7,0,0,5] d0 (k0.map fun t => (t,.exit)))=true := by decide +kernel
theorem x0 {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a s0 U) : False := by
  apply replay_sound ha k0 _ 2 w0 r
  intro n hn
  simp only [k0,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl
  · exact x1 ha
theorem eliminated {a : ℕ} (ha : 262≤a) (U : Finset ℕ) (r : Realizes true a ⟨[37,61,71,281],[1],34717672797,36,282⟩ U) : False := x0 ha U r
end OMA.FortySeven281


/- The first three residual primes in the two remaining q = 47 profiles. -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

def residualTriples : List ℕ → List (ℕ × ℕ × ℕ)
  | [2,1,1,1] => [(61,71,73),(61,71,127),(61,73,127),(71,73,127)]
  | [1,1,1,1,1] => [(61,73,127),(61,73,191)]
  | _ => []

private theorem agree_on_pair {i j k l p : ℕ} {R : Finset ℕ}
    (pair : FirstTwo R i j) (three : Begins R [k,l,p]) : k=i ∧ l=j := by
  obtain ⟨im,il,jm,jl⟩ := pair
  obtain ⟨km,kl,lm,ll,_,_,_⟩ := three
  have same : k=i := le_antisymm (kl _ im) (il _ km)
  subst k
  exact ⟨rfl,le_antisymm (ll _ jm) (jl _ lm)⟩

private theorem after_three_61_71 {a p : ℕ} {R : Finset ℕ}
    (run : Realizes true a (along [2,1,1,1] [31,47]) R)
    (pre : Begins R [61,71,p]) (hp : p+1<2^128) :
    Realizes true a (along [2,1,1,1] [31,47,61,71,p]) (((R.erase 61).erase 71).erase p) := by
  obtain ⟨m1,l1,m2,l2,m3,l3,_⟩ := pre
  exact after_realizes (after_realizes (after_realizes run m1 l1 (by decide))
    m2 l2 (by decide)) m3 l3 hp

theorem triples_of_remaining {a : ℕ} {R : Finset ℕ} {parts : List ℕ} (ha : 262≤a)
    (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (run : Realizes true a (along parts [31,47]) R)
    (pair : ∃ij∈stems parts, FirstTwo R ij.1 ij.2) :
    ∃i j p,(i,j,p)∈residualTriples parts ∧ Begins R [i,j,p] := by
  obtain ⟨k,l,p,choices,pre⟩ := three_for_remaining ha shape run pair
  obtain ⟨⟨i,j⟩,mem,two⟩ := pair
  obtain ⟨ei,ej⟩ := agree_on_pair two pre
  change k=i at ei
  change l=j at ej
  subst k
  subst l
  refine ⟨i,j,p,?_,pre⟩
  rcases shape with rfl|rfl
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change p∈[73,127,191,281] at choices
      simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
      rcases choices with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (FortySeven191.eliminated ha _ (after_three_61_71 run pre (by decide))).elim
      · exact (FortySeven281.eliminated ha _ (after_three_61_71 run pre (by decide))).elim
    · change p∈[127] at choices
      have eq : p=127 := by simpa using choices
      subst p
      decide
    · change p∈[127] at choices
      have eq : p=127 := by simpa using choices
      subst p
      decide
  · simp only [stems,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩
    change p∈[127,191] at choices
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with rfl|rfl <;> decide

theorem triples_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let parts := encode (partition (insert 31 (insert 47 R)))
    ∃i j p,(i,j,p)∈residualTriples parts ∧ Begins R [i,j,p] := by
  obtain ⟨shape,pair⟩ := remaining_profiles_from_h4 ha pr bal unused budget
  exact triples_of_remaining ha shape (live_from_h4 pr bal unused budget).2 pair

end OMA.FortySeven


namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge

private theorem triple_contains_73_or_127 {parts : List ℕ} {i j p : ℕ}
    (shape : parts=[2,1,1,1] ∨ parts=[1,1,1,1,1])
    (mem : (i,j,p)∈residualTriples parts) : j=73 ∨ p=73 ∨ p=127 := by
  rcases shape with rfl|rfl <;>
    simp only [residualTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem <;>
    tauto

theorem mem_73_or_127_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    73∈R ∨ 127∈R := by
  obtain ⟨shape,_⟩ := remaining_profiles_from_h4 ha pr bal unused budget
  obtain ⟨i,j,p,mem,⟨_,_,hj,_,hp,_,_⟩⟩ := triples_from_h4 ha pr bal unused budget
  have pj : j∈R := Finset.mem_of_mem_erase hj
  have pp : p∈R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
  rcases triple_contains_73_or_127 shape mem with rfl|rfl|rfl
  · exact Or.inl pj
  · exact Or.inl pp
  · exact Or.inr pp

end OMA.FortySeven
#print axioms OMA.FortySeven.triples_from_h4
#print axioms OMA.FortySeven.mem_73_or_127_from_h4
