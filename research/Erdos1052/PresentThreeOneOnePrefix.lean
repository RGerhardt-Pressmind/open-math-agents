import Erdos1052ElevenCensus
/-!
# First residual primes for 37 present with three-adic charges 3, 1, 1

The census algorithm, its analytic cap, and its correspondence with the
normalized balance are by @kaleidoKurt, commit
`d2b15779c116fcfd970663586039ca67860f14ee`, research/erdos1052-e11.
The exact list of four surviving initial segments and the checked split at each
small excluded subtree are proved here from those definitions. They cover 433
states outside the five initial prefixes followed by 857 further states with
initial segment 31, 53, 61, 73, 191. Upper states and both of their guards and
child lists are checked directly by the kernel. The earliest primes are those
of the residual support after removal of 37.
-/

/- A checked boundary between independent subtrees of the 37-present census.
The census algorithm and its soundness theorem are @kaleidoKurt's.  The
one-step decomposition below preserves every test and fails on the same
inconclusive cases.  Only the children at verified split points are exposed. -/
namespace OMA.ElevenCensusReplay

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

end OMA.ElevenCensusReplay

/- Kernel certificates for small excluded subtrees of the 37-present [3,1,1] census.
The original transition and primality checks are unchanged. At the two split
points, the complete list of actual children is recomputed in Lean. -/
namespace OMA.Eleven311
open ElevenCensusReplay
def along (ps : List ℕ) : Node := ps.foldl after (start true [3,1,1])
def safeWindow (s : Node) : Prop := 2^s.twos<2*s.denominator ∧
  2^s.twos<threshold*(2*s.denominator-2^s.twos) ∧ ceiling s+1<2^128
instance (s : Node) : Decidable (safeWindow s) := by unfold safeWindow; infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_47 : run true 39 (along [47])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_53 : run true 39 (along [53])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_73 : run true 39 (along [73])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_107 : run true 39 (along [107])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_127 : run true 39 (along [127])=true := by decide +kernel
theorem window_start : safeWindow (along []) := by decide +kernel
theorem choices_start : choices true (along []) (floor (along [])) (ceiling (along []))=[23,31,47,53,73,107,127] := by decide +kernel
theorem cases_start : ∀ q∈([23,31,47,53,73,107,127] : List ℕ), q∈([23,31] : List ℕ) ∨ ∃ fuel, run true fuel (after (along []) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_47⟩
  · exact Or.inr ⟨_,closed_53⟩
  · exact Or.inr ⟨_,closed_73⟩
  · exact Or.inr ⟨_,closed_107⟩
  · exact Or.inr ⟨_,closed_127⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_137 : run true 35 (along [23,53,73,127,137])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_191 : run true 35 (along [23,53,73,127,191])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_367_383 : run true 33 (along [23,53,73,127,211,367,383])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_367_421 : run true 33 (along [23,53,73,127,211,367,421])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_367_733 : run true 33 (along [23,53,73,127,211,367,733])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_367_761 : run true 33 (along [23,53,73,127,211,367,761])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_367_1523 : run true 33 (along [23,53,73,127,211,367,1523])=true := by decide +kernel
theorem closed_23_53_73_127_211_367 : run true 34 (along [23,53,73,127,211,367])=true := by
  apply join_verified (fuel:=33) (ps:=[383,421,733,761,1523]) (by decide +kernel)
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact closed_23_53_73_127_211_367_383
  · exact closed_23_53_73_127_211_367_421
  · exact closed_23_53_73_127_211_367_733
  · exact closed_23_53_73_127_211_367_761
  · exact closed_23_53_73_127_211_367_1523
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_383 : run true 34 (along [23,53,73,127,211,383])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_421 : run true 34 (along [23,53,73,127,211,421])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_761 : run true 34 (along [23,53,73,127,211,761])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_1103 : run true 34 (along [23,53,73,127,211,1103])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_211_1471 : run true 34 (along [23,53,73,127,211,1471])=true := by decide +kernel
theorem closed_23_53_73_127_211 : run true 35 (along [23,53,73,127,211])=true := by
  apply join_verified (fuel:=34) (ps:=[367,383,421,761,1103,1471]) (by decide +kernel)
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_23_53_73_127_211_367
  · exact closed_23_53_73_127_211_383
  · exact closed_23_53_73_127_211_421
  · exact closed_23_53_73_127_211_761
  · exact closed_23_53_73_127_211_1103
  · exact closed_23_53_73_127_211_1471
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_317 : run true 35 (along [23,53,73,127,317])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_367 : run true 35 (along [23,53,73,127,367])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_383 : run true 35 (along [23,53,73,127,383])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_127_761 : run true 35 (along [23,53,73,127,761])=true := by decide +kernel
theorem closed_23_53_73_127 : run true 36 (along [23,53,73,127])=true := by
  apply join_verified (fuel:=35) (ps:=[137,191,211,317,367,383,761]) (by decide +kernel)
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_23_53_73_127_137
  · exact closed_23_53_73_127_191
  · exact closed_23_53_73_127_211
  · exact closed_23_53_73_127_317
  · exact closed_23_53_73_127_367
  · exact closed_23_53_73_127_383
  · exact closed_23_53_73_127_761
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_137 : run true 36 (along [23,53,73,137])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_191 : run true 36 (along [23,53,73,191])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_211 : run true 36 (along [23,53,73,211])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_317 : run true 36 (along [23,53,73,317])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_367 : run true 36 (along [23,53,73,367])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_73_383 : run true 36 (along [23,53,73,383])=true := by decide +kernel
theorem closed_23_53_73 : run true 37 (along [23,53,73])=true := by
  apply join_verified (fuel:=36) (ps:=[127,137,191,211,317,367,383]) (by decide +kernel)
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_23_53_73_127
  · exact closed_23_53_73_137
  · exact closed_23_53_73_191
  · exact closed_23_53_73_211
  · exact closed_23_53_73_317
  · exact closed_23_53_73_367
  · exact closed_23_53_73_383
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_127 : run true 37 (along [23,53,127])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_137 : run true 37 (along [23,53,137])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_191 : run true 37 (along [23,53,191])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_211 : run true 37 (along [23,53,211])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_53_317 : run true 37 (along [23,53,317])=true := by decide +kernel
theorem closed_23_53 : run true 38 (along [23,53])=true := by
  apply join_verified (fuel:=37) (ps:=[73,127,137,191,211,317]) (by decide +kernel)
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact closed_23_53_73
  · exact closed_23_53_127
  · exact closed_23_53_137
  · exact closed_23_53_191
  · exact closed_23_53_211
  · exact closed_23_53_317
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_73 : run true 38 (along [23,73])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_107 : run true 38 (along [23,107])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_127 : run true 38 (along [23,127])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_137 : run true 38 (along [23,137])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_23_191 : run true 38 (along [23,191])=true := by decide +kernel
theorem window_23 : safeWindow (along [23]) := by decide +kernel
theorem choices_23 : choices true (along [23]) (floor (along [23])) (ceiling (along [23]))=[31,47,53,73,107,127,137,191] := by decide +kernel
theorem cases_23 : ∀ q∈([31,47,53,73,107,127,137,191] : List ℕ), q∈([31,47] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23]) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_23_53⟩
  · exact Or.inr ⟨_,closed_23_73⟩
  · exact Or.inr ⟨_,closed_23_107⟩
  · exact Or.inr ⟨_,closed_23_127⟩
  · exact Or.inr ⟨_,closed_23_137⟩
  · exact Or.inr ⟨_,closed_23_191⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_61 : run true 38 (along [31,61])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_73 : run true 38 (along [31,73])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_107 : run true 38 (along [31,107])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_127 : run true 38 (along [31,127])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_191 : run true 38 (along [31,191])=true := by decide +kernel
theorem window_31 : safeWindow (along [31]) := by decide +kernel
theorem choices_31 : choices true (along [31]) (floor (along [31])) (ceiling (along [31]))=[47,53,61,73,107,127,191] := by decide +kernel
theorem cases_31 : ∀ q∈([47,53,61,73,107,127,191] : List ℕ), q∈([47,53] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31]) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_31_61⟩
  · exact Or.inr ⟨_,closed_31_73⟩
  · exact Or.inr ⟨_,closed_31_107⟩
  · exact Or.inr ⟨_,closed_31_127⟩
  · exact Or.inr ⟨_,closed_31_191⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_73 : run true 37 (along [31,53,73])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_127 : run true 37 (along [31,53,127])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_191 : run true 37 (along [31,53,191])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_211 : run true 37 (along [31,53,211])=true := by decide +kernel
theorem window_31_53 : safeWindow (along [31,53]) := by decide +kernel
theorem choices_31_53 : choices true (along [31,53]) (floor (along [31,53])) (ceiling (along [31,53]))=[61,73,127,191,211] := by decide +kernel
theorem cases_31_53 : ∀ q∈([61,73,127,191,211] : List ℕ), q∈([61] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,53]) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_31_53_73⟩
  · exact Or.inr ⟨_,closed_31_53_127⟩
  · exact Or.inr ⟨_,closed_31_53_191⟩
  · exact Or.inr ⟨_,closed_31_53_211⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_127 : run true 36 (along [31,53,61,127])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_191 : run true 36 (along [31,53,61,191])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_211 : run true 36 (along [31,53,61,211])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_317 : run true 36 (along [31,53,61,317])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_383 : run true 36 (along [31,53,61,383])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_443 : run true 36 (along [31,53,61,443])=true := by decide +kernel
theorem window_31_53_61 : safeWindow (along [31,53,61]) := by decide +kernel
theorem choices_31_53_61 : choices true (along [31,53,61]) (floor (along [31,53,61])) (ceiling (along [31,53,61]))=[73,127,191,211,317,383,443] := by decide +kernel
theorem cases_31_53_61 : ∀ q∈([73,127,191,211,317,383,443] : List ℕ), q∈([73] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,53,61]) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_31_53_61_127⟩
  · exact Or.inr ⟨_,closed_31_53_61_191⟩
  · exact Or.inr ⟨_,closed_31_53_61_211⟩
  · exact Or.inr ⟨_,closed_31_53_61_317⟩
  · exact Or.inr ⟨_,closed_31_53_61_383⟩
  · exact Or.inr ⟨_,closed_31_53_61_443⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_73_211 : run true 35 (along [31,53,61,73,211])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_73_317 : run true 35 (along [31,53,61,73,317])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_73_383 : run true 35 (along [31,53,61,73,383])=true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem closed_31_53_61_73_487 : run true 35 (along [31,53,61,73,487])=true := by decide +kernel
theorem window_31_53_61_73 : safeWindow (along [31,53,61,73]) := by decide +kernel
theorem choices_31_53_61_73 : choices true (along [31,53,61,73]) (floor (along [31,53,61,73])) (ceiling (along [31,53,61,73]))=[127,191,211,317,383,487] := by decide +kernel
theorem cases_31_53_61_73 : ∀ q∈([127,191,211,317,383,487] : List ℕ), q∈([127,191] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,53,61,73]) q)=true := by
  intro q hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨_,closed_31_53_61_73_211⟩
  · exact Or.inr ⟨_,closed_31_53_61_73_317⟩
  · exact Or.inr ⟨_,closed_31_53_61_73_383⟩
  · exact Or.inr ⟨_,closed_31_53_61_73_487⟩
end OMA.Eleven311

/- In the exponent-eleven branch with 37 present and three-adic charges 3,1,1,
the ordered residual prime set has one of five possible initial segments. -/
namespace OMA.Eleven311
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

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


theorem first_primes_of_realizes {a : ℕ} {S : Finset ℕ} (ha : 262≤a) (r0 : Realizes true a (start true [3,1,1]) S) :
    Begins S [23,31] ∨
    Begins S [23,47] ∨
    Begins S [31,47] ∨
    Begins S [31,53,61,73,127] ∨
    Begins S [31,53,61,73,191] := by
  obtain ⟨p23,c1,m1,l1,r1⟩:=next_kept r0 ha window_start choices_start cases_start
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c1
  rcases c1 with rfl|rfl
  ·
    obtain ⟨p31,c2,m2,l2,r2⟩:=next_kept r1 ha window_23 choices_23 cases_23
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c2
    rcases c2 with rfl|rfl
    · exact Or.inl ⟨m1,l1,m2,l2,True.intro⟩
    · exact Or.inr (Or.inl ⟨m1,l1,m2,l2,True.intro⟩)
  ·
    obtain ⟨p47,c2,m2,l2,r2⟩:=next_kept r1 ha window_31 choices_31 cases_31
    simp only [List.mem_cons,List.not_mem_nil,or_false] at c2
    rcases c2 with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl ⟨m1,l1,m2,l2,True.intro⟩))
    ·
      obtain ⟨p61,c3,m3,l3,r3⟩:=next_kept r2 ha window_31_53 choices_31_53 cases_31_53
      simp only [List.mem_cons,List.not_mem_nil,or_false] at c3
      rcases c3 with rfl
      ·
        obtain ⟨p73,c4,m4,l4,r4⟩:=next_kept r3 ha window_31_53_61 choices_31_53_61 cases_31_53_61
        simp only [List.mem_cons,List.not_mem_nil,or_false] at c4
        rcases c4 with rfl
        ·
          obtain ⟨p127,c5,m5,l5,r5⟩:=next_kept r4 ha window_31_53_61_73 choices_31_53_61_73 cases_31_53_61_73
          simp only [List.mem_cons,List.not_mem_nil,or_false] at c5
          rcases c5 with rfl|rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m1,l1,m2,l2,m3,l3,m4,l4,m5,l5,True.intro⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨m1,l1,m2,l2,m3,l3,m4,l4,m5,l5,True.intro⟩))))
theorem present_311_first_primes {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T)
    (profile : encode (partition (T.erase 37))=[3,1,1]) :
    Begins (T.erase 37) [23,31] ∨
    Begins (T.erase 37) [23,47] ∨
    Begins (T.erase 37) [31,47] ∨
    Begins (T.erase 37) [31,53,61,73,127] ∨
    Begins (T.erase 37) [31,53,61,73,191] := by
  obtain ⟨_,r⟩:=present_start h bal no257 budget h37
  rw [profile] at r
  exact first_primes_of_realizes ha r
end OMA.Eleven311

/- Certified disjoint pieces of the 857-state subtree above 31,53,61,73,191.
The original run is used at both leaves and joins. -/
namespace OMA.Eleven311
open ElevenCensusReplay
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_3448831 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,3448831])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_3933823 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,3933823])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_9114487 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,9114487])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_12535807 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,12535807])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_23480011 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,23480011])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_33554167 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,33554167])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_36457951 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,36457951])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_38273023 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,38273023])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_47694991 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,47694991])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_55181311 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,55181311])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_57110527 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,57110527])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_62941183 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271,62941183])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,4194271])=true := by
  apply join_verified (fuel:=10) (ps:=[9114487,12535807,23480011,33554167,36457951,38273023,47694991,55181311,57110527,62941183]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_9114487
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_12535807
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_23480011
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_33554167
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_36457951
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_38273023
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_47694991
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_55181311
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_57110527
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271_62941183
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_9114487 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,9114487])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_12535807 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,12535807])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_23480011 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,23480011])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_36457951 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071,36457951])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,131071])=true := by
  apply join_verified (fuel:=11) (ps:=[3448831,3933823,4194271,9114487,12535807,23480011,36457951]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_3448831
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_3933823
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_4194271
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_9114487
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_12535807
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_23480011
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071_36457951
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_149503 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,149503])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_223087 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,223087])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_245863 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,245863])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_499423 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,499423])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_524287 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,524287])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_783487 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,783487])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_862207 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,862207])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_892351 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607,892351])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,15607])=true := by
  apply join_verified (fuel:=12) (ps:=[131071,149503,223087,245863,499423,524287,783487,862207,892351]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_131071
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_149503
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_223087
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_245863
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_499423
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_524287
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_783487
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_862207
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607_892351
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_53887 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,53887])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_131071 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,131071])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_149503 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121,149503])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121 : run true 14 (along [31,53,61,73,191,211,383,421,1531,1951,3061,6121])=true := by
  apply join_verified (fuel:=13) (ps:=[15607,53887,131071,149503]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_15607
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_53887
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_131071
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121_149503
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_249727 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,249727])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_262111 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,262111])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_862207 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,862207])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1048447 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,1048447])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1048573 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,1048573])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1642741 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,1642741])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_2338603 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,2338603])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_3448831 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,3448831])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_3995647 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287,3995647])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,524287])=true := by
  apply join_verified (fuel:=11) (ps:=[862207,1048447,1048573,1642741,2338603,3448831,3995647]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_862207
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1048447
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1048573
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_1642741
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_2338603
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_3448831
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287_3995647
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_862207 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,862207])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_1048447 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,1048447])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_1642741 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,1642741])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_2338603 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343,2338603])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,9343])=true := by
  apply join_verified (fuel:=12) (ps:=[249727,262111,524287,862207,1048447,1642741,2338603]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_249727
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_262111
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_524287
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_862207
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_1048447
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_1642741
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343_2338603
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_262111 : run true 8 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503,262111])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_499423 : run true 8 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503,499423])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_524287 : run true 8 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503,524287])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_1048447 : run true 8 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503,1048447])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_2338603 : run true 8 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503,2338603])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,149503])=true := by
  apply join_verified (fuel:=8) (ps:=[262111,499423,524287,1048447,2338603]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_262111
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_499423
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_524287
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_1048447
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503_2338603
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_223087 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,223087])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_262111 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,262111])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_499423 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,499423])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_524287 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,524287])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_892351 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,892351])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_1048447 : run true 9 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071,1048447])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,131071])=true := by
  apply join_verified (fuel:=9) (ps:=[149503,223087,262111,499423,524287,892351,1048447]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_149503
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_223087
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_262111
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_499423
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_524287
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_892351
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071_1048447
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_149503 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,149503])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_223087 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,223087])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_262111 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,262111])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_499423 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,499423])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_524287 : run true 10 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773,524287])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,107773])=true := by
  apply join_verified (fuel:=10) (ps:=[131071,149503,223087,262111,499423,524287]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_131071
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_149503
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_223087
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_262111
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_499423
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773_524287
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_131071 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,131071])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_149503 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,149503])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_223087 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,223087])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_262111 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,262111])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_499423 : run true 11 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887,499423])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,53887])=true := by
  apply join_verified (fuel:=11) (ps:=[107773,131071,149503,223087,262111,499423]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_107773
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_131071
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_149503
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_223087
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_262111
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887_499423
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_131071 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,131071])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_149503 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,149503])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_223087 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,223087])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_245863 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,245863])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_262111 : run true 12 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607,262111])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,15607])=true := by
  apply join_verified (fuel:=12) (ps:=[53887,131071,149503,223087,245863,262111]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_53887
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_131071
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_149503
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_223087
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_245863
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607_262111
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_16381 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,16381])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_53887 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,53887])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_131071 : run true 13 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191,131071])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191 : run true 14 (along [31,53,61,73,191,211,383,421,1531,1951,3061,8191])=true := by
  apply join_verified (fuel:=13) (ps:=[9343,15607,16381,53887,131071]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_9343
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_15607
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_16381
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_53887
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191_131071
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_9343 : run true 14 (along [31,53,61,73,191,211,383,421,1531,1951,3061,9343])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_15607 : run true 14 (along [31,53,61,73,191,211,383,421,1531,1951,3061,15607])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061_53887 : run true 14 (along [31,53,61,73,191,211,383,421,1531,1951,3061,53887])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_3061 : run true 15 (along [31,53,61,73,191,211,383,421,1531,1951,3061])=true := by
  apply join_verified (fuel:=14) (ps:=[6121,8191,9343,15607,53887]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_6121
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_8191
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_9343
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_15607
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061_53887
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_8191 : run true 15 (along [31,53,61,73,191,211,383,421,1531,1951,8191])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_9343 : run true 15 (along [31,53,61,73,191,211,383,421,1531,1951,9343])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951_15607 : run true 15 (along [31,53,61,73,191,211,383,421,1531,1951,15607])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_1951 : run true 16 (along [31,53,61,73,191,211,383,421,1531,1951])=true := by
  apply join_verified (fuel:=15) (ps:=[3061,8191,9343,15607]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_3061
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_8191
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_9343
  · exact dead_31_53_61_73_191_211_383_421_1531_1951_15607
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_3061 : run true 16 (along [31,53,61,73,191,211,383,421,1531,3061])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_8191 : run true 16 (along [31,53,61,73,191,211,383,421,1531,8191])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531_9343 : run true 16 (along [31,53,61,73,191,211,383,421,1531,9343])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1531 : run true 17 (along [31,53,61,73,191,211,383,421,1531])=true := by
  apply join_verified (fuel:=16) (ps:=[1951,3061,8191,9343]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531_1951
  · exact dead_31_53_61_73_191_211_383_421_1531_3061
  · exact dead_31_53_61_73_191_211_383_421_1531_8191
  · exact dead_31_53_61_73_191_211_383_421_1531_9343
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421_1951 : run true 17 (along [31,53,61,73,191,211,383,421,1951])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_421 : run true 18 (along [31,53,61,73,191,211,383,421])=true := by
  apply join_verified (fuel:=17) (ps:=[1531,1951]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421_1531
  · exact dead_31_53_61_73_191_211_383_421_1951
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_487 : run true 18 (along [31,53,61,73,191,211,383,487])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_1531 : run true 18 (along [31,53,61,73,191,211,383,1531])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383_1951 : run true 18 (along [31,53,61,73,191,211,383,1951])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_383 : run true 19 (along [31,53,61,73,191,211,383])=true := by
  apply join_verified (fuel:=18) (ps:=[421,487,1531,1951]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383_421
  · exact dead_31_53_61_73_191_211_383_487
  · exact dead_31_53_61_73_191_211_383_1531
  · exact dead_31_53_61_73_191_211_383_1951
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_421 : run true 19 (along [31,53,61,73,191,211,421])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_487 : run true 19 (along [31,53,61,73,191,211,487])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211_1951 : run true 19 (along [31,53,61,73,191,211,1951])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_211 : run true 20 (along [31,53,61,73,191,211])=true := by
  apply join_verified (fuel:=19) (ps:=[383,421,487,1951]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211_383
  · exact dead_31_53_61_73_191_211_421
  · exact dead_31_53_61_73_191_211_487
  · exact dead_31_53_61_73_191_211_1951
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_317 : run true 20 (along [31,53,61,73,191,317])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_383 : run true 20 (along [31,53,61,73,191,383])=true := by decide +kernel
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191_487 : run true 20 (along [31,53,61,73,191,487])=true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem dead_31_53_61_73_191 : run true 21 (along [31,53,61,73,191])=true := by
  apply join_verified (fuel:=20) (ps:=[211,317,383,487]) (by decide +kernel)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact dead_31_53_61_73_191_211
  · exact dead_31_53_61_73_191_317
  · exact dead_31_53_61_73_191_383
  · exact dead_31_53_61_73_191_487
end OMA.Eleven311

/- The branch with prefix 31,53,61,73,191 has no realizations. -/
namespace OMA.Eleven311
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

theorem exclude_initial_191 {a : ℕ} {S : Finset ℕ} (ha : 262≤a)
    (r : Realizes true a (start true [3,1,1]) S) :
    ¬Begins S [31,53,61,73,191] := by
  rintro ⟨m1,l1,m2,l2,m3,l3,m4,l4,m5,l5,_⟩
  have r1:=after_realizes r m1 l1 (by decide)
  have r2:=after_realizes r1 m2 l2 (by decide)
  have r3:=after_realizes r2 m3 l3 (by decide)
  have r4:=after_realizes r3 m4 l4 (by decide)
  have r5:=after_realizes r4 m5 l5 (by decide)
  exact ElevenReplayCap.closed_of_replay ha 21 _ _ dead_31_53_61_73_191 r5

theorem present_311_forced {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (prime : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T)
    (profile : encode (partition (T.erase 37))=[3,1,1]) :
    Begins (T.erase 37) [23,31] ∨ Begins (T.erase 37) [23,47] ∨
    Begins (T.erase 37) [31,47] ∨ Begins (T.erase 37) [31,53,61,73,127] := by
  obtain ⟨_,r⟩:=present_start prime balance no257 budget h37
  rw [profile] at r
  obtain h|h|h|h|h:=first_primes_of_realizes ha r
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (exclude_initial_191 ha r h).elim
theorem begins_subset {S : Finset ℕ} {ps : List ℕ} (h : Begins S ps) : ps.toFinset ⊆ S := by
  induction ps generalizing S with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,_,hr⟩:=h
    rw [List.toFinset_cons]
    exact Finset.insert_subset_iff.mpr ⟨hp,(ih hr).trans (Finset.erase_subset _ _)⟩

theorem present_311_support {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (prime : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T)
    (profile : encode (partition (T.erase 37))=[3,1,1]) :
    ({23,31}:Finset ℕ) ⊆ T ∨ ({23,47}:Finset ℕ) ⊆ T ∨ ({31,47}:Finset ℕ) ⊆ T ∨
      ({31,53,61,73,127}:Finset ℕ) ⊆ T := by
  have sub {ps} (h : Begins (T.erase 37) ps) : ps.toFinset ⊆ T :=
    (begins_subset h).trans (Finset.erase_subset _ _)
  obtain h|h|h|h:=present_311_forced ha prime balance no257 budget h37 profile
  · exact Or.inl (sub h)
  · exact Or.inr (Or.inl (sub h))
  · exact Or.inr (Or.inr (Or.inl (sub h)))
  · exact Or.inr (Or.inr (Or.inr (sub h)))
end OMA.Eleven311
