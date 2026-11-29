import Erdos1052ElevenCensus
/-!
# Small residual primes for the exponent-eleven profile [2,1,1,1]

The normalized balance, the census and its soundness are due to @kaleidoKurt
(d2b15779c116fcfd970663586039ca67860f14ee). The generic one-step split and
ordered-prefix proof follow the companion [3,1,1] certificate. Each excluded
subtree below is checked by the Lean kernel. Candidate generation outside
Lean serves only to select the finite splits.
-/

namespace OMA.Profile2111
open ElevenCensusReplay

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

end OMA.Profile2111

namespace OMA.Profile2111
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def along (ps : List ℕ) : Node := ps.foldl after (start true [2,1,1,1])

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




set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

private theorem closed_47 : run true 4 (along [47]) = true := by decide +kernel

private theorem closed_71 : run true 2 (along [71]) = true := by decide +kernel

private theorem closed_73 : run true 1 (along [73]) = true := by decide +kernel

private theorem closed_127 : run true 1 (along [127]) = true := by decide +kernel

private theorem window_start : safeWindow (along []) := by decide +kernel

private theorem choices_start : choices true (along []) (floor (along [])) (ceiling (along []))=[23,31,47,71,73,127] := by decide +kernel

private theorem cases_start : ∀ q∈([23,31,47,71,73,127] : List ℕ), q∈([23,31] : List ℕ) ∨ ∃ fuel, run true fuel (after (along []) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_47⟩

  · exact Or.inr ⟨_,closed_71⟩

  · exact Or.inr ⟨_,closed_73⟩

  · exact Or.inr ⟨_,closed_127⟩

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_16777183 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,16777183]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_33548287 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,33548287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_33554167 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,33554167]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_36803071 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,36803071]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_38273023 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,38273023]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_57110527 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271,57110527]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,4194271]) = true := by

  apply join_verified (ps:=[16777183,33548287,33554167,36803071,38273023,57110527]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_16777183

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_33548287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_33554167

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_36803071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_38273023

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271_57110527

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_16777183 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,16777183]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_33548287 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,33548287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_36803071 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,36803071]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_38273023 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287,38273023]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,524287]) = true := by

  apply join_verified (ps:=[4194271,16777183,33548287,36803071,38273023]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_4194271

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_16777183

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_33548287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_36803071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287_38273023

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_892351 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,892351]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_4194271 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071,4194271]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,131071]) = true := by

  apply join_verified (ps:=[524287,892351,4194271]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_892351

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071_4194271

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_149503 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,149503]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_223087 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,223087]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_524287 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_892351 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881,892351]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,71881]) = true := by

  apply join_verified (ps:=[131071,149503,223087,524287,892351]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_131071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_149503

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_223087

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881_892351

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_524287 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_579583 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_618637 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_2474551 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071,2474551]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_4194271 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071,4194271]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,131071]) = true := by

  apply join_verified (ps:=[524287,579583,618637,2474551,4194271]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_618637

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_2474551

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071_4194271

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_216211 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,216211]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_524287 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_579583 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_618637 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,74167]) = true := by

  apply join_verified (ps:=[131071,216211,524287,579583,618637]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_131071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_216211

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167_618637

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_216211 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,216211]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_579583 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_618637 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_776221 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,776221]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_1048573 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,1048573]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_2474551 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,2474551]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_3104887 : run true 8 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287,3104887]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,524287]) = true := by

  apply join_verified (ps:=[579583,618637,776221,1048573,2474551,3104887]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_618637

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_776221

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_1048573

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_2474551

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287_3104887

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_579583 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_618637 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_776221 : run true 9 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111,776221]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,388111]) = true := by

  apply join_verified (ps:=[524287,579583,618637,776221]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_618637

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111_776221

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_524287 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_579583 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_618637 : run true 10 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,149503]) = true := by

  apply join_verified (ps:=[216211,388111,524287,579583,618637]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_216211

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_388111

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503_618637

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_216211 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,216211]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_223087 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,223087]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_388111 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,388111]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_524287 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_579583 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_618637 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_892351 : run true 11 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071,892351]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,131071]) = true := by

  apply join_verified (ps:=[149503,216211,223087,388111,524287,579583,618637,892351]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_149503

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_216211

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_223087

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_388111

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_618637

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071_892351

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_149503 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,149503]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_216211 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,216211]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_223087 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,223087]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_388111 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,388111]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_524287 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,524287]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_579583 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,579583]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381_618637 : run true 12 (along [23,71,73,127,137,191,283,547,1093,8191,16381,618637]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_16381 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,16381]) = true := by

  apply join_verified (ps:=[71881,74167,131071,149503,216211,223087,388111,524287,579583,618637]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_71881

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_74167

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_131071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_149503

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_216211

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_223087

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_388111

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_524287

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_579583

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381_618637

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_18541 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,18541]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_71881 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,71881]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_74167 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,74167]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_131071 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,131071]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191_149503 : run true 13 (along [23,71,73,127,137,191,283,547,1093,8191,149503]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_8191 : run true 14 (along [23,71,73,127,137,191,283,547,1093,8191]) = true := by

  apply join_verified (ps:=[16381,18541,71881,74167,131071,149503]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_16381

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_18541

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_71881

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_74167

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_131071

  · exact closed_23_71_73_127_137_191_283_547_1093_8191_149503

private theorem closed_23_71_73_127_137_191_283_547_1093_9343 : run true 14 (along [23,71,73,127,137,191,283,547,1093,9343]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093_18541 : run true 14 (along [23,71,73,127,137,191,283,547,1093,18541]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_1093 : run true 15 (along [23,71,73,127,137,191,283,547,1093]) = true := by

  apply join_verified (ps:=[8191,9343,18541]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093_8191

  · exact closed_23_71_73_127_137_191_283_547_1093_9343

  · exact closed_23_71_73_127_137_191_283_547_1093_18541

private theorem closed_23_71_73_127_137_191_283_547_8191 : run true 15 (along [23,71,73,127,137,191,283,547,8191]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547_9343 : run true 15 (along [23,71,73,127,137,191,283,547,9343]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191_283_547 : run true 16 (along [23,71,73,127,137,191,283,547]) = true := by

  apply join_verified (ps:=[1093,8191,9343]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191_283_547_1093

  · exact closed_23_71_73_127_137_191_283_547_8191

  · exact closed_23_71_73_127_137_191_283_547_9343

private theorem closed_23_71_73_127_137_191_283 : run true 17 (along [23,71,73,127,137,191,283]) = true := by

  apply join_verified (ps:=[547]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl

  · exact closed_23_71_73_127_137_191_283_547

private theorem closed_23_71_73_127_137_191_547 : run true 17 (along [23,71,73,127,137,191,547]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_191 : run true 18 (along [23,71,73,127,137,191]) = true := by

  apply join_verified (ps:=[283,547]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl

  · exact closed_23_71_73_127_137_191_283

  · exact closed_23_71_73_127_137_191_547

private theorem closed_23_71_73_127_137_283 : run true 18 (along [23,71,73,127,137,283]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_383 : run true 18 (along [23,71,73,127,137,383]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_547 : run true 18 (along [23,71,73,127,137,547]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_761 : run true 18 (along [23,71,73,127,137,761]) = true := by decide +kernel

private theorem closed_23_71_73_127_137_821 : run true 18 (along [23,71,73,127,137,821]) = true := by decide +kernel

private theorem closed_23_71_73_127_137 : run true 19 (along [23,71,73,127,137]) = true := by

  apply join_verified (ps:=[191,283,383,547,761,821]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137_191

  · exact closed_23_71_73_127_137_283

  · exact closed_23_71_73_127_137_383

  · exact closed_23_71_73_127_137_547

  · exact closed_23_71_73_127_137_761

  · exact closed_23_71_73_127_137_821

private theorem closed_23_71_73_127_191 : run true 19 (along [23,71,73,127,191]) = true := by decide +kernel

private theorem closed_23_71_73_127_283 : run true 19 (along [23,71,73,127,283]) = true := by decide +kernel

private theorem closed_23_71_73_127_367 : run true 19 (along [23,71,73,127,367]) = true := by decide +kernel

private theorem closed_23_71_73_127_383 : run true 19 (along [23,71,73,127,383]) = true := by decide +kernel

private theorem closed_23_71_73_127_761 : run true 19 (along [23,71,73,127,761]) = true := by decide +kernel

private theorem closed_23_71_73_127 : run true 20 (along [23,71,73,127]) = true := by

  apply join_verified (ps:=[137,191,283,367,383,761]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127_137

  · exact closed_23_71_73_127_191

  · exact closed_23_71_73_127_283

  · exact closed_23_71_73_127_367

  · exact closed_23_71_73_127_383

  · exact closed_23_71_73_127_761

private theorem closed_23_71_73_137 : run true 20 (along [23,71,73,137]) = true := by decide +kernel

private theorem closed_23_71_73_191 : run true 20 (along [23,71,73,191]) = true := by decide +kernel

private theorem closed_23_71_73_283 : run true 20 (along [23,71,73,283]) = true := by decide +kernel

private theorem closed_23_71_73_367 : run true 20 (along [23,71,73,367]) = true := by decide +kernel

private theorem closed_23_71_73_383 : run true 20 (along [23,71,73,383]) = true := by decide +kernel

private theorem closed_23_71_73 : run true 21 (along [23,71,73]) = true := by

  apply join_verified (ps:=[127,137,191,283,367,383]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73_127

  · exact closed_23_71_73_137

  · exact closed_23_71_73_191

  · exact closed_23_71_73_283

  · exact closed_23_71_73_367

  · exact closed_23_71_73_383

private theorem closed_23_71_127 : run true 21 (along [23,71,127]) = true := by decide +kernel

private theorem closed_23_71_137 : run true 21 (along [23,71,137]) = true := by decide +kernel

private theorem closed_23_71_191 : run true 21 (along [23,71,191]) = true := by decide +kernel

private theorem closed_23_71_283 : run true 21 (along [23,71,283]) = true := by decide +kernel

private theorem closed_23_71 : run true 22 (along [23,71]) = true := by

  apply join_verified (ps:=[73,127,137,191,283]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl

  · exact closed_23_71_73

  · exact closed_23_71_127

  · exact closed_23_71_137

  · exact closed_23_71_191

  · exact closed_23_71_283

private theorem closed_23_73 : run true 3 (along [23,73]) = true := by decide +kernel

private theorem closed_23_127 : run true 2 (along [23,127]) = true := by decide +kernel

private theorem closed_23_137 : run true 1 (along [23,137]) = true := by decide +kernel

private theorem closed_23_191 : run true 1 (along [23,191]) = true := by decide +kernel

private theorem window_23 : safeWindow (along [23]) := by decide +kernel

private theorem choices_23 : choices true (along [23]) (floor (along [23])) (ceiling (along [23]))=[31,47,71,73,127,137,191] := by decide +kernel

private theorem cases_23 : ∀ q∈([31,47,71,73,127,137,191] : List ℕ), q∈([31,47] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_23_71⟩

  · exact Or.inr ⟨_,closed_23_73⟩

  · exact Or.inr ⟨_,closed_23_127⟩

  · exact Or.inr ⟨_,closed_23_137⟩

  · exact Or.inr ⟨_,closed_23_191⟩

private theorem closed_31_71 : run true 5 (along [31,71]) = true := by decide +kernel

private theorem closed_31_73 : run true 2 (along [31,73]) = true := by decide +kernel

private theorem closed_31_127 : run true 1 (along [31,127]) = true := by decide +kernel

private theorem closed_31_191 : run true 1 (along [31,191]) = true := by decide +kernel

private theorem window_31 : safeWindow (along [31]) := by decide +kernel

private theorem choices_31 : choices true (along [31]) (floor (along [31])) (ceiling (along [31]))=[47,61,71,73,127,191] := by decide +kernel

private theorem cases_31 : ∀ q∈([47,61,71,73,127,191] : List ℕ), q∈([47,61] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_71⟩

  · exact Or.inr ⟨_,closed_31_73⟩

  · exact Or.inr ⟨_,closed_31_127⟩

  · exact Or.inr ⟨_,closed_31_191⟩

private theorem closed_23_31_137 : run true 4 (along [23,31,137]) = true := by decide +kernel

private theorem closed_23_31_191 : run true 4 (along [23,31,191]) = true := by decide +kernel

private theorem closed_23_31_367 : run true 3 (along [23,31,367]) = true := by decide +kernel

private theorem closed_23_31_383 : run true 1 (along [23,31,383]) = true := by decide +kernel

private theorem closed_23_31_443 : run true 1 (along [23,31,443]) = true := by decide +kernel

private theorem closed_23_31_557 : run true 1 (along [23,31,557]) = true := by decide +kernel

private theorem window_23_31 : safeWindow (along [23,31]) := by decide +kernel

private theorem choices_23_31 : choices true (along [23,31]) (floor (along [23,31])) (ceiling (along [23,31]))=[47,61,71,73,127,137,191,367,383,443,557] := by decide +kernel

private theorem cases_23_31 : ∀ q∈([47,61,71,73,127,137,191,367,383,443,557] : List ℕ), q∈([47,61,71,73,127] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23,31]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_23_31_137⟩

  · exact Or.inr ⟨_,closed_23_31_191⟩

  · exact Or.inr ⟨_,closed_23_31_367⟩

  · exact Or.inr ⟨_,closed_23_31_383⟩

  · exact Or.inr ⟨_,closed_23_31_443⟩

  · exact Or.inr ⟨_,closed_23_31_557⟩

private theorem closed_23_47_127 : run true 2 (along [23,47,127]) = true := by decide +kernel

private theorem closed_23_47_137 : run true 1 (along [23,47,137]) = true := by decide +kernel

private theorem closed_23_47_191 : run true 1 (along [23,47,191]) = true := by decide +kernel

private theorem closed_23_47_281 : run true 1 (along [23,47,281]) = true := by decide +kernel

private theorem closed_23_47_367 : run true 1 (along [23,47,367]) = true := by decide +kernel

private theorem closed_23_47_383 : run true 1 (along [23,47,383]) = true := by decide +kernel

private theorem window_23_47 : safeWindow (along [23,47]) := by decide +kernel

private theorem choices_23_47 : choices true (along [23,47]) (floor (along [23,47])) (ceiling (along [23,47]))=[71,73,127,137,191,281,367,383] := by decide +kernel

private theorem cases_23_47 : ∀ q∈([71,73,127,137,191,281,367,383] : List ℕ), q∈([71,73] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23,47]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_23_47_127⟩

  · exact Or.inr ⟨_,closed_23_47_137⟩

  · exact Or.inr ⟨_,closed_23_47_191⟩

  · exact Or.inr ⟨_,closed_23_47_281⟩

  · exact Or.inr ⟨_,closed_23_47_367⟩

  · exact Or.inr ⟨_,closed_23_47_383⟩

private theorem closed_23_47_71_137 : run true 4 (along [23,47,71,137]) = true := by decide +kernel

private theorem closed_23_47_71_191 : run true 5 (along [23,47,71,191]) = true := by decide +kernel

private theorem closed_23_47_71_281 : run true 2 (along [23,47,71,281]) = true := by decide +kernel

private theorem closed_23_47_71_283 : run true 3 (along [23,47,71,283]) = true := by decide +kernel

private theorem closed_23_47_71_367 : run true 2 (along [23,47,71,367]) = true := by decide +kernel

private theorem closed_23_47_71_383 : run true 1 (along [23,47,71,383]) = true := by decide +kernel

private theorem closed_23_47_71_443 : run true 1 (along [23,47,71,443]) = true := by decide +kernel

private theorem closed_23_47_71_563 : run true 1 (along [23,47,71,563]) = true := by decide +kernel

private theorem window_23_47_71 : safeWindow (along [23,47,71]) := by decide +kernel

private theorem choices_23_47_71 : choices true (along [23,47,71]) (floor (along [23,47,71])) (ceiling (along [23,47,71]))=[73,127,137,191,281,283,367,383,443,563] := by decide +kernel

private theorem cases_23_47_71 : ∀ q∈([73,127,137,191,281,283,367,383,443,563] : List ℕ), q∈([73,127] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23,47,71]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_23_47_71_137⟩

  · exact Or.inr ⟨_,closed_23_47_71_191⟩

  · exact Or.inr ⟨_,closed_23_47_71_281⟩

  · exact Or.inr ⟨_,closed_23_47_71_283⟩

  · exact Or.inr ⟨_,closed_23_47_71_367⟩

  · exact Or.inr ⟨_,closed_23_47_71_383⟩

  · exact Or.inr ⟨_,closed_23_47_71_443⟩

  · exact Or.inr ⟨_,closed_23_47_71_563⟩

private theorem closed_23_47_73_137 : run true 1 (along [23,47,73,137]) = true := by decide +kernel

private theorem closed_23_47_73_191 : run true 2 (along [23,47,73,191]) = true := by decide +kernel

private theorem closed_23_47_73_281 : run true 1 (along [23,47,73,281]) = true := by decide +kernel

private theorem closed_23_47_73_367 : run true 1 (along [23,47,73,367]) = true := by decide +kernel

private theorem closed_23_47_73_383 : run true 1 (along [23,47,73,383]) = true := by decide +kernel

private theorem closed_23_47_73_563 : run true 1 (along [23,47,73,563]) = true := by decide +kernel

private theorem window_23_47_73 : safeWindow (along [23,47,73]) := by decide +kernel

private theorem choices_23_47_73 : choices true (along [23,47,73]) (floor (along [23,47,73])) (ceiling (along [23,47,73]))=[127,137,191,281,367,383,563] := by decide +kernel

private theorem cases_23_47_73 : ∀ q∈([127,137,191,281,367,383,563] : List ℕ), q∈([127] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [23,47,73]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_23_47_73_137⟩

  · exact Or.inr ⟨_,closed_23_47_73_191⟩

  · exact Or.inr ⟨_,closed_23_47_73_281⟩

  · exact Or.inr ⟨_,closed_23_47_73_367⟩

  · exact Or.inr ⟨_,closed_23_47_73_383⟩

  · exact Or.inr ⟨_,closed_23_47_73_563⟩

private theorem closed_31_47_73 : run true 4 (along [31,47,73]) = true := by decide +kernel

private theorem closed_31_47_127 : run true 2 (along [31,47,127]) = true := by decide +kernel

private theorem closed_31_47_191 : run true 1 (along [31,47,191]) = true := by decide +kernel

private theorem closed_31_47_281 : run true 1 (along [31,47,281]) = true := by decide +kernel

private theorem window_31_47 : safeWindow (along [31,47]) := by decide +kernel

private theorem choices_31_47 : choices true (along [31,47]) (floor (along [31,47])) (ceiling (along [31,47]))=[61,71,73,127,191,281] := by decide +kernel

private theorem cases_31_47 : ∀ q∈([61,71,73,127,191,281] : List ℕ), q∈([61,71] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,47]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_47_73⟩

  · exact Or.inr ⟨_,closed_31_47_127⟩

  · exact Or.inr ⟨_,closed_31_47_191⟩

  · exact Or.inr ⟨_,closed_31_47_281⟩

private theorem closed_31_47_61_127_191_281 : run true 3 (along [31,47,61,127,191,281]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_383 : run true 3 (along [31,47,61,127,191,383]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_443 : run true 3 (along [31,47,61,127,191,443]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_487 : run true 3 (along [31,47,61,127,191,487]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_563 : run true 3 (along [31,47,61,127,191,563]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_751 : run true 3 (along [31,47,61,127,191,751]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_761 : run true 3 (along [31,47,61,127,191,761]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_887 : run true 3 (along [31,47,61,127,191,887]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_1097 : run true 3 (along [31,47,61,127,191,1097]) = true := by decide +kernel

private theorem closed_31_47_61_127_191_1151 : run true 3 (along [31,47,61,127,191,1151]) = true := by decide +kernel

private theorem closed_31_47_61_127_191 : run true 4 (along [31,47,61,127,191]) = true := by

  apply join_verified (ps:=[281,383,443,487,563,751,761,887,1097,1151]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_31_47_61_127_191_281

  · exact closed_31_47_61_127_191_383

  · exact closed_31_47_61_127_191_443

  · exact closed_31_47_61_127_191_487

  · exact closed_31_47_61_127_191_563

  · exact closed_31_47_61_127_191_751

  · exact closed_31_47_61_127_191_761

  · exact closed_31_47_61_127_191_887

  · exact closed_31_47_61_127_191_1097

  · exact closed_31_47_61_127_191_1151

private theorem closed_31_47_61_127_281 : run true 4 (along [31,47,61,127,281]) = true := by decide +kernel

private theorem closed_31_47_61_127_383 : run true 4 (along [31,47,61,127,383]) = true := by decide +kernel

private theorem closed_31_47_61_127_443 : run true 4 (along [31,47,61,127,443]) = true := by decide +kernel

private theorem closed_31_47_61_127_487 : run true 4 (along [31,47,61,127,487]) = true := by decide +kernel

private theorem closed_31_47_61_127_563 : run true 4 (along [31,47,61,127,563]) = true := by decide +kernel

private theorem closed_31_47_61_127_751 : run true 4 (along [31,47,61,127,751]) = true := by decide +kernel

private theorem closed_31_47_61_127_761 : run true 4 (along [31,47,61,127,761]) = true := by decide +kernel

private theorem closed_31_47_61_127_887 : run true 4 (along [31,47,61,127,887]) = true := by decide +kernel

private theorem closed_31_47_61_127 : run true 5 (along [31,47,61,127]) = true := by

  apply join_verified (ps:=[191,281,383,443,487,563,751,761,887]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_31_47_61_127_191

  · exact closed_31_47_61_127_281

  · exact closed_31_47_61_127_383

  · exact closed_31_47_61_127_443

  · exact closed_31_47_61_127_487

  · exact closed_31_47_61_127_563

  · exact closed_31_47_61_127_751

  · exact closed_31_47_61_127_761

  · exact closed_31_47_61_127_887

private theorem closed_31_47_61_191 : run true 2 (along [31,47,61,191]) = true := by decide +kernel

private theorem closed_31_47_61_281 : run true 1 (along [31,47,61,281]) = true := by decide +kernel

private theorem closed_31_47_61_383 : run true 1 (along [31,47,61,383]) = true := by decide +kernel

private theorem closed_31_47_61_443 : run true 1 (along [31,47,61,443]) = true := by decide +kernel

private theorem closed_31_47_61_487 : run true 1 (along [31,47,61,487]) = true := by decide +kernel

private theorem closed_31_47_61_563 : run true 1 (along [31,47,61,563]) = true := by decide +kernel

private theorem window_31_47_61 : safeWindow (along [31,47,61]) := by decide +kernel

private theorem choices_31_47_61 : choices true (along [31,47,61]) (floor (along [31,47,61])) (ceiling (along [31,47,61]))=[71,73,127,191,281,383,443,487,563] := by decide +kernel

private theorem cases_31_47_61 : ∀ q∈([71,73,127,191,281,383,443,487,563] : List ℕ), q∈([71,73] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,47,61]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_47_61_127⟩

  · exact Or.inr ⟨_,closed_31_47_61_191⟩

  · exact Or.inr ⟨_,closed_31_47_61_281⟩

  · exact Or.inr ⟨_,closed_31_47_61_383⟩

  · exact Or.inr ⟨_,closed_31_47_61_443⟩

  · exact Or.inr ⟨_,closed_31_47_61_487⟩

  · exact Or.inr ⟨_,closed_31_47_61_563⟩

private theorem closed_31_47_71_127_191 : run true 4 (along [31,47,71,127,191]) = true := by decide +kernel

private theorem closed_31_47_71_127_281 : run true 4 (along [31,47,71,127,281]) = true := by decide +kernel

private theorem closed_31_47_71_127_283 : run true 4 (along [31,47,71,127,283]) = true := by decide +kernel

private theorem closed_31_47_71_127_383 : run true 4 (along [31,47,71,127,383]) = true := by decide +kernel

private theorem closed_31_47_71_127_443 : run true 4 (along [31,47,71,127,443]) = true := by decide +kernel

private theorem closed_31_47_71_127_563 : run true 4 (along [31,47,71,127,563]) = true := by decide +kernel

private theorem closed_31_47_71_127_743 : run true 4 (along [31,47,71,127,743]) = true := by decide +kernel

private theorem closed_31_47_71_127_751 : run true 4 (along [31,47,71,127,751]) = true := by decide +kernel

private theorem closed_31_47_71_127_761 : run true 4 (along [31,47,71,127,761]) = true := by decide +kernel

private theorem closed_31_47_71_127 : run true 5 (along [31,47,71,127]) = true := by

  apply join_verified (ps:=[191,281,283,383,443,563,743,751,761]) (by decide +kernel)

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact closed_31_47_71_127_191

  · exact closed_31_47_71_127_281

  · exact closed_31_47_71_127_283

  · exact closed_31_47_71_127_383

  · exact closed_31_47_71_127_443

  · exact closed_31_47_71_127_563

  · exact closed_31_47_71_127_743

  · exact closed_31_47_71_127_751

  · exact closed_31_47_71_127_761

private theorem closed_31_47_71_191 : run true 3 (along [31,47,71,191]) = true := by decide +kernel

private theorem closed_31_47_71_281 : run true 1 (along [31,47,71,281]) = true := by decide +kernel

private theorem closed_31_47_71_283 : run true 1 (along [31,47,71,283]) = true := by decide +kernel

private theorem closed_31_47_71_383 : run true 1 (along [31,47,71,383]) = true := by decide +kernel

private theorem closed_31_47_71_443 : run true 1 (along [31,47,71,443]) = true := by decide +kernel

private theorem window_31_47_71 : safeWindow (along [31,47,71]) := by decide +kernel

private theorem choices_31_47_71 : choices true (along [31,47,71]) (floor (along [31,47,71])) (ceiling (along [31,47,71]))=[73,127,191,281,283,383,443] := by decide +kernel

private theorem cases_31_47_71 : ∀ q∈([73,127,191,281,283,383,443] : List ℕ), q∈([73] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,47,71]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_47_71_127⟩

  · exact Or.inr ⟨_,closed_31_47_71_191⟩

  · exact Or.inr ⟨_,closed_31_47_71_281⟩

  · exact Or.inr ⟨_,closed_31_47_71_283⟩

  · exact Or.inr ⟨_,closed_31_47_71_383⟩

  · exact Or.inr ⟨_,closed_31_47_71_443⟩

private theorem closed_31_61_73 : run true 3 (along [31,61,73]) = true := by decide +kernel

private theorem closed_31_61_127 : run true 1 (along [31,61,127]) = true := by decide +kernel

private theorem closed_31_61_191 : run true 1 (along [31,61,191]) = true := by decide +kernel

private theorem window_31_61 : safeWindow (along [31,61]) := by decide +kernel

private theorem choices_31_61 : choices true (along [31,61]) (floor (along [31,61])) (ceiling (along [31,61]))=[71,73,127,191] := by decide +kernel

private theorem cases_31_61 : ∀ q∈([71,73,127,191] : List ℕ), q∈([71] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,61]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_61_73⟩

  · exact Or.inr ⟨_,closed_31_61_127⟩

  · exact Or.inr ⟨_,closed_31_61_191⟩

private theorem closed_31_61_71_127 : run true 5 (along [31,61,71,127]) = true := by decide +kernel

private theorem closed_31_61_71_191 : run true 1 (along [31,61,71,191]) = true := by decide +kernel

private theorem closed_31_61_71_283 : run true 1 (along [31,61,71,283]) = true := by decide +kernel

private theorem closed_31_61_71_383 : run true 1 (along [31,61,71,383]) = true := by decide +kernel

private theorem closed_31_61_71_443 : run true 1 (along [31,61,71,443]) = true := by decide +kernel

private theorem window_31_61_71 : safeWindow (along [31,61,71]) := by decide +kernel

private theorem choices_31_61_71 : choices true (along [31,61,71]) (floor (along [31,61,71])) (ceiling (along [31,61,71]))=[73,127,191,283,383,443] := by decide +kernel

private theorem cases_31_61_71 : ∀ q∈([73,127,191,283,383,443] : List ℕ), q∈([73] : List ℕ) ∨ ∃ fuel, run true fuel (after (along [31,61,71]) q)=true := by

  intro q h

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl|rfl|rfl|rfl|rfl

  · exact Or.inl (by decide)

  · exact Or.inr ⟨_,closed_31_61_71_127⟩

  · exact Or.inr ⟨_,closed_31_61_71_191⟩

  · exact Or.inr ⟨_,closed_31_61_71_283⟩

  · exact Or.inr ⟨_,closed_31_61_71_383⟩

  · exact Or.inr ⟨_,closed_31_61_71_443⟩

def possiblePrefixes : List (List ℕ) :=
  [[23,31,47],
   [23,31,61],
   [23,31,71],
   [23,31,73],
   [23,31,127],
   [23,47,71,73],
   [23,47,71,127],
   [23,47,73,127],
   [31,47,61,71],
   [31,47,61,73],
   [31,47,71,73],
   [31,61,71,73]]

theorem first_primes_of_realizes {a : ℕ} {S : Finset ℕ} (ha : 262≤a)
    (r0 : Realizes true a (start true [2,1,1,1]) S) :
    ∃ ps∈possiblePrefixes, Begins S ps := by

  obtain ⟨p1,h,m1,l1,r1⟩ := next_kept r0 ha window_start choices_start cases_start

  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

  rcases h with rfl|rfl

  ·

    obtain ⟨p2,h,m2,l2,r2⟩ := next_kept r1 ha window_23 choices_23 cases_23

    simp only [List.mem_cons,List.not_mem_nil,or_false] at h

    rcases h with rfl|rfl

    ·

      obtain ⟨p3,h,m3,l3,r3⟩ := next_kept r2 ha window_23_31 choices_23_31 cases_23_31

      simp only [List.mem_cons,List.not_mem_nil,or_false] at h

      rcases h with rfl|rfl|rfl|rfl|rfl

      · exact ⟨[23,31,47],by decide,m1,l1,m2,l2,m3,l3,True.intro⟩

      · exact ⟨[23,31,61],by decide,m1,l1,m2,l2,m3,l3,True.intro⟩

      · exact ⟨[23,31,71],by decide,m1,l1,m2,l2,m3,l3,True.intro⟩

      · exact ⟨[23,31,73],by decide,m1,l1,m2,l2,m3,l3,True.intro⟩

      · exact ⟨[23,31,127],by decide,m1,l1,m2,l2,m3,l3,True.intro⟩

    ·

      obtain ⟨p3,h,m3,l3,r3⟩ := next_kept r2 ha window_23_47 choices_23_47 cases_23_47

      simp only [List.mem_cons,List.not_mem_nil,or_false] at h

      rcases h with rfl|rfl

      ·

        obtain ⟨p4,h,m4,l4,r4⟩ := next_kept r3 ha window_23_47_71 choices_23_47_71 cases_23_47_71

        simp only [List.mem_cons,List.not_mem_nil,or_false] at h

        rcases h with rfl|rfl

        · exact ⟨[23,47,71,73],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

        · exact ⟨[23,47,71,127],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

      ·

        obtain ⟨p4,h,m4,l4,r4⟩ := next_kept r3 ha window_23_47_73 choices_23_47_73 cases_23_47_73

        simp only [List.mem_cons,List.not_mem_nil,or_false] at h

        rcases h with rfl

        · exact ⟨[23,47,73,127],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

  ·

    obtain ⟨p2,h,m2,l2,r2⟩ := next_kept r1 ha window_31 choices_31 cases_31

    simp only [List.mem_cons,List.not_mem_nil,or_false] at h

    rcases h with rfl|rfl

    ·

      obtain ⟨p3,h,m3,l3,r3⟩ := next_kept r2 ha window_31_47 choices_31_47 cases_31_47

      simp only [List.mem_cons,List.not_mem_nil,or_false] at h

      rcases h with rfl|rfl

      ·

        obtain ⟨p4,h,m4,l4,r4⟩ := next_kept r3 ha window_31_47_61 choices_31_47_61 cases_31_47_61

        simp only [List.mem_cons,List.not_mem_nil,or_false] at h

        rcases h with rfl|rfl

        · exact ⟨[31,47,61,71],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

        · exact ⟨[31,47,61,73],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

      ·

        obtain ⟨p4,h,m4,l4,r4⟩ := next_kept r3 ha window_31_47_71 choices_31_47_71 cases_31_47_71

        simp only [List.mem_cons,List.not_mem_nil,or_false] at h

        rcases h with rfl

        · exact ⟨[31,47,71,73],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

    ·

      obtain ⟨p3,h,m3,l3,r3⟩ := next_kept r2 ha window_31_61 choices_31_61 cases_31_61

      simp only [List.mem_cons,List.not_mem_nil,or_false] at h

      rcases h with rfl

      ·

        obtain ⟨p4,h,m4,l4,r4⟩ := next_kept r3 ha window_31_61_71 choices_31_61_71 cases_31_61_71

        simp only [List.mem_cons,List.not_mem_nil,or_false] at h

        rcases h with rfl

        · exact ⟨[31,61,71,73],by decide,m1,l1,m2,l2,m3,l3,m4,l4,True.intro⟩

theorem present_2111_prefixes {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T, ¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T)
    (profile : encode (partition (T.erase 37))=[2,1,1,1]) :
    ∃ ps∈possiblePrefixes, Begins (T.erase 37) ps := by
  obtain ⟨_,r⟩ := present_start pr bal no257 budget h37
  rw [profile] at r
  exact first_primes_of_realizes ha r

theorem begins_subset {S : Finset ℕ} {ps : List ℕ} (h : Begins S ps) : ps.toFinset ⊆ S := by
  induction ps generalizing S with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp,_,hr⟩:=h
    rw [List.toFinset_cons]
    exact Finset.insert_subset_iff.mpr ⟨hp,(ih hr).trans (Finset.erase_subset _ _)⟩



/-- Every normalized support of this profile contains at least three members of
the indicated seven small primes. -/
theorem present_2111_three_small {a : ℕ} {T : Finset ℕ} (ha : 262≤a)
    (pr : InitialPrime T) (bal : ElevenPartitionStart.balance a T)
    (no257 : ∀ p∈T, ¬257∣p+1) (budget : ∑p∈T,cost p=5) (h37 : 37∈T)
    (profile : encode (partition (T.erase 37))=[2,1,1,1]) :
    3 ≤ (T ∩ {23,31,47,61,71,73,127}).card := by
  obtain ⟨ps,hps,h⟩ := present_2111_prefixes ha pr bal no257 budget h37 profile
  have cap : ∀ xs∈possiblePrefixes,
      3 ≤ xs.toFinset.card ∧ xs.toFinset ⊆ ({23,31,47,61,71,73,127}:Finset ℕ) := by decide
  obtain ⟨hc,hs⟩ := cap ps hps
  exact hc.trans (Finset.card_le_card (Finset.subset_inter
    ((begins_subset h).trans (Finset.erase_subset _ _)) hs))
end OMA.Profile2111
