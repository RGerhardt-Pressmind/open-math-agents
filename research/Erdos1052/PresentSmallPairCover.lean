import Erdos1052ElevenCensus

/-! The first two residual primes when 37 has been removed.
The state, cap, and proof of soundness are from @kaleidoKurt's certified
exponent-eleven census, revision d2b15779c116fcfd970663586039ca67860f14ee.
We recompute only those children outside the five possible initial pairs.
Every numerical certificate is a Lean kernel computation. -/

set_option Elab.async false
namespace OMA.ElevenFirstPairs
open Finset ElevenCensusReplay ElevenReplaySound ElevenPartitionBridge

def validWindow (s : Node) : Prop :=
  2^s.twos < 2*s.denominator ∧
  2^s.twos < threshold*(2*s.denominator - 2^s.twos) ∧ ceiling s+1 < 2^128

instance (s : Node) : Decidable (validWindow s) := by unfold validWindow; infer_instance

def accepts (s : Node) (keep : ℕ → Bool) : Bool :=
  decide (validWindow s) && (choices true s (floor s) (ceiling s)).all
    (fun p => keep p || run true 22 (after s p))

theorem accepts_sound {a : ℕ} {s : Node} {S : Finset ℕ} {keep : ℕ → Bool}
    (r : Realizes true a s S) (ha : 262 ≤ a) (ok : accepts s keep = true) :
    ∃ p∈S, (∀ q∈S, p≤q) ∧ keep p=true ∧ Realizes true a (after s p) (S.erase p) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨upper,gap,bound⟩,all⟩ := ok
  obtain ⟨p,hp,mem,least,short⟩ := next_live r ha upper gap bound
  have next := after_realizes r mem least short
  have good := List.all_eq_true.mp all p hp
  change (keep p || run true 22 (after s p))=true at good
  simp only [Bool.or_eq_true] at good
  rcases good with yes | closed
  · exact ⟨p,mem,least,yes,next⟩
  · exact (ElevenReplayCap.closed_of_replay ha 22 _ _ closed next).elim

def pairs : List (ℕ × ℕ) := [(23,31),(23,47),(31,47),(31,53),(31,61)]

def checked (parts : List ℕ) : Bool :=
  let s := start true parts
  accepts s (fun p => (p==23 || p==31) && accepts (after s p) (fun q => pairs.contains (p,q)))

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

private theorem c5 : checked [5]=true := by decide +kernel
private theorem c41 : checked [4,1]=true := by decide +kernel
private theorem c32 : checked [3,2]=true := by decide +kernel
private theorem c311 : checked [3,1,1]=true := by decide +kernel
private theorem c221 : checked [2,2,1]=true := by decide +kernel
private theorem c2111 : checked [2,1,1,1]=true := by decide +kernel
private theorem c11111 : checked [1,1,1,1,1]=true := by decide +kernel

theorem all_profiles {parts : List ℕ} (hp : parts∈jobs true) : checked parts=true := by
  rw [job_names.1] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h
  · exact h ▸ c5
  · exact h ▸ c41
  · exact h ▸ c32
  · exact h ▸ c311
  · exact h ▸ c221
  · exact h ▸ c2111
  · exact h ▸ c11111

/-- The smallest two primes of the residual support form one of five pairs. -/
theorem present_first_pair {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (prime : InitialPrime T)
    (balance : ElevenPartitionStart.balance a T) (no257 : ∀p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    let S := T.erase 37
    ∃ p∈S, (∀ u∈S,p≤u) ∧ ∃ q∈S.erase p, (∀ v∈S.erase p,q≤v) ∧ (p,q)∈pairs := by
  obtain ⟨jobsOK,r⟩ := present_start prime balance no257 budget h37
  obtain ⟨p,pm,pl,yes,next⟩ := accepts_sound r ha (all_profiles jobsOK)
  change ((p==23 || p==31) && accepts _ (fun q => pairs.contains (p,q)))=true at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨q,qm,ql,ys,_⟩ := accepts_sound (keep:=fun q => pairs.contains (p,q)) next ha yes.2
  exact ⟨p,pm,pl,q,qm,ql,by simpa using ys⟩

/-- Public form, using the hypotheses of the 37-present step directly. -/
theorem small_pair_cover : ∀ (a : ℕ) (T : Finset ℕ), 262 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬257 ∣ p+1) → (∑ p ∈ T,(p+1).factorization 3 = 5) → 37 ∈ T →
    let S := T.erase 37
    ∃ p q : ℕ, (p,q) ∈ ([(23,31),(23,47),(31,47),(31,53),(31,61)] : List (ℕ × ℕ)) ∧
      p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ q ∈ S.erase p ∧ (∀ r ∈ S.erase p, q ≤ r) := by
  intro a T ha prime balance no257 budget h37
  obtain ⟨p,pm,pl,q,qm,ql,pq⟩ := present_first_pair ha prime balance no257 budget h37
  exact ⟨p,q,pq,pm,pl,qm,ql⟩

end OMA.ElevenFirstPairs
#print axioms OMA.ElevenFirstPairs.small_pair_cover
