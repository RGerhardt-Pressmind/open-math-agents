import FortySeven22H4
import FortySevenFull31Block057

/-! The two residual profiles in the genuine q = 47 equation. -/
namespace OMA.FortySeven
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound

theorem remaining_profiles_from_h4 {a : ℕ} {R : Finset ℕ} (ha : 262≤a)
    (pr : ∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r))
    (unused : ∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1)
    (budget : (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5) :
    let profile := encode (partition (insert 31 (insert 47 R)))
    (profile=[2,1,1,1] ∨ profile=[1,1,1,1,1]) ∧
      ∃ij∈stems profile, FirstTwo R ij.1 ij.2 := by
  let profile := encode (partition (insert 31 (insert 47 R)))
  obtain ⟨types,order⟩ := narrowed_from_h4 ha pr bal unused budget
  change (profile=[3,1,1] ∨ profile=[2,1,1,1] ∨ profile=[1,1,1,1,1]) at types
  refine ⟨?_,order⟩
  rcases types with three|kept
  · have run := (live_from_h4 pr bal unused budget).2
    change Realizes true a (along profile [31,47]) R at run
    rw [three] at run
    exact (FortySevenFull31.eliminated ha R run).elim
  · exact kept

end OMA.FortySeven
#print axioms OMA.FortySeven.remaining_profiles_from_h4
