import Eleven47FifteenTerminals
import Eleven47MillionRange0
import Eleven47MillionRange1
import Eleven47MillionRange2
import Eleven47MillionRange3
import Eleven47MillionIndex2029
import TerminalOrder

/-! Every ordinary dyadic seed prime exceeds one million in either large q=47
three-budget profile. The four parameter windows use only the Lean standard
library. This file proves that their witnesses are sound for the raw census
and records a seed prime in the remaining support above the threshold. -/

/- A local predecessor certificate for both large 31,47 profiles.
The graph and valuation statements are derived from @kaleidoKurt's signed census.
Each lookup returns a prime whose failure to lie in the remaining support has
already been proved by a smaller successor factor. -/
namespace OMA.FortySevenMillion
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenCensusReplay
  OMA.FortySevenRestore863 OMA.FortySevenSupply

structure Context (R : Finset ℕ) : Prop where
  prime : ∀q∈R,q.Prime
  low : ∀q∈R,60 < q
  off : ∀q∈R,q∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)
  no27 : ∀q∈R,¬27∣q+1
  square : ∀q∈R,∀p,p.Prime → p≠2 → p≠3 → ¬p*p∣q+1
  child : ∀q∈R,∀p,p.Prime → p≠2 → p≠3 → p∉({37,31,47}:Finset ℕ) → p∣q+1 → p∈R

theorem context_of_profiles {a : ℕ} {R : Finset ℕ} {ps : List ℕ} (st : liveState a ps R)
    (prof : ps=[2,1,1,1] ∨ ps=[1,1,1,1,1]) (low : ∀q∈R,60 < q)
    (off : ∀q∈R,q∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) :
    Context R := by
  refine ⟨fun q hq => (st.state.future q hq).1,low,off,?_,(graph st.state).2.2,?_⟩
  · intro q hq dv
    have exp := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp (show 3^3∣q+1 from dv)
    change 3 ≤ cost q at exp
    have member : cost q∈(along ps [31,47]).parts := by
      apply List.count_pos_iff.mp
      rw [st.counts _ (by omega)]
      exact Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
    rcases prof with rfl|rfl
    · change cost q∈[2,1,1] at member
      simp at member
      omega
    · change cost q∈[1,1,1,1] at member
      simp at member
      omega
  · exact fun q hq p pp p2 p3 gone div => (closure st hq pp p2 p3 div).resolve_left gone


structure Forbidden (R : Finset ℕ) (d : ℕ) : Prop where
  prime : d.Prime
  large : 3 < d
  fresh : d∉({37,31,47}:Finset ℕ)
  absent : d∉R

theorem fromChild {R : Finset ℕ} (g : Context R) {d q : ℕ}
    (ban : Forbidden R d) (dv : d∣q+1) : q∉R := by
  intro hq
  have big := ban.large
  exact ban.absent (g.child q hq d ban.prime (by omega) (by omega) ban.fresh dv)

private theorem ban5 {R : Finset ℕ} (g : Context R) : Forbidden R 5 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 5) (g.low _ h)
private theorem ban7 {R : Finset ℕ} (g : Context R) : Forbidden R 7 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 7) (g.low _ h)
private theorem ban11 {R : Finset ℕ} (g : Context R) : Forbidden R 11 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 11) (g.low _ h)
private theorem ban13 {R : Finset ℕ} (g : Context R) : Forbidden R 13 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 13) (g.low _ h)
private theorem ban17 {R : Finset ℕ} (g : Context R) : Forbidden R 17 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 17) (g.low _ h)
private theorem ban19 {R : Finset ℕ} (g : Context R) : Forbidden R 19 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 19) (g.low _ h)
private theorem ban23 {R : Finset ℕ} (g : Context R) : Forbidden R 23 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 23) (g.low _ h)
private theorem ban29 {R : Finset ℕ} (g : Context R) : Forbidden R 29 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 29) (g.low _ h)
private theorem ban41 {R : Finset ℕ} (g : Context R) : Forbidden R 41 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 41) (g.low _ h)
private theorem ban43 {R : Finset ℕ} (g : Context R) : Forbidden R 43 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 43) (g.low _ h)
private theorem ban53 {R : Finset ℕ} (g : Context R) : Forbidden R 53 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 53) (g.low _ h)
private theorem ban59 {R : Finset ℕ} (g : Context R) : Forbidden R 59 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => (by decide : ¬60 < 59) (g.low _ h)
private theorem ban67 {R : Finset ℕ} (g : Context R) : Forbidden R 67 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.off _ h (by decide)
private theorem ban79 {R : Finset ℕ} (g : Context R) : Forbidden R 79 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨16,rfl⟩
private theorem ban83 {R : Finset ℕ} (g : Context R) : Forbidden R 83 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.off _ h (by decide)
private theorem ban89 {R : Finset ℕ} (g : Context R) : Forbidden R 89 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨18,rfl⟩
private theorem ban97 {R : Finset ℕ} (g : Context R) : Forbidden R 97 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨2,rfl⟩
private theorem ban101 {R : Finset ℕ} (g : Context R) : Forbidden R 101 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨6,rfl⟩
private theorem ban103 {R : Finset ℕ} (g : Context R) : Forbidden R 103 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨8,rfl⟩
private theorem ban107 {R : Finset ℕ} (g : Context R) : Forbidden R 107 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨4,rfl⟩
private theorem ban109 {R : Finset ℕ} (g : Context R) : Forbidden R 109 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨22,rfl⟩
private theorem ban113 {R : Finset ℕ} (g : Context R) : Forbidden R 113 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨6,rfl⟩
private theorem ban131 {R : Finset ℕ} (g : Context R) : Forbidden R 131 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨12,rfl⟩
private theorem ban137 {R : Finset ℕ} (g : Context R) : Forbidden R 137 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨6,rfl⟩
private theorem ban139 {R : Finset ℕ} (g : Context R) : Forbidden R 139 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28,rfl⟩
private theorem ban149 {R : Finset ℕ} (g : Context R) : Forbidden R 149 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨6,rfl⟩
private theorem ban151 {R : Finset ℕ} (g : Context R) : Forbidden R 151 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨8,rfl⟩
private theorem ban157 {R : Finset ℕ} (g : Context R) : Forbidden R 157 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban79 g) ⟨2,rfl⟩
private theorem ban163 {R : Finset ℕ} (g : Context R) : Forbidden R 163 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨4,rfl⟩
private theorem ban167 {R : Finset ℕ} (g : Context R) : Forbidden R 167 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨24,rfl⟩
private theorem ban173 {R : Finset ℕ} (g : Context R) : Forbidden R 173 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨6,rfl⟩
private theorem ban179 {R : Finset ℕ} (g : Context R) : Forbidden R 179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨36,rfl⟩
private theorem ban181 {R : Finset ℕ} (g : Context R) : Forbidden R 181 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨26,rfl⟩
private theorem ban193 {R : Finset ℕ} (g : Context R) : Forbidden R 193 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban97 g) ⟨2,rfl⟩
private theorem ban197 {R : Finset ℕ} (g : Context R) : Forbidden R 197 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨18,rfl⟩
private theorem ban199 {R : Finset ℕ} (g : Context R) : Forbidden R 199 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨8,rfl⟩
private theorem ban211 {R : Finset ℕ} (g : Context R) : Forbidden R 211 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨4,rfl⟩
private theorem ban223 {R : Finset ℕ} (g : Context R) : Forbidden R 223 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨32,rfl⟩
private theorem ban227 {R : Finset ℕ} (g : Context R) : Forbidden R 227 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨12,rfl⟩
private theorem ban229 {R : Finset ℕ} (g : Context R) : Forbidden R 229 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨46,rfl⟩
private theorem ban233 {R : Finset ℕ} (g : Context R) : Forbidden R 233 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨18,rfl⟩
private theorem ban239 {R : Finset ℕ} (g : Context R) : Forbidden R 239 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨48,rfl⟩
private theorem ban241 {R : Finset ℕ} (g : Context R) : Forbidden R 241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨2,rfl⟩
private theorem ban251 {R : Finset ℕ} (g : Context R) : Forbidden R 251 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨36,rfl⟩
private theorem ban257 {R : Finset ℕ} (g : Context R) : Forbidden R 257 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.off _ h (by decide)
private theorem ban263 {R : Finset ℕ} (g : Context R) : Forbidden R 263 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨24,rfl⟩
private theorem ban269 {R : Finset ℕ} (g : Context R) : Forbidden R 269 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨10,rfl⟩
private theorem ban271 {R : Finset ℕ} (g : Context R) : Forbidden R 271 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨16,rfl⟩
private theorem ban293 {R : Finset ℕ} (g : Context R) : Forbidden R 293 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨6,rfl⟩
private theorem ban307 {R : Finset ℕ} (g : Context R) : Forbidden R 307 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨44,rfl⟩
private theorem ban311 {R : Finset ℕ} (g : Context R) : Forbidden R 311 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨24,rfl⟩
private theorem ban313 {R : Finset ℕ} (g : Context R) : Forbidden R 313 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban157 g) ⟨2,rfl⟩
private theorem ban317 {R : Finset ℕ} (g : Context R) : Forbidden R 317 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨6,rfl⟩
private theorem ban331 {R : Finset ℕ} (g : Context R) : Forbidden R 331 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.off _ h (by decide)
private theorem ban337 {R : Finset ℕ} (g : Context R) : Forbidden R 337 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨2,rfl⟩
private theorem ban347 {R : Finset ℕ} (g : Context R) : Forbidden R 347 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨12,rfl⟩
private theorem ban349 {R : Finset ℕ} (g : Context R) : Forbidden R 349 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨14,rfl⟩
private theorem ban353 {R : Finset ℕ} (g : Context R) : Forbidden R 353 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban59 g) ⟨6,rfl⟩
private theorem ban359 {R : Finset ℕ} (g : Context R) : Forbidden R 359 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨72,rfl⟩
private theorem ban367 {R : Finset ℕ} (g : Context R) : Forbidden R 367 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨16,rfl⟩
private theorem ban373 {R : Finset ℕ} (g : Context R) : Forbidden R 373 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨34,rfl⟩
private theorem ban401 {R : Finset ℕ} (g : Context R) : Forbidden R 401 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨6,rfl⟩
private theorem ban419 {R : Finset ℕ} (g : Context R) : Forbidden R 419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨84,rfl⟩
private theorem ban421 {R : Finset ℕ} (g : Context R) : Forbidden R 421 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban211 g) ⟨2,rfl⟩
private theorem ban431 {R : Finset ℕ} (g : Context R) : Forbidden R 431 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨16,rfl⟩
private theorem ban433 {R : Finset ℕ} (g : Context R) : Forbidden R 433 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨62,rfl⟩
private theorem ban439 {R : Finset ℕ} (g : Context R) : Forbidden R 439 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨88,rfl⟩
private theorem ban449 {R : Finset ℕ} (g : Context R) : Forbidden R 449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨18,rfl⟩
private theorem ban457 {R : Finset ℕ} (g : Context R) : Forbidden R 457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban229 g) ⟨2,rfl⟩
private theorem ban467 {R : Finset ℕ} (g : Context R) : Forbidden R 467 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨36,rfl⟩
private theorem ban479 {R : Finset ℕ} (g : Context R) : Forbidden R 479 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨96,rfl⟩
private theorem ban491 {R : Finset ℕ} (g : Context R) : Forbidden R 491 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨12,rfl⟩
private theorem ban499 {R : Finset ℕ} (g : Context R) : Forbidden R 499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨20,rfl⟩
private theorem ban503 {R : Finset ℕ} (g : Context R) : Forbidden R 503 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨72,rfl⟩
private theorem ban509 {R : Finset ℕ} (g : Context R) : Forbidden R 509 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨102,rfl⟩
private theorem ban521 {R : Finset ℕ} (g : Context R) : Forbidden R 521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨18,rfl⟩
private theorem ban523 {R : Finset ℕ} (g : Context R) : Forbidden R 523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban131 g) ⟨4,rfl⟩
private theorem ban547 {R : Finset ℕ} (g : Context R) : Forbidden R 547 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban137 g) ⟨4,rfl⟩
private theorem ban577 {R : Finset ℕ} (g : Context R) : Forbidden R 577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 17 (by norm_num1) (by decide) (by decide) ⟨2,rfl⟩
private theorem ban607 {R : Finset ℕ} (g : Context R) : Forbidden R 607 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨32,rfl⟩
private theorem ban613 {R : Finset ℕ} (g : Context R) : Forbidden R 613 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban307 g) ⟨2,rfl⟩
private theorem ban619 {R : Finset ℕ} (g : Context R) : Forbidden R 619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨124,rfl⟩
private theorem ban631 {R : Finset ℕ} (g : Context R) : Forbidden R 631 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban79 g) ⟨8,rfl⟩
private theorem ban647 {R : Finset ℕ} (g : Context R) : Forbidden R 647 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨24,rfl⟩
private theorem ban653 {R : Finset ℕ} (g : Context R) : Forbidden R 653 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban109 g) ⟨6,rfl⟩
private theorem ban659 {R : Finset ℕ} (g : Context R) : Forbidden R 659 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨132,rfl⟩
private theorem ban673 {R : Finset ℕ} (g : Context R) : Forbidden R 673 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban337 g) ⟨2,rfl⟩
private theorem ban677 {R : Finset ℕ} (g : Context R) : Forbidden R 677 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban113 g) ⟨6,rfl⟩
private theorem ban683 {R : Finset ℕ} (g : Context R) : Forbidden R 683 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨36,rfl⟩
private theorem ban701 {R : Finset ℕ} (g : Context R) : Forbidden R 701 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨26,rfl⟩
private theorem ban727 {R : Finset ℕ} (g : Context R) : Forbidden R 727 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨104,rfl⟩
private theorem ban733 {R : Finset ℕ} (g : Context R) : Forbidden R 733 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban367 g) ⟨2,rfl⟩
private theorem ban739 {R : Finset ℕ} (g : Context R) : Forbidden R 739 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨148,rfl⟩
private theorem ban823 {R : Finset ℕ} (g : Context R) : Forbidden R 823 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban103 g) ⟨8,rfl⟩
private theorem ban853 {R : Finset ℕ} (g : Context R) : Forbidden R 853 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨122,rfl⟩
private theorem ban919 {R : Finset ℕ} (g : Context R) : Forbidden R 919 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨184,rfl⟩
private theorem ban967 {R : Finset ℕ} (g : Context R) : Forbidden R 967 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨8,rfl⟩
private theorem ban977 {R : Finset ℕ} (g : Context R) : Forbidden R 977 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban163 g) ⟨6,rfl⟩
private theorem ban1021 {R : Finset ℕ} (g : Context R) : Forbidden R 1021 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨146,rfl⟩
private theorem ban1063 {R : Finset ℕ} (g : Context R) : Forbidden R 1063 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨152,rfl⟩
private theorem ban1087 {R : Finset ℕ} (g : Context R) : Forbidden R 1087 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨64,rfl⟩
private theorem ban1091 {R : Finset ℕ} (g : Context R) : Forbidden R 1091 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨156,rfl⟩
private theorem ban1103 {R : Finset ℕ} (g : Context R) : Forbidden R 1103 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨48,rfl⟩
private theorem ban1109 {R : Finset ℕ} (g : Context R) : Forbidden R 1109 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨222,rfl⟩
private theorem ban1117 {R : Finset ℕ} (g : Context R) : Forbidden R 1117 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨86,rfl⟩
private theorem ban1153 {R : Finset ℕ} (g : Context R) : Forbidden R 1153 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban577 g) ⟨2,rfl⟩
private theorem ban1223 {R : Finset ℕ} (g : Context R) : Forbidden R 1223 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨72,rfl⟩
private theorem ban1229 {R : Finset ℕ} (g : Context R) : Forbidden R 1229 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨246,rfl⟩
private theorem ban1231 {R : Finset ℕ} (g : Context R) : Forbidden R 1231 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨176,rfl⟩
private theorem ban1237 {R : Finset ℕ} (g : Context R) : Forbidden R 1237 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban619 g) ⟨2,rfl⟩
private theorem ban1279 {R : Finset ℕ} (g : Context R) : Forbidden R 1279 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨256,rfl⟩
private theorem ban1301 {R : Finset ℕ} (g : Context R) : Forbidden R 1301 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨186,rfl⟩
private theorem ban1319 {R : Finset ℕ} (g : Context R) : Forbidden R 1319 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨264,rfl⟩
private theorem ban1367 {R : Finset ℕ} (g : Context R) : Forbidden R 1367 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨72,rfl⟩
private theorem ban1423 {R : Finset ℕ} (g : Context R) : Forbidden R 1423 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨16,rfl⟩
private theorem ban1447 {R : Finset ℕ} (g : Context R) : Forbidden R 1447 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban181 g) ⟨8,rfl⟩
private theorem ban1511 {R : Finset ℕ} (g : Context R) : Forbidden R 1511 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨56,rfl⟩
private theorem ban1549 {R : Finset ℕ} (g : Context R) : Forbidden R 1549 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨62,rfl⟩
private theorem ban1567 {R : Finset ℕ} (g : Context R) : Forbidden R 1567 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨32,rfl⟩
private theorem ban1571 {R : Finset ℕ} (g : Context R) : Forbidden R 1571 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban131 g) ⟨12,rfl⟩
private theorem ban1583 {R : Finset ℕ} (g : Context R) : Forbidden R 1583 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨144,rfl⟩
private theorem ban1597 {R : Finset ℕ} (g : Context R) : Forbidden R 1597 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨94,rfl⟩
private theorem ban1607 {R : Finset ℕ} (g : Context R) : Forbidden R 1607 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨24,rfl⟩
private theorem ban1783 {R : Finset ℕ} (g : Context R) : Forbidden R 1783 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban223 g) ⟨8,rfl⟩
private theorem ban1847 {R : Finset ℕ} (g : Context R) : Forbidden R 1847 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨264,rfl⟩
private theorem ban1877 {R : Finset ℕ} (g : Context R) : Forbidden R 1877 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban313 g) ⟨6,rfl⟩
private theorem ban1933 {R : Finset ℕ} (g : Context R) : Forbidden R 1933 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban967 g) ⟨2,rfl⟩
private theorem ban1949 {R : Finset ℕ} (g : Context R) : Forbidden R 1949 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨78,rfl⟩
private theorem ban1999 {R : Finset ℕ} (g : Context R) : Forbidden R 1999 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨80,rfl⟩
private theorem ban2029 {R : Finset ℕ} (g : Context R) : Forbidden R 2029 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨406,rfl⟩
private theorem ban2179 {R : Finset ℕ} (g : Context R) : Forbidden R 2179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨436,rfl⟩
private theorem ban2207 {R : Finset ℕ} (g : Context R) : Forbidden R 2207 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨96,rfl⟩
private theorem ban2213 {R : Finset ℕ} (g : Context R) : Forbidden R 2213 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨82,rfl⟩
private theorem ban2281 {R : Finset ℕ} (g : Context R) : Forbidden R 2281 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨326,rfl⟩
private theorem ban2287 {R : Finset ℕ} (g : Context R) : Forbidden R 2287 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨208,rfl⟩
private theorem ban2377 {R : Finset ℕ} (g : Context R) : Forbidden R 2377 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨82,rfl⟩
private theorem ban2447 {R : Finset ℕ} (g : Context R) : Forbidden R 2447 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨144,rfl⟩
private theorem ban2459 {R : Finset ℕ} (g : Context R) : Forbidden R 2459 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨492,rfl⟩
private theorem ban2521 {R : Finset ℕ} (g : Context R) : Forbidden R 2521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨194,rfl⟩
private theorem ban2539 {R : Finset ℕ} (g : Context R) : Forbidden R 2539 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨508,rfl⟩
private theorem ban2551 {R : Finset ℕ} (g : Context R) : Forbidden R 2551 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨232,rfl⟩
private theorem ban2557 {R : Finset ℕ} (g : Context R) : Forbidden R 2557 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1279 g) ⟨2,rfl⟩
private theorem ban2591 {R : Finset ℕ} (g : Context R) : Forbidden R 2591 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨96,rfl⟩
private theorem ban2683 {R : Finset ℕ} (g : Context R) : Forbidden R 2683 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨244,rfl⟩
private theorem ban2711 {R : Finset ℕ} (g : Context R) : Forbidden R 2711 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban113 g) ⟨24,rfl⟩
private theorem ban2719 {R : Finset ℕ} (g : Context R) : Forbidden R 2719 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨544,rfl⟩
private theorem ban2729 {R : Finset ℕ} (g : Context R) : Forbidden R 2729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨546,rfl⟩
private theorem ban2749 {R : Finset ℕ} (g : Context R) : Forbidden R 2749 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨110,rfl⟩
private theorem ban2767 {R : Finset ℕ} (g : Context R) : Forbidden R 2767 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban173 g) ⟨16,rfl⟩
private theorem ban2879 {R : Finset ℕ} (g : Context R) : Forbidden R 2879 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨576,rfl⟩
private theorem ban2897 {R : Finset ℕ} (g : Context R) : Forbidden R 2897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨414,rfl⟩
private theorem ban2999 {R : Finset ℕ} (g : Context R) : Forbidden R 2999 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨120,rfl⟩
private theorem ban3019 {R : Finset ℕ} (g : Context R) : Forbidden R 3019 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨604,rfl⟩
private theorem ban3037 {R : Finset ℕ} (g : Context R) : Forbidden R 3037 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨62,rfl⟩
private theorem ban3109 {R : Finset ℕ} (g : Context R) : Forbidden R 3109 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨622,rfl⟩
private theorem ban3221 {R : Finset ℕ} (g : Context R) : Forbidden R 3221 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban179 g) ⟨18,rfl⟩
private theorem ban3319 {R : Finset ℕ} (g : Context R) : Forbidden R 3319 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨664,rfl⟩
private theorem ban3331 {R : Finset ℕ} (g : Context R) : Forbidden R 3331 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨68,rfl⟩
private theorem ban3359 {R : Finset ℕ} (g : Context R) : Forbidden R 3359 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨672,rfl⟩
private theorem ban3529 {R : Finset ℕ} (g : Context R) : Forbidden R 3529 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨706,rfl⟩
private theorem ban3617 {R : Finset ℕ} (g : Context R) : Forbidden R 3617 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨134,rfl⟩
private theorem ban3719 {R : Finset ℕ} (g : Context R) : Forbidden R 3719 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨744,rfl⟩
private theorem ban3739 {R : Finset ℕ} (g : Context R) : Forbidden R 3739 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨748,rfl⟩
private theorem ban3877 {R : Finset ℕ} (g : Context R) : Forbidden R 3877 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨554,rfl⟩
private theorem ban4057 {R : Finset ℕ} (g : Context R) : Forbidden R 4057 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2029 g) ⟨2,rfl⟩
private theorem ban4079 {R : Finset ℕ} (g : Context R) : Forbidden R 4079 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨816,rfl⟩
private theorem ban4159 {R : Finset ℕ} (g : Context R) : Forbidden R 4159 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨832,rfl⟩
private theorem ban4231 {R : Finset ℕ} (g : Context R) : Forbidden R 4231 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 23 (by norm_num1) (by decide) (by decide) ⟨8,rfl⟩
private theorem ban4339 {R : Finset ℕ} (g : Context R) : Forbidden R 4339 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨868,rfl⟩
private theorem ban4357 {R : Finset ℕ} (g : Context R) : Forbidden R 4357 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2179 g) ⟨2,rfl⟩
private theorem ban4363 {R : Finset ℕ} (g : Context R) : Forbidden R 4363 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1091 g) ⟨4,rfl⟩
private theorem ban4649 {R : Finset ℕ} (g : Context R) : Forbidden R 4649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨186,rfl⟩
private theorem ban4789 {R : Finset ℕ} (g : Context R) : Forbidden R 4789 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨958,rfl⟩
private theorem ban4861 {R : Finset ℕ} (g : Context R) : Forbidden R 4861 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨442,rfl⟩
private theorem ban4937 {R : Finset ℕ} (g : Context R) : Forbidden R 4937 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban823 g) ⟨6,rfl⟩
private theorem ban5077 {R : Finset ℕ} (g : Context R) : Forbidden R 5077 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2539 g) ⟨2,rfl⟩
private theorem ban5081 {R : Finset ℕ} (g : Context R) : Forbidden R 5081 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨42,rfl⟩
private theorem ban5113 {R : Finset ℕ} (g : Context R) : Forbidden R 5113 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2557 g) ⟨2,rfl⟩
private theorem ban5119 {R : Finset ℕ} (g : Context R) : Forbidden R 5119 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1024,rfl⟩
private theorem ban5197 {R : Finset ℕ} (g : Context R) : Forbidden R 5197 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨226,rfl⟩
private theorem ban5209 {R : Finset ℕ} (g : Context R) : Forbidden R 5209 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1042,rfl⟩
private theorem ban5407 {R : Finset ℕ} (g : Context R) : Forbidden R 5407 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨32,rfl⟩
private theorem ban5419 {R : Finset ℕ} (g : Context R) : Forbidden R 5419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1084,rfl⟩
private theorem ban5449 {R : Finset ℕ} (g : Context R) : Forbidden R 5449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨218,rfl⟩
private theorem ban5737 {R : Finset ℕ} (g : Context R) : Forbidden R 5737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨302,rfl⟩
private theorem ban5749 {R : Finset ℕ} (g : Context R) : Forbidden R 5749 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨230,rfl⟩
private theorem ban5801 {R : Finset ℕ} (g : Context R) : Forbidden R 5801 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban967 g) ⟨6,rfl⟩
private theorem ban5821 {R : Finset ℕ} (g : Context R) : Forbidden R 5821 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨142,rfl⟩
private theorem ban6037 {R : Finset ℕ} (g : Context R) : Forbidden R 6037 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3019 g) ⟨2,rfl⟩
private theorem ban6079 {R : Finset ℕ} (g : Context R) : Forbidden R 6079 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1216,rfl⟩
private theorem ban6203 {R : Finset ℕ} (g : Context R) : Forbidden R 6203 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨564,rfl⟩
private theorem ban6277 {R : Finset ℕ} (g : Context R) : Forbidden R 6277 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨146,rfl⟩
private theorem ban6301 {R : Finset ℕ} (g : Context R) : Forbidden R 6301 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨274,rfl⟩
private theorem ban6359 {R : Finset ℕ} (g : Context R) : Forbidden R 6359 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1272,rfl⟩
private theorem ban6397 {R : Finset ℕ} (g : Context R) : Forbidden R 6397 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨914,rfl⟩
private theorem ban6427 {R : Finset ℕ} (g : Context R) : Forbidden R 6427 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1607 g) ⟨4,rfl⟩
private theorem ban6637 {R : Finset ℕ} (g : Context R) : Forbidden R 6637 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3319 g) ⟨2,rfl⟩
private theorem ban6661 {R : Finset ℕ} (g : Context R) : Forbidden R 6661 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3331 g) ⟨2,rfl⟩
private theorem ban6761 {R : Finset ℕ} (g : Context R) : Forbidden R 6761 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨138,rfl⟩
private theorem ban6763 {R : Finset ℕ} (g : Context R) : Forbidden R 6763 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨356,rfl⟩
private theorem ban6793 {R : Finset ℕ} (g : Context R) : Forbidden R 6793 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨158,rfl⟩
private theorem ban7039 {R : Finset ℕ} (g : Context R) : Forbidden R 7039 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1408,rfl⟩
private theorem ban7069 {R : Finset ℕ} (g : Context R) : Forbidden R 7069 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1414,rfl⟩
private theorem ban7129 {R : Finset ℕ} (g : Context R) : Forbidden R 7129 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1426,rfl⟩
private theorem ban7151 {R : Finset ℕ} (g : Context R) : Forbidden R 7151 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban149 g) ⟨48,rfl⟩
private theorem ban7159 {R : Finset ℕ} (g : Context R) : Forbidden R 7159 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1432,rfl⟩
private theorem ban7237 {R : Finset ℕ} (g : Context R) : Forbidden R 7237 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨1034,rfl⟩
private theorem ban7369 {R : Finset ℕ} (g : Context R) : Forbidden R 7369 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1474,rfl⟩
private theorem ban7477 {R : Finset ℕ} (g : Context R) : Forbidden R 7477 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3739 g) ⟨2,rfl⟩
private theorem ban7517 {R : Finset ℕ} (g : Context R) : Forbidden R 7517 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨1074,rfl⟩
private theorem ban7547 {R : Finset ℕ} (g : Context R) : Forbidden R 7547 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨444,rfl⟩
private theorem ban7757 {R : Finset ℕ} (g : Context R) : Forbidden R 7757 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban431 g) ⟨18,rfl⟩
private theorem ban7883 {R : Finset ℕ} (g : Context R) : Forbidden R 7883 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨292,rfl⟩
private theorem ban7963 {R : Finset ℕ} (g : Context R) : Forbidden R 7963 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨724,rfl⟩
private theorem ban7993 {R : Finset ℕ} (g : Context R) : Forbidden R 7993 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨1142,rfl⟩
private theorem ban8059 {R : Finset ℕ} (g : Context R) : Forbidden R 8059 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1612,rfl⟩
private theorem ban8233 {R : Finset ℕ} (g : Context R) : Forbidden R 8233 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨358,rfl⟩
private theorem ban8317 {R : Finset ℕ} (g : Context R) : Forbidden R 8317 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4159 g) ⟨2,rfl⟩
private theorem ban8329 {R : Finset ℕ} (g : Context R) : Forbidden R 8329 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨170,rfl⟩
private theorem ban8461 {R : Finset ℕ} (g : Context R) : Forbidden R 8461 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4231 g) ⟨2,rfl⟩
private theorem ban8527 {R : Finset ℕ} (g : Context R) : Forbidden R 8527 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨656,rfl⟩
private theorem ban8677 {R : Finset ℕ} (g : Context R) : Forbidden R 8677 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4339 g) ⟨2,rfl⟩
private theorem ban8681 {R : Finset ℕ} (g : Context R) : Forbidden R 8681 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1447 g) ⟨6,rfl⟩
private theorem ban8719 {R : Finset ℕ} (g : Context R) : Forbidden R 8719 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1744,rfl⟩
private theorem ban8779 {R : Finset ℕ} (g : Context R) : Forbidden R 8779 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨1756,rfl⟩
private theorem ban9049 {R : Finset ℕ} (g : Context R) : Forbidden R 9049 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨362,rfl⟩
private theorem ban9311 {R : Finset ℕ} (g : Context R) : Forbidden R 9311 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban97 g) ⟨96,rfl⟩
private theorem ban9371 {R : Finset ℕ} (g : Context R) : Forbidden R 9371 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨852,rfl⟩
private theorem ban9497 {R : Finset ℕ} (g : Context R) : Forbidden R 9497 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1583 g) ⟨6,rfl⟩
private theorem ban9791 {R : Finset ℕ} (g : Context R) : Forbidden R 9791 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨576,rfl⟩
private theorem ban10009 {R : Finset ℕ} (g : Context R) : Forbidden R 10009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2002,rfl⟩
private theorem ban10369 {R : Finset ℕ} (g : Context R) : Forbidden R 10369 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2074,rfl⟩
private theorem ban10607 {R : Finset ℕ} (g : Context R) : Forbidden R 10607 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨816,rfl⟩
private theorem ban10837 {R : Finset ℕ} (g : Context R) : Forbidden R 10837 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5419 g) ⟨2,rfl⟩
private theorem ban10939 {R : Finset ℕ} (g : Context R) : Forbidden R 10939 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2188,rfl⟩
private theorem ban11117 {R : Finset ℕ} (g : Context R) : Forbidden R 11117 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨654,rfl⟩
private theorem ban11351 {R : Finset ℕ} (g : Context R) : Forbidden R 11351 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1032,rfl⟩
private theorem ban11369 {R : Finset ℕ} (g : Context R) : Forbidden R 11369 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2274,rfl⟩
private theorem ban11483 {R : Finset ℕ} (g : Context R) : Forbidden R 11483 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1044,rfl⟩
private theorem ban11551 {R : Finset ℕ} (g : Context R) : Forbidden R 11551 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 19 (by norm_num1) (by decide) (by decide) ⟨32,rfl⟩
private theorem ban11593 {R : Finset ℕ} (g : Context R) : Forbidden R 11593 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1054,rfl⟩
private theorem ban11689 {R : Finset ℕ} (g : Context R) : Forbidden R 11689 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2338,rfl⟩
private theorem ban11839 {R : Finset ℕ} (g : Context R) : Forbidden R 11839 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2368,rfl⟩
private theorem ban12049 {R : Finset ℕ} (g : Context R) : Forbidden R 12049 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨482,rfl⟩
private theorem ban12073 {R : Finset ℕ} (g : Context R) : Forbidden R 12073 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6037 g) ⟨2,rfl⟩
private theorem ban12157 {R : Finset ℕ} (g : Context R) : Forbidden R 12157 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6079 g) ⟨2,rfl⟩
private theorem ban12409 {R : Finset ℕ} (g : Context R) : Forbidden R 12409 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2482,rfl⟩
private theorem ban12473 {R : Finset ℕ} (g : Context R) : Forbidden R 12473 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨462,rfl⟩
private theorem ban12601 {R : Finset ℕ} (g : Context R) : Forbidden R 12601 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6301 g) ⟨2,rfl⟩
private theorem ban12799 {R : Finset ℕ} (g : Context R) : Forbidden R 12799 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨512,rfl⟩
private theorem ban13007 {R : Finset ℕ} (g : Context R) : Forbidden R 13007 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban271 g) ⟨48,rfl⟩
private theorem ban13009 {R : Finset ℕ} (g : Context R) : Forbidden R 13009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2602,rfl⟩
private theorem ban13099 {R : Finset ℕ} (g : Context R) : Forbidden R 13099 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨524,rfl⟩
private theorem ban13109 {R : Finset ℕ} (g : Context R) : Forbidden R 13109 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2622,rfl⟩
private theorem ban13229 {R : Finset ℕ} (g : Context R) : Forbidden R 13229 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨490,rfl⟩
private theorem ban13331 {R : Finset ℕ} (g : Context R) : Forbidden R 13331 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1212,rfl⟩
private theorem ban13513 {R : Finset ℕ} (g : Context R) : Forbidden R 13513 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨466,rfl⟩
private theorem ban13759 {R : Finset ℕ} (g : Context R) : Forbidden R 13759 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2752,rfl⟩
private theorem ban14153 {R : Finset ℕ} (g : Context R) : Forbidden R 14153 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨2022,rfl⟩
private theorem ban14737 {R : Finset ℕ} (g : Context R) : Forbidden R 14737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7369 g) ⟨2,rfl⟩
private theorem ban14939 {R : Finset ℕ} (g : Context R) : Forbidden R 14939 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2988,rfl⟩
private theorem ban14969 {R : Finset ℕ} (g : Context R) : Forbidden R 14969 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨2994,rfl⟩
private theorem ban15193 {R : Finset ℕ} (g : Context R) : Forbidden R 15193 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban107 g) ⟨142,rfl⟩
private theorem ban15401 {R : Finset ℕ} (g : Context R) : Forbidden R 15401 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨906,rfl⟩
private theorem ban15661 {R : Finset ℕ} (g : Context R) : Forbidden R 15661 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨382,rfl⟩
private theorem ban16187 {R : Finset ℕ} (g : Context R) : Forbidden R 16187 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨852,rfl⟩
private theorem ban16553 {R : Finset ℕ} (g : Context R) : Forbidden R 16553 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨186,rfl⟩
private theorem ban16631 {R : Finset ℕ} (g : Context R) : Forbidden R 16631 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨616,rfl⟩
private theorem ban16633 {R : Finset ℕ} (g : Context R) : Forbidden R 16633 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban8317 g) ⟨2,rfl⟩
private theorem ban16649 {R : Finset ℕ} (g : Context R) : Forbidden R 16649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨666,rfl⟩
private theorem ban16981 {R : Finset ℕ} (g : Context R) : Forbidden R 16981 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨2426,rfl⟩
private theorem ban17291 {R : Finset ℕ} (g : Context R) : Forbidden R 17291 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1572,rfl⟩
private theorem ban17609 {R : Finset ℕ} (g : Context R) : Forbidden R 17609 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨3522,rfl⟩
private theorem ban17627 {R : Finset ℕ} (g : Context R) : Forbidden R 17627 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨1356,rfl⟩
private theorem ban18379 {R : Finset ℕ} (g : Context R) : Forbidden R 18379 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨3676,rfl⟩
private theorem ban18661 {R : Finset ℕ} (g : Context R) : Forbidden R 18661 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨2666,rfl⟩
private theorem ban19031 {R : Finset ℕ} (g : Context R) : Forbidden R 19031 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨1464,rfl⟩
private theorem ban19433 {R : Finset ℕ} (g : Context R) : Forbidden R 19433 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨474,rfl⟩
private theorem ban19819 {R : Finset ℕ} (g : Context R) : Forbidden R 19819 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨3964,rfl⟩
private theorem ban19961 {R : Finset ℕ} (g : Context R) : Forbidden R 19961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1109 g) ⟨18,rfl⟩
private theorem ban20233 {R : Finset ℕ} (g : Context R) : Forbidden R 20233 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨302,rfl⟩
private theorem ban20807 {R : Finset ℕ} (g : Context R) : Forbidden R 20807 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 17 (by norm_num1) (by decide) (by decide) ⟨72,rfl⟩
private theorem ban20921 {R : Finset ℕ} (g : Context R) : Forbidden R 20921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨1902,rfl⟩
private theorem ban21929 {R : Finset ℕ} (g : Context R) : Forbidden R 21929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4386,rfl⟩
private theorem ban22129 {R : Finset ℕ} (g : Context R) : Forbidden R 22129 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4426,rfl⟩
private theorem ban22283 {R : Finset ℕ} (g : Context R) : Forbidden R 22283 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban619 g) ⟨36,rfl⟩
private theorem ban22717 {R : Finset ℕ} (g : Context R) : Forbidden R 22717 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban307 g) ⟨74,rfl⟩
private theorem ban22859 {R : Finset ℕ} (g : Context R) : Forbidden R 22859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4572,rfl⟩
private theorem ban23321 {R : Finset ℕ} (g : Context R) : Forbidden R 23321 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨138,rfl⟩
private theorem ban23327 {R : Finset ℕ} (g : Context R) : Forbidden R 23327 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨864,rfl⟩
private theorem ban23447 {R : Finset ℕ} (g : Context R) : Forbidden R 23447 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban977 g) ⟨24,rfl⟩
private theorem ban23627 {R : Finset ℕ} (g : Context R) : Forbidden R 23627 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨2148,rfl⟩
private theorem ban23929 {R : Finset ℕ} (g : Context R) : Forbidden R 23929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4786,rfl⟩
private theorem ban24097 {R : Finset ℕ} (g : Context R) : Forbidden R 24097 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban12049 g) ⟨2,rfl⟩
private theorem ban24169 {R : Finset ℕ} (g : Context R) : Forbidden R 24169 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4834,rfl⟩
private theorem ban24251 {R : Finset ℕ} (g : Context R) : Forbidden R 24251 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨564,rfl⟩
private theorem ban24379 {R : Finset ℕ} (g : Context R) : Forbidden R 24379 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4876,rfl⟩
private theorem ban24517 {R : Finset ℕ} (g : Context R) : Forbidden R 24517 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨1886,rfl⟩
private theorem ban24611 {R : Finset ℕ} (g : Context R) : Forbidden R 24611 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨3516,rfl⟩
private theorem ban24793 {R : Finset ℕ} (g : Context R) : Forbidden R 24793 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨506,rfl⟩
private theorem ban24809 {R : Finset ℕ} (g : Context R) : Forbidden R 24809 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨4962,rfl⟩
private theorem ban24907 {R : Finset ℕ} (g : Context R) : Forbidden R 24907 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨1916,rfl⟩
private theorem ban25247 {R : Finset ℕ} (g : Context R) : Forbidden R 25247 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban263 g) ⟨96,rfl⟩
private theorem ban25673 {R : Finset ℕ} (g : Context R) : Forbidden R 25673 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨2334,rfl⟩
private theorem ban25741 {R : Finset ℕ} (g : Context R) : Forbidden R 25741 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban211 g) ⟨122,rfl⟩
private theorem ban25849 {R : Finset ℕ} (g : Context R) : Forbidden R 25849 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1034,rfl⟩
private theorem ban26041 {R : Finset ℕ} (g : Context R) : Forbidden R 26041 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨898,rfl⟩
private theorem ban26171 {R : Finset ℕ} (g : Context R) : Forbidden R 26171 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban727 g) ⟨36,rfl⟩
private theorem ban26393 {R : Finset ℕ} (g : Context R) : Forbidden R 26393 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨498,rfl⟩
private theorem ban26539 {R : Finset ℕ} (g : Context R) : Forbidden R 26539 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨5308,rfl⟩
private theorem ban26921 {R : Finset ℕ} (g : Context R) : Forbidden R 26921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨3846,rfl⟩
private theorem ban27061 {R : Finset ℕ} (g : Context R) : Forbidden R 27061 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨3866,rfl⟩
private theorem ban27961 {R : Finset ℕ} (g : Context R) : Forbidden R 27961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨2542,rfl⟩
private theorem ban28123 {R : Finset ℕ} (g : Context R) : Forbidden R 28123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban79 g) ⟨356,rfl⟩
private theorem ban28151 {R : Finset ℕ} (g : Context R) : Forbidden R 28151 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨1656,rfl⟩
private theorem ban28619 {R : Finset ℕ} (g : Context R) : Forbidden R 28619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨1060,rfl⟩
private theorem ban28649 {R : Finset ℕ} (g : Context R) : Forbidden R 28649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1146,rfl⟩
private theorem ban29209 {R : Finset ℕ} (g : Context R) : Forbidden R 29209 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨5842,rfl⟩
private theorem ban30071 {R : Finset ℕ} (g : Context R) : Forbidden R 30071 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨4296,rfl⟩
private theorem ban30467 {R : Finset ℕ} (g : Context R) : Forbidden R 30467 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2539 g) ⟨12,rfl⟩
private theorem ban30713 {R : Finset ℕ} (g : Context R) : Forbidden R 30713 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5119 g) ⟨6,rfl⟩
private theorem ban30859 {R : Finset ℕ} (g : Context R) : Forbidden R 30859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨6172,rfl⟩
private theorem ban31019 {R : Finset ℕ} (g : Context R) : Forbidden R 31019 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨6204,rfl⟩
private theorem ban31321 {R : Finset ℕ} (g : Context R) : Forbidden R 31321 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban15661 g) ⟨2,rfl⟩
private theorem ban31769 {R : Finset ℕ} (g : Context R) : Forbidden R 31769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨6354,rfl⟩
private theorem ban32009 {R : Finset ℕ} (g : Context R) : Forbidden R 32009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨6402,rfl⟩
private theorem ban32027 {R : Finset ℕ} (g : Context R) : Forbidden R 32027 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨1884,rfl⟩
private theorem ban32299 {R : Finset ℕ} (g : Context R) : Forbidden R 32299 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1292,rfl⟩
private theorem ban32441 {R : Finset ℕ} (g : Context R) : Forbidden R 32441 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5407 g) ⟨6,rfl⟩
private theorem ban32987 {R : Finset ℕ} (g : Context R) : Forbidden R 32987 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2749 g) ⟨12,rfl⟩
private theorem ban33889 {R : Finset ℕ} (g : Context R) : Forbidden R 33889 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨6778,rfl⟩
private theorem ban33961 {R : Finset ℕ} (g : Context R) : Forbidden R 33961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban16981 g) ⟨2,rfl⟩
private theorem ban34487 {R : Finset ℕ} (g : Context R) : Forbidden R 34487 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban479 g) ⟨72,rfl⟩
private theorem ban34649 {R : Finset ℕ} (g : Context R) : Forbidden R 34649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1386,rfl⟩
private theorem ban34763 {R : Finset ℕ} (g : Context R) : Forbidden R 34763 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2897 g) ⟨12,rfl⟩
private theorem ban35081 {R : Finset ℕ} (g : Context R) : Forbidden R 35081 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1949 g) ⟨18,rfl⟩
private theorem ban35111 {R : Finset ℕ} (g : Context R) : Forbidden R 35111 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨5016,rfl⟩
private theorem ban35449 {R : Finset ℕ} (g : Context R) : Forbidden R 35449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1418,rfl⟩
private theorem ban36107 {R : Finset ℕ} (g : Context R) : Forbidden R 36107 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨2124,rfl⟩
private theorem ban36191 {R : Finset ℕ} (g : Context R) : Forbidden R 36191 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨2784,rfl⟩
private theorem ban36779 {R : Finset ℕ} (g : Context R) : Forbidden R 36779 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7356,rfl⟩
private theorem ban37019 {R : Finset ℕ} (g : Context R) : Forbidden R 37019 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7404,rfl⟩
private theorem ban37307 {R : Finset ℕ} (g : Context R) : Forbidden R 37307 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3109 g) ⟨12,rfl⟩
private theorem ban37321 {R : Finset ℕ} (g : Context R) : Forbidden R 37321 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban18661 g) ⟨2,rfl⟩
private theorem ban37339 {R : Finset ℕ} (g : Context R) : Forbidden R 37339 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7468,rfl⟩
private theorem ban37369 {R : Finset ℕ} (g : Context R) : Forbidden R 37369 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7474,rfl⟩
private theorem ban37483 {R : Finset ℕ} (g : Context R) : Forbidden R 37483 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban9371 g) ⟨4,rfl⟩
private theorem ban37811 {R : Finset ℕ} (g : Context R) : Forbidden R 37811 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨1644,rfl⟩
private theorem ban38713 {R : Finset ℕ} (g : Context R) : Forbidden R 38713 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨2978,rfl⟩
private theorem ban38729 {R : Finset ℕ} (g : Context R) : Forbidden R 38729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7746,rfl⟩
private theorem ban38921 {R : Finset ℕ} (g : Context R) : Forbidden R 38921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨2994,rfl⟩
private theorem ban39161 {R : Finset ℕ} (g : Context R) : Forbidden R 39161 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban107 g) ⟨366,rfl⟩
private theorem ban39163 {R : Finset ℕ} (g : Context R) : Forbidden R 39163 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban9791 g) ⟨4,rfl⟩
private theorem ban39241 {R : Finset ℕ} (g : Context R) : Forbidden R 39241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨5606,rfl⟩
private theorem ban39371 {R : Finset ℕ} (g : Context R) : Forbidden R 39371 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨2316,rfl⟩
private theorem ban39769 {R : Finset ℕ} (g : Context R) : Forbidden R 39769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7954,rfl⟩
private theorem ban39883 {R : Finset ℕ} (g : Context R) : Forbidden R 39883 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨236,rfl⟩
private theorem ban39979 {R : Finset ℕ} (g : Context R) : Forbidden R 39979 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨7996,rfl⟩
private theorem ban40361 {R : Finset ℕ} (g : Context R) : Forbidden R 40361 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 31 (by norm_num1) (by decide) (by decide) ⟨42,rfl⟩
private theorem ban41179 {R : Finset ℕ} (g : Context R) : Forbidden R 41179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨8236,rfl⟩
private theorem ban41507 {R : Finset ℕ} (g : Context R) : Forbidden R 41507 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1153 g) ⟨36,rfl⟩
private theorem ban42649 {R : Finset ℕ} (g : Context R) : Forbidden R 42649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1706,rfl⟩
private theorem ban42953 {R : Finset ℕ} (g : Context R) : Forbidden R 42953 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7159 g) ⟨6,rfl⟩
private theorem ban43403 {R : Finset ℕ} (g : Context R) : Forbidden R 43403 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3617 g) ⟨12,rfl⟩
private theorem ban43627 {R : Finset ℕ} (g : Context R) : Forbidden R 43627 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨3356,rfl⟩
private theorem ban44059 {R : Finset ℕ} (g : Context R) : Forbidden R 44059 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨8812,rfl⟩
private theorem ban44257 {R : Finset ℕ} (g : Context R) : Forbidden R 44257 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban22129 g) ⟨2,rfl⟩
private theorem ban44281 {R : Finset ℕ} (g : Context R) : Forbidden R 44281 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨6326,rfl⟩
private theorem ban44449 {R : Finset ℕ} (g : Context R) : Forbidden R 44449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1778,rfl⟩
private theorem ban44633 {R : Finset ℕ} (g : Context R) : Forbidden R 44633 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨1038,rfl⟩
private theorem ban44843 {R : Finset ℕ} (g : Context R) : Forbidden R 44843 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban101 g) ⟨444,rfl⟩
private theorem ban45259 {R : Finset ℕ} (g : Context R) : Forbidden R 45259 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨9052,rfl⟩
private theorem ban45307 {R : Finset ℕ} (g : Context R) : Forbidden R 45307 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban241 g) ⟨188,rfl⟩
private theorem ban45403 {R : Finset ℕ} (g : Context R) : Forbidden R 45403 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11351 g) ⟨4,rfl⟩
private theorem ban45433 {R : Finset ℕ} (g : Context R) : Forbidden R 45433 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban22717 g) ⟨2,rfl⟩
private theorem ban45673 {R : Finset ℕ} (g : Context R) : Forbidden R 45673 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨1114,rfl⟩
private theorem ban47129 {R : Finset ℕ} (g : Context R) : Forbidden R 47129 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨9426,rfl⟩
private theorem ban47137 {R : Finset ℕ} (g : Context R) : Forbidden R 47137 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨962,rfl⟩
private theorem ban47659 {R : Finset ℕ} (g : Context R) : Forbidden R 47659 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨9532,rfl⟩
private theorem ban47857 {R : Finset ℕ} (g : Context R) : Forbidden R 47857 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23929 g) ⟨2,rfl⟩
private theorem ban47881 {R : Finset ℕ} (g : Context R) : Forbidden R 47881 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨538,rfl⟩
private theorem ban48073 {R : Finset ℕ} (g : Context R) : Forbidden R 48073 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 43 (by norm_num1) (by decide) (by decide) ⟨26,rfl⟩
private theorem ban48649 {R : Finset ℕ} (g : Context R) : Forbidden R 48649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨1946,rfl⟩
private theorem ban48779 {R : Finset ℕ} (g : Context R) : Forbidden R 48779 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨9756,rfl⟩
private theorem ban49009 {R : Finset ℕ} (g : Context R) : Forbidden R 49009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨290,rfl⟩
private theorem ban49033 {R : Finset ℕ} (g : Context R) : Forbidden R 49033 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban24517 g) ⟨2,rfl⟩
private theorem ban49481 {R : Finset ℕ} (g : Context R) : Forbidden R 49481 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2749 g) ⟨18,rfl⟩
private theorem ban49801 {R : Finset ℕ} (g : Context R) : Forbidden R 49801 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban673 g) ⟨74,rfl⟩
private theorem ban50153 {R : Finset ℕ} (g : Context R) : Forbidden R 50153 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨3858,rfl⟩
private theorem ban51481 {R : Finset ℕ} (g : Context R) : Forbidden R 51481 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban25741 g) ⟨2,rfl⟩
private theorem ban51673 {R : Finset ℕ} (g : Context R) : Forbidden R 51673 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨7382,rfl⟩
private theorem ban51721 {R : Finset ℕ} (g : Context R) : Forbidden R 51721 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨4702,rfl⟩
private theorem ban51787 {R : Finset ℕ} (g : Context R) : Forbidden R 51787 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨428,rfl⟩
private theorem ban51899 {R : Finset ℕ} (g : Context R) : Forbidden R 51899 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨2076,rfl⟩
private theorem ban52009 {R : Finset ℕ} (g : Context R) : Forbidden R 52009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨10402,rfl⟩
private theorem ban52027 {R : Finset ℕ} (g : Context R) : Forbidden R 52027 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13007 g) ⟨4,rfl⟩
private theorem ban53147 {R : Finset ℕ} (g : Context R) : Forbidden R 53147 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨1236,rfl⟩
private theorem ban53323 {R : Finset ℕ} (g : Context R) : Forbidden R 53323 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13331 g) ⟨4,rfl⟩
private theorem ban53353 {R : Finset ℕ} (g : Context R) : Forbidden R 53353 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨7622,rfl⟩
private theorem ban53419 {R : Finset ℕ} (g : Context R) : Forbidden R 53419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨10684,rfl⟩
private theorem ban53881 {R : Finset ℕ} (g : Context R) : Forbidden R 53881 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨1858,rfl⟩
private theorem ban54121 {R : Finset ℕ} (g : Context R) : Forbidden R 54121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban27061 g) ⟨2,rfl⟩
private theorem ban54409 {R : Finset ℕ} (g : Context R) : Forbidden R 54409 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨10882,rfl⟩
private theorem ban55049 {R : Finset ℕ} (g : Context R) : Forbidden R 55049 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨2202,rfl⟩
private theorem ban55259 {R : Finset ℕ} (g : Context R) : Forbidden R 55259 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨11052,rfl⟩
private theorem ban55529 {R : Finset ℕ} (g : Context R) : Forbidden R 55529 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨11106,rfl⟩
private theorem ban55787 {R : Finset ℕ} (g : Context R) : Forbidden R 55787 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4649 g) ⟨12,rfl⟩
private theorem ban57467 {R : Finset ℕ} (g : Context R) : Forbidden R 57467 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4789 g) ⟨12,rfl⟩
private theorem ban57991 {R : Finset ℕ} (g : Context R) : Forbidden R 57991 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨5272,rfl⟩
private theorem ban58417 {R : Finset ℕ} (g : Context R) : Forbidden R 58417 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29209 g) ⟨2,rfl⟩
private theorem ban58427 {R : Finset ℕ} (g : Context R) : Forbidden R 58427 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨2164,rfl⟩
private theorem ban58699 {R : Finset ℕ} (g : Context R) : Forbidden R 58699 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨2348,rfl⟩
private theorem ban59243 {R : Finset ℕ} (g : Context R) : Forbidden R 59243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4937 g) ⟨12,rfl⟩
private theorem ban60443 {R : Finset ℕ} (g : Context R) : Forbidden R 60443 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨2628,rfl⟩
private theorem ban60923 {R : Finset ℕ} (g : Context R) : Forbidden R 60923 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5077 g) ⟨12,rfl⟩
private theorem ban61729 {R : Finset ℕ} (g : Context R) : Forbidden R 61729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨12346,rfl⟩
private theorem ban61979 {R : Finset ℕ} (g : Context R) : Forbidden R 61979 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨12396,rfl⟩
private theorem ban62939 {R : Finset ℕ} (g : Context R) : Forbidden R 62939 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨12588,rfl⟩
private theorem ban63179 {R : Finset ℕ} (g : Context R) : Forbidden R 63179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨2340,rfl⟩
private theorem ban64123 {R : Finset ℕ} (g : Context R) : Forbidden R 64123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨3772,rfl⟩
private theorem ban64747 {R : Finset ℕ} (g : Context R) : Forbidden R 64747 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban16187 g) ⟨4,rfl⟩
private theorem ban64921 {R : Finset ℕ} (g : Context R) : Forbidden R 64921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨5902,rfl⟩
private theorem ban65809 {R : Finset ℕ} (g : Context R) : Forbidden R 65809 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨13162,rfl⟩
private theorem ban66523 {R : Finset ℕ} (g : Context R) : Forbidden R 66523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban16631 g) ⟨4,rfl⟩
private theorem ban66923 {R : Finset ℕ} (g : Context R) : Forbidden R 66923 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨396,rfl⟩
private theorem ban67579 {R : Finset ℕ} (g : Context R) : Forbidden R 67579 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨13516,rfl⟩
private theorem ban68507 {R : Finset ℕ} (g : Context R) : Forbidden R 68507 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨6228,rfl⟩
private theorem ban68699 {R : Finset ℕ} (g : Context R) : Forbidden R 68699 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨2748,rfl⟩
private theorem ban69163 {R : Finset ℕ} (g : Context R) : Forbidden R 69163 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17291 g) ⟨4,rfl⟩
private theorem ban70459 {R : Finset ℕ} (g : Context R) : Forbidden R 70459 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14092,rfl⟩
private theorem ban70619 {R : Finset ℕ} (g : Context R) : Forbidden R 70619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14124,rfl⟩
private theorem ban70843 {R : Finset ℕ} (g : Context R) : Forbidden R 70843 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨796,rfl⟩
private theorem ban70969 {R : Finset ℕ} (g : Context R) : Forbidden R 70969 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14194,rfl⟩
private theorem ban71329 {R : Finset ℕ} (g : Context R) : Forbidden R 71329 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14266,rfl⟩
private theorem ban72139 {R : Finset ℕ} (g : Context R) : Forbidden R 72139 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14428,rfl⟩
private theorem ban72859 {R : Finset ℕ} (g : Context R) : Forbidden R 72859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨14572,rfl⟩
private theorem ban74587 {R : Finset ℕ} (g : Context R) : Forbidden R 74587 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨2572,rfl⟩
private theorem ban75323 {R : Finset ℕ} (g : Context R) : Forbidden R 75323 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6277 g) ⟨12,rfl⟩
private theorem ban76123 {R : Finset ℕ} (g : Context R) : Forbidden R 76123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19031 g) ⟨4,rfl⟩
private theorem ban76283 {R : Finset ℕ} (g : Context R) : Forbidden R 76283 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨5868,rfl⟩
private theorem ban77243 {R : Finset ℕ} (g : Context R) : Forbidden R 77243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨1884,rfl⟩
private theorem ban77339 {R : Finset ℕ} (g : Context R) : Forbidden R 77339 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨15468,rfl⟩
private theorem ban78059 {R : Finset ℕ} (g : Context R) : Forbidden R 78059 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨15612,rfl⟩
private theorem ban79537 {R : Finset ℕ} (g : Context R) : Forbidden R 79537 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban39769 g) ⟨2,rfl⟩
private theorem ban79777 {R : Finset ℕ} (g : Context R) : Forbidden R 79777 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban113 g) ⟨706,rfl⟩
private theorem ban79867 {R : Finset ℕ} (g : Context R) : Forbidden R 79867 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨1948,rfl⟩
private theorem ban81163 {R : Finset ℕ} (g : Context R) : Forbidden R 81163 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban103 g) ⟨788,rfl⟩
private theorem ban81707 {R : Finset ℕ} (g : Context R) : Forbidden R 81707 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨7428,rfl⟩
private theorem ban81883 {R : Finset ℕ} (g : Context R) : Forbidden R 81883 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨7444,rfl⟩
private theorem ban82619 {R : Finset ℕ} (g : Context R) : Forbidden R 82619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨3060,rfl⟩
private theorem ban82699 {R : Finset ℕ} (g : Context R) : Forbidden R 82699 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨3308,rfl⟩
private theorem ban82939 {R : Finset ℕ} (g : Context R) : Forbidden R 82939 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨16588,rfl⟩
private theorem ban83137 {R : Finset ℕ} (g : Context R) : Forbidden R 83137 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨7558,rfl⟩
private theorem ban83227 {R : Finset ℕ} (g : Context R) : Forbidden R 83227 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban20807 g) ⟨4,rfl⟩
private theorem ban83761 {R : Finset ℕ} (g : Context R) : Forbidden R 83761 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨11966,rfl⟩
private theorem ban84059 {R : Finset ℕ} (g : Context R) : Forbidden R 84059 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨16812,rfl⟩
private theorem ban84523 {R : Finset ℕ} (g : Context R) : Forbidden R 84523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨7684,rfl⟩
private theorem ban84827 {R : Finset ℕ} (g : Context R) : Forbidden R 84827 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7069 g) ⟨12,rfl⟩
private theorem ban85243 {R : Finset ℕ} (g : Context R) : Forbidden R 85243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban101 g) ⟨844,rfl⟩
private theorem ban85381 {R : Finset ℕ} (g : Context R) : Forbidden R 85381 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨7762,rfl⟩
private theorem ban86027 {R : Finset ℕ} (g : Context R) : Forbidden R 86027 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨1284,rfl⟩
private theorem ban86161 {R : Finset ℕ} (g : Context R) : Forbidden R 86161 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨1286,rfl⟩
private theorem ban86923 {R : Finset ℕ} (g : Context R) : Forbidden R 86923 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban701 g) ⟨124,rfl⟩
private theorem ban87323 {R : Finset ℕ} (g : Context R) : Forbidden R 87323 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨4596,rfl⟩
private theorem ban89449 {R : Finset ℕ} (g : Context R) : Forbidden R 89449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨3578,rfl⟩
private theorem ban89521 {R : Finset ℕ} (g : Context R) : Forbidden R 89521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨5266,rfl⟩
private theorem ban90203 {R : Finset ℕ} (g : Context R) : Forbidden R 90203 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7517 g) ⟨12,rfl⟩
private theorem ban90619 {R : Finset ℕ} (g : Context R) : Forbidden R 90619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨18124,rfl⟩
private theorem ban91163 {R : Finset ℕ} (g : Context R) : Forbidden R 91163 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban107 g) ⟨852,rfl⟩
private theorem ban91297 {R : Finset ℕ} (g : Context R) : Forbidden R 91297 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban239 g) ⟨382,rfl⟩
private theorem ban92507 {R : Finset ℕ} (g : Context R) : Forbidden R 92507 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨7116,rfl⟩
private theorem ban93083 {R : Finset ℕ} (g : Context R) : Forbidden R 93083 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7757 g) ⟨12,rfl⟩
private theorem ban93307 {R : Finset ℕ} (g : Context R) : Forbidden R 93307 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23327 g) ⟨4,rfl⟩
private theorem ban93563 {R : Finset ℕ} (g : Context R) : Forbidden R 93563 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨4068,rfl⟩
private theorem ban93787 {R : Finset ℕ} (g : Context R) : Forbidden R 93787 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23447 g) ⟨4,rfl⟩
private theorem ban95083 {R : Finset ℕ} (g : Context R) : Forbidden R 95083 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨8644,rfl⟩
private theorem ban95819 {R : Finset ℕ} (g : Context R) : Forbidden R 95819 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨19164,rfl⟩
private theorem ban96587 {R : Finset ℕ} (g : Context R) : Forbidden R 96587 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2683 g) ⟨36,rfl⟩
private theorem ban96763 {R : Finset ℕ} (g : Context R) : Forbidden R 96763 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨5692,rfl⟩
private theorem ban97003 {R : Finset ℕ} (g : Context R) : Forbidden R 97003 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban24251 g) ⟨4,rfl⟩
private theorem ban97729 {R : Finset ℕ} (g : Context R) : Forbidden R 97729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨19546,rfl⟩
private theorem ban97883 {R : Finset ℕ} (g : Context R) : Forbidden R 97883 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2719 g) ⟨36,rfl⟩
private theorem ban98017 {R : Finset ℕ} (g : Context R) : Forbidden R 98017 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban49009 g) ⟨2,rfl⟩
private theorem ban98123 {R : Finset ℕ} (g : Context R) : Forbidden R 98123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨7548,rfl⟩
private theorem ban98299 {R : Finset ℕ} (g : Context R) : Forbidden R 98299 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨3932,rfl⟩
private theorem ban98443 {R : Finset ℕ} (g : Context R) : Forbidden R 98443 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban24611 g) ⟨4,rfl⟩
private theorem ban98459 {R : Finset ℕ} (g : Context R) : Forbidden R 98459 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨19692,rfl⟩
private theorem ban98939 {R : Finset ℕ} (g : Context R) : Forbidden R 98939 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨19788,rfl⟩
private theorem ban99787 {R : Finset ℕ} (g : Context R) : Forbidden R 99787 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨7676,rfl⟩
private theorem ban100459 {R : Finset ℕ} (g : Context R) : Forbidden R 100459 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨20092,rfl⟩
private theorem ban100747 {R : Finset ℕ} (g : Context R) : Forbidden R 100747 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨1132,rfl⟩
private theorem ban100987 {R : Finset ℕ} (g : Context R) : Forbidden R 100987 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban25247 g) ⟨4,rfl⟩
private theorem ban102523 {R : Finset ℕ} (g : Context R) : Forbidden R 102523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 19 (by norm_num1) (by decide) (by decide) ⟨284,rfl⟩
private theorem ban102539 {R : Finset ℕ} (g : Context R) : Forbidden R 102539 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨20508,rfl⟩
private theorem ban102587 {R : Finset ℕ} (g : Context R) : Forbidden R 102587 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban83 g) ⟨1236,rfl⟩
private theorem ban102769 {R : Finset ℕ} (g : Context R) : Forbidden R 102769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨20554,rfl⟩
private theorem ban102859 {R : Finset ℕ} (g : Context R) : Forbidden R 102859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨20572,rfl⟩
private theorem ban103099 {R : Finset ℕ} (g : Context R) : Forbidden R 103099 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4124,rfl⟩
private theorem ban104123 {R : Finset ℕ} (g : Context R) : Forbidden R 104123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban8677 g) ⟨12,rfl⟩
private theorem ban104683 {R : Finset ℕ} (g : Context R) : Forbidden R 104683 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban26171 g) ⟨4,rfl⟩
private theorem ban105227 {R : Finset ℕ} (g : Context R) : Forbidden R 105227 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban79 g) ⟨1332,rfl⟩
private theorem ban105323 {R : Finset ℕ} (g : Context R) : Forbidden R 105323 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨1572,rfl⟩
private theorem ban105563 {R : Finset ℕ} (g : Context R) : Forbidden R 105563 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨5556,rfl⟩
private theorem ban106619 {R : Finset ℕ} (g : Context R) : Forbidden R 106619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨21324,rfl⟩
private theorem ban106699 {R : Finset ℕ} (g : Context R) : Forbidden R 106699 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4268,rfl⟩
private theorem ban107243 {R : Finset ℕ} (g : Context R) : Forbidden R 107243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨3972,rfl⟩
private theorem ban107761 {R : Finset ℕ} (g : Context R) : Forbidden R 107761 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53881 g) ⟨2,rfl⟩
private theorem ban107867 {R : Finset ℕ} (g : Context R) : Forbidden R 107867 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89 g) ⟨1212,rfl⟩
private theorem ban108923 {R : Finset ℕ} (g : Context R) : Forbidden R 108923 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨3756,rfl⟩
private theorem ban109387 {R : Finset ℕ} (g : Context R) : Forbidden R 109387 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨4756,rfl⟩
private theorem ban109579 {R : Finset ℕ} (g : Context R) : Forbidden R 109579 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨21916,rfl⟩
private theorem ban109819 {R : Finset ℕ} (g : Context R) : Forbidden R 109819 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 17 (by norm_num1) (by decide) (by decide) ⟨380,rfl⟩
private theorem ban110641 {R : Finset ℕ} (g : Context R) : Forbidden R 110641 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨2258,rfl⟩
private theorem ban112603 {R : Finset ℕ} (g : Context R) : Forbidden R 112603 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban28151 g) ⟨4,rfl⟩
private theorem ban113329 {R : Finset ℕ} (g : Context R) : Forbidden R 113329 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨22666,rfl⟩
private theorem ban113723 {R : Finset ℕ} (g : Context R) : Forbidden R 113723 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨4212,rfl⟩
private theorem ban113947 {R : Finset ℕ} (g : Context R) : Forbidden R 113947 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban467 g) ⟨244,rfl⟩
private theorem ban113963 {R : Finset ℕ} (g : Context R) : Forbidden R 113963 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban9497 g) ⟨12,rfl⟩
private theorem ban114299 {R : Finset ℕ} (g : Context R) : Forbidden R 114299 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4572,rfl⟩
private theorem ban115259 {R : Finset ℕ} (g : Context R) : Forbidden R 115259 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨23052,rfl⟩
private theorem ban115963 {R : Finset ℕ} (g : Context R) : Forbidden R 115963 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨2188,rfl⟩
private theorem ban115981 {R : Finset ℕ} (g : Context R) : Forbidden R 115981 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban57991 g) ⟨2,rfl⟩
private theorem ban117499 {R : Finset ℕ} (g : Context R) : Forbidden R 117499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4700,rfl⟩
private theorem ban117979 {R : Finset ℕ} (g : Context R) : Forbidden R 117979 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨23596,rfl⟩
private theorem ban118603 {R : Finset ℕ} (g : Context R) : Forbidden R 118603 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban149 g) ⟨796,rfl⟩
private theorem ban118619 {R : Finset ℕ} (g : Context R) : Forbidden R 118619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨23724,rfl⟩
private theorem ban119179 {R : Finset ℕ} (g : Context R) : Forbidden R 119179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨23836,rfl⟩
private theorem ban119227 {R : Finset ℕ} (g : Context R) : Forbidden R 119227 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨2908,rfl⟩
private theorem ban119243 {R : Finset ℕ} (g : Context R) : Forbidden R 119243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨6276,rfl⟩
private theorem ban120283 {R : Finset ℕ} (g : Context R) : Forbidden R 120283 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban30071 g) ⟨4,rfl⟩
private theorem ban120299 {R : Finset ℕ} (g : Context R) : Forbidden R 120299 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4812,rfl⟩
private theorem ban120721 {R : Finset ℕ} (g : Context R) : Forbidden R 120721 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨17246,rfl⟩
private theorem ban121867 {R : Finset ℕ} (g : Context R) : Forbidden R 121867 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban30467 g) ⟨4,rfl⟩
private theorem ban122299 {R : Finset ℕ} (g : Context R) : Forbidden R 122299 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4892,rfl⟩
private theorem ban122363 {R : Finset ℕ} (g : Context R) : Forbidden R 122363 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨4532,rfl⟩
private theorem ban122449 {R : Finset ℕ} (g : Context R) : Forbidden R 122449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨4898,rfl⟩
private theorem ban123419 {R : Finset ℕ} (g : Context R) : Forbidden R 123419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨1020,rfl⟩
private theorem ban123457 {R : Finset ℕ} (g : Context R) : Forbidden R 123457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban61729 g) ⟨2,rfl⟩
private theorem ban123707 {R : Finset ℕ} (g : Context R) : Forbidden R 123707 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨732,rfl⟩
private theorem ban124427 {R : Finset ℕ} (g : Context R) : Forbidden R 124427 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban10369 g) ⟨12,rfl⟩
private theorem ban125339 {R : Finset ℕ} (g : Context R) : Forbidden R 125339 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨25068,rfl⟩
private theorem ban125617 {R : Finset ℕ} (g : Context R) : Forbidden R 125617 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban107 g) ⟨1174,rfl⟩
private theorem ban125707 {R : Finset ℕ} (g : Context R) : Forbidden R 125707 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨11428,rfl⟩
private theorem ban126107 {R : Finset ℕ} (g : Context R) : Forbidden R 126107 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban113 g) ⟨1116,rfl⟩
private theorem ban126241 {R : Finset ℕ} (g : Context R) : Forbidden R 126241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨7426,rfl⟩
private theorem ban126859 {R : Finset ℕ} (g : Context R) : Forbidden R 126859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨25372,rfl⟩
private theorem ban127643 {R : Finset ℕ} (g : Context R) : Forbidden R 127643 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨11604,rfl⟩
private theorem ban128923 {R : Finset ℕ} (g : Context R) : Forbidden R 128923 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban167 g) ⟨772,rfl⟩
private theorem ban129121 {R : Finset ℕ} (g : Context R) : Forbidden R 129121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨18446,rfl⟩
private theorem ban129419 {R : Finset ℕ} (g : Context R) : Forbidden R 129419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨25884,rfl⟩
private theorem ban129841 {R : Finset ℕ} (g : Context R) : Forbidden R 129841 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban64921 g) ⟨2,rfl⟩
private theorem ban130043 {R : Finset ℕ} (g : Context R) : Forbidden R 130043 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban10837 g) ⟨12,rfl⟩
private theorem ban130267 {R : Finset ℕ} (g : Context R) : Forbidden R 130267 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨4492,rfl⟩
private theorem ban130523 {R : Finset ℕ} (g : Context R) : Forbidden R 130523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban149 g) ⟨876,rfl⟩
private theorem ban130859 {R : Finset ℕ} (g : Context R) : Forbidden R 130859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨26172,rfl⟩
private theorem ban130987 {R : Finset ℕ} (g : Context R) : Forbidden R 130987 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨11908,rfl⟩
private theorem ban131707 {R : Finset ℕ} (g : Context R) : Forbidden R 131707 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨6932,rfl⟩
private theorem ban132619 {R : Finset ℕ} (g : Context R) : Forbidden R 132619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨26524,rfl⟩
private theorem ban132961 {R : Finset ℕ} (g : Context R) : Forbidden R 132961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨6998,rfl⟩
private theorem ban133403 {R : Finset ℕ} (g : Context R) : Forbidden R 133403 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11117 g) ⟨12,rfl⟩
private theorem ban133499 {R : Finset ℕ} (g : Context R) : Forbidden R 133499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨5340,rfl⟩
private theorem ban134219 {R : Finset ℕ} (g : Context R) : Forbidden R 134219 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨26844,rfl⟩
private theorem ban134683 {R : Finset ℕ} (g : Context R) : Forbidden R 134683 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨12244,rfl⟩
private theorem ban135697 {R : Finset ℕ} (g : Context R) : Forbidden R 135697 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨7142,rfl⟩
private theorem ban136177 {R : Finset ℕ} (g : Context R) : Forbidden R 136177 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨19454,rfl⟩
private theorem ban136603 {R : Finset ℕ} (g : Context R) : Forbidden R 136603 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨10508,rfl⟩
private theorem ban136849 {R : Finset ℕ} (g : Context R) : Forbidden R 136849 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨5474,rfl⟩
private theorem ban136859 {R : Finset ℕ} (g : Context R) : Forbidden R 136859 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨27372,rfl⟩
private theorem ban137947 {R : Finset ℕ} (g : Context R) : Forbidden R 137947 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban34487 g) ⟨4,rfl⟩
private theorem ban138139 {R : Finset ℕ} (g : Context R) : Forbidden R 138139 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨27628,rfl⟩
private theorem ban140443 {R : Finset ℕ} (g : Context R) : Forbidden R 140443 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban35111 g) ⟨4,rfl⟩
private theorem ban140929 {R : Finset ℕ} (g : Context R) : Forbidden R 140929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28186,rfl⟩
private theorem ban141179 {R : Finset ℕ} (g : Context R) : Forbidden R 141179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28236,rfl⟩
private theorem ban141403 {R : Finset ℕ} (g : Context R) : Forbidden R 141403 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨6148,rfl⟩
private theorem ban141499 {R : Finset ℕ} (g : Context R) : Forbidden R 141499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨5660,rfl⟩
private theorem ban141937 {R : Finset ℕ} (g : Context R) : Forbidden R 141937 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban70969 g) ⟨2,rfl⟩
private theorem ban142369 {R : Finset ℕ} (g : Context R) : Forbidden R 142369 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28474,rfl⟩
private theorem ban143419 {R : Finset ℕ} (g : Context R) : Forbidden R 143419 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28684,rfl⟩
private theorem ban143569 {R : Finset ℕ} (g : Context R) : Forbidden R 143569 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨2930,rfl⟩
private theorem ban144203 {R : Finset ℕ} (g : Context R) : Forbidden R 144203 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban197 g) ⟨732,rfl⟩
private theorem ban144241 {R : Finset ℕ} (g : Context R) : Forbidden R 144241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨20606,rfl⟩
private theorem ban144539 {R : Finset ℕ} (g : Context R) : Forbidden R 144539 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨28908,rfl⟩
private theorem ban144763 {R : Finset ℕ} (g : Context R) : Forbidden R 144763 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban36191 g) ⟨4,rfl⟩
private theorem ban145259 {R : Finset ℕ} (g : Context R) : Forbidden R 145259 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨5380,rfl⟩
private theorem ban145723 {R : Finset ℕ} (g : Context R) : Forbidden R 145723 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨8572,rfl⟩
private theorem ban146603 {R : Finset ℕ} (g : Context R) : Forbidden R 146603 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨7716,rfl⟩
private theorem ban146843 {R : Finset ℕ} (g : Context R) : Forbidden R 146843 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban4079 g) ⟨36,rfl⟩
private theorem ban147179 {R : Finset ℕ} (g : Context R) : Forbidden R 147179 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨29436,rfl⟩
private theorem ban147739 {R : Finset ℕ} (g : Context R) : Forbidden R 147739 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨29548,rfl⟩
private theorem ban148123 {R : Finset ℕ} (g : Context R) : Forbidden R 148123 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨7796,rfl⟩
private theorem ban148747 {R : Finset ℕ} (g : Context R) : Forbidden R 148747 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨3628,rfl⟩
private theorem ban149579 {R : Finset ℕ} (g : Context R) : Forbidden R 149579 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨5540,rfl⟩
private theorem ban151243 {R : Finset ℕ} (g : Context R) : Forbidden R 151243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban37811 g) ⟨4,rfl⟩
private theorem ban151499 {R : Finset ℕ} (g : Context R) : Forbidden R 151499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨6060,rfl⟩
private theorem ban151609 {R : Finset ℕ} (g : Context R) : Forbidden R 151609 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨30322,rfl⟩
private theorem ban151969 {R : Finset ℕ} (g : Context R) : Forbidden R 151969 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨30394,rfl⟩
private theorem ban152017 {R : Finset ℕ} (g : Context R) : Forbidden R 152017 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨5242,rfl⟩
private theorem ban152203 {R : Finset ℕ} (g : Context R) : Forbidden R 152203 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨11708,rfl⟩
private theorem ban152443 {R : Finset ℕ} (g : Context R) : Forbidden R 152443 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨6628,rfl⟩
private theorem ban154321 {R : Finset ℕ} (g : Context R) : Forbidden R 154321 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨22046,rfl⟩
private theorem ban154523 {R : Finset ℕ} (g : Context R) : Forbidden R 154523 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban79 g) ⟨1956,rfl⟩
private theorem ban155569 {R : Finset ℕ} (g : Context R) : Forbidden R 155569 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨31114,rfl⟩
private theorem ban155627 {R : Finset ℕ} (g : Context R) : Forbidden R 155627 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨5764,rfl⟩
private theorem ban156619 {R : Finset ℕ} (g : Context R) : Forbidden R 156619 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨31324,rfl⟩
private theorem ban156683 {R : Finset ℕ} (g : Context R) : Forbidden R 156683 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨14244,rfl⟩
private theorem ban157019 {R : Finset ℕ} (g : Context R) : Forbidden R 157019 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨31404,rfl⟩
private theorem ban157057 {R : Finset ℕ} (g : Context R) : Forbidden R 157057 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨1298,rfl⟩
private theorem ban157307 {R : Finset ℕ} (g : Context R) : Forbidden R 157307 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13109 g) ⟨12,rfl⟩
private theorem ban157483 {R : Finset ℕ} (g : Context R) : Forbidden R 157483 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban39371 g) ⟨4,rfl⟩
private theorem ban158017 {R : Finset ℕ} (g : Context R) : Forbidden R 158017 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨22574,rfl⟩
private theorem ban158161 {R : Finset ℕ} (g : Context R) : Forbidden R 158161 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2551 g) ⟨62,rfl⟩
private theorem ban158363 {R : Finset ℕ} (g : Context R) : Forbidden R 158363 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨2988,rfl⟩
private theorem ban158747 {R : Finset ℕ} (g : Context R) : Forbidden R 158747 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13229 g) ⟨12,rfl⟩
private theorem ban159169 {R : Finset ℕ} (g : Context R) : Forbidden R 159169 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨31834,rfl⟩
private theorem ban159499 {R : Finset ℕ} (g : Context R) : Forbidden R 159499 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨6380,rfl⟩
private theorem ban159979 {R : Finset ℕ} (g : Context R) : Forbidden R 159979 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨31996,rfl⟩
private theorem ban161563 {R : Finset ℕ} (g : Context R) : Forbidden R 161563 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨956,rfl⟩
private theorem ban162059 {R : Finset ℕ} (g : Context R) : Forbidden R 162059 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨32412,rfl⟩
private theorem ban162577 {R : Finset ℕ} (g : Context R) : Forbidden R 162577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨962,rfl⟩
private theorem ban162601 {R : Finset ℕ} (g : Context R) : Forbidden R 162601 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨14782,rfl⟩
private theorem ban163243 {R : Finset ℕ} (g : Context R) : Forbidden R 163243 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1103 g) ⟨148,rfl⟩
private theorem ban163259 {R : Finset ℕ} (g : Context R) : Forbidden R 163259 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨32652,rfl⟩
private theorem ban163403 {R : Finset ℕ} (g : Context R) : Forbidden R 163403 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.no27 _ h ⟨6052,rfl⟩
private theorem ban164449 {R : Finset ℕ} (g : Context R) : Forbidden R 164449 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨6578,rfl⟩
private theorem ban166027 {R : Finset ℕ} (g : Context R) : Forbidden R 166027 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41507 g) ⟨4,rfl⟩
private theorem ban168769 {R : Finset ℕ} (g : Context R) : Forbidden R 168769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨33754,rfl⟩
private theorem ban169009 {R : Finset ℕ} (g : Context R) : Forbidden R 169009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨33802,rfl⟩
private theorem ban170761 {R : Finset ℕ} (g : Context R) : Forbidden R 170761 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban85381 g) ⟨2,rfl⟩
private theorem ban171169 {R : Finset ℕ} (g : Context R) : Forbidden R 171169 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨34234,rfl⟩
private theorem ban173617 {R : Finset ℕ} (g : Context R) : Forbidden R 173617 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1847 g) ⟨94,rfl⟩
private theorem ban174121 {R : Finset ℕ} (g : Context R) : Forbidden R 174121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨13394,rfl⟩
private theorem ban178897 {R : Finset ℕ} (g : Context R) : Forbidden R 178897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban89449 g) ⟨2,rfl⟩
private theorem ban193009 {R : Finset ℕ} (g : Context R) : Forbidden R 193009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨38602,rfl⟩
private theorem ban194521 {R : Finset ℕ} (g : Context R) : Forbidden R 194521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨10238,rfl⟩
private theorem ban194977 {R : Finset ℕ} (g : Context R) : Forbidden R 194977 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨27854,rfl⟩
private theorem ban197689 {R : Finset ℕ} (g : Context R) : Forbidden R 197689 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨39538,rfl⟩
private theorem ban199489 {R : Finset ℕ} (g : Context R) : Forbidden R 199489 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨39898,rfl⟩
private theorem ban200017 {R : Finset ℕ} (g : Context R) : Forbidden R 200017 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨4082,rfl⟩
private theorem ban203569 {R : Finset ℕ} (g : Context R) : Forbidden R 203569 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨40714,rfl⟩
private theorem ban203761 {R : Finset ℕ} (g : Context R) : Forbidden R 203761 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨15674,rfl⟩
private theorem ban207457 {R : Finset ℕ} (g : Context R) : Forbidden R 207457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2207 g) ⟨94,rfl⟩
private theorem ban208129 {R : Finset ℕ} (g : Context R) : Forbidden R 208129 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨41626,rfl⟩
private theorem ban210097 {R : Finset ℕ} (g : Context R) : Forbidden R 210097 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨30014,rfl⟩
private theorem ban211441 {R : Finset ℕ} (g : Context R) : Forbidden R 211441 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨30206,rfl⟩
private theorem ban211801 {R : Finset ℕ} (g : Context R) : Forbidden R 211801 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban137 g) ⟨1546,rfl⟩
private theorem ban216289 {R : Finset ℕ} (g : Context R) : Forbidden R 216289 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨43258,rfl⟩
private theorem ban219361 {R : Finset ℕ} (g : Context R) : Forbidden R 219361 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨1298,rfl⟩
private theorem ban223921 {R : Finset ℕ} (g : Context R) : Forbidden R 223921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban103 g) ⟨2174,rfl⟩
private theorem ban224737 {R : Finset ℕ} (g : Context R) : Forbidden R 224737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban3037 g) ⟨74,rfl⟩
private theorem ban225961 {R : Finset ℕ} (g : Context R) : Forbidden R 225961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨20542,rfl⟩
private theorem ban226609 {R : Finset ℕ} (g : Context R) : Forbidden R 226609 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨45322,rfl⟩
private theorem ban228577 {R : Finset ℕ} (g : Context R) : Forbidden R 228577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨32654,rfl⟩
private theorem ban231289 {R : Finset ℕ} (g : Context R) : Forbidden R 231289 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨46258,rfl⟩
private theorem ban231961 {R : Finset ℕ} (g : Context R) : Forbidden R 231961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban115981 g) ⟨2,rfl⟩
private theorem ban235537 {R : Finset ℕ} (g : Context R) : Forbidden R 235537 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨8122,rfl⟩
private theorem ban237217 {R : Finset ℕ} (g : Context R) : Forbidden R 237217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨13954,rfl⟩
private theorem ban239521 {R : Finset ℕ} (g : Context R) : Forbidden R 239521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨10414,rfl⟩
private theorem ban244177 {R : Finset ℕ} (g : Context R) : Forbidden R 244177 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 11 (by norm_num1) (by decide) (by decide) ⟨2018,rfl⟩
private theorem ban244897 {R : Finset ℕ} (g : Context R) : Forbidden R 244897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban122449 g) ⟨2,rfl⟩
private theorem ban247729 {R : Finset ℕ} (g : Context R) : Forbidden R 247729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨49546,rfl⟩
private theorem ban248737 {R : Finset ℕ} (g : Context R) : Forbidden R 248737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨35534,rfl⟩
private theorem ban254257 {R : Finset ℕ} (g : Context R) : Forbidden R 254257 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨13382,rfl⟩
private theorem ban255121 {R : Finset ℕ} (g : Context R) : Forbidden R 255121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨36446,rfl⟩
private theorem ban255649 {R : Finset ℕ} (g : Context R) : Forbidden R 255649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨10226,rfl⟩
private theorem ban261169 {R : Finset ℕ} (g : Context R) : Forbidden R 261169 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨5330,rfl⟩
private theorem ban265921 {R : Finset ℕ} (g : Context R) : Forbidden R 265921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban132961 g) ⟨2,rfl⟩
private theorem ban268897 {R : Finset ℕ} (g : Context R) : Forbidden R 268897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨38414,rfl⟩
private theorem ban270577 {R : Finset ℕ} (g : Context R) : Forbidden R 270577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨5522,rfl⟩
private theorem ban272257 {R : Finset ℕ} (g : Context R) : Forbidden R 272257 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨38894,rfl⟩
private theorem ban272737 {R : Finset ℕ} (g : Context R) : Forbidden R 272737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban53 g) ⟨5146,rfl⟩
private theorem ban276961 {R : Finset ℕ} (g : Context R) : Forbidden R 276961 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨39566,rfl⟩
private theorem ban278689 {R : Finset ℕ} (g : Context R) : Forbidden R 278689 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 31 (by norm_num1) (by decide) (by decide) ⟨290,rfl⟩
private theorem ban279121 {R : Finset ℕ} (g : Context R) : Forbidden R 279121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban67 g) ⟨4166,rfl⟩
private theorem ban279649 {R : Finset ℕ} (g : Context R) : Forbidden R 279649 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨11186,rfl⟩
private theorem ban283489 {R : Finset ℕ} (g : Context R) : Forbidden R 283489 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨56698,rfl⟩
private theorem ban290209 {R : Finset ℕ} (g : Context R) : Forbidden R 290209 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨58042,rfl⟩
private theorem ban290737 {R : Finset ℕ} (g : Context R) : Forbidden R 290737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨41534,rfl⟩
private theorem ban291217 {R : Finset ℕ} (g : Context R) : Forbidden R 291217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨10042,rfl⟩
private theorem ban294241 {R : Finset ℕ} (g : Context R) : Forbidden R 294241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨22634,rfl⟩
private theorem ban299329 {R : Finset ℕ} (g : Context R) : Forbidden R 299329 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨59866,rfl⟩
private theorem ban299857 {R : Finset ℕ} (g : Context R) : Forbidden R 299857 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨23066,rfl⟩
private theorem ban300481 {R : Finset ℕ} (g : Context R) : Forbidden R 300481 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 13 (by norm_num1) (by decide) (by decide) ⟨1778,rfl⟩
private theorem ban301489 {R : Finset ℕ} (g : Context R) : Forbidden R 301489 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨60298,rfl⟩
private theorem ban302977 {R : Finset ℕ} (g : Context R) : Forbidden R 302977 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨23306,rfl⟩
private theorem ban303217 {R : Finset ℕ} (g : Context R) : Forbidden R 303217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban151609 g) ⟨2,rfl⟩
private theorem ban306577 {R : Finset ℕ} (g : Context R) : Forbidden R 306577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨18034,rfl⟩
private theorem ban308929 {R : Finset ℕ} (g : Context R) : Forbidden R 308929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨61786,rfl⟩
private theorem ban309457 {R : Finset ℕ} (g : Context R) : Forbidden R 309457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban359 g) ⟨862,rfl⟩
private theorem ban312289 {R : Finset ℕ} (g : Context R) : Forbidden R 312289 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨62458,rfl⟩
private theorem ban316177 {R : Finset ℕ} (g : Context R) : Forbidden R 316177 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban149 g) ⟨2122,rfl⟩
private theorem ban317089 {R : Finset ℕ} (g : Context R) : Forbidden R 317089 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨63418,rfl⟩
private theorem ban318337 {R : Finset ℕ} (g : Context R) : Forbidden R 318337 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban159169 g) ⟨2,rfl⟩
private theorem ban325201 {R : Finset ℕ} (g : Context R) : Forbidden R 325201 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban162601 g) ⟨2,rfl⟩
private theorem ban326737 {R : Finset ℕ} (g : Context R) : Forbidden R 326737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨14206,rfl⟩
private theorem ban327409 {R : Finset ℕ} (g : Context R) : Forbidden R 327409 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨65482,rfl⟩
private theorem ban328897 {R : Finset ℕ} (g : Context R) : Forbidden R 328897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban164449 g) ⟨2,rfl⟩
private theorem ban341521 {R : Finset ℕ} (g : Context R) : Forbidden R 341521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban170761 g) ⟨2,rfl⟩
private theorem ban342481 {R : Finset ℕ} (g : Context R) : Forbidden R 342481 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨48926,rfl⟩
private theorem ban343489 {R : Finset ℕ} (g : Context R) : Forbidden R 343489 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨7010,rfl⟩
private theorem ban346849 {R : Finset ℕ} (g : Context R) : Forbidden R 346849 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨13874,rfl⟩
private theorem ban347041 {R : Finset ℕ} (g : Context R) : Forbidden R 347041 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban2377 g) ⟨146,rfl⟩
private theorem ban348241 {R : Finset ℕ} (g : Context R) : Forbidden R 348241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban174121 g) ⟨2,rfl⟩
private theorem ban350737 {R : Finset ℕ} (g : Context R) : Forbidden R 350737 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban157 g) ⟨2234,rfl⟩
private theorem ban351217 {R : Finset ℕ} (g : Context R) : Forbidden R 351217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨50174,rfl⟩
private theorem ban351457 {R : Finset ℕ} (g : Context R) : Forbidden R 351457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban17 g) ⟨20674,rfl⟩
private theorem ban361441 {R : Finset ℕ} (g : Context R) : Forbidden R 361441 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban1423 g) ⟨254,rfl⟩
private theorem ban370081 {R : Finset ℕ} (g : Context R) : Forbidden R 370081 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨19478,rfl⟩
private theorem ban376417 {R : Finset ℕ} (g : Context R) : Forbidden R 376417 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨7682,rfl⟩
private theorem ban377617 {R : Finset ℕ} (g : Context R) : Forbidden R 377617 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban349 g) ⟨1082,rfl⟩
private theorem ban377809 {R : Finset ℕ} (g : Context R) : Forbidden R 377809 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨75562,rfl⟩
private theorem ban378817 {R : Finset ℕ} (g : Context R) : Forbidden R 378817 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨34438,rfl⟩
private theorem ban385537 {R : Finset ℕ} (g : Context R) : Forbidden R 385537 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨8966,rfl⟩
private theorem ban388657 {R : Finset ℕ} (g : Context R) : Forbidden R 388657 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨13402,rfl⟩
private theorem ban389041 {R : Finset ℕ} (g : Context R) : Forbidden R 389041 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban194521 g) ⟨2,rfl⟩
private theorem ban389569 {R : Finset ℕ} (g : Context R) : Forbidden R 389569 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨77914,rfl⟩
private theorem ban391057 {R : Finset ℕ} (g : Context R) : Forbidden R 391057 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban19 g) ⟨20582,rfl⟩
private theorem ban392929 {R : Finset ℕ} (g : Context R) : Forbidden R 392929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨78586,rfl⟩
private theorem ban394897 {R : Finset ℕ} (g : Context R) : Forbidden R 394897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨56414,rfl⟩
private theorem ban395377 {R : Finset ℕ} (g : Context R) : Forbidden R 395377 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban197689 g) ⟨2,rfl⟩
private theorem ban399937 {R : Finset ℕ} (g : Context R) : Forbidden R 399937 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨8162,rfl⟩
private theorem ban402769 {R : Finset ℕ} (g : Context R) : Forbidden R 402769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨80554,rfl⟩
private theorem ban402817 {R : Finset ℕ} (g : Context R) : Forbidden R 402817 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban13 g) ⟨30986,rfl⟩
private theorem ban406177 {R : Finset ℕ} (g : Context R) : Forbidden R 406177 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban43 g) ⟨9446,rfl⟩
private theorem ban407857 {R : Finset ℕ} (g : Context R) : Forbidden R 407857 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨37078,rfl⟩
private theorem ban410929 {R : Finset ℕ} (g : Context R) : Forbidden R 410929 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨82186,rfl⟩
private theorem ban411361 {R : Finset ℕ} (g : Context R) : Forbidden R 411361 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨58766,rfl⟩
private theorem ban413521 {R : Finset ℕ} (g : Context R) : Forbidden R 413521 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban199 g) ⟨2078,rfl⟩
private theorem ban414769 {R : Finset ℕ} (g : Context R) : Forbidden R 414769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨82954,rfl⟩
private theorem ban416401 {R : Finset ℕ} (g : Context R) : Forbidden R 416401 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨8498,rfl⟩
private theorem ban419281 {R : Finset ℕ} (g : Context R) : Forbidden R 419281 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban29 g) ⟨14458,rfl⟩
private theorem ban423457 {R : Finset ℕ} (g : Context R) : Forbidden R 423457 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 7 (by norm_num1) (by decide) (by decide) ⟨8642,rfl⟩
private theorem ban423601 {R : Finset ℕ} (g : Context R) : Forbidden R 423601 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban211801 g) ⟨2,rfl⟩
private theorem ban427969 {R : Finset ℕ} (g : Context R) : Forbidden R 427969 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨85594,rfl⟩
private theorem ban428977 {R : Finset ℕ} (g : Context R) : Forbidden R 428977 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨38998,rfl⟩
private theorem ban429217 {R : Finset ℕ} (g : Context R) : Forbidden R 429217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban317 g) ⟨1354,rfl⟩
private theorem ban432337 {R : Finset ℕ} (g : Context R) : Forbidden R 432337 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban113 g) ⟨3826,rfl⟩
private theorem ban432577 {R : Finset ℕ} (g : Context R) : Forbidden R 432577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban216289 g) ⟨2,rfl⟩
private theorem ban433729 {R : Finset ℕ} (g : Context R) : Forbidden R 433729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨86746,rfl⟩
private theorem ban433777 {R : Finset ℕ} (g : Context R) : Forbidden R 433777 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban107 g) ⟨4054,rfl⟩
private theorem ban437809 {R : Finset ℕ} (g : Context R) : Forbidden R 437809 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨87562,rfl⟩
private theorem ban439729 {R : Finset ℕ} (g : Context R) : Forbidden R 439729 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨87946,rfl⟩
private theorem ban441121 {R : Finset ℕ} (g : Context R) : Forbidden R 441121 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨40102,rfl⟩
private theorem ban442609 {R : Finset ℕ} (g : Context R) : Forbidden R 442609 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨88522,rfl⟩
private theorem ban447841 {R : Finset ℕ} (g : Context R) : Forbidden R 447841 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban223921 g) ⟨2,rfl⟩
private theorem ban448177 {R : Finset ℕ} (g : Context R) : Forbidden R 448177 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban23 g) ⟨19486,rfl⟩
private theorem ban451921 {R : Finset ℕ} (g : Context R) : Forbidden R 451921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban225961 g) ⟨2,rfl⟩
private theorem ban456241 {R : Finset ℕ} (g : Context R) : Forbidden R 456241 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban157 g) ⟨2906,rfl⟩
private theorem ban461569 {R : Finset ℕ} (g : Context R) : Forbidden R 461569 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨92314,rfl⟩
private theorem ban462577 {R : Finset ℕ} (g : Context R) : Forbidden R 462577 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban231289 g) ⟨2,rfl⟩
private theorem ban463921 {R : Finset ℕ} (g : Context R) : Forbidden R 463921 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban231961 g) ⟨2,rfl⟩
private theorem ban465169 {R : Finset ℕ} (g : Context R) : Forbidden R 465169 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨93034,rfl⟩
private theorem ban466801 {R : Finset ℕ} (g : Context R) : Forbidden R 466801 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨66686,rfl⟩
private theorem ban468289 {R : Finset ℕ} (g : Context R) : Forbidden R 468289 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨93658,rfl⟩
private theorem ban468817 {R : Finset ℕ} (g : Context R) : Forbidden R 468817 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban7 g) ⟨66974,rfl⟩
private theorem ban469009 {R : Finset ℕ} (g : Context R) : Forbidden R 469009 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨93802,rfl⟩
private theorem ban471217 {R : Finset ℕ} (g : Context R) : Forbidden R 471217 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban11 g) ⟨42838,rfl⟩
private theorem ban473377 {R : Finset ℕ} (g : Context R) : Forbidden R 473377 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6397 g) ⟨74,rfl⟩
private theorem ban475681 {R : Finset ℕ} (g : Context R) : Forbidden R 475681 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban41 g) ⟨11602,rfl⟩
private theorem ban481249 {R : Finset ℕ} (g : Context R) : Forbidden R 481249 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨19250,rfl⟩
private theorem ban483409 {R : Finset ℕ} (g : Context R) : Forbidden R 483409 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨96682,rfl⟩
private theorem ban486769 {R : Finset ℕ} (g : Context R) : Forbidden R 486769 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨97354,rfl⟩
private theorem ban487489 {R : Finset ℕ} (g : Context R) : Forbidden R 487489 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 41 (by norm_num1) (by decide) (by decide) ⟨290,rfl⟩
private theorem ban490849 {R : Finset ℕ} (g : Context R) : Forbidden R 490849 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨19634,rfl⟩
private theorem ban491137 {R : Finset ℕ} (g : Context R) : Forbidden R 491137 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban6637 g) ⟨74,rfl⟩
private theorem ban493249 {R : Finset ℕ} (g : Context R) : Forbidden R 493249 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fun h => g.square _ h 5 (by norm_num1) (by decide) (by decide) ⟨19730,rfl⟩
private theorem ban496609 {R : Finset ℕ} (g : Context R) : Forbidden R 496609 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban5 g) ⟨99322,rfl⟩
private theorem ban496897 {R : Finset ℕ} (g : Context R) : Forbidden R 496897 := by
  refine ⟨by norm_num1,by decide,by decide,?_⟩
  exact fromChild g (ban59 g) ⟨8422,rfl⟩

private theorem atIdx_prop {α : Type} {P : α→Prop} (xs : List α) (n : ℕ) (d : α)
    (fallback : P d) (items : ∀x∈xs,P x) : P (atIdx xs n d) := by
  induction xs generalizing n with
  | nil => exact fallback
  | cons x xs ih =>
    cases n with
    | zero => exact items x (by simp)
    | succ n => exact ih n (fun y hy => items y (List.mem_cons_of_mem x hy))

private theorem row0_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row0) : Forbidden R d := by
  simp only [row0,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban5 g
  · exact ban7 g
  · exact ban11 g
  · exact ban13 g
  · exact ban17 g
  · exact ban19 g
  · exact ban23 g
  · exact ban29 g
  · exact ban41 g
  · exact ban43 g
  · exact ban53 g
  · exact ban59 g
  · exact ban67 g
  · exact ban79 g
  · exact ban83 g
  · exact ban89 g

private theorem row1_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row1) : Forbidden R d := by
  simp only [row1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban97 g
  · exact ban101 g
  · exact ban103 g
  · exact ban107 g
  · exact ban109 g
  · exact ban113 g
  · exact ban131 g
  · exact ban137 g
  · exact ban139 g
  · exact ban149 g
  · exact ban151 g
  · exact ban157 g
  · exact ban163 g
  · exact ban167 g
  · exact ban173 g
  · exact ban179 g

private theorem row2_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row2) : Forbidden R d := by
  simp only [row2,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban181 g
  · exact ban193 g
  · exact ban197 g
  · exact ban199 g
  · exact ban211 g
  · exact ban223 g
  · exact ban227 g
  · exact ban229 g
  · exact ban233 g
  · exact ban239 g
  · exact ban241 g
  · exact ban251 g
  · exact ban257 g
  · exact ban263 g
  · exact ban269 g
  · exact ban271 g

private theorem row3_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row3) : Forbidden R d := by
  simp only [row3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban293 g
  · exact ban307 g
  · exact ban311 g
  · exact ban313 g
  · exact ban317 g
  · exact ban331 g
  · exact ban337 g
  · exact ban347 g
  · exact ban349 g
  · exact ban353 g
  · exact ban359 g
  · exact ban367 g
  · exact ban373 g
  · exact ban401 g
  · exact ban419 g
  · exact ban421 g

private theorem row4_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row4) : Forbidden R d := by
  simp only [row4,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban431 g
  · exact ban433 g
  · exact ban439 g
  · exact ban449 g
  · exact ban457 g
  · exact ban467 g
  · exact ban479 g
  · exact ban491 g
  · exact ban499 g
  · exact ban503 g
  · exact ban509 g
  · exact ban521 g
  · exact ban523 g
  · exact ban547 g
  · exact ban577 g
  · exact ban607 g

private theorem row5_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row5) : Forbidden R d := by
  simp only [row5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban613 g
  · exact ban619 g
  · exact ban631 g
  · exact ban647 g
  · exact ban653 g
  · exact ban659 g
  · exact ban673 g
  · exact ban677 g
  · exact ban683 g
  · exact ban701 g
  · exact ban727 g
  · exact ban733 g
  · exact ban739 g
  · exact ban823 g
  · exact ban853 g
  · exact ban919 g

private theorem row6_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row6) : Forbidden R d := by
  simp only [row6,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban967 g
  · exact ban977 g
  · exact ban1021 g
  · exact ban1063 g
  · exact ban1087 g
  · exact ban1091 g
  · exact ban1103 g
  · exact ban1109 g
  · exact ban1117 g
  · exact ban1153 g
  · exact ban1223 g
  · exact ban1229 g
  · exact ban1231 g
  · exact ban1237 g
  · exact ban1279 g
  · exact ban1301 g

private theorem row7_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row7) : Forbidden R d := by
  simp only [row7,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban1319 g
  · exact ban1367 g
  · exact ban1423 g
  · exact ban1447 g
  · exact ban1511 g
  · exact ban1549 g
  · exact ban1567 g
  · exact ban1571 g
  · exact ban1583 g
  · exact ban1597 g
  · exact ban1607 g
  · exact ban1783 g
  · exact ban1847 g
  · exact ban1877 g
  · exact ban1933 g
  · exact ban1949 g

private theorem row8_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row8) : Forbidden R d := by
  simp only [row8,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban1999 g
  · exact ban2029 g
  · exact ban2179 g
  · exact ban2207 g
  · exact ban2213 g
  · exact ban2281 g
  · exact ban2287 g
  · exact ban2377 g
  · exact ban2447 g
  · exact ban2459 g
  · exact ban2521 g
  · exact ban2539 g
  · exact ban2551 g
  · exact ban2557 g
  · exact ban2591 g
  · exact ban2683 g

private theorem row9_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row9) : Forbidden R d := by
  simp only [row9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban2711 g
  · exact ban2719 g
  · exact ban2729 g
  · exact ban2749 g
  · exact ban2767 g
  · exact ban2879 g
  · exact ban2897 g
  · exact ban2999 g
  · exact ban3019 g
  · exact ban3037 g
  · exact ban3109 g
  · exact ban3221 g
  · exact ban3319 g
  · exact ban3331 g
  · exact ban3359 g
  · exact ban3529 g

private theorem row10_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row10) : Forbidden R d := by
  simp only [row10,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban3617 g
  · exact ban3719 g
  · exact ban3739 g
  · exact ban3877 g
  · exact ban4057 g
  · exact ban4079 g
  · exact ban4159 g
  · exact ban4231 g
  · exact ban4339 g
  · exact ban4357 g
  · exact ban4363 g
  · exact ban4649 g
  · exact ban4789 g
  · exact ban4861 g
  · exact ban4937 g
  · exact ban5077 g

private theorem row11_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row11) : Forbidden R d := by
  simp only [row11,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban5081 g
  · exact ban5113 g
  · exact ban5119 g
  · exact ban5197 g
  · exact ban5209 g
  · exact ban5407 g
  · exact ban5419 g
  · exact ban5449 g
  · exact ban5737 g
  · exact ban5749 g
  · exact ban5801 g
  · exact ban5821 g
  · exact ban6037 g
  · exact ban6079 g
  · exact ban6203 g
  · exact ban6277 g

private theorem row12_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row12) : Forbidden R d := by
  simp only [row12,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban6301 g
  · exact ban6359 g
  · exact ban6397 g
  · exact ban6427 g
  · exact ban6637 g
  · exact ban6661 g
  · exact ban6761 g
  · exact ban6763 g
  · exact ban6793 g
  · exact ban7039 g
  · exact ban7069 g
  · exact ban7129 g
  · exact ban7151 g
  · exact ban7159 g
  · exact ban7237 g
  · exact ban7369 g

private theorem row13_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row13) : Forbidden R d := by
  simp only [row13,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban7477 g
  · exact ban7517 g
  · exact ban7547 g
  · exact ban7757 g
  · exact ban7883 g
  · exact ban7963 g
  · exact ban7993 g
  · exact ban8059 g
  · exact ban8233 g
  · exact ban8317 g
  · exact ban8329 g
  · exact ban8461 g
  · exact ban8527 g
  · exact ban8677 g
  · exact ban8681 g
  · exact ban8719 g

private theorem row14_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row14) : Forbidden R d := by
  simp only [row14,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban8779 g
  · exact ban9049 g
  · exact ban9311 g
  · exact ban9371 g
  · exact ban9497 g
  · exact ban9791 g
  · exact ban10009 g
  · exact ban10369 g
  · exact ban10607 g
  · exact ban10837 g
  · exact ban10939 g
  · exact ban11117 g
  · exact ban11351 g
  · exact ban11369 g
  · exact ban11483 g
  · exact ban11551 g

private theorem row15_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row15) : Forbidden R d := by
  simp only [row15,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban11593 g
  · exact ban11689 g
  · exact ban11839 g
  · exact ban12049 g
  · exact ban12073 g
  · exact ban12157 g
  · exact ban12409 g
  · exact ban12473 g
  · exact ban12601 g
  · exact ban12799 g
  · exact ban13007 g
  · exact ban13009 g
  · exact ban13099 g
  · exact ban13109 g
  · exact ban13229 g
  · exact ban13331 g

private theorem row16_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row16) : Forbidden R d := by
  simp only [row16,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban13513 g
  · exact ban13759 g
  · exact ban14153 g
  · exact ban14737 g
  · exact ban14939 g
  · exact ban14969 g
  · exact ban15193 g
  · exact ban15401 g
  · exact ban15661 g
  · exact ban16187 g
  · exact ban16553 g
  · exact ban16631 g
  · exact ban16633 g
  · exact ban16649 g
  · exact ban16981 g
  · exact ban17291 g

private theorem row17_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row17) : Forbidden R d := by
  simp only [row17,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban17609 g
  · exact ban17627 g
  · exact ban18379 g
  · exact ban18661 g
  · exact ban19031 g
  · exact ban19433 g
  · exact ban19819 g
  · exact ban19961 g
  · exact ban20233 g
  · exact ban20807 g
  · exact ban20921 g
  · exact ban21929 g
  · exact ban22129 g
  · exact ban22283 g
  · exact ban22717 g
  · exact ban22859 g

private theorem row18_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row18) : Forbidden R d := by
  simp only [row18,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban23321 g
  · exact ban23327 g
  · exact ban23447 g
  · exact ban23627 g
  · exact ban23929 g
  · exact ban24097 g
  · exact ban24169 g
  · exact ban24251 g
  · exact ban24379 g
  · exact ban24517 g
  · exact ban24611 g
  · exact ban24793 g
  · exact ban24809 g
  · exact ban24907 g
  · exact ban25247 g
  · exact ban25673 g

private theorem row19_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row19) : Forbidden R d := by
  simp only [row19,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban25741 g
  · exact ban25849 g
  · exact ban26041 g
  · exact ban26171 g
  · exact ban26393 g
  · exact ban26539 g
  · exact ban26921 g
  · exact ban27061 g
  · exact ban27961 g
  · exact ban28123 g
  · exact ban28151 g
  · exact ban28619 g
  · exact ban28649 g
  · exact ban29209 g
  · exact ban30071 g
  · exact ban30467 g

private theorem row20_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row20) : Forbidden R d := by
  simp only [row20,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban30713 g
  · exact ban30859 g
  · exact ban31019 g
  · exact ban31321 g
  · exact ban31769 g
  · exact ban32009 g
  · exact ban32027 g
  · exact ban32299 g
  · exact ban32441 g
  · exact ban32987 g
  · exact ban33889 g
  · exact ban33961 g
  · exact ban34487 g
  · exact ban34649 g
  · exact ban34763 g
  · exact ban35081 g

private theorem row21_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row21) : Forbidden R d := by
  simp only [row21,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban35111 g
  · exact ban35449 g
  · exact ban36107 g
  · exact ban36191 g
  · exact ban36779 g
  · exact ban37019 g
  · exact ban37307 g
  · exact ban37321 g
  · exact ban37339 g
  · exact ban37369 g
  · exact ban37483 g
  · exact ban37811 g
  · exact ban38713 g
  · exact ban38729 g
  · exact ban38921 g
  · exact ban39161 g

private theorem row22_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row22) : Forbidden R d := by
  simp only [row22,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban39163 g
  · exact ban39241 g
  · exact ban39371 g
  · exact ban39769 g
  · exact ban39883 g
  · exact ban39979 g
  · exact ban40361 g
  · exact ban41179 g
  · exact ban41507 g
  · exact ban42649 g
  · exact ban42953 g
  · exact ban43403 g
  · exact ban43627 g
  · exact ban44059 g
  · exact ban44257 g
  · exact ban44281 g

private theorem row23_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row23) : Forbidden R d := by
  simp only [row23,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban44449 g
  · exact ban44633 g
  · exact ban44843 g
  · exact ban45259 g
  · exact ban45307 g
  · exact ban45403 g
  · exact ban45433 g
  · exact ban45673 g
  · exact ban47129 g
  · exact ban47137 g
  · exact ban47659 g
  · exact ban47857 g
  · exact ban47881 g
  · exact ban48073 g
  · exact ban48649 g
  · exact ban48779 g

private theorem row24_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row24) : Forbidden R d := by
  simp only [row24,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban49009 g
  · exact ban49033 g
  · exact ban49481 g
  · exact ban49801 g
  · exact ban50153 g
  · exact ban51481 g
  · exact ban51673 g
  · exact ban51721 g
  · exact ban51787 g
  · exact ban51899 g
  · exact ban52009 g
  · exact ban52027 g
  · exact ban53147 g
  · exact ban53323 g
  · exact ban53353 g
  · exact ban53419 g

private theorem row25_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row25) : Forbidden R d := by
  simp only [row25,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban53881 g
  · exact ban54121 g
  · exact ban54409 g
  · exact ban55049 g
  · exact ban55259 g
  · exact ban55529 g
  · exact ban55787 g
  · exact ban57467 g
  · exact ban57991 g
  · exact ban58417 g
  · exact ban58427 g
  · exact ban58699 g
  · exact ban59243 g
  · exact ban60443 g
  · exact ban60923 g
  · exact ban61729 g

private theorem row26_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row26) : Forbidden R d := by
  simp only [row26,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban61979 g
  · exact ban62939 g
  · exact ban63179 g
  · exact ban64123 g
  · exact ban64747 g
  · exact ban64921 g
  · exact ban65809 g
  · exact ban66523 g
  · exact ban66923 g
  · exact ban67579 g
  · exact ban68507 g
  · exact ban68699 g
  · exact ban69163 g
  · exact ban70459 g
  · exact ban70619 g
  · exact ban70843 g

private theorem row27_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row27) : Forbidden R d := by
  simp only [row27,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban70969 g
  · exact ban71329 g
  · exact ban72139 g
  · exact ban72859 g
  · exact ban74587 g
  · exact ban75323 g
  · exact ban76123 g
  · exact ban76283 g
  · exact ban77243 g
  · exact ban77339 g
  · exact ban78059 g
  · exact ban79537 g
  · exact ban79777 g
  · exact ban79867 g
  · exact ban81163 g
  · exact ban81707 g

private theorem row28_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row28) : Forbidden R d := by
  simp only [row28,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban81883 g
  · exact ban82619 g
  · exact ban82699 g
  · exact ban82939 g
  · exact ban83137 g
  · exact ban83227 g
  · exact ban83761 g
  · exact ban84059 g
  · exact ban84523 g
  · exact ban84827 g
  · exact ban85243 g
  · exact ban85381 g
  · exact ban86027 g
  · exact ban86161 g
  · exact ban86923 g
  · exact ban87323 g

private theorem row29_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row29) : Forbidden R d := by
  simp only [row29,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban89449 g
  · exact ban89521 g
  · exact ban90203 g
  · exact ban90619 g
  · exact ban91163 g
  · exact ban91297 g
  · exact ban92507 g
  · exact ban93083 g
  · exact ban93307 g
  · exact ban93563 g
  · exact ban93787 g
  · exact ban95083 g
  · exact ban95819 g
  · exact ban96587 g
  · exact ban96763 g
  · exact ban97003 g

private theorem row30_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row30) : Forbidden R d := by
  simp only [row30,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban97729 g
  · exact ban97883 g
  · exact ban98017 g
  · exact ban98123 g
  · exact ban98299 g
  · exact ban98443 g
  · exact ban98459 g
  · exact ban98939 g
  · exact ban99787 g
  · exact ban100459 g
  · exact ban100747 g
  · exact ban100987 g
  · exact ban102523 g
  · exact ban102539 g
  · exact ban102587 g
  · exact ban102769 g

private theorem row31_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row31) : Forbidden R d := by
  simp only [row31,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban102859 g
  · exact ban103099 g
  · exact ban104123 g
  · exact ban104683 g
  · exact ban105227 g
  · exact ban105323 g
  · exact ban105563 g
  · exact ban106619 g
  · exact ban106699 g
  · exact ban107243 g
  · exact ban107761 g
  · exact ban107867 g
  · exact ban108923 g
  · exact ban109387 g
  · exact ban109579 g
  · exact ban109819 g

private theorem row32_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row32) : Forbidden R d := by
  simp only [row32,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban110641 g
  · exact ban112603 g
  · exact ban113329 g
  · exact ban113723 g
  · exact ban113947 g
  · exact ban113963 g
  · exact ban114299 g
  · exact ban115259 g
  · exact ban115963 g
  · exact ban115981 g
  · exact ban117499 g
  · exact ban117979 g
  · exact ban118603 g
  · exact ban118619 g
  · exact ban119179 g
  · exact ban119227 g

private theorem row33_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row33) : Forbidden R d := by
  simp only [row33,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban119243 g
  · exact ban120283 g
  · exact ban120299 g
  · exact ban120721 g
  · exact ban121867 g
  · exact ban122299 g
  · exact ban122363 g
  · exact ban122449 g
  · exact ban123419 g
  · exact ban123457 g
  · exact ban123707 g
  · exact ban124427 g
  · exact ban125339 g
  · exact ban125617 g
  · exact ban125707 g
  · exact ban126107 g

private theorem row34_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row34) : Forbidden R d := by
  simp only [row34,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban126241 g
  · exact ban126859 g
  · exact ban127643 g
  · exact ban128923 g
  · exact ban129121 g
  · exact ban129419 g
  · exact ban129841 g
  · exact ban130043 g
  · exact ban130267 g
  · exact ban130523 g
  · exact ban130859 g
  · exact ban130987 g
  · exact ban131707 g
  · exact ban132619 g
  · exact ban132961 g
  · exact ban133403 g

private theorem row35_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row35) : Forbidden R d := by
  simp only [row35,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban133499 g
  · exact ban134219 g
  · exact ban134683 g
  · exact ban135697 g
  · exact ban136177 g
  · exact ban136603 g
  · exact ban136849 g
  · exact ban136859 g
  · exact ban137947 g
  · exact ban138139 g
  · exact ban140443 g
  · exact ban140929 g
  · exact ban141179 g
  · exact ban141403 g
  · exact ban141499 g
  · exact ban141937 g

private theorem row36_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row36) : Forbidden R d := by
  simp only [row36,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban142369 g
  · exact ban143419 g
  · exact ban143569 g
  · exact ban144203 g
  · exact ban144241 g
  · exact ban144539 g
  · exact ban144763 g
  · exact ban145259 g
  · exact ban145723 g
  · exact ban146603 g
  · exact ban146843 g
  · exact ban147179 g
  · exact ban147739 g
  · exact ban148123 g
  · exact ban148747 g
  · exact ban149579 g

private theorem row37_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row37) : Forbidden R d := by
  simp only [row37,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban151243 g
  · exact ban151499 g
  · exact ban151609 g
  · exact ban151969 g
  · exact ban152017 g
  · exact ban152203 g
  · exact ban152443 g
  · exact ban154321 g
  · exact ban154523 g
  · exact ban155569 g
  · exact ban155627 g
  · exact ban156619 g
  · exact ban156683 g
  · exact ban157019 g
  · exact ban157057 g
  · exact ban157307 g

private theorem row38_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row38) : Forbidden R d := by
  simp only [row38,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban157483 g
  · exact ban158017 g
  · exact ban158161 g
  · exact ban158363 g
  · exact ban158747 g
  · exact ban159169 g
  · exact ban159499 g
  · exact ban159979 g
  · exact ban161563 g
  · exact ban162059 g
  · exact ban162577 g
  · exact ban162601 g
  · exact ban163243 g
  · exact ban163259 g
  · exact ban163403 g
  · exact ban164449 g

private theorem row39_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row39) : Forbidden R d := by
  simp only [row39,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban166027 g
  · exact ban168769 g
  · exact ban169009 g
  · exact ban170761 g
  · exact ban171169 g
  · exact ban173617 g
  · exact ban174121 g
  · exact ban178897 g
  · exact ban193009 g
  · exact ban194521 g
  · exact ban194977 g
  · exact ban197689 g
  · exact ban199489 g
  · exact ban200017 g
  · exact ban203569 g
  · exact ban203761 g

private theorem row40_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row40) : Forbidden R d := by
  simp only [row40,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban207457 g
  · exact ban208129 g
  · exact ban210097 g
  · exact ban211441 g
  · exact ban211801 g
  · exact ban216289 g
  · exact ban219361 g
  · exact ban223921 g
  · exact ban224737 g
  · exact ban225961 g
  · exact ban226609 g
  · exact ban228577 g
  · exact ban231289 g
  · exact ban231961 g
  · exact ban235537 g
  · exact ban237217 g

private theorem row41_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row41) : Forbidden R d := by
  simp only [row41,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban239521 g
  · exact ban244177 g
  · exact ban244897 g
  · exact ban247729 g
  · exact ban248737 g
  · exact ban254257 g
  · exact ban255121 g
  · exact ban255649 g
  · exact ban261169 g
  · exact ban265921 g
  · exact ban268897 g
  · exact ban270577 g
  · exact ban272257 g
  · exact ban272737 g
  · exact ban276961 g
  · exact ban278689 g

private theorem row42_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row42) : Forbidden R d := by
  simp only [row42,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban279121 g
  · exact ban279649 g
  · exact ban283489 g
  · exact ban290209 g
  · exact ban290737 g
  · exact ban291217 g
  · exact ban294241 g
  · exact ban299329 g
  · exact ban299857 g
  · exact ban300481 g
  · exact ban301489 g
  · exact ban302977 g
  · exact ban303217 g
  · exact ban306577 g
  · exact ban308929 g
  · exact ban309457 g

private theorem row43_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row43) : Forbidden R d := by
  simp only [row43,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban312289 g
  · exact ban316177 g
  · exact ban317089 g
  · exact ban318337 g
  · exact ban325201 g
  · exact ban326737 g
  · exact ban327409 g
  · exact ban328897 g
  · exact ban341521 g
  · exact ban342481 g
  · exact ban343489 g
  · exact ban346849 g
  · exact ban347041 g
  · exact ban348241 g
  · exact ban350737 g
  · exact ban351217 g

private theorem row44_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row44) : Forbidden R d := by
  simp only [row44,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban351457 g
  · exact ban361441 g
  · exact ban370081 g
  · exact ban376417 g
  · exact ban377617 g
  · exact ban377809 g
  · exact ban378817 g
  · exact ban385537 g
  · exact ban388657 g
  · exact ban389041 g
  · exact ban389569 g
  · exact ban391057 g
  · exact ban392929 g
  · exact ban394897 g
  · exact ban395377 g
  · exact ban399937 g

private theorem row45_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row45) : Forbidden R d := by
  simp only [row45,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban402769 g
  · exact ban402817 g
  · exact ban406177 g
  · exact ban407857 g
  · exact ban410929 g
  · exact ban411361 g
  · exact ban413521 g
  · exact ban414769 g
  · exact ban416401 g
  · exact ban419281 g
  · exact ban423457 g
  · exact ban423601 g
  · exact ban427969 g
  · exact ban428977 g
  · exact ban429217 g
  · exact ban432337 g

private theorem row46_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row46) : Forbidden R d := by
  simp only [row46,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban432577 g
  · exact ban433729 g
  · exact ban433777 g
  · exact ban437809 g
  · exact ban439729 g
  · exact ban441121 g
  · exact ban442609 g
  · exact ban447841 g
  · exact ban448177 g
  · exact ban451921 g
  · exact ban456241 g
  · exact ban461569 g
  · exact ban462577 g
  · exact ban463921 g
  · exact ban465169 g
  · exact ban466801 g

private theorem row47_valid {R : Finset ℕ} (g : Context R) (d : ℕ) (mem : d∈row47) : Forbidden R d := by
  simp only [row47,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ban468289 g
  · exact ban468817 g
  · exact ban469009 g
  · exact ban471217 g
  · exact ban473377 g
  · exact ban475681 g
  · exact ban481249 g
  · exact ban483409 g
  · exact ban486769 g
  · exact ban487489 g
  · exact ban490849 g
  · exact ban491137 g
  · exact ban493249 g
  · exact ban496609 g
  · exact ban496897 g

private theorem rows_valid {R : Finset ℕ} (g : Context R) (row : List ℕ)
    (h : row∈rows) : ∀d∈row,Forbidden R d := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0_valid g
  · exact row1_valid g
  · exact row2_valid g
  · exact row3_valid g
  · exact row4_valid g
  · exact row5_valid g
  · exact row6_valid g
  · exact row7_valid g
  · exact row8_valid g
  · exact row9_valid g
  · exact row10_valid g
  · exact row11_valid g
  · exact row12_valid g
  · exact row13_valid g
  · exact row14_valid g
  · exact row15_valid g
  · exact row16_valid g
  · exact row17_valid g
  · exact row18_valid g
  · exact row19_valid g
  · exact row20_valid g
  · exact row21_valid g
  · exact row22_valid g
  · exact row23_valid g
  · exact row24_valid g
  · exact row25_valid g
  · exact row26_valid g
  · exact row27_valid g
  · exact row28_valid g
  · exact row29_valid g
  · exact row30_valid g
  · exact row31_valid g
  · exact row32_valid g
  · exact row33_valid g
  · exact row34_valid g
  · exact row35_valid g
  · exact row36_valid g
  · exact row37_valid g
  · exact row38_valid g
  · exact row39_valid g
  · exact row40_valid g
  · exact row41_valid g
  · exact row42_valid g
  · exact row43_valid g
  · exact row44_valid g
  · exact row45_valid g
  · exact row46_valid g
  · exact row47_valid g



theorem blockedAt_valid {R : Finset ℕ} (g : Context R) (i : ℕ) : Forbidden R (blockedAt i) := by
  have base : ∀d∈([5]:List ℕ),Forbidden R d := by
    intro d hd
    rw [List.mem_singleton] at hd
    subst d
    exact ban5 g
  have row := atIdx_prop (P:=fun xs : List ℕ => ∀d∈xs,Forbidden R d) rows (i/16) [5] base (rows_valid g)
  exact atIdx_prop _ _ 5 (ban5 g) row

end OMA.FortySevenMillion

/- Small verified witnesses classify a multiplier as smooth, composite, ruled
out by the successor of 32k+1, or a member of the fifteen-element list. -/
namespace OMA.FortySevenMillion
open Finset

private def smoothPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,863]

private theorem disjoint_smooth {p : ℕ} (pr : p.Prime) (big : 241 ≤ p) (except : p≠863) :
    ¬p∣smoothKey := by
  intro dvd
  have multiple : smoothKey∣smoothPrimes.prod^15 := by decide +kernel
  have dp := pr.dvd_of_dvd_pow (dvd.trans multiple)
  obtain ⟨c,hc,dc⟩ := (Nat.prime_iff.mp pr).dvd_prod_iff.mp dp
  have checked : smoothPrimes.all (fun v => decide (v=863 ∨ (0 < v ∧ v < 241)))=true := by decide +kernel
  obtain rfl|sz := of_decide_eq_true (List.all_eq_true.mp checked c hc)
  · exact except ((Nat.prime_dvd_prime_iff_eq pr (by norm_num1 : Nat.Prime 863)).mp dc)
  · have := Nat.le_of_dvd sz.1 dc
    omega

private theorem square_member {d : ℕ} (member : d∈squareBases) : d.Prime ∧ 3 < d := by
  simp only [squareBases,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem slot_sound {R : Finset ℕ} (g : Context R) {k p w : ℕ}
    (hk : k≠0) (pd : p∣k) (pr : p.Prime) (big : 241 ≤ p) (except : p≠863)
    (hq : 32*k+1∈R) (ok : slot k w=true) : 32*k+1∈candidates := by
  unfold slot at ok
  split at ok
  · obtain z|sm := of_decide_eq_true ok
    · exact False.elim (hk z)
    · exact False.elim (disjoint_smooth pr big except (pd.trans sm))
  split at ok
  · exact of_decide_eq_true ok
  split at ok
  · exact False.elim (g.no27 _ hq (of_decide_eq_true ok))
  split at ok
  · obtain ⟨lo,hi,dv⟩ := of_decide_eq_true ok
    have cases := (Nat.dvd_prime (g.prime _ hq)).mp dv
    omega
  split at ok
  · obtain ⟨inList,dv⟩ := of_decide_eq_true ok
    obtain ⟨pp,gt⟩ := square_member inList
    exact False.elim (g.square _ hq _ pp (by omega) (by omega) dv)
  · exact False.elim (fromChild g (blockedAt_valid g ((w-5)/3)) (of_decide_eq_true ok) hq)


end OMA.FortySevenMillion

/- The four intervals cover all possible multipliers. -/
namespace OMA.FortySevenMillion
theorem fullWindow : Window 0 31250 := (joinWindow (joinWindow audit_0_8192 audit_8192_16384) (joinWindow audit_16384_24576 audit_24576_31250))

theorem membership_below_million {R : Finset ℕ} (g : Context R) {r p : ℕ}
    (mem : r∈R) (pr : p.Prime) (big : 241 ≤ p) (except : p≠863)
    (ord : 32*p∣r-1) (cap : r≤1000000) : r∈candidates := by
  obtain ⟨j,hj⟩ := ord
  let k := p*j
  have pos := (g.prime r mem).two_le
  have form : 32*k+1=r := by dsimp [k]; rw [←Nat.mul_assoc,←hj]; omega
  have pk : p∣k := ⟨j,rfl⟩
  obtain ⟨w,ok⟩ := fullWindow k (Nat.zero_le _) (by omega)
  have atK : 32*k+1∈R := form.symm ▸ mem
  exact form ▸ slot_sound g (by omega) pk pr big except atK ok

end OMA.FortySevenMillion

/- In both large 31,47 profiles, every ordinary prime dividing the dyadic seed
exceeds one million. The source and the prime-index sieve are the literal H4
hypotheses. The checked ordered stems and the independent obstruction at 2029
are used after the parameterized multiplier certificate. -/
namespace OMA.FortySevenMillion
open Finset OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.Eleven47Index

theorem raw_seed_above_million {a r p : ℕ} {R : Finset ℕ}
    (h8 : a%16=8) (sieve : Sieve a)
    (pr : ∀q∈R,Allowed q) (bal : Balance a R) (unused : Unused R) (budget : Budget R)
    (prof : encode (partition (insert 31 (insert 47 R)))=[2,1,1,1] ∨
      encode (partition (insert 31 (insert 47 R)))=[1,1,1,1,1])
    (pp : p.Prime) (shape : a=8*p ∨ a=8*p^2)
    (rp : r.Prime) (ordinary : r≠257) (seed : r∣2^a+1) :
    r∈R ∧ 1000000 < r := by
  have di : p∣a/8 := by
    rcases shape with h|h
    · rw [h,Nat.mul_div_cancel_left _ (by decide : 0<8)]
    · rw [h,Nat.mul_div_cancel_left _ (by decide : 0<8)]
      exact dvd_pow_self p (by decide)
  have floor := prime_index_floor h8 sieve pr bal unused pp di
  have ha : 262 ≤ a := by
    rcases shape with h|h
    · omega
    · have hsq : p ≤ p^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right p (by omega)
      omega
  have shp : a/8=p ∨ a/8=p^2 := by
    rcases shape with eq|eq
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have bounds := OMA.Eleven37Terminal.raw_terminal (show a=8*(a/8) by omega) shp pp
    (pp.odd_of_ne_two (by omega)) rp ordinary seed
  have bigR := bounds.2.2.1
  obtain ⟨_,st⟩ := OMA.FortySevenRestore863.live_from_h4 pr bal unused budget
  have mem := OMA.FortySevenSupply.seed_member st rp (by omega) seed
  obtain ⟨ij,hij,first⟩ := OMA.FortySeven.stems_from_h4 ha pr bal unused budget
  have lower : 60 < ij.1 := by
    rcases prof with eq|eq
    · rw [eq] at hij
      change ij∈[(61,71),(61,73),(71,73)] at hij
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hij
      rcases hij with rfl|rfl|rfl <;> decide
    · rw [eq] at hij
      have same : ij=(61,73) := by simpa only [OMA.FortySeven.stems,List.mem_singleton] using hij
      rw [same]
      decide
  have context := context_of_profiles st prof (fun q hq => lower.trans_le (first.2.1 q hq))
    (fun q hq => (pr q hq).2.2.2)
  have no863 : p≠863 := fun eq => OMA.FortySevenSupply.no_863 h8 pr bal unused budget (eq ▸ di)
  refine ⟨mem,?_⟩
  by_contra! cap
  have listed := membership_below_million context mem pp floor no863 bounds.1 cap
  have pair := OMA.FortySevenSupply.only_2029_from_fifteen listed pp floor bounds.1 shape seed
  exact OMA.Eleven47Index.no_2029 h8 ha pr bal unused budget (pair.2 ▸ di)

/-- The largest ordinary prime in the raw support can only be supplied by the seed. -/
theorem maximum_divides_seed {a : ℕ} {R : Finset ℕ} (pr : ∀q∈R,Allowed q)
    (bal : Balance a R) (ne : R.Nonempty) : R.max' ne∣2^a+1 := by
  classical
  let m := R.max' ne
  have mem : m∈R := R.max'_mem ne
  obtain ⟨low,prime,_,_⟩ := pr m mem
  have rhs := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) mem)
    (2^(a+1)*(3^5*257*37*31*47))
  have all : m∣(2^a+1)*2^27*(47+1)*(∏t∈R,(t+1)) := by
    rw [bal]
    exact rhs
  change m∣2^a+1
  by_contra nonseed
  have no2 : ¬m∣2^27 := by
    intro d
    have lim := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow d)
    omega
  have no48 : ¬m∣47+1 := by
    intro d
    have lim := Nat.le_of_dvd (by decide : 0<47+1) d
    have eq : m=48 := by omega
    exact (by decide : ¬Nat.Prime 48) (eq ▸ prime)
  have tail := (prime.dvd_mul.mp all).resolve_left (fun h =>
    (prime.dvd_mul.mp h).elim (fun left => (prime.dvd_mul.mp left).elim nonseed no2) no48)
  obtain ⟨q,hq,dq⟩ := (prime.prime.dvd_finsetProd_iff (fun t : ℕ => t+1)).mp tail
  have le : q ≤ m := R.le_max' q hq
  obtain ⟨j,dj⟩ := dq
  obtain ⟨_,pq,nq,_⟩ := pr q hq
  obtain ⟨s,qs⟩ := pq.odd_of_ne_two nq
  obtain ⟨t,mt⟩ := prime.odd_of_ne_two (by omega)
  have jlarge : 2 ≤ j := by
    by_contra small
    obtain zero|one := (show j=0 ∨ j=1 by omega)
    · simp [zero] at dj
    · simp [one] at dj
      omega
  have bound := Nat.mul_le_mul_left m jlarge
  omega

/-- Both large profiles therefore contain an actual remaining prime above the threshold. -/
theorem raw_has_large_seed_member {a p : ℕ} {R : Finset ℕ} (h8 : a%16=8) (sieve : Sieve a)
    (pr : ∀q∈R,Allowed q) (bal : Balance a R) (unused : Unused R) (budget : Budget R)
    (prof : encode (partition (insert 31 (insert 47 R)))=[2,1,1,1] ∨
      encode (partition (insert 31 (insert 47 R)))=[1,1,1,1,1])
    (pp : p.Prime) (shape : a=8*p ∨ a=8*p^2) :
    ∃r∈R, r.Prime ∧ r∣2^a+1 ∧ 1000000 < r := by
  classical
  have ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact (by decide +kernel : ¬Budget (∅:Finset ℕ)) budget)
  let r := R.max' ne
  have hr : r∈R := R.max'_mem ne
  have good := pr r hr
  have ordinary : r≠257 := fun eq => good.2.2.2 (by simp [eq])
  have seed : r∣2^a+1 := maximum_divides_seed pr bal ne
  exact ⟨r,hr,good.2.1,seed,(raw_seed_above_million h8 sieve pr bal unused budget prof pp shape
    good.2.1 ordinary seed).2⟩

end OMA.FortySevenMillion

#print axioms OMA.FortySevenMillion.membership_below_million
#print axioms OMA.FortySevenMillion.raw_seed_above_million
#print axioms OMA.FortySevenMillion.raw_has_large_seed_member
