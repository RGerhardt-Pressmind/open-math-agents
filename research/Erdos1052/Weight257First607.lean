import Weight257Dyadic607
import Weight257Index391

/-! # Index restrictions from the literal 607 branch of #53043 -/

namespace OMA.Weight257.Allocations607

theorem index_from_residual {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (h8 : a%16=8) (da : (257^j : ℕ).log2 ≤ a) (large : 488 ≤ a)
    (pos : 0<e) (div : 1024∣e) (je : j≤e) (wm : w∈blocks)
    (dis : Disjoint U V) (off : 607∉U∪V) (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) :
    391≤j ∧ (j≤1000 → (j,w)∈first_pairs) := by
  obtain ⟨X,Y,uv,five,xp,yp,xb,yb⟩ := restore wm dis off pr binary odd
  have low : 391≤j := by
    by_contra! small
    have re := OMA.Weight257QuotaForest.registered_before_391 j small a X h8 da xp
      ⟨e,e-j,Y,pos,even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div),
       by omega,uv,five,yp,yb⟩ xb
    split at re <;> omega
  refine ⟨low,fun max => first_allocations low max (of_balances da je wm ?_ ?_ binary odd)⟩
  · intro p m
    have := (pr p (Finset.mem_union_left V m)).1
    omega
  · intro p m
    have := (pr p (Finset.mem_union_right U m)).1
    omega

end OMA.Weight257.Allocations607

#print axioms OMA.Weight257.Allocations607.index_from_residual
