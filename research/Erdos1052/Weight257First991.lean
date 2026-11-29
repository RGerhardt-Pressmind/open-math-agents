import Weight257Dyadic991
import Weight257Index391

/-! # Index restrictions from the literal 991 branch of #53043 -/

namespace OMA.Weight257.Allocations991

def possible2000 : Finset (ℕ×(ℕ×ℕ)) :=
  {(569,11,1783), (845,5,19), (889,0,1), (933,21,1783*991),
   (1209,15,19*991), (1253,10,991), (1458,11,1783), (1600,26,33572107), (1778,0,1)}

theorem index_from_residual {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (h8 : a%16=8) (da : (257^j : ℕ).log2 ≤ a) (large : 488 ≤ a)
    (pos : 0<e) (div : 1024∣e) (je : j≤e) (wm : w∈blocks)
    (dis : Disjoint U V) (off991 : 991∉U∪V) (off1783 : 1783∉U∪V) (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(26-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏p∈V,p)) :
    569≤j ∧ (j≤2000 → (j,w)∈possible2000) := by
  obtain ⟨X,Y,uv,five,xp,yp,xb,yb⟩ := restore wm dis off991 off1783 pr binary odd
  have low : 391≤j := by
    by_contra! small
    have re := OMA.Weight257QuotaForest.registered_before_391 j small a X h8 da xp
      ⟨e,e-j,Y,pos,even_iff_two_dvd.mpr ((by decide : 2∣1024).trans div),
       by omega,uv,five,yp,yb⟩ xb
    split at re <;> omega
  have fit := of_balances da je wm
    (fun p m => (pr p (Finset.mem_union_left V m)).2.pos)
    (fun p m => (pr p (Finset.mem_union_right U m)).2.pos) binary odd
  have tab : ∀ z∈choices2000, 391≤z.1 → 569≤z.1 ∧ z∈possible2000 := by decide +kernel
  by_cases small : j≤2000
  · obtain ⟨cut,record⟩ := tab (j,w) (allocations2000 (by omega) small fit) low
    exact ⟨cut,fun _ => record⟩
  · exact ⟨by omega,fun h => (small h).elim⟩

end OMA.Weight257.Allocations991

#print axioms OMA.Weight257.Allocations991.index_from_residual
