module

public import Kpz.Profile.WavePainleveEnclosure
public import Kpz.Profile.WavePainleveUnion
public import Kpz.Profile.WavePainleveIntegral

/-!
# From the finite checks to the real integral

The common scalar table runs from −144 to 48. Its entry at position
184 starts the integration interval. The last coupled piece ends at
36. After decoding just one integer at this endpoint, the only term
to subtract is a rational polynomial in the spatial argument.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

def decoded (z : Six ℤ) := (z.map (4*·)).map (fun x : ℤ => (x:ℝ)/unitScale)

lemma read_tangent (b Y : ℤ) (q : Jet) (z : Six ℤ) :
    (readRow (tangent b Y q z)).x = decoded z := rfl

theorem from_panels {b Y : ℤ} {last : Six ℤ} {es : List Entry}
    (hn : es.length = 176)
    (h : panels b Y last (-207) 176 (nodes.drop 184) es = true)
    (ht : Terminal (decoded last))
    (hl : (getLeft last es).v = 0 ∧ (getLeft last es).j = 0) :
    ∃ p, Test b (Y/(unitScale:ℝ)) curve p ∧ (p 36).x = decoded last := by
  obtain ⟨hc,hf⟩ := after_drop (c:= -575) (us:=nodes)
    (by rw [nodes_length];norm_num) nodes_checked (by rw [nodes_length]; decide : 184 ≤ nodes.length)
  have he : (-575:ℤ)+2*(↑(184:ℕ):ℤ) = -207 := by decide
  rw [he] at hc hf
  have hm : (-207:ℤ) + 2*((nodes.drop 184).length:ℤ) = 193 := by
    rw [List.length_drop,nodes_length]
    decide
  have hn' : es ≠ [] := by intro hx; rw [hx] at hn; exact absurd hn (by decide)
  obtain ⟨p,hs,h₁,h₂⟩ := solve_panels (es:=es) (last:=last) (b:=b) (Y:=Y)
    hm hc hn' (by rw [hn];exact h)
  have hi : knot (-207) = -52 := by norm_num [knot]
  have hj : knot ((-207:ℤ)+2*(es.length:ℤ)) = 36 := by rw [hn];norm_num [knot]
  rw [hi,hj] at hs
  rw [hi] at h₁ hf
  rw [hj] at h₂
  have hw : (p 36).x = decoded last := by rw [h₂,read_tangent]
  have hv : (p (-52)).x = decoded (getLeft last es) := by rw [h₁,read_tangent]
  refine ⟨p,⟨hs.replace (fun s h' => (hf s h'.1).symm),hw.symm ▸ ht,?_,?_⟩,hw⟩
  · rw [hv]
    simp [decoded,Six.map,hl.1]
  rw [hv]
  simp [decoded,Six.map,hl.2]

theorem ReferenceIntegral.table {b y a : ℝ} {B Y : ℤ} {last : Six ℤ} {es : List Entry}
    (hr : ReferenceIntegral b y a) (hy : y ∈ Icc (0:ℝ) 2.31)
    (hn : es.length = 176)
    (h : panels B Y last (-207) 176 (nodes.drop 184) es = true)
    (hb : (B:ℝ) = b) (he : Y/(unitScale:ℝ) = y)
    (ht : Terminal (decoded last))
    (hl : (getLeft last es).v = 0 ∧ (getLeft last es).j = 0) :
    |a - ((decoded last).j - (36-y^2)^2/2)| ≤ 1/10^13 := by
  obtain ⟨p,hp,hp'⟩ := from_panels hn h ht hl
  rw [hb,he] at hp
  have hv := hr.certify hy curve_verified hp
  rwa [hp'] at hv

end Kpz.Profile.Painleve
