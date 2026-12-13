module

public import Quench.Three.Fusion.Casimir
public import Quench.Potts.MomentumCone

/-!
# Arithmetic restrictions on the joint spectrum of energy and momentum

The integer momentum transfers the congruence from one chirality to
the other without changing the offset. A coarse cone estimate then
excludes all negative indices. This gives both chiral energies with
the same fractional part and a sharp cone in the limit.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {L : ∀ i, Level (N i)}
  {x p a : ℝ} {s : Prop}

/-- Here x and p are the limits of N times the gap and the principal
momentum. The indices m and n measure the two chiral energies above
a common fractional part. -/
def InTower (s : Prop) (x p : ℝ) :=
  ∃ a : ℝ, Offset s a ∧ ∃ m n : ℕ,
    x+p = 4*π*(a+m) ∧ x-p = 4*π*(a+n)

theorem InTower.cone (h : InTower s x p) : |p| ≤ x := by
  obtain ⟨a,ha,m,n,hm,hn⟩ := h
  have ha' := (offset_bounds ha).1
  apply abs_le.mpr
  constructor
  · linarith [show 0 ≤ 4*π*(a+m) by positivity]
  linarith [show 0 ≤ 4*π*(a+n) by positivity]

theorem InTower.charged (h : InTower s x p) (hs : ¬s) : 4*π/15+|p| ≤ x := by
  obtain ⟨a,ha,m,n,hm,hn⟩ := h
  have ha' := mul_le_mul_of_nonneg_left (offset_charged ha hs) pi_pos.le
  rw [← le_sub_iff_add_le',abs_le]
  constructor
  · linarith [show 0 ≤ π*m by positivity]
  linarith [show 0 ≤ π*n by positivity]

theorem InTower.integral (h : InTower s x p) :
    ∃ a : ℝ, Offset s a ∧ ∃ m n : ℕ,
      x = 2*π*(2*a+m+n) ∧ p = 2*π*((m:ℝ)-n) := by
  obtain ⟨a,ha,m,n,hm,hn⟩ := h
  exact ⟨a,ha,m,n,by linarith,by linarith⟩

theorem tower_of_offset (ha : Offset s a) (h : |p| ≤ x+1)
    (hp : ∃ k : ℤ, p = 2*π*k) (he : ∃ j : ℤ, x+p = 4*π*(a+j)) :
    InTower s x p := by
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk⟩ := hp
  have hj' : x-p = 4*π*(a+((j-k:ℤ):ℝ)) := by push_cast;linarith
  have hm := offset_nonnegative ha (by linarith [(abs_le.mp h).1]) hj
  have hn := offset_nonnegative ha (by linarith [(abs_le.mp h).2]) hj'
  refine ⟨a,ha,j.toNat,(j-k).toNat,?_,?_⟩
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hm]
    exact hj
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
  exact hj'

theorem tower [l.NeBot] (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N l atTop)
    (hx : Tendsto (fun i => (N i:ℝ)*(L i).gap (Ω i) ell) l (𝓝 x))
    (hp : Tendsto (fun i => (N i:ℝ)*(L i).momentum) l (𝓝 p))
    (hs : ∀ᶠ i in l, (L i).Neutral ↔ s) :
    InTower s x p := by
  let β := Factor.normalization ell_pos.le ell_upper
  have hv : Scaling β l L (x-2*π/15) p := by
    refine ⟨Factor.normalization_wide _ _,hn,?_,hp⟩
    refine (hx.sub (casimir Ω hn)).congr fun i => ?_
    rw [(L i).gap_eq (Ω i) β]
    change (N i:ℝ)*((L i).rate β-(Ω i).line.rate β) - -(N i:ℝ)*(Ω i).line.rate β = _
    ring
  obtain ⟨a,ha,j,hj⟩ := hv.offset (Factor.normalization_quadratic _ _) hs
  have hc := RowLine.momentum_limit (L := fun i => (L i).toRowLine)
    Ω hn ell_three ell_pos.le ell_upper hx hp
  rw [show (q Colour-1)/2=1 by norm_num [q,Colour]] at hc
  exact tower_of_offset ha hc (RowLine.momentum_integral (L := fun i => (L i).toRowLine) hp)
    ⟨j,by linarith⟩

end Quench.Potts.Three.Spectral
end
