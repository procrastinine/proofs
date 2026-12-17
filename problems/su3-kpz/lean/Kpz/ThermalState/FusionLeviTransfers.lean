import Kpz.ThermalState.FusionLeviWeights
import Kpz.ThermalState.FusionLeviRoots

/-!
# Bounds on the individual transfers

In the second highest-weight projection the two widths are interchanged.
Each reflected pair of letters therefore carries at most the smaller
width. All unpaired letters keep their weight in the highest product.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

open Kpz.Profile Kpz.Yangian

variable {s : ℕ} {μ : Fin d → ℂ}

def position (μ : Fin d → ℂ) (r : Axis d a b) : ℕ := ⌊(μ r.dst).re⌋₊

namespace Weight

variable (h : Weight a s μ w)

include h

lemma real (i : Fin d) : μ i = ((μ i).re : ℂ) := by
  simp [h.diag]

lemma real_eq (i : Fin d) : (μ i).re = Scatter.level a s i + count w i.val := by
  simp [h.diag]

lemma at_target (r : Axis d a b) : (μ r.dst).re = (count w r.dst.val : ℝ) := by
  rw [h.real_eq,Scatter.level,ite_eq_right (not_lt.mpr r.hi),zero_add]

lemma amount (r : Axis d a b) : position μ r = count w r.dst.val := by
  simp [position,h.at_target]

lemma width (r : Axis d a b) : count w r.val.val + position μ r = m := by
  rw [h.amount]
  exact h.pair (r:=⟨r.val.val,r.small⟩) r.lo

lemma bound {v : Cfg d (a*s)} (g : Weight b m μ v) (r : Axis d a b) :
    position μ r ≤ min s m := by
  let t : Axis d b a := ⟨r.val,r.small,r.lo,by have := r.property;omega⟩
  have he : t.dst = r.dst := by
    apply Fin.ext
    simp [Axis.dst,t,Nat.add_comm]
  have h₁ := g.width t
  have h₂ := h.width r
  have ht : position μ t = position μ r := by simp [position,he]
  omega

lemma at_source (r : Axis d a b) :
    (μ r.val).re = top a s b m r.val - position μ r := by
  rw [h.real_eq,top,show Scatter.level b m r.val = (m : ℝ) by simp [Scatter.level,r.small]]
  have he : (count w r.val.val : ℝ) + position μ r = m := by exact_mod_cast h.width r
  linarith

lemma unchanged (i : Fin d) (hl : ∀ r : Axis d a b, i ≠ r.val)
    (hr : ∀ r : Axis d a b, i ≠ r.dst) :
    (μ i).re = top a s b m i := by
  rw [h.real_eq,top]
  congr 1
  unfold Scatter.level
  by_cases ha : i.val < a
  · by_cases hb : i.val < b
    · have he : d ≤ a+b-1-i.val := by
        by_contra! ht
        exact hl ⟨i,ha,hb,by omega⟩ rfl
      have hp := h.pair (r:=⟨i.val,hb⟩) ha
      change count w i.val + count w (a+b-1-i.val) = m at hp
      rw [count_large w he,add_zero] at hp
      rw [ite_eq_left hb,hp]
    rw [ite_eq_right hb,h.absent (Or.inl ⟨ha,not_lt.mp hb⟩),Nat.cast_zero]
  by_cases hb : i.val < b
  · let r : Fin b := ⟨a+b-1-i.val,by omega⟩
    have hp := h.full (r:=r) (by dsimp [r];omega)
    rw [show a+b-1-r.val = i.val by dsimp [r];omega] at hp
    rw [ite_eq_left hb,hp]
  have he : a+b ≤ i.val := by
    by_contra! ht
    let r : Axis d a b := ⟨⟨a+b-1-i.val,by omega⟩,by dsimp;omega⟩
    exact hr r (Fin.ext (by dsimp [r,Axis.dst];omega))
  rw [ite_eq_right hb,h.absent (Or.inr he),Nat.cast_zero]

end Weight
end Levi
end Kpz.ThermalState.Fusion
