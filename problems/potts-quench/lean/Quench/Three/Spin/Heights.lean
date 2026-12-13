module

public import Quench.Three.Spin.Limits

/-!
# Energies and angular frequencies above the three-state vacuum
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

theorem energy_eq (a : Label) :
    energy a = (a.left:ℝ)+a.right+((number a.family:ℝ)+1)/15 := by
  rw [energy,Label.rate,Label.height]
  push_cast
  have hπ := Real.pi_pos
  field_simp
  ring

theorem energy_origin : energy origin = 0 := by simp [energy,origin_rate]

theorem spin_origin : origin.spin = 0 := by simp [origin,Label.spin]

theorem cone (a : Label) : |(a.spin:ℝ)| ≤ energy a := by
  rw [energy_eq,Label.spin]
  push_cast
  have hl : -1 ≤ (number a.family:ℝ) := by
    generalize a.family = i
    fin_cases i <;> norm_num [number]
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.left,Nat.cast_nonneg (α := ℝ) a.right]

theorem energy_nonneg (a : Label) : 0 ≤ energy a := (abs_nonneg _).trans (cone a)

theorem energy_gap {a : Label} (ha : a ≠ origin) : 2/15 ≤ energy a := by
  rw [energy_eq]
  obtain ⟨i,m,k⟩ := a
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hk := Nat.cast_nonneg (α := ℝ) k
  fin_cases i <;> norm_num [number,origin] at ha ⊢ <;> try linarith
  have h : (1:ℝ) ≤ m+k := by exact_mod_cast (show 1 ≤ m+k by omega)
  linarith

end Quench.Potts.Three.Magnetic
end
