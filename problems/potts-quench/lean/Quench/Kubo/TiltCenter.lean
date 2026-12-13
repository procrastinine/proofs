module

public import Quench.Kubo.MassTrace
public import Quench.Kubo.TiltBound

/-!
# Recentering a detector moment under a real preparation
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator Classical

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {X Y D : Matrix I I ℂ} {A M R : ℝ}

theorem BoundedTilt.mass_change (h : BoundedTilt (M*A) X Y (100*(M+1)))
    (hx : X.IsHermitian) (ha : massTrace X = A) (hm : 0 < M) :
    |massTrace (X+Y) - A| ≤ A/100 := by
  subst A
  have hp := massTrace_pos hx
  have hh := h.change (mul_pos hm hp) (z := 1) (by rw [norm_one];linarith)
  rw [traceMoment,one_smul,norm_one,mul_one,massTrace_eq (hx.add h.1),massTrace_eq hx,
    ← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_of_nonneg hp.le] at hh
  refine hh.trans_eq ?_
  field_simp

theorem BoundedTilt.recenter {B : ℝ} (hd : BoundedTilt A X D R)
    (hb : 0 < B) (he : A ≤ B) (h₁ : X + (2:ℝ) • Y ∈ traceCap I B) :
    BoundedTilt B (X+Y) D (R/2) := by
  refine ⟨hd.1,fun t ht => ?_⟩
  have h₂ := hd.2 (2*t) (by rw [abs_mul,abs_of_pos zero_lt_two];linarith)
  have h₃ : X + (2*t) • D ∈ traceCap I B := ⟨h₂.1,h₂.2.trans he⟩
  convert traceCap_convex I hb h₁ h₃ (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num) using 1
  module

end Quench.Potts.Kubo
end
