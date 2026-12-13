import Kpz.Profile.ScatterGaugeDifference

/-!
# Combining bounds in a moving frame

Products give sums of differentiated packets. The constants in the
normalised estimates may be increased and add across such sums.
-/

noncomputable section
open Set

namespace Kpz.Profile.Gauge

variable {C D R : ℝ} {I : Set ℝ} {m : ℕ} {f g : ℝ → ℝ}

theorem Controlled.mono (h : Controlled R C I m f) (hR : 0 ≤ R) (hC : C ≤ D) :
    Controlled R D I m f := by
  induction m generalizing f with
  | zero => exact fun x hx => (h x hx).trans hC
  | succ m ih =>
    obtain ⟨u,e,hu,he,hd⟩ := h
    exact ⟨u,e,ih hu,(fun x hx => (he x hx).trans (div_le_div_of_nonneg_right hC hR)),hd⟩

theorem Controlled.add (hf : Controlled R C I m f) (hg : Controlled R D I m g) :
    Controlled R (C+D) I m (fun x => f x + g x) := by
  induction m generalizing f g with
  | zero => exact fun x hx => (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))
  | succ m ih =>
    obtain ⟨u,e,hu,he,hf⟩ := hf
    obtain ⟨v,a,hv,ha,hg⟩ := hg
    refine ⟨fun x => u x + v x,fun x => e x + a x,ih hu hv,?_,?_⟩
    · intro x hx
      rw [add_div]
      exact (abs_add_le _ _).trans (add_le_add (he x hx) (ha x hx))
    · intro x hx
      rw [mul_add,add_add_add_comm]
      exact (hf x hx).add (hg x hx)

end Kpz.Profile.Gauge
