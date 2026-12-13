module

public import Squeezing.GraphSpinBand
public import Squeezing.QuarticThermalPauli

@[expose] public section

/-!
# Interaction order bounds total-spin bandwidth
-/

noncomputable section
namespace Squeezing.GraphSpin
open ChainOperators QuarticThermal

variable {N d : ℕ} {A : Op N}

theorem word_band (w : List (Fin N × PauliAxis)) : Band w.length (word w) := by
  induction w with
  | nil => simpa only [word,List.map_nil,List.prod_nil,List.length_nil] using Band.one N
  | cons p w ih =>
    rw [List.length_cons,Nat.add_comm]
    simpa only [word,List.map_cons,List.prod_cons] using (Band.localOp (pauli p.2) p.1).mul ih

theorem order_band (h : Order d A) : Band d A := by
  unfold Order at h
  induction h using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨w,hw,rfl⟩ := ha
    exact (word_band w).mono hw
  | zero => exact Band.zero _ _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact ha.scalar c

end Squeezing.GraphSpin
