import Kpz.ThermalPressure.KernelSine

/-!
# Translated charges

A translate of a local vector is local, with the support enlarged by the
length of the translation and the same norm.
-/

noncomputable section

open Kpz.Setting Kpz.ThermalTransport

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} [NeZero d]

lemma supported_translate {v : Loc d} {r : ℕ} (hv : Supported v r) (m : ℤ) :
    Supported (translate m v) (r + m.natAbs) := by
  have h := Sh_mem_HL hv m
  refine HL_mono ?_ h
  intro x hx
  simp only [Iv,Set.mem_ofPred_eq] at hx ⊢
  have h₁ := le_abs_self m
  have h₂ := neg_abs_le m
  push_cast at hx ⊢
  omega

lemma norm_translate (v : Loc d) (m : ℤ) : ‖translate m v‖ = ‖v‖ := by
  change ‖Sh m (v : Hs d)‖ = ‖(v : Hs d)‖
  exact (Sh m).norm_map _

end Kpz.ThermalPressure.Kernel
