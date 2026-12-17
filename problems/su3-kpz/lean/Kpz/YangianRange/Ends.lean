import Kpz.YangianRange.Interval
import Kpz.Yangian.OpenCriterion

/-!
# Separate boundary terms

The two end operators may be viewed in larger endpoint intervals.
This makes the property stable under linear combinations. Their
joint squared trace norm becomes constant when the supports separate.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

namespace Ends

variable {Y Z : ∀ L, Obs d L}

lemma enlarge (h : Ends Y) :
    ∀ᶠ k in atTop, ∃ U W : Obs d k, ∀ᶠ L in atTop,
      Y L = padL d 0 L 0 k U + padL d 0 L (L-k) k W := by
  obtain ⟨m,U,W,h⟩ := h
  filter_upwards [eventually_ge_atTop m] with k hk
  refine ⟨padL d 0 k 0 m U,padL d 0 k (k-m) m W,?_⟩
  filter_upwards [h,eventually_ge_atTop k] with L hL hl
  rw [hL,pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),zero_add,
    show L-k+(k-m) = L-m by omega]

lemma zero : Ends (d:=d) (fun _ => 0) :=
  ⟨0,0,0,Eventually.of_forall fun _ => by rw [map_zero,map_zero,add_zero]⟩

lemma congr (hy : Ends Y) (h : ∀ᶠ L in atTop, Y L = Z L) : Ends Z := by
  obtain ⟨m,U,W,he⟩ := hy
  exact ⟨m,U,W,(h.and he).mono fun _ h => h.1.symm.trans h.2⟩

lemma add (hy : Ends Y) (hz : Ends Z) : Ends (fun L => Y L + Z L) := by
  obtain ⟨k,⟨U,W,h⟩,⟨A,B,g⟩⟩ := (hy.enlarge.and hz.enlarge).exists
  refine ⟨k,U+A,W+B,?_⟩
  filter_upwards [h,g] with L hL gL
  rw [hL,gL,map_add,map_add]
  abel

lemma sub (hy : Ends Y) (hz : Ends Z) : Ends (fun L => Y L - Z L) := by
  obtain ⟨k,⟨U,W,h⟩,⟨A,B,g⟩⟩ := (hy.enlarge.and hz.enlarge).exists
  refine ⟨k,U-A,W-B,?_⟩
  filter_upwards [h,g] with L hL gL
  rw [hL,gL,map_sub,map_sub]
  abel

lemma smul (hy : Ends Y) (z : ℂ) : Ends (fun L => z • Y L) := by
  obtain ⟨k,U,W,h⟩ := hy
  refine ⟨k,z • U,z • W,?_⟩
  filter_upwards [h] with L hL
  rw [hL,smul_add,map_smul,map_smul]

lemma eventually_fixed (hy : Ends Y) : ∃ C : ℝ, ∀ᶠ L in atTop, ms (Y L) = C := by
  obtain ⟨k,U,W,h⟩ := hy
  refine ⟨ms U + ms W + 2*(ntr Uᴴ * ntr W).re,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*k)] with L hL hl
  have h₁ : Before (L-k) (padL d 0 L 0 k Uᴴ) := (pad_before _).weaken (by omega)
  rw [hL,ms_add,ms_pad (by omega),ms_pad (by omega),← Kpz.Experiment.pad_adjoint,
    ntr_separate h₁ (pad_after W),ntr_pad (by omega),ntr_pad (by omega)]

lemma small (hy : Ends Y) : Small (fun L => ms (Y L)) := by
  obtain ⟨_,h⟩ := hy.eventually_fixed
  exact small_of_eventually_const h

lemma bounded (hy : Ends Y) : ∃ C : ℝ, ∀ᶠ L in atTop, ‖Y L‖ ≤ C := by
  obtain ⟨k,U,W,h⟩ := hy
  refine ⟨‖U‖ + ‖W‖,?_⟩
  filter_upwards [h,eventually_ge_atTop k] with L hL hl
  rw [hL]
  exact (norm_add_le _ _).trans (add_le_add (Kpz.Experiment.norm_padL_le (by omega) _ _)
    (Kpz.Experiment.norm_padL_le (by omega) _ _))

end Ends
end Kpz.Yangian.Range
