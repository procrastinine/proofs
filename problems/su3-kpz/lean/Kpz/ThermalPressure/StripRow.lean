import Kpz.ThermalPressure.StripWeight

/-!
# Uniform recovery of the rapidity contact at every auxiliary rectangle
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet Set ThermalHierarchy
open ThermalState.Fusion (realPart)

variable {F P : Family d} {J : ℂ} {site : RowIndex d} {r : ℕ} {c : Flows}

theorem KernelIdentity.recover (h : KernelIdentity site P F c r) (hw : WeightLaw P F r J) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (1/2:ℝ) 1, ∀ {C : ℝ} {f : ℂ → ℂ},
      Strip.Bounds f t C → ∀ {A B : ℝ}, LinearTest (Strip.sides f t) A →
      LinearTest (fun x : ℝ => (f x).re) B → ∀ i,
      |(∫ x, realPart (normalizedWeight F r) i x * (Strip.sides f t x - 2*(f x).re)) -
        (∫ x : ℝ, regularDrift P F r i x*(f x).re) -
          (if i = site then observation c r f else 0)| ≤ D*(1-t)*A := by
  let U := normalizedWeight F r
  let G := hor (U-P*U) + ver (P*U)
  have hf : SmoothAxis U := (hw.smooth.jet _).smul _
  have hg : SmoothAxis (P * U) := fun i u => (hw.regular i u).mul (hf i u)
  obtain ⟨_,_,hi⟩ := hw.normalized.1.linear_moment hf (by omega)
  obtain ⟨M,hM,hm⟩ := hw.incoming.linear_moment (hf.incoming hg) (by omega)
  obtain ⟨D,hD,hd⟩ := Reproduces.recover c r
  refine ⟨D*(M+1),by positivity,fun t ht C f hb A B ha hl i => ?_⟩
  have hz : regularDrift P F r i = fun x => realPart G i x - 2*realPart U i x := by
    funext x
    simp [regularDrift,greenDrift,sub_mul,one_mul,ThermalState.Fusion.realPart,G,U]
  rw [hz]
  have hv := ha.nonneg
  have ht' := sub_nonneg.mpr ht.2
  refine (hd t ht hb ha hl (hi i).1 (hm i).1 (i = site) (h i)).trans ?_
  rw [show D*(M+1)*(1-t)*A = D*(1-t)*A*(M+1) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add (hm i).2
    (by split <;> norm_num)) (by positivity)

end Kpz.ThermalPressure
