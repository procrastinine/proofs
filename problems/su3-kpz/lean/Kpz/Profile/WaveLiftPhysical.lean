import Kpz.Profile.WaveLiftMoment
import Kpz.Profile.WaveSmearPhysical
import Kpz.Profile.ScatterPairedDistance

/-!
# The physical angular lift estimate

Crossing computes all distances in the family of cut vectors at a
fixed rapidity. The integrated commutator estimate on the finite
registers can therefore be applied directly to this Hilbert-space
family. The resulting moment bound gives both the angular loss and
the error in replacing the lifted angle by its sine.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


open Smear
open scoped Matrix.Norms.L2Operator

variable [IsMarkovKernel κ]

include A in
theorem cut_separation (hJ : J.Physical) (hq : trace q = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : RowIndex d) (u t : ℝ) (ht : t ∈ Ico (0:ℝ) 1),
      ‖cutDifference Q i u 0 t (by simp) (by rw [abs_of_nonneg ht.1]; exact ht.2.le)‖ ≤
        K * log (2*((i.2:ℝ)+1))^2 := by
  obtain ⟨C,hC,h⟩ := paired_distance S hS
  refine ⟨C*‖Q‖,by positivity,?_⟩
  intro i u t ht
  let R := exteriorRectangle (row_height i) (i.2+1)
  let f := fun x : Ico (0:ℝ) 1 => pairedCut Q i u x (interior_parameter x.2).le
  have he := h _ _ _ R (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u Q J.hermitian
    J.traceless (Hs d) f (fun x y => by
      rw [dist_eq_norm]
      exact A.mixed_distance hJ hq i u u (interior_parameter x.2) (interior_parameter y.2))
    ⟨t,ht⟩
  rw [dist_eq_norm,Nat.cast_succ] at he
  exact he.trans_eq (by ring)

theorem lift (hJ : J.Physical) (hq : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ k ∂brillouin, A.LiftBound C k := by
  obtain ⟨K,hK,h⟩ := A.cut_separation hJ hq
  obtain ⟨B,c,hB,hc,hc',hb⟩ := paired_moments hK J.traceless h
  exact A.lift_estimate hJ hq hc hc' hB hb

end Continuation
end JointRows
end Kpz.Profile.Cut
