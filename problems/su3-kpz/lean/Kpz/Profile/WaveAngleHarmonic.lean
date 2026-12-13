import Kpz.Profile.WaveAngleRows
import Kpz.Profile.WaveAngleTest
import Kpz.Profile.JetTest

/-!
# Harmonic tests on the physical spectral fibres

Testing the lifted phase uses the same bounded observable for every
row. A quadratic estimate on the complex row, at the fixed momentum
under consideration, justifies integrating that lift and applying
the strip mean-value formula to the result.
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


variable [IsMarkovKernel κ] {k B t : ℝ} {i : RowIndex d} {w : ℂ}

omit [IsMarkovKernel κ] in
theorem measurable_fibre (k : ℝ) (i : RowIndex d) :
    Measurable (Function.uncurry fun z => A.F (k,z) i) := by
  let g := fun p : (ℝ × Ω) × (RowIndex d × ℂ) => A.F p.1 p.2.1 p.2.2
  have hg : Measurable g := A.measurable
  have h : Measurable (fun p : Ω × ℂ => ((k,p.1),i,p.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  exact hg.comp h

def RowEnergy (k : ℝ) (i : RowIndex d) (B : ℝ) :=
  Angle.EnergyBound (κ k) (fun z => A.F (k,z) i) ((i.2:ℝ)+1) B

theorem lift_growth (he : A.RowEnergy k i B) (hB : 0 ≤ B) (hw : |w.im| ≤ t/2)
    (ht : t < 1) :
    Integrable (fun z => A.θ (k,z) i w) (κ k) ∧
    ∫ z, ‖A.θ (k,z) i w‖ ∂κ k ≤ Angle.growthBound B ((i.2:ℝ)+1) t * exp |w.re| :=
  Angle.exponential_moment (f := fun z => A.F (k,z) i) (fun z => A.phase i (k,z))
    (A.measurable_fibre k i) he (by simp) hB hw ht

theorem test_growth (he : A.RowEnergy k i B) (hB : 0 ≤ B) (Z : Jet.Test Ω)
    (hw : |w.im| ≤ t/2) (ht : t < 1) :
    Integrable (fun z => (Z.z z:ℂ) * A.θ (k,z) i w) (κ k) ∧
      ‖∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k‖ ≤
        Angle.growthBound B ((i.2:ℝ)+1) t * exp |w.re| := by
  obtain ⟨hi,h⟩ := Angle.test_moment (f := fun z => A.F (k,z) i)
    (fun z => A.phase i (k,z)) (A.measurable_fibre k i) he (by simp) hB Z.measurable Z.bound hw ht
  exact ⟨hi,(norm_integral_le_integral_norm _).trans h⟩

theorem test_analytic (he : A.RowEnergy k i B) (hB : 0 ≤ B) (Z : Jet.Test Ω) :
    AnalyticOnNhd ℂ (fun w => ∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k) strip :=
  Angle.test_analytic (f := fun z => A.F (k,z) i) (fun z => A.phase i (k,z))
    (A.measurable_fibre k i) he (by simp) hB Z.measurable Z.bound

end Continuation
end JointRows
end Kpz.Profile.Cut
