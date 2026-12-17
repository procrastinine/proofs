import Kpz.ThermalCurrent.VertexPowerFrame
import Kpz.ThermalVertex.RealCoupling

/-!
# Reality from two highest columns

For a single auxiliary width the Cartan and raising operators share
coordinates with the physical representation. Real structures on the
two highest-weight modules then fix both the coupling and a test spin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} [NeZero d] [NeZero n]
    {B : Rep S.𝔤 (Fin n)} {I J F : Type} [Fintype I] [Fintype J] [Fintype F] [Nonempty J]
    {U : RootBasis S.V I J} {R : RootBasis B I J}
    {P : PairSpectrum B S.V F} {wt : F → I → ℝ} {ν μ ρ : I → ℝ}
    {x : Matrix (Fin d) Unit ℂ} {a : Matrix (Fin n) Unit ℂ} {σ : ℝ} {y : Fin N → ℝ}

theorem graded_real_of_highest (h : RootFrame U ρ) (hx : U.HighestColumn μ x)
    (g : RootFrame R ρ) (ha : R.HighestColumn ν a) (D : P.HighestSectors R U.H U.E wt)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    GradedReal S B := by
  obtain ⟨W,hw⟩ := RealSpin.exists_of_highest hx S.cV_pos.ne'
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨w,hn,hq⟩ := hw.direction S.cV_pos.ne' j (h.faithful j)
  have hb := hw.bond S.cV_pos.ne' S.h_inv S.h_herm hy hσ ht hn hq
  obtain ⟨Z,hz⟩ := RealSpin.exists_of_highest ha g.positive.ne'
  exact ⟨w,Z,W,hn,hz.unitary,hw.unitary,hb,hq,hw.pair hz g.positive.ne' D⟩

end Kpz.ThermalCurrent
