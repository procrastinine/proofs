import Kpz.ThermalVertex.Rescale
import Kpz.ThermalCurrent.VertexTrainPhysical

/-!
# A spectral graph with absorption at zero rapidity

The graph labels specify the scattering matrix and the sector
supersolution specifies the absorption scale at zero rapidity. At
that rapidity the thermal register is fresh, and it is also fresh at
all but finitely many other rapidities. The train identity holds on
the whole real axis.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

open Filter Kpz.ThermalRegister

variable [Nonempty α] {S : Kpz.LaxFamily.Setting N d}

/-- The data for one register, with an explicit bound M on the
expected number of fresh sites needed to reach the scalar sector. -/
structure AbsorbingGraph (S : Kpz.LaxFamily.Setting N d) (A : Rep S.𝔤 α) where
  Sec : LaxData.Sectors A.T
  J : Type
  [fin : Fintype J]
  P : PairSpectrum A S.V J
  root : J
  z : ℝ → J → ℂ
  labels : P.Labels root z
  M : ℝ
  absorption : ThermalRegister.Absorbs (A := A) Sec (spectralGate labels 0) M

attribute [instance] AbsorbingGraph.fin

namespace AbsorbingGraph

variable {A : Rep S.𝔤 α} (X : AbsorbingGraph S A)

def gate (u : ℝ) : Gate α d := spectralGate X.labels u

theorem intertwines (u : ℝ) : GateAt A S.V u (X.gate u).R :=
  spectral_intertwines X.labels u

theorem rotates (u : ℝ) : Rotates (X.gate u) A S.V := spectral_rotates X.labels u

variable [NeZero d] {η : Bond d} {σ : ℝ} {y : Fin N → ℝ}

theorem train (he : η.h = toCfg S.h) (hy : y ≠ 0)
    (ht : Test S.V S.h σ (S.V.act y)) (u : ℝ) : Nonempty (Train η (X.gate u)) :=
  spectral_train_of_test he S.h_inv hy ht X.labels u

theorem absorbs : (X.gate 0).Absorbs (Real.sqrt 2) (Real.log 2 / 2) (2*X.M+1) := by
  obtain ⟨_,m,hz,hm,hs,hb⟩ := X.absorption
  exact absorbs_of_supersolution X.Sec (X.gate 0) (D := S.V.T)
    (fun b => (X.rotates 0 b).eq) m hz hm hs hb

theorem fresh_zero (η : Bond d) (β : ℝ) : Fresh η β (X.gate 0) := by
  have hM : 1 ≤ X.M := X.absorption.1
  exact fresh_of_absorbs η β X.absorbs (half_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)))
    (by positivity)

theorem fresh : ∀ᶠ u : ℝ in cofinite, ∀ (η : Bond d) (β : ℝ), Fresh η β (X.gate u) :=
  spectral_fresh X.labels X.absorption

theorem input (he : η.h = toCfg S.h) (hv : S.V.act v ≠ 0)
    (ha : 0 < A.cT) (u : ℝ) : Nonempty (SpinInput η S.V v A (X.gate u)) :=
  ⟨⟨S.h,he,S.h_inv,X.rotates u,X.Sec,ha,fun h => hv (by rw [h,S.V.act_zero])⟩⟩

end AbsorbingGraph
end Kpz.ThermalVertex
