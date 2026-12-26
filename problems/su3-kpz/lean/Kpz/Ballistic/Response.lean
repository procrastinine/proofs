import Kpz.Ballistic.MeanVector

/-!
# The derivative of the auxiliary spin

The response of a single component can be expressed as a covariance
between central charges. Cauchy–Schwarz and the variance bounds then
give a bound independent of the choice of representation except for
the logarithm of its dimension.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] (D : Generators 𝔤 α)

def field (p q : Fin N → ℝ) (b : Fin N) (t : ℝ) :=
  gibbs (-(D.act p + (t:ℂ) • D.act q)) 1 (D.T b)

lemma field_zero (b : Fin N) : field D p q b 0 = (polarization D p b:ℂ) := by
  simp [field,polarization_coe]

variable [Nonempty α]

lemma field_deriv (hq : q ∈ Drude.center 𝔤 p) (b : Fin N)
    {v : Fin N → ℝ} (he : ∀ w ∈ Drude.center 𝔤 p, v ⬝ᵥ w = w b) :
    HasDerivAt (field D p q b) (connected (-D.act p) 1 (D.act q) (D.act v)) 0 := by
  have h (t : ℝ) : field D p q b t = gibbs (-D.act (p + t • q)) 1 (D.act v) := by
    rw [← polarization_eval,he _ (polarization_vary D hq t),polarization_coe,
      D.act_add,D.act_smul,field]
  have hc : Commute (D.act p) (D.act q) :=
    D.commute (mem_centralizer.mp (Drude.center_le 𝔤 p hq))
  have heq : field D p q b = Tilt.mean (-D.act p) (D.act q) (D.act v) := by
    funext t
    rw [h,Tilt.mean,Kpz.ThermalHierarchy.tilt,D.act_add,D.act_smul,
      one_smul,neg_smul,Complex.coe_smul,neg_add]
  rw [heq]
  have hd := Tilt.derivative (H:=-D.act p) (by simp [D.act_herm]) (D.act_herm q)
    hc.neg_left (D.act v) 0
  rw [Tilt.first,Kpz.ThermalHierarchy.tilt,one_smul,neg_zero,zero_smul,add_zero] at hd
  exact hd


lemma field_diff (hq : q ∈ Drude.center 𝔤 p) (b : Fin N) :
    DifferentiableAt ℝ (field D p q b) 0 := by
  obtain ⟨v,_,he⟩ := component (Drude.center 𝔤 p) b
  exact (field_deriv D hq b he).differentiableAt

lemma response (hq : q ∈ Drude.center 𝔤 p) (b : Fin N)
    {v : Fin N → ℝ} (he : ∀ w ∈ Drude.center 𝔤 p, v ⬝ᵥ w = w b) :
    ‖deriv (field D p q b) 0‖ ≤
      deviation (-D.act p) 1 (D.act q) * deviation (-D.act p) 1 (D.act v) := by
  rw [(field_deriv D hq b he).deriv]
  have hc := deviation_cauchy (-D.act p) 1 (D.act q) (D.act v) (by simp [D.act_herm])
  rwa [covariance,D.act_herm] at hc

end Gaps
end Kpz.Ballistic
