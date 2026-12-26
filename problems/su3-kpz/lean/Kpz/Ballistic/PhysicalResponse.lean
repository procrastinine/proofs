import Kpz.Ballistic.ScaledRegister

/-!
# Response of the physical end spin

A one-dimensional register recovers the differentiability of each
end expectation. Linearity in the observable then lets us recombine
the component derivatives in any chosen spin direction.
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

open Kpz.ThermalOrder.Boundary (vary vary_admissible commute_of_bracket)
open Kpz.ThermalDefect
variable [NeZero d] {η : Bond d} {β : ℝ} {ψ Q : One d}

def physical (η : Bond d) (β : ℝ) (ψ Q B : One d) (t : ℝ) :=
  Kpz.ThermalOrder.endMean η β (vary ψ Q t) B

lemma physical_diff (hc : Commute ψ Q) (hp : Admissible η ψ) (hq : Admissible η Q)
    (β : ℝ) (B : One d) : DifferentiableAt ℝ (physical η β ψ Q B) 0 := by
  let O : Matrix Unit Unit ℂ := 0
  have ho : Oᴴ = O := conjTranspose_zero
  have he : physical η β ψ Q B = independent η β O ψ O Q
      (fun _ : Unit => 1) (fun _ => B) := by
    funext t
    simp only [independent,Fintype.sum_unique,physical,O,smul_zero,add_zero,neg_zero,
      gibbs_one _ _ conjTranspose_zero,one_mul]
  rw [he,← detached_mean ho ho hp hq,endMean_eq η β O hp.herm]
  exact ((detached_conserved ho ho (.refl O) hc hp hq β).hasDerivAt _).differentiableAt

lemma physical_linear (hp : Admissible η ψ) (hq : Admissible η Q)
    (β : ℝ) (V : Rep 𝔤 (Fin d)) (w : Fin N → ℝ) (t : ℝ) :
    physical η β ψ Q (V.act w) t =
      ∑ b, (w b:ℂ) * physical η β ψ Q (V.T b) t := by
  have ha := vary_admissible hp hq t
  refine tendsto_nhds_unique (physical_limit ha β (V.act w)) ?_
  refine (tendsto_finsetSum (univ : Finset (Fin N)) fun b _ =>
    (physical_limit ha β (V.T b)).const_mul (w b:ℂ)).congr fun n => ?_
  rw [Rep.act,Kpz.Lax.loc_sum,gibbs_sum]
  simp only [Kpz.Lax.loc_smul,gibbs_smul]

lemma physical_deriv (hc : Commute ψ Q) (hp : Admissible η ψ) (hq : Admissible η Q)
    (β : ℝ) (V : Rep 𝔤 (Fin d)) (w : Fin N → ℝ) :
    HasDerivAt (physical η β ψ Q (V.act w))
      (∑ b, (w b:ℂ) * deriv (physical η β ψ Q (V.T b)) 0) 0 := by
  rw [funext (physical_linear hp hq β V w)]
  exact HasDerivAt.fun_sum fun b _ =>
    ((physical_diff hc hp hq β (V.T b)).hasDerivAt.const_mul (w b:ℂ))

end Gaps

end Kpz.Ballistic
