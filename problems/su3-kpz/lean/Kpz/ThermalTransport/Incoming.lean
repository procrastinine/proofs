import Kpz.ThermalTransport.SweepPairing
import Kpz.ThermalTransport.StackTrain
import Kpz.ThermalCurrent.VertexContract

/-!
# Density of the incoming register

Moving a sweep through a free Gibbs density costs only two boundary
terms. After contraction this gives an operator norm estimate relative
to the normalized trace on the register, uniform even in the size of
a stack of registers.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d n m : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (η : Bond d) (β : ℝ) (R : Gate α d)

/-- Register density after a free chain of length n+1, relative to the
normalized trace. -/
def incomingDensity (n : ℕ) : Matrix α α ℂ :=
  contract (freeState η β (n+1)) (imaginary (free η α n) β R.Ug * R.Ugᴴ)

omit [Nonempty α] in
theorem incoming_density (n : ℕ) (Q : Matrix α α ℂ) :
    ntr (contract (freeState η β (n+1)) (registerSweep R Q (n+1))) =
      ntr (incomingDensity η β R n * Q) := by
  rw [incomingDensity,← contract_right,contract_ntr,contract_ntr,freeState_eval,freeState_eval,
    ← gibbs_joint,← gibbs_joint,registerSweep]
  rw [gibbs,gibbs,imaginary,← Matrix.mul_assoc _ _ R.Ug,Matrix.trace_mul_comm _ R.Ug,free]
  simp only [← Matrix.mul_assoc,weight_mul_neg,Matrix.one_mul]

theorem incoming_norm {η : Bond d} {R : Gate α d} (T : Train η R) (n : ℕ) :
    ‖incomingDensity η β R n - 1‖ ≤ Real.exp (trainRate η β * T.B) - 1 := by
  let P := freeState η β (n+1)
  let U := R.Ug (r := n+1)
  have hn : ntr P = 1 := freeState_normalized _ _ _
  have he : contract P (1 : Joint α d (n+1)) = 1 := by
    rw [← map_one (auxHom α _),contract_aux,hn,one_smul]
  have hU : ‖U‖ = 1 := norm_unitary R.Ug_unitary.1
  have hd := slide_diff η β hU (T.slide n) (T.local_term n false) (T.local_term n true)
  rw [incomingDensity,← he,← map_sub,show imaginary (free η α n) β U * Uᴴ - 1 =
    (imaginary (free η α n) β U - U) * Uᴴ by rw [Matrix.sub_mul,show U*Uᴴ=1 from R.Ug_unitary.2]]
  refine (contract_norm (freeState_nonnegative _ _ _) hn _).trans ((norm_mul_le ..).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose,hU,mul_one]
  exact hd

def averagedSweep (ρ : Matrix α α ℂ) (Y : Obs d m) :=
  ptrA (auxHom α _ ρ * swept R Y)

theorem averaged_front (ρ : Matrix α α ℂ) (Y : Obs d m) (n : ℕ) :
    averagedSweep R ρ (front m n Y) = front m n (averagedSweep R ρ Y) := by
  rw [averagedSweep,averagedSweep,swept_front,front,← ptrA_pad,
    pad_mul _ _ (by omega : 0+m ≤ m+n),pad_aux]

theorem incoming_replace (D X Y : Obs d m) (n : ℕ) :
    ntr (tensor (freeState η β (n+1)) D * ((back (n+1) m X)ᴴ * R.TcU (back (n+1) m Y))) =
    ntr (tensor (freeState η β (n+1)) D * ((back (n+1) m X)ᴴ *
      back (n+1) m (averagedSweep R (incomingDensity η β R n) Y))) := by
  rw [incoming_test,incoming_density,← contract_left,contract_ntr,
    ← Matrix.mul_assoc _ (siteHom _ _ _),aux_site_comm,Matrix.mul_assoc (siteHom _ _ _),
    ptrA_siteHom_mul,back,← Kpz.Experiment.pad_adjoint,← back_mul,
    tensor_back _ _ _ (freeState_normalized _ _ _)]
  rfl

end Kpz.ThermalTransport.Auxiliary
