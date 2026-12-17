import Kpz.ThermalPressure.LazyGap
import Kpz.Profile.ScatterPairedGap
import Kpz.Profile.WaveContactSharp

/-!
# Quadratic auxiliary tensors in an individual spin direction
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Finset
open Kpz.Profile.Scatter.Recovery

variable {S Z X : Tensor α d} {ρ L : ℝ}

section
variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- Apply a register map entry by entry. -/
def onTensor (F : Mat α →ₗ[ℂ] Mat γ) (X : Tensor α d) : Tensor γ d :=
  Matrix.of fun i j => F (X i j)

omit [NeZero d] [Fintype α] [DecidableEq α] [Nonempty α] [Fintype γ] [DecidableEq γ] in
lemma on_tensor_trace (F : Mat α →ₗ[ℂ] Mat γ) (X : Tensor α d) :
    trace (onTensor F X) = F (trace X) := by
  simp only [trace,diag_apply,onTensor,Matrix.of_apply,map_sum]

omit [NeZero d] [Fintype α] [DecidableEq α] [Nonempty α] [Fintype γ] [DecidableEq γ] in
lemma on_tensor_probe (F : Mat α →ₗ[ℂ] Mat γ) (X : Tensor α d) (q : One d) :
    Scatter.contract q (onTensor F X) = F (Scatter.contract q X) := by
  simp only [Scatter.contract,onTensor,Matrix.of_apply,map_sum,map_smul]

omit [NeZero d] [Nonempty α] in
lemma on_tensor_lie (F : Mat α →ₗ[ℂ] Mat γ) (hx : Brackets S X)
    {W : Tensor γ d} (hf : ∀ i j Y, adM (W i j) (F Y) = F (adM (S i j) Y)) :
    Brackets W (onTensor F X) := by
  intro i j k l
  change adM (W i j) (F (X k l)) = _
  rw [hf,ad_apply,hx,map_sub]
  split_ifs <;> simp only [onTensor,Matrix.of_apply,map_zero]

end

/-- The Casimir average becomes an exact identity for each probe.
No self-adjointness of the image is assumed. -/
lemma probe_mass (hx : Brackets S X) (hs : Sᴴ = S) (hox : trace X = 0)
    {q : One d} (ht : trace q = 0) :
    ((d:ℝ)^2-1)*hn (Scatter.contract q X)^2 = hn q^2 * mass X := by
  have he := Ward.trace_contract (Ward.adjoint_brackets hx hs) hx ht qᴴ
  rw [← Ward.contract_adjoint,hox,Matrix.mul_zero,trace_zero,sub_zero,mul_left_comm (trace _)] at he
  have hv := mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast NeZero.ne d)
    ((mul_assoc _ _ _).symm.trans he)
  rw [← flatten_energy]
  have he' : trace (qᴴ*q) = ((hn q^2:ℝ):ℂ) := by
    rw [hn_sq]
    exact (Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def,← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose])).symm
  rw [he'] at hv
  simpa only [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.sub_re,Ward.trace_gram,← hn_sq] using congrArg Complex.re hv

end HalfLine

end Kpz.ThermalPressure

