import Kpz.ThermalCurrent.VertexQuadraticCluster
import Kpz.ThermalCurrent.VertexQuadraticIncoming

/-!
# A stationary density for the average renewal channel

Replacing the entrance perturbation by its truncation at the last
renewal costs a term tending to zero for each fixed final block.
Averaging the renewal identity then produces stationarity while the
exit perturbation gives uniform bounds on the resulting density.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

open Filter Topology
variable [Nonempty α]

def stationary (η : Bond d) (β : ℝ) (R : Gate α d) (S : Scale (Z η β)) (D : Mat α) :=
  ∀ X, HasSum (fun j => (law η β S).w j * evaluate D (action η β R j X)) (evaluate D X)

namespace Ends
variable (h : Ends η R T V L ε a E)
include h

theorem limit (hc : ∀ i, η.Conserves (V i)) (β : ℝ)
    (S : Scale (Z η β)) (he : 0 ≤ ε) (ha : sizeBound η β a ≤ 1) :
    ∃ ρ ∈ region T L ε (sizeBound η β a), stationary η β R S ρ := by
  have hd (n : ℕ) : density η β E n ∈ region T L ε (sizeBound η β a) :=
    ⟨h.hermitian β n,h.invariant hc β n,h.small β he ha n⟩
  obtain ⟨ρ,hρ,φ,hφ,ht⟩ := cluster he hd
  refine ⟨ρ,hρ,fun X => invariant_average (law η β S) hφ
    (A:=2*‖X‖) (fun n => ?_) (h.bounded β X) ?_ (ht X)
    (fun j => ht (action η β R j X)) (h.last_sum β S X)⟩
  · refine (evaluate_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hb := norm_le_norm_sub_add (density η β E n) 1
    rw [norm_one] at hb
    linarith [(hd n).2.2.norm]
  · intro j
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_sub_atTop_nat 1)
    have hv := (hp.const_mul (price η (-β) a)).mul_const ‖X‖
    rw [mul_zero,zero_mul] at hv
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hv)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    exact h.last_error β X j n hn

end Ends

private theorem normalized (he : 0 ≤ ε) (ha : a ≤ 1/8) (hd : ρ ∈ region T L ε a) :
    ∃ k : ℝ, ntr (k • ρ) = 1 ∧ k • ρ ∈ region T L ε (4*a) ∧ Faithful (k • ρ) := by
  obtain ⟨hh,hc,hb⟩ := hd
  let t := (ntr ρ).re
  have ht : |t - 1| ≤ a := by
    have hu := (Complex.abs_re_le_norm _).trans ((trace_bound _).trans hb.norm)
    rw [ntr_sub,ntr_one,Complex.sub_re,Complex.one_re] at hu
    exact hu
  have ht' : (1:ℝ)/2 ≤ t := by linarith [(abs_le.mp ht).1]
  have hp : 0 < t := by linarith
  have hn : ntr ρ = (t:ℂ) := by
    have hu := ntr_conjTranspose ρ
    rw [hh,Complex.star_def] at hu
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hu
      rw [Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  have heq : t⁻¹ • ρ - 1 = ((t⁻¹:ℝ):ℂ) • ((ρ-1) + (((1-t):ℝ):ℂ) • 1) := by
    rw [Complex.coe_smul,Complex.coe_smul,sub_smul,one_smul,← add_sub_assoc,sub_add_cancel,
      smul_sub,inv_smul_smul₀ hp.ne']
  have hm : Smooth L ε (t⁻¹ • ρ - 1) (4*a) := by
    rw [heq]
    refine ((hb.add ((one_smooth L he).smul ((1-t:ℝ):ℂ))).smul ((t⁻¹:ℝ):ℂ)).mono he ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,mul_one,inv_mul_le_iff₀ hp]
    nlinarith [hb.nonneg]
  have hh' : (t⁻¹ • ρ)ᴴ = t⁻¹ • ρ := by rw [conjTranspose_smul,hh,star_trivial]
  have hs : (t⁻¹ • ρ - 1)ᴴ = t⁻¹ • ρ - 1 := by rw [conjTranspose_sub,hh',conjTranspose_one]
  have hu : ‖t⁻¹ • ρ - 1‖ ≤ 1/2 := hm.norm.trans (by linarith)
  refine ⟨t⁻¹,?_,⟨hh',fun i => (hc i).smul_left _,hm⟩,⟨?_,?_⟩⟩
  · rw [← Complex.coe_smul,ntr_smul,hn,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]
  · have hl := le_sub_iff_add_le.mp (lower_of_norm hs hu)
    exact (show (1/2:ℝ) • (1:Mat α) = -((1/2:ℝ) • 1) + 1 by module).trans_le hl
  · have hv := sub_le_iff_le_add.mp (upper_of_norm hs hu)
    exact hv.trans (by rw [← show (1/2+1:ℝ) • (1:Mat α) = (1/2:ℝ) • 1 + 1 by module]
                       exact smul_le_smul_of_nonneg_right (by norm_num) zero_le_one)

theorem Ends.incoming (h : Ends η R T V L ε a E)
    (hc : ∀ i, η.Conserves (V i)) (β : ℝ)
    (S : Scale (Z η β)) (he : 0 ≤ ε) (ha : sizeBound η β a ≤ 1/8) :
    ∃ ρ ∈ region T L ε (4 * sizeBound η β a),
      ntr ρ = 1 ∧ Faithful ρ ∧ stationary η β R S ρ := by
  obtain ⟨ρ,hρ,hs⟩ := h.limit hc β S he (ha.trans (by norm_num))
  obtain ⟨k,hn,hk,hf⟩ := normalized he ha hρ
  refine ⟨k • ρ,hk,hn,hf,fun X => ?_⟩
  have hm (Y : Mat α) : evaluate (k • ρ) Y = k * evaluate ρ Y := by
    rw [evaluate,evaluate,← Complex.coe_smul,Matrix.smul_mul,ntr_smul,Complex.re_ofReal_mul]
  simp_rw [hm,mul_left_comm (law η β S |>.w _) k]
  exact (hs X).mul_left k

end Endpoint
end Quadratic
end Kpz.ThermalCurrent
