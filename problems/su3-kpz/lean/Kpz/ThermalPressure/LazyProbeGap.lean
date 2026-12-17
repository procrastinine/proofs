import Kpz.ThermalPressure.LazyParallelogram

/-!
# Uniform tracial gap for each equivariant charge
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
open Kpz.Profile.Scatter.Recovery Kpz.Profile.Casimir Kpz.Profile.Cut Kpz.Rows.Gate

variable {S Z X : Tensor α d} {ρ L : ℝ}


lemma probe_gap (h : Gap.Quadratic (gateTensor R) S ρ L)
    (hs : Zᴴ = Z) (hx : Brackets Z X) (ht : trace X = 0) {z : ℂ}
    (he : S = Z + z • 1) (hd : 2 ≤ d) {q : One d} (hq : trace q = 0) :
    (d:ℝ)*hn (Scatter.contract q X)^2 ≤
      314*L^2*hn (defect R (Scatter.contract q X))^2 := by
  have hw : Brackets Z (gateTensor R) := by
    have hf := h.action.left_scalar (-z)
    rwa [he,neg_smul,add_neg_cancel_right] at hf
  have hdg := on_tensor_lie (defectMap R) hx (defect_action hw)
  have hdt : trace (onTensor (defectMap R) X) = 0 := by
    rw [on_tensor_trace,ht,map_zero]
  have hp : 0 < (d:ℝ)^2-1 := by nlinarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have ha := probe_mass hdg (total_star hs) hdt hq
  rw [on_tensor_probe] at ha
  have hgap := complex_gap h hs hx ht he
  rw [defect_energy] at hgap
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ (d:ℝ),probe_mass hx hs ht hq,
    mul_left_comm _ (314*L^2)]
  change _ ≤ _ * (_ * hn (defectMap R _)^2)
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_left hgap (sq_nonneg (hn q))]

lemma tracial_probe_gap (h : Gap.Quadratic (gateTensor R) S ρ L)
    (hs : Zᴴ = Z) (hx : Brackets Z X) (ht : trace X = 0) {z : ℂ}
    (he : S = Z + z • 1) (hd : 2 ≤ d) {q : One d} (hq : trace q = 0) :
    normalizedHS (Scatter.contract q X) ≤
      18*L*normalizedHS (defect R (Scatter.contract q X)) := by
  have ht' := probe_gap h hs hx ht he hd hq
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one h.size
  have hh := normalizedHS_nonneg (defect R (Scatter.contract q X))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (18*L),normalizedHS,normalizedHS,div_pow,div_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  field_simp
  linarith only [ht',mul_nonneg (sq_nonneg L)
    (sq_nonneg (hn (defect R (Scatter.contract q X))))]

end HalfLine

end Kpz.ThermalPressure

