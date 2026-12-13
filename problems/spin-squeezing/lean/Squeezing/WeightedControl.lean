module

public import Squeezing.WeightedForm

@[expose] public section

/-!
# Field control of the cost of the two tests
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


structure Controlled (T G D : Op N) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  torque : T.toLinearMap.IsSymmetric
  energy : G.toLinearMap.IsSymmetric
  fields : ∃ (ι : Type) (_ : Fintype ι) (F : ι → Op N),
    (∀ v, form F v = expval D v) ∧
    (∀ v, ∑ i, ‖comm T (F i) v‖^2 ≤ K^2 * expval D v)
  double : ∀ v, expval (comm T (comm T G)) v ≤ K * expval D v

theorem Spectrum.filtered (a : Spectrum T) (hs : 0 < s) (v : Space N) :
    T (a.E s v) = (s:ℂ) • a.O s v ∧ T (a.O s v) = (s:ℂ) • (v-a.E s v) := by
  constructor
  · exact DFunLike.congr_fun (a.times_even hs) v
  have he := a.times_odd hs
  rw [a.complement] at he
  exact DFunLike.congr_fun he v

namespace Controlled
variable (h : Controlled T G D K)
include h

theorem resolvent (a : Spectrum T) (hs : 0 < s) (hb : 4*K ≤ s) (v : Space N) :
    expval D (a.E s v) ≤ 4 * expval D v := by
  obtain ⟨ι,hι,F,hf,hc⟩ := h.fields
  simp only [←hf] at hc ⊢
  exact many_fields h.torque hc hs h.nonneg hb (a.filtered hs v).1 (a.filtered hs v).2

theorem expense (a : Spectrum T) (d : Frame σ L) (hs : 0 < s) (hb : 4*K ≤ s) :
    mean σ (a.E s*comm T (comm T G)*a.E s) ≤ 4*K*mean σ D := by
  rw [d.diagonal,d.diagonal,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [expval_pull (A:=a.E s) (a.symm (even s)),mul_left_comm (4*K),mul_assoc 4 K]
  apply mul_le_mul_of_nonneg_left _ (d.pos i).le
  refine (h.double _).trans ?_
  rw [mul_left_comm 4 K]
  exact mul_le_mul_of_nonneg_left (h.resolvent a hs hb _) h.nonneg

theorem disturbance (a : Spectrum T) (d : Frame σ L) (hs : 0 < s) (hb : 4*K ≤ s) :
    2 * mean σ (a.H s*G) - (mean σ (a.plus s*G*a.plus s) +
      mean σ (a.minus s*G*a.minus s)) ≤ 4*K*mean σ D / s^2 := by
  have he := h.expense a d hs hb
  rw [a.disturbance hs,mean_scale,mean_sub,mean_add,mean_add,
    swap_mean d h.energy (show (a.H s).toLinearMap.IsSymmetric from a.symm _)] at he
  rw [le_div_iff₀ (by positivity)]
  linarith only [he]

end Controlled

end Squeezing.WeightedTorque
