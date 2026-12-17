import Kpz.ModeExclusion.PulseSchedule
import Kpz.ModeExclusion.PulseLocal
/-!
# Variation of a cut through a short interval

The cut difference over an interval equals the input spin sum minus
its image under the row. Unitarity therefore bounds the norm of that
difference by twice the norm of the spin sum.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Rows Kpz.Setting Kpz.Lax Kpz.ThermalState
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Cut
open scoped Matrix.Norms.L2Operator InnerProductSpace
namespace Kpz.ModeExclusion.Quantum
variable {d L m : ℕ} [NeZero d] {x y z : Hs d} {K : ℝ}

open Kpz.CurrentBound Microscopic Kpz.Fibre Kpz.LaxFamily Real
variable {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d}
  {T : Hs d →L[ℂ] Hs d} {A : Fin n → Hs d}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)


lemma spin_site_norm (S : Kpz.LaxFamily.Setting n d) (i : Fin n) (b : ℤ) :
    ‖qv (S.V.T i) b‖^2 = S.V.cT := by
  rw [@norm_sq_eq_re_inner ℂ,inner_qv_qv_self (S.V.herm i),(Optical.basis_charge S i).1]
  rfl

lemma spin_interval_norm (S : Kpz.LaxFamily.Setting n d) (i : Fin n) (k : ℕ) :
    ‖sitePulse (S.V.T i) k‖ = √k*√S.V.cT := by
  rw [←sqrt_mul (by positivity),←Real.sqrt_sq (norm_nonneg _),sitePulse,norm_sum_sq_orth]
  · simp only [spin_site_norm,sum_const,card_range,nsmul_eq_mul]
  intro x _ y _ h
  rw [inner_qv_qv (S.V.herm i) (S.V.trace_T i),ite_eq_right (by omega)]

lemma SpinRow.interval_gradient (h : SpinRow S T A) (i : Fin n) (k : ℕ) :
    A i - Sh (-(k:ℤ)) (A i) = sitePulse (S.V.T i) k - T (sitePulse (S.V.T i) k) := by
  have he (j : ℕ) : qv (S.V.T i) (-(j:ℤ)) - T (qv (S.V.T i) (-(j:ℤ))) =
      Sh (-(j:ℤ)) (A i) - Sh (-((j+1:ℕ):ℤ)) (A i) := by
    have h₀ := congrArg (Sh (-(j:ℤ))) (h.gradient i)
    rw [map_sub,map_sub,←h.shifts,Sh_qv,zero_add,Sh_add,show -(j:ℤ)+-1 = -((j+1:ℕ):ℤ) by omega] at h₀
    exact h₀
  rw [sitePulse,map_sum,←sum_sub_distrib]
  simp_rw [he]
  simpa [Sh_zero] using (sum_range_sub' (fun j => Sh (-(j:ℤ)) (A i)) k).symm

lemma SpinRow.interval_price (h : SpinRow S T A) (i : Fin n) (k : ℕ) (b : ℤ) :
    ‖Sh b (A i) - Sh (b-k) (A i)‖ ≤ 2 * (√k*√S.V.cT) := by
  rw [sub_eq_add_neg b (k:ℤ),←Sh_add,←map_sub,LinearIsometryEquiv.norm_map,h.interval_gradient]
  exact (norm_sub_le _ _).trans (by rw [h.regular.norm_eq,spin_interval_norm,two_mul])

include hs in
lemma past_price (i : Fin n) (k : ℕ) (b : ℤ) :
    ‖past hS R ha₁ ha (S.V.T i) 0 b - past hS R ha₁ ha (S.V.T i) 0 (b-k)‖ ≤
      2 * (√k*√S.V.cT) := by
  rw [past,past,bn_translate,bn_translate _ _ (b-k-1),show b-k-1 = b-1-k by omega]
  exact (spin_rectangle hS R ha ha₁ hs 0).interval_price i k (b-1)

end Kpz.ModeExclusion.Quantum
