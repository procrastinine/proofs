import Kpz.WeakField.Comparison
import Kpz.Transport.TimeAverage

/-!
# Combining the two projection estimates

Choose the ring just outside the propagation cone. The error in
the first estimate can be absorbed by the second one when the
circumference times the error is small. The ballistic term in the
resulting bound also gives a lower bound for the atom at zero.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.ThermalTransport

def coefficient (a B C r : ℝ) :=
  min (a^2 / C / 2 / (r+1)) (a^2 / B) / 3 / (B+1)

lemma combine {a B C r μ t L ε χ M : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hc : 0 < C) (hr : 0 < r) (ht : 0 < t)
    (hL : 0 < L) (hLt : L ≤ (r+1)*t) (he : L*ε ≤ a^2 / C / 2)
    (hp : 0 < χ) (hx : χ ≤ B+1)
    (h₁ : ((a*|-μ|)^2/B - ε) * t^2 ≤ M * χ)
    (h₂ : (a^2/(C*L) - ε) * t^2 ≤ M * χ) :
    coefficient a B C r * (t+μ^2*t^2) ≤ M := by
  have h₃ := (finite_scale ha hc hr ht hL hLt he).trans h₂
  have h₄ : ε ≤ a^2/(C*L) - ε := by
    rw [le_sub_iff_add_le,div_mul_eq_div_div,le_div_iff₀ hL]
    linarith
  have h₅ := (mul_le_mul_of_nonneg_right h₄ (sq_nonneg t)).trans h₂
  have h₆ : a^2/B * (μ^2*t^2) ≤ 2*(M*χ) := by
    rw [mul_pow,abs_neg,sq_abs,mul_div_right_comm] at h₁
    linarith only [h₁,h₅]
  have hm : 0 ≤ M := nonneg_of_mul_nonneg_left (le_trans (by positivity) h₃) hp
  let k := min (a^2/C/2/(r+1)) (a^2/B)
  have hk : k*t ≤ M*χ := (mul_le_mul_of_nonneg_right (min_le_left ..) ht.le).trans h₃
  have hk' : k*(μ^2*t^2) ≤ 2*(M*χ) :=
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans h₆
  change k / 3 / (B+1) * _ ≤ M
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hm)
  linarith only [hk,hk']

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)

theorem atom {k μ : ℝ} (hk : 0 ≤ k)
    (h : ∀ᶠ t in atTop, k * (t+μ^2*t^2) ≤ A.correlation.moment 2 t) :
    k * μ^2 ≤ (A.spectrum.symm.I 0).real {0} := by
  refine ge_of_tendsto (Kpz.Transport.ballistic_limit _) ?_
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [← A.correlation.second_current A.transform A.weak_symm_current,le_div_iff₀ (by positivity)]
  exact le_trans (by rw [mul_assoc]; gcongr; linarith) ht


end Kpz.WeakField
