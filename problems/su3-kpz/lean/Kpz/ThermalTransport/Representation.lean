import Kpz.ThermalTransport.Propagation

/-!
# Equilibrium dynamics from static Gibbs input

The static local covariance and its exponential clustering suffice for
the time-dependent estimates required in the transport argument. The
rate can vary with the time interval, since the construction of the
spectral measure and its time derivatives is local in time.
-/

noncomputable section

open Kpz.Setting Real
open scoped InnerProductSpace

namespace Kpz.ThermalTransport

/-- Exponential decay with any strictly positive rate absorbs the two
spatial powers needed for the moment estimates. -/
theorem summable_exp_weight {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    Summable fun m : ℤ => (1+(m:ℝ)^2) * (D * exp (-(c * |(m:ℝ)|))) := by
  have h := (summable_exp_neg_mul_abs (c := c/2) (by positivity)).mul_left
    (D * (1 + (c^2)⁻¹) * 8)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro m
  have hw := weight_le (mul_nonneg hc.le (abs_nonneg (m:ℝ)))
  have he : 1 + (m:ℝ)^2 ≤ (1 + (c^2)⁻¹) * (1 + (c * |(m:ℝ)|)^2) := by
    rw [mul_pow,sq_abs,add_mul,one_mul,mul_add ((c^2)⁻¹),inv_mul_cancel_left₀
      (by positivity)]
    linarith [mul_nonneg (sq_nonneg c) (sq_nonneg (m:ℝ)),inv_nonneg.mpr (sq_nonneg c)]
  calc
    _ ≤ (1 + (c^2)⁻¹) * (1 + (c * |(m:ℝ)|)^2) * (D * exp (-(c * |(m:ℝ)|))) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = D * (1 + (c^2)⁻¹) * ((1 + (c * |(m:ℝ)|)^2) * exp (-(c * |(m:ℝ)|))) := by ring
    _ ≤ D * (1 + (c^2)⁻¹) * (8 * exp (-(1 / 2 * (c * |(m:ℝ)|)))) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by rw [show 1 / 2 * (c * |(m:ℝ)|) = c/2 * |(m:ℝ)| by ring]; ring

namespace GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {f : Yangian.One d} (G : GibbsLimit η β f)

/-- A thermal equilibrium representation constructed without postulating
a time evolution or any frequency-domain regularity. -/
def equilibrium : Equilibrium G.form.H where
  T := G.form.T
  U := G.form.U
  zero := G.form.T_zero
  add := G.form.T_add
  group := G.form.group
  commute := G.form.commute
  core := G.form.core
  dense := G.form.dense
  shift x := by
    rintro _ ⟨v,rfl⟩
    exact ⟨translate x v,(G.form.T_embed x v).symm⟩
  generator := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Complex.I • G.form.embed (η.Kloc v),?_,G.form.deriv v⟩
    exact G.form.core.smul_mem _ ⟨η.Kloc v,rfl⟩
  decay := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ R
    obtain ⟨r,hr⟩ := v.2
    obtain ⟨s,hs⟩ := w.2
    obtain ⟨D,c,hD,hc,h⟩ := G.propagation R
    have hB := G.B_pos
    refine ⟨fun m => D * (4*G.B)^(r+s) * ‖v‖ * ‖w‖ * exp (-(c * |(m:ℝ)|)),
      summable_exp_weight hc (by positivity),?_⟩
    exact fun m t ht => h t ht v w r s hr hs m

end GibbsLimit
end Kpz.ThermalTransport
