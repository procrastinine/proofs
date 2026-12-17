import Kpz.ThermalVertex.HilbertTrace
import Kpz.ThermalCurrent.Contraction

/-!
# A trace sum rule for a rational scattering operator

The exchange equation fixes the anticommutator of the spin current
with the gate. The commutator is determined by the spin defect and
the invariant coupling. The parallelogram identity gives an exact
sum of two nonnegative terms at every real rapidity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


variable [Nonempty α] [NeZero d] {u : ℝ}

theorem pair_square (A : Rep G α) (V : Rep G (Fin d)) :
    ∑ a, (siteL A a + siteR V a) * (siteL A a + siteR V a) =
      (↑((N:ℝ)*A.cT):ℂ) • (1 : PairM α (Fin d)) +
      (↑((N:ℝ)*V.cT):ℂ) • 1 + (2:ℂ) • pairX A V := by
  simp only [siteL,siteR,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,Finset.sum_add_distrib,← sum_kron,← kron_sum,
    generator_casimir,smul_kronecker,kronecker_smul,one_kronecker_one,two_smul,pairX]
  abel

theorem coupling_comm (h : Rotates R A V) : Commute R.R (pairX A V) := by
  have he : adM R.R (∑ a, (siteL A a + siteR V a) * (siteL A a + siteR V a)) = 0 := by
    rw [map_sum]
    apply sum_eq_zero
    intro a _
    exact ad_eq_zero ((h a).mul_right (h a)).eq
  rw [pair_square,map_add,map_add,map_smul,map_smul,map_smul,ad_eq_zero
    (show R.R * 1 = 1 * R.R by simp),smul_zero,smul_zero,zero_add,zero_add] at he
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

omit [Nonempty α] [NeZero d] in
theorem defect_total (h : GateAt A V u R.R) : Rotates R A V := h.total

/-- The two terms have a fixed sum independent of the rapidity and the gate. -/
theorem defect (h : GateAt A V u R.R) (a : Fin N) :
    let Y := adM (siteR V a) R.R
    u^2 * ms Y + ms (adM Y (pairX A V))/4 = G.Cadj * A.cT * V.cT := by
  let X := pairX A V
  let D : PairM α (Fin d) := siteR V a
  let Y := adM D R.R
  let J := adM D X
  have hh : adM Y X = J * R.R - R.R * J := by
    have hc : R.R * X = X * R.R := (coupling_comm (defect_total h)).eq
    simp only [Y,J,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,hc]
    rw [← Matrix.mul_assoc X R.R,← hc,Matrix.mul_assoc]
    abel
  have hterm : u^2 * ms Y = ms (J * R.R + R.R * J) / 4 := by
    rw [← ms_real_smul]
    have he : (u:ℂ) • Y = Complex.I • (((1/2:ℝ):ℂ) • (J * R.R + R.R * J)) := by
      rw [smul_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
        ← mul_div_assoc, mul_one]
      exact equation h a
    rw [he,ms_I,ms_real_smul]
    ring
  change u^2 * ms Y + ms (adM Y X)/4 = _
  rw [hh,hterm,ms_add,ms_sub,ms_left R.unit_left,ms_right R.unit_left]
  rw [← ms_aux A V a]
  change _ = ms J
  ring

theorem defect_bounds (h : GateAt A V u R.R) (a : Fin N)
    {M : ℝ} (hx : ‖pairX A V‖ ≤ M) :
    let Y := adM (siteR V a) R.R
    u^2 * ms Y ≤ G.Cadj * A.cT * V.cT ∧
      G.Cadj * A.cT * V.cT ≤ (u^2 + M^2) * ms Y := by
  dsimp only
  rw [← defect h a]
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (ms_nonneg _) (by norm_num))
  · rw [add_mul]
    exact add_le_add le_rfl (by linarith only [ms_ad hx (adM (siteR V a) R.R)])

end Kpz.ThermalVertex
