module

public import Squeezing.IsingCorrections

@[expose] public section

/-!
# A finite lower bound for the cost at any interaction time

The squared Wineland parameter is multiplied by the square of
the initial polarization before taking its square root x. The same
factor rescales the number V of spins within two graph steps.
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}


def price (V x : ℝ) :=
  3*x+6*x^2+Real.sqrt V*(5*x^2+4*x^3)+(2*Real.sqrt 2/3)*V*x^3

variable {d : Angles N} {V W h c : ℝ}

theorem contribution (d : Angles N) (u v : ℝ) :
    (∑ i, d.localX i) * v^3 =
    (∑ i, d.localX i * ((u*d.totalSlope i)^3+v^3)) +
    (∑ i, u^3 * d.localX i * (-3*d.totalSlope i*d.D₂ i + 2*d.D₃ i)) -
      u^3*d.cubicSum := by
  rw [Finset.sum_mul,Angles.cubicSum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Budget

theorem weighted (H : Budget d u v c h x a) (hV : d.Reach V)
    (hw : |u^3*d.cubicSum| ≤ (N*h)*(2*Real.sqrt 2/3*W*x^3)) :
    1 ≤ 3*x+6*x^2+a*Real.sqrt V*(5*x^2+4*x^3)+2*Real.sqrt 2/3*W*x^3 := by
  have hn := H.size
  have hp := H.pos
  have hh := congrArg abs (contribution d u v)
  rw [abs_mul,H.signal,abs_pow] at hh
  have hb := hh.le.trans ((abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (H.replacement hV) (H.repeated hV))) hw))
  apply le_of_mul_le_mul_left _ (show 0 < N*h by positivity)
  linarith only [hb,mul_le_mul_of_nonneg_left H.v_cube (show 0 ≤ N*h by positivity)]

theorem finite (H : Budget d u v c h x a) (hV : d.Reach V) : 1 ≤ price (a^2*V) x := by
  rw [price,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq H.pol.le]
  exact H.weighted hV (H.cubic hV)

theorem total (H : Budget d u v c h x a) :
    1 ≤ 3*x+6*x^2+a*Real.sqrt N*(5*x^2+4*x^3)+2*Real.sqrt 2/3*(a^2*d.mass)*x^3 :=
  H.weighted d.reaches H.cubic_total

end Budget

theorem price_mono (hv : 0 ≤ V) (hx : 0 ≤ x) (hy : x ≤ y) : price V x ≤ price V y := by
  unfold price
  gcongr

end Squeezing.Ising
