import Kpz.Yangian.Generator

/-!
# The logarithmic derivative on every edge

For a coupling gap x, the phase contributes a positive Lorentzian
with inverse width 2/|x|. Extending the inverse width to x = 0 will
let us sum over all ordered pairs of sectors, including zero blocks.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace SpinTrace

def frequency (x : ℝ) : ℝ := if x = 0 then 1 else 2 / |x|

lemma frequency_pos (x : ℝ) : 0 < frequency x := by
  unfold frequency
  split <;> positivity

def peak (r u : ℝ) : ℂ := ((1 + (r*u)^2 : ℝ)⁻¹ : ℝ)

lemma peak_gap {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    peak (frequency x) u = (x:ℂ)^2 / ((x:ℂ)^2 + 4*(u:ℂ)^2) := by
  have h : (1 + (frequency x * u)^2)⁻¹ = x^2 / (x^2 + 4*u^2) := by
    rw [frequency, ite_eq_right hx, mul_pow, div_pow, sq_abs]
    have hn : 0 < x^2 + 4*u^2 := by positivity
    have hm : 0 < 1 + 2^2 / x^2 * u^2 := by positivity
    field_simp
    ring
  rw [peak, h]
  push_cast
  rfl

lemma logarithm_phase {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    (x:ℂ) * (Complex.I * star (phase x u) * deriv (phase x) u) =
      4 * peak (frequency x) u := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
    simpa using ((hasDerivAt_id u).ofReal_comp)
  have hd := ((h.add_const (Complex.I/2*x)).div (h.sub_const (Complex.I/2*x))
    (phase_denom hx u)).deriv
  have hp : star (phase x u) = (phase x u)⁻¹ :=
    eq_inv_of_mul_eq_one_left (phase_unit hx u)
  have hn : (x:ℂ)^2 + 4*(u:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show x^2 + 4*u^2 ≠ 0 by positivity)
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have he : deriv (phase x) u =
      (1 * ((u:ℂ)-Complex.I/2*x) - ((u:ℂ)+Complex.I/2*x) * 1) /
      ((u:ℂ)-Complex.I/2*x)^2 := hd
  rw [peak_gap hx, he, hp, phase]
  have h₁ := phase_denom hx u
  have h₂ := phase_num hx u
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  simp

variable {J : Type*} [Fintype J] {S : PairSpectrum V V J} {root : J} {z : ℝ → J → ℂ}

def localEnergy (z : ℝ → J → ℂ) (u : ℝ) (j : J) : ℂ :=
  Complex.I * star (z u j) * deriv (fun t => z t j) u

lemma difference [NeZero d] (h : S.Labels root z) {j k : J}
    (he : S.graph.Adj j k) (u : ℝ) :
    ((S.x j:ℂ)-S.x k) * (localEnergy z u j - localEnergy z u k) =
      4 * peak (frequency (S.x j - S.x k)) u := by
  let x := S.x j - S.x k
  have hx : x ≠ 0 := sub_ne_zero.mpr (h.gaps he)
  have hd : deriv (fun t => z t j) u = deriv (phase x) u * z u k +
      phase x u * deriv (fun t => z t k) u := by
    rw [show (fun t => z t j) = (fun t => phase x t * z t k) from funext (h.step he)]
    exact (((phase_rational hx).differentiable u).hasDerivAt.mul
      (h.differentiable k u).hasDerivAt).deriv
  have ea : z u j = phase x u * z u k := h.step he u
  have hl : localEnergy z u j - localEnergy z u k =
      Complex.I * star (phase x u) * deriv (phase x) u := by
    rw [localEnergy, localEnergy, hd, ea, star_mul']
    linear_combination Complex.I * star (phase x u) * deriv (phase x) u * h.unit u k +
      Complex.I * star (z u k) * deriv (fun t => z t k) u * phase_unit hx u
  rw [hl, ← Complex.ofReal_sub]
  exact logarithm_phase hx u

end SpinTrace
end Kpz.Yangian
