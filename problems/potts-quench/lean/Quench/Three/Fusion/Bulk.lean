module

public import Quench.Three.Fusion.Cut
public import Quench.Potts.BandJulia

/-!
# Boundary normalization of the crossed row

For three colours the harmonic boundary datum is a squared sine.
Reflection identifies the product of the two scalar factors on
opposite edges, including its complex phase.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Complex

variable (β : Bulk ell) {t : ℂ}

def P (t : ℂ) := exp (β.φ (t+1/2))

theorem central_band (h : t ∈ strip) : t+1/2 ∈ band := by
  have hs := abs_le.mp (show |t.re| ≤ 1/2 from h)
  simp [band]
  constructor <;> linarith

theorem strip_mirror (h : t ∈ strip) : -star t ∈ strip := by
  simpa [strip] using h

theorem P_analytic (h : t ∈ strip) : AnalyticAt ℂ (P β) t :=
  ((β.analytic _ (central_band h)).comp (f := fun z => z+1/2)
    ((show Differentiable ℂ (fun z : ℂ => z+1/2) by fun_prop).analyticAt t)).cexp

theorem P_ne (t : ℂ) : P β t ≠ 0 := exp_ne_zero _

theorem P_lower (h : t ∈ strip) : 1 ≤ ‖P β t‖ := by
  rw [P, norm_exp]
  exact Real.one_le_exp_iff.mpr (β.nonneg _ (central_band h))

theorem P_upper : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ strip,
    ‖P β t‖ ≤ Real.exp (A * (1+|t.im|)) := by
  obtain ⟨A,hA,H⟩ := β.growth
  refine ⟨A,hA,fun t h => ?_⟩
  rw [P, norm_exp, Real.exp_le_exp]
  simpa using H _ (central_band h)

theorem P_mirror (h : t ∈ strip) : P β (-star t) = star (P β t) := by
  have he : -star t + 1/2 = reflect (t+1/2) := by
    rw [reflect, star_add, star_div₀, star_ofNat, star_one]
    ring
  rw [P, P, he, β.symmetry _ (central_band h), Complex.star_def, exp_conj]

theorem d_pair_one (t : ℂ) : d (1-t) * d (1+t) = normW t - 1 := by
  rw [d_pair, normW_one]

theorem P_shift (h : t.re = 0) :
    P β (t-1/2) * P β (t+1/2) = (normW t-1)^2 := by
  have ht : star t = -t := by apply Complex.ext <;> simp [h]
  have he : t+1/2 = -star (t-1/2) := by
    rw [star_sub, star_div₀, star_ofNat, star_one, ht]
    ring
  have h₁ : d (1+t) = star (d (1-t)) := by rw [← d_star, star_sub, star_one, ht, sub_neg_eq_add]
  have h₂ : 0 < ‖d (1-t)‖ := norm_pos_iff.mpr (d_nonzero (by simp [h]) (by simp [h]))
  rw [he, P_mirror β (by simp [strip,h]), ← d_pair_one, h₁, Complex.star_def,
    mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, P, sub_add_cancel, norm_exp,
    β.edge _ h, amplitude_three, two_mul, Real.exp_add, Real.exp_log h₂]
  simp [sq]

end Quench.Potts.Three.Spectral
end
