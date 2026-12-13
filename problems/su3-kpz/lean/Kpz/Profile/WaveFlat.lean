import Kpz.Profile.WaveAbelSpectrum

/-!
# Orthogonal translates have bounded spectral density

When a vector is orthogonal to all its nonzero translates, every
positive moment of its translation density vanishes. Its resolvent
is constant throughout the open disk, so the same differentiation
argument used for the paired gates applies at all momenta.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace Abel

theorem flat_bound {a : ℝ → ℝ} (ha : Integrable a brillouin) (hp : ∀ k, 0 ≤ a k)
    (h : ∀ m : ℕ, 0 < m → moments brillouin a phase m = 0) :
    ∀ᵐ k ∂brillouin, a k ≤ 4*π*‖moments brillouin a phase 0‖ := by
  have hm : Measurable phase := by simp only [funext phase_exp]; fun_prop
  have hξ (z : ℂ) (hz : ‖z‖ < 1) : transform brillouin a phase z =
      moments brillouin a phase 0 := by
    rw [transform_eq ha hm (fun k => (phase_norm k).le) hz,series,
      tsum_eq_single 0 (fun m hne => by rw [h m (Nat.pos_of_ne_zero hne),mul_zero]),
      pow_zero,one_mul]
  have hd := density_bound (s := Ioc (-π) π) measurableSet_Ioc (by positivity : 0 < 2*π) ha
  filter_upwards [hd] with k hk
  refine (hk (4 * ‖moments brillouin a phase 0‖) ?_).trans_eq (by ring)
  intro δ hδ hδ'
  have hz : ‖((1-δ:ℝ):ℂ) * phase (-k)‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hδ'),phase_norm]
    linarith
  have hb := congrArg norm (hξ _ hz)
  have h₁ := mass_of_transform ha hp hm (fun k => (phase_norm k).le) (phase_norm (-k))
    hδ hδ' hb.le (show MeasurableSet (Metric.closedBall k δ) from measurableSet_closedBall)
    (fun t ht => (phase_close k t).trans (Metric.mem_closedBall.mp ht))
  exact h₁.trans_eq (by ring)

end Abel

namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ}

lemma shift_power {x : Hs d} (hx : x ∈ D.space) (m : ℕ) :
    Sh (-(m:ℤ)) x ∈ D.space := by
  induction m with
  | zero => simpa only [Nat.cast_zero,neg_zero,Sh_zero] using hx
  | succ m ih =>
    rw [show -((m+1:ℕ):ℤ) = -1 + -(m:ℤ) by omega,← Sh_add]
    exact D.shift _ ih

lemma shift_power_value {x : Hs d} (hx : x ∈ D.space) (m : ℕ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (Sh (-(m:ℤ)) x) p =
      Abel.phase p.1 ^ m * D.coefficient x p := by
  induction m with
  | zero => simp [Sh_zero]
  | succ m ih =>
    have ht : ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (Sh (-1) (Sh (-(m:ℤ)) x)) p =
        Abel.phase p.1 * D.coefficient (Sh (-(m:ℤ)) x) p := by
      rw [D.coefficient_of_mem (D.shift _ (shift_power hx m)),D.coefficient_of_mem (shift_power hx m)]
      exact D.translate ⟨_,shift_power hx m⟩
    filter_upwards [ih,ht] with p hp ht'
    rw [show -((m+1:ℕ):ℤ) = -1 + -(m:ℤ) by omega,← Sh_add,ht',hp,_root_.pow_succ',mul_assoc]

variable [IsMarkovKernel κ]

lemma density_fourier {x : Hs d} (hx : x ∈ D.space) (m : ℕ) :
    Abel.moments brillouin (D.density x) Abel.phase m =
      ⟪x,Sh (-(m:ℤ)) x⟫_ℂ := by
  exact density_pair (shift_power hx m) _ m (shift_power_value hx m)

theorem flat_density {x : Hs d} (hx : x ∈ D.space)
    (h : ∀ m : ℕ, 0 < m → ⟪x,Sh (-(m:ℤ)) x⟫_ℂ = 0) :
    ∀ᵐ k ∂brillouin, D.density x k ≤ 4 * π * ‖⟪x,x⟫_ℂ‖ := by
  have he := Abel.flat_bound (D.density_integrable x) (D.density_nonneg x)
    (fun m hm => (density_fourier hx m).trans (h m hm))
  simpa only [density_fourier hx,Nat.cast_zero,neg_zero,Sh_zero] using he

end ChargeSpectrum
end Kpz.Profile.Cut
