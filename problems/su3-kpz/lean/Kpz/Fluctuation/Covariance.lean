import Kpz.Fluctuation.CurrentPairing

/-!
# The covariance of the limiting transfers

The common profile determines the time dependence for every
pair of colours. Both rescaled times may vary along the limit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

variable {r : Mat (Fin d)} {G : ℝ → ℝ}

lemma transfer_pairing (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) (s t : ℝ) (N : ℕ) :
    ⟪transfer r s N,transfer q t N⟫_ℂ = ntr (r*q) / (2*(chi q:ℂ)) *
      ((‖transfer q s N‖^2 + ‖transfer q t N‖^2 - ‖transfer q (t-s) N‖^2 : ℝ) : ℂ) := by
  rw [transfer_sq,transfer_sq,transfer_sq,transfer,transfer,inner_smul_left,inner_smul_right,
    current_pairing hd hh hq ht hr hr',mul_sub]
  push_cast
  simp only [map_inv₀,map_natCast,div_eq_mul_inv,← inv_pow]
  ring

def covariance (q r : Mat (Fin d)) (G : ℝ → ℝ) (s t : ℝ) :=
  ntr (r*q) / 2 *
    ((momentCoefficient G 1 * (|s|^(2/3:ℝ) + |t|^(2/3:ℝ) - |t-s|^(2/3:ℝ)) : ℝ) : ℂ)

theorem transfer_covariance (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (hr : rᴴ = r) (hr' : trace r = 0) {s : ℝ} {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun N => ⟪transfer r (u N) N,transfer q (v N) N⟫_ℂ)
      atTop (𝓝 (covariance q r G s t)) := by
  have ha := transfer_variance_limit h hd hh hq ht hu
  have hb := transfer_variance_limit h hd hh hq ht hv
  have hc := transfer_variance_limit h hd hh hq ht (hv.sub hu)
  have he := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((ha.add hb).sub hc))).const_mul (ntr (r*q) / (2*(chi q:ℂ)))
  simp only [Function.comp_def] at he
  simp only [transfer_pairing hd hh hq ht hr hr']
  convert he using 2
  have hp := Complex.ofReal_ne_zero.mpr (chi_pos hh hq).ne'
  unfold covariance
  push_cast
  field_simp

end Kpz.Fluctuation
