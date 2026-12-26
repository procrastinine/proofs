import Kpz.Fluctuation.TransferLimit
import Kpz.Profile.WaveNonlinear

/-!
# The transfer variance at a fixed or varying macroscopic time

The first absolute moment of the limiting pulse gives the coefficient
of the two-thirds power law. The result also holds at time zero.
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

variable {G : ℝ → ℝ}

lemma cubic_tendsto (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N:ℝ)^3*t) atTop atTop :=
  ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop).atTop_mul_const ht

lemma transfer_variance (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (hq : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Tendsto (fun N => ‖transfer q t N‖^2) atTop
      (𝓝 (chi q * momentCoefficient G 1 * |t|^(2/3:ℝ))) := by
  by_cases hz : t = 0
  · simp [hz,transfer,current_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  refine (((transfer_asymptotic h hd hh hq ht).comp (cubic_tendsto (abs_pos.mpr hz))).mul_const
    (|t|^(2/3:ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have he := cubic_scale N t 2
  simp only [Nat.cast_ofNat] at he
  simp only [Function.comp_apply]
  rw [transfer_sq,← abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3),← abs_mul,
    current_abs,he,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^3)]
  have hp := abs_pos.mpr hz
  field_simp

theorem transfer_variance_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (hq : q ≠ 0) (ht : trace q = 0) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun N => ‖transfer q (s N) N‖^2) atTop
      (𝓝 (chi q * momentCoefficient G 1 * |t|^(2/3:ℝ))) := by
  obtain ⟨a,ha⟩ := (transfer_fixed hd hh hq ht t).norm_limit
  have h₁ := tendsto_nhds_unique (ha.pow 2) (transfer_variance h hd hh hq ht t)
  rw [← h₁]
  apply Tendsto.pow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ha.sub (transfer_continuity hd hh hq ht hs))
    (by simpa using ha.add (transfer_continuity hd hh hq ht hs)) ?_ ?_
  · intro N
    linarith [abs_le.mp (abs_norm_sub_norm_le (transfer q (s N) N) (transfer q t N))]
  · intro N
    linarith [abs_le.mp (abs_norm_sub_norm_le (transfer q (s N) N) (transfer q t N))]

end Kpz.Fluctuation
