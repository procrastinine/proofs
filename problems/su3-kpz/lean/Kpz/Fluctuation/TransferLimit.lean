import Kpz.Fluctuation.Riemann

/-!
# Strong convergence of integrated charge transfer

The change of a linearly tapered left block differs from the transfer
by an average over translated cuts. Its squared error is bounded by
a constant times the reciprocal of the taper length.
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

open MeasureTheory

def ramp (q : Mat (Fin d)) (R : ℕ) (N : ℕ) :=
  (R:ℝ)⁻¹ • average (volume.restrict (Set.Ioc 0 (R:ℝ))) (block q) N

def truncated (q : Mat (Fin d)) (R : ℕ) (t : ℝ) (N : ℕ) :=
  ramp q R N - physical d t N (ramp q R N)

lemma ramp_strong (hh : qᴴ = q) (ht : trace q = 0) (R : ℕ) : Strong (ramp q R) :=
  (block_dominated hh ht R).strong.real_smul _

lemma truncated_strong (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    (R : ℕ) (t : ℝ) : Strong (truncated q R t) :=
  (ramp_strong hh ht R).sub (physical_strong hd t (ramp_strong hh ht R))

lemma ramp_sum (q : Mat (Fin d)) (R N : ℕ) (hn : 0 < N) :
    ramp q R N = ((N^2*R:ℕ):ℝ)⁻¹ • ∑ j ∈ range (N^2*R),
      field q (leftStart (fun _ => j)) (fun _ => j) N := by
  unfold ramp average
  erw [scaled_floor (fun j => field q (leftStart (fun _ => j)) (fun _ => j) N) N R hn,
    smul_smul,Nat.cast_mul,Nat.cast_pow,_root_.mul_inv_rev ((N:ℝ)^2) (R:ℝ)]

lemma transfer_error (q : Mat (Fin d)) (R N : ℕ) (hr : 0 < R) (hn : 0 < N) (t : ℝ) :
    transfer q t N - truncated q R t N =
      ((N^2*R:ℕ):ℝ)⁻¹ • spatialSum (N^2*R) (transfer q t N) := by
  have hu (c : ℝ) (x : Hs d) : physical d t N (c • x) = c • physical d t N x :=
    ((physical d t N).restrictScalars ℝ).map_smul c x
  rw [truncated,ramp_sum q R N hn,hu,map_sum,← smul_sub,
    ← sum_sub_distrib]
  simp only [left_difference]
  rw [sum_sub_distrib,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,
    inv_smul_smul₀ (by positivity : ((N^2*R:ℕ):ℝ) ≠ 0),sub_sub_cancel]
  rfl

theorem transfer_approximation (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0)
    (ht : trace q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R N : ℕ), 0 < R → 0 < N → ∀ t : ℝ,
      ‖transfer q t N - truncated q R t N‖^2 ≤ C * |t|^(4/3:ℝ) / R := by
  obtain ⟨C,hC,h⟩ := current_sum_bound hd hh hq ht
  refine ⟨C,hC,fun R N hr hn t => ?_⟩
  rw [transfer_error q R N hr hn,transfer,spatial_smul,norm_smul,norm_smul,
    norm_inv,Real.norm_natCast,norm_inv,Complex.norm_natCast,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ _) (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  have he := cubic_scale N t 4
  simp only [Nat.cast_ofNat] at he
  rw [he,Nat.cast_mul,Nat.cast_pow]
  field_simp

lemma transfer_fixed (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    (t : ℝ) : Strong (transfer q t) := by
  obtain ⟨C,hC,h⟩ := transfer_approximation hd hh hq ht
  apply Strong.close
  intro ε hε
  obtain ⟨R,hr⟩ := exists_nat_gt (C * |t|^(4/3:ℝ) / ε^2)
  have hr' : 0 < R := by exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ C * |t|^(4/3:ℝ) / ε^2) hr
  refine ⟨_,truncated_strong hd hh ht R t,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hn
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact (h R N hr' hn t).trans_lt ((div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm (ε^2)]; exact (div_lt_iff₀ (by positivity)).mp hr))

lemma transfer_continuity (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun N => ‖transfer q (s N) N - transfer q t N‖) atTop (𝓝 0) := by
  have hu := hs.sub_const t
  rw [sub_self] at hu
  simpa only [transfer_distance] using transfer_small hd hh hq ht hu

theorem transfer_strong (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Strong (fun N => transfer q (s N) N) :=
  (transfer_fixed hd hh hq ht t).of_small (transfer_continuity hd hh hq ht hs)

end Kpz.Fluctuation
