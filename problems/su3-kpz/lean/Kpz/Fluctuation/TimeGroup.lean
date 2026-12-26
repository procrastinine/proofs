import Kpz.Fluctuation.Diagonal

/-!
# The group in physical time

The continuity assertion follows from the convergence for varying
times by choosing a diagonal sequence of microscopic times. This
works for every vector since each has a representative.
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

open UniformSpace

theorem evolution_continuous (hd : 2 ≤ d) (x : Space d) :
    Continuous (fun t => evolution hd t x) := by
  obtain ⟨X,hx,rfl⟩ := representative x
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm,evolution_vec]
  have hc : ContinuousAt (fun s => ‖(physical_strong hd s hx).vec -
      (physical_strong hd t hx).vec‖) t := by
    refine continuous_of_diagonal
      (fun N s => ‖physical d s N (X N) - physical d t N (X N)‖)
      (fun s => (physical_strong hd s hx).vec_distance (physical_strong hd t hx)) ?_
    intro s hs
    rw [sub_self,norm_zero]
    exact time_independent hd hs tendsto_const_nhds hx
  simpa only [sub_self,norm_zero] using hc.tendsto

lemma strong_transfer (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (t : ℝ) :
    Strong (transfer q t) := by
  by_cases hq : q = 0
  · subst q
    refine strong_zero.congr (.of_forall fun N => ?_)
    have he := current_smul 0 (0 : Mat (Fin d)) ((N:ℝ)^3*t)
    simp only [zero_smul] at he
    rw [transfer,he,smul_zero]
  exact transfer_fixed hd hh hq ht t

/-- Integrated current as a vector on the limiting field. -/
def flux (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (t : ℝ) : Space d :=
  (strong_transfer hd hh ht t).vec

theorem flux_cocycle (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (s t : ℝ) :
    flux hd hh ht (s+t) = flux hd hh ht s + evolution hd s (flux hd hh ht t) := by
  unfold flux
  rw [evolution_vec,← Strong.vec_add]
  exact Strong.vec_congr _ _ (transfer_cocycle q s t)

theorem flux_add (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0)
    {r : Mat (Fin d)} (hr : rᴴ = r) (hr' : trace r = 0) (t : ℝ) :
    flux hd (q:=q+r) (by simp [hh,hr]) (by simp [ht,hr']) t =
      flux hd hh ht t + flux hd hr hr' t := by
  unfold flux
  rw [← Strong.vec_add]
  refine Strong.vec_congr _ _ fun N => ?_
  simp only [transfer,current_add,smul_add]

theorem flux_smul (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) (c t : ℝ) :
    flux hd (q:=(c:ℂ) • q) (by simp [hh]) (by simp [ht]) t =
      (c:ℂ) • flux hd hh ht t := by
  unfold flux
  rw [← Strong.vec_smul]
  refine Strong.vec_congr _ _ fun N => ?_
  rw [transfer,transfer,current_smul,smul_comm]

theorem flux_covariance {G : ℝ → ℝ} (h : StrongLimit q G) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) {r : Mat (Fin d)}
    (hr : rᴴ = r) (hr' : trace r = 0) (s t : ℝ) :
    ⟪flux hd hr hr' s,flux hd hh ht t⟫_ℂ = covariance q r G s t :=
  tendsto_nhds_unique ((strong_transfer hd hr hr' s).vec_inner (strong_transfer hd hh ht t))
    (transfer_covariance h hd hh hq ht hr hr' tendsto_const_nhds tendsto_const_nhds)

theorem flux_varying (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    (transfer_strong hd hh hq ht hs).vec = flux hd hh ht t :=
  (Strong.vec_eq _ _).mpr (transfer_continuity hd hh hq ht hs)

theorem flux_ramp (hd : 2 ≤ d) (hh : qᴴ = q) (hq : q ≠ 0) (ht : trace q = 0) (t : ℝ) :
    Tendsto (fun R => (ramp_strong hh ht R).vec - evolution hd t (ramp_strong hh ht R).vec)
      atTop (𝓝 (flux hd hh ht t)) := by
  obtain ⟨C,hC,h⟩ := transfer_approximation hd hh hq ht
  have hu : Tendsto (fun R : ℕ => Real.sqrt (C*|t|^(4/3:ℝ)/R)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (a:= C*|t|^(4/3:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ))).sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [eventually_gt_atTop 0] with R hr
  rw [dist_comm,dist_eq_norm,evolution_vec,← Strong.vec_sub,flux,
    ← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact le_of_tendsto (((strong_transfer hd hh ht t).vec_distance
    (truncated_strong hd hh ht R t)).pow 2)
    ((eventually_gt_atTop 0).mono fun N hn => h R N hr hn t)

end Kpz.Fluctuation
