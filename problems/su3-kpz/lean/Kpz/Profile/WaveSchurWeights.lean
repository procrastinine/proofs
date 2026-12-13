module

public import Kpz.Profile.WaveSchurRealKernel

/-!
# The mass and energy series

Regrouping the two sums in the kernel gives the mass function of an
integer variable. The same regrouping after differentiating gives the
squared speed. Both series admit exponential weights of arbitrary size.
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur.Axis

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t : ℝ)

private lemma regroup {p u v : ℕ → ℝ} (hp : p 0 = u 0)
    (hs : ∀ n, p (n+1) = u (n+1) + v n) (hu : Summable u) (hv : Summable v) :
    HasSum p (∑' n, (u n + v n)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [range_one,sum_singleton,hp,hs]
  have he := ((hasSum_nat_add_iff' 1).mpr hu.hasSum).add hv.hasSum
  rw [hu.tsum_add hv]
  simpa only [Pi.add_apply,range_one,sum_singleton,add_sub_right_comm] using he

include h hL

lemma nonnegative (n : ℕ) : 0 ≤ b L n := by
  rcases hL.eq_or_lt with rfl|hp
  · cases n with
    | zero => rw [h.boundary 0 le_rfl]; norm_num
    | succ k => rw [h.initial]
  exact (h.positive hp n).le

theorem mass_nonneg (n : ℕ) : 0 ≤ mass (b L) L c t n := by
  cases n with
  | zero => exact sq_nonneg _
  | succ n => exact mul_nonneg (nonnegative h hL _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem total : HasSum (mass (b L) L c t) (K (b L) L c t t) := by
  obtain ⟨hx,hv⟩ := growth_coordinates h hL (show 0 < |t|+1 by positivity) c
  have hx' := ((hx.mul hx).weighted h hL).summable (inside t)
  have hv' := ((hv.mul hv).shifted h hL).summable (inside t)
  exact regroup (by simp only [mass,h.boundary L hL,one_mul,pow_two])
    (fun n => by simp only [mass,mul_add,pow_two]) hx' hv'

theorem energy_sum : HasSum (energy (b L) L c t)
    (deriv (fun u => deriv (fun l => K (b L) L c l u) t) t) := by
  have hr : 0 < |t|+1 := by positivity
  have hx := (growth_derivatives h hL hr c).1
  have hv := growth_deriv_V h hL hr c
  have hx' := ((hx.mul hx).weighted h hL).summable (inside t)
  have hv' := ((hv.mul hv).shifted h hL).summable (inside t)
  rw [(mixed_series h hL c t).deriv]
  exact regroup (by simp only [energy,h.boundary L hL,one_mul,pow_two])
    (fun n => by simp only [energy,mul_add,pow_two]) hx' hv'

lemma exponential_weight {u : ℕ → ℝ} (hu : Growth (Ioo (-(|t|+1)) (|t|+1)) (fun n _ => u n)) :
    Summable (fun n => u n * mass (b L) L c t n) := by
  obtain ⟨hx,hv⟩ := growth_coordinates h hL (show 0 < |t|+1 by positivity) c
  have hs := ((hu.next.mul ((hx.next.pow 2).add (hv.pow 2))).shifted h hL).summable (inside t)
  apply (summable_nat_add_iff 1).mp
  exact hs.congr (fun n => by rw [mass]; ring)

theorem exponential_moments (r : ℝ) :
    Summable (fun n : ℕ => exp ((n:ℝ)*r) * mass (b L) L c t n) := by
  refine exponential_weight h hL c t ⟨1,exp r,zero_le_one,(exp_pos _).le,fun n _ _ => ?_⟩
  simp [exp_nat_mul,abs_of_pos (exp_pos _)]

theorem moments (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^k * mass (b L) L c t n) :=
  exponential_weight h hL c t ((Growth.index _).pow k)

theorem cumulative_limit : Tendsto (P (b L) L c t) atTop (𝓝 (K (b L) L c t t)) := by
  have he := ((total h hL c t).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,cumulative h hL] using he

theorem moment_limit (k : ℕ) : Tendsto (moment (b L) L c t k) atTop
    (𝓝 (∑' n : ℕ, (n:ℝ)^k * mass (b L) L c t n)) :=
  (moments h hL c t k).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)

theorem speed_limit : Tendsto (speed (b L) L c t) atTop
    (𝓝 (deriv (fun u => deriv (fun l => K (b L) L c l u) t) t)) :=
  (energy_sum h hL c t).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end Kpz.Profile.Schur.Axis
