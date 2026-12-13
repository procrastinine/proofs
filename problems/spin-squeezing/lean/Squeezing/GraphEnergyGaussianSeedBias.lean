module

public import Squeezing.GraphEnergyGaussianSeedMatrix

@[expose] public section

/-!
# Vanishing drift of the scaled y spin

The constant test in the thermal balance identity bounds the mean
frequency by a static commutator term and a vanishing spacing error.
Replacing frequency by the real part of the chord preserves the limit.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {d : Scale} {r ε k u : ℝ} {g : ∀ n, Gibbs r (d.step n)}


def drift (s : Law) (u : ℝ) := s.avg fun i => (chord u (s.gap i)).re

theorem abs_split (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_zero] using abs_sub_le x y 0

theorem frequency_bound (s : Gibbs r ε) :
    |s.test (fun _ => 1)| ≤ s.asymmetry/ε + r^2*ε*s.gaps := by
  have hd : |s.difference (fun _ => 1)| ≤ s.asymmetry := by
    unfold Gibbs.difference Gibbs.asymmetry
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (s.prob i),mul_one,mul_one]
  have hw := s.ward zero_le_one (f:=fun _ => 1) (fun _ => by simp)
  have hε := s.spacing
  apply (mul_le_mul_iff_right₀ hε).mp
  have hh := (abs_split _ (s.difference (fun _ => 1))).trans (add_le_add hw hd)
  rw [abs_mul,abs_of_pos hε] at hh
  exact hh.trans_eq (by field_simp; ring)

theorem drift_error (s : Gibbs r ε) (hu : 0 < u) :
    |drift s.law u - s.test (fun _ => 1)| ≤ 2*u*s.law.total := by
  rw [drift,Gibbs.test,Law.total,←s.law.avg_mul,Law.avg,Law.avg,Law.avg,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (s.law.positive _),mul_one]
  exact mul_le_mul_of_nonneg_left (chord_dist hu _) (s.law.positive _)

theorem drift_limit {v : ℕ → ℝ} (h : Ordered d g) (hu : Window d v) :
    Tendsto (fun n => drift (g n).law (v n)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h.energy
  obtain ⟨B,_,hb⟩ := h.control.total
  have ht := (((hu.small.const_mul 2).mul_const B).add
    (h.comm.add ((d.small.const_mul (r^2)).mul_const C)))
  simp only [mul_zero,zero_mul,add_zero] at ht
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hc,hb] with n hn hi
  rw [Function.comp_apply]
  have hp := hu.pos n
  have he := d.pos n
  exact (abs_split _ ((g n).test (fun _ => 1))).trans (add_le_add
    ((drift_error _ hp).trans (mul_le_mul_of_nonneg_left hi (by positivity)))
    ((frequency_bound _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hn (by positivity)) _)))

theorem increment_mean {N : ℕ} {m : Magnet N} {β : ℝ} (b : m.Frame)
    (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) (u : ℝ) :
    r*gibbs m.H (star m.A * increment m β r ε u) β = drift (b.data hβ hr he).law u := by
  rw [b.weighted,drift,Gibbs.average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.entry_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.entry_star,entry_increment]
  let z := chord u (β/(r*ε)*(b.E j-b.E i))
  let a := b.entry m.A i j
  change r*(b.prob β i*(star a*(z*a)).re) = r*b.prob β i*‖a‖^2*z.re
  rw [show star a*(z*a) = a*star a*z by ring,Complex.star_def,
    Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  ring


end Squeezing.Velocity.Pointer.Seed
