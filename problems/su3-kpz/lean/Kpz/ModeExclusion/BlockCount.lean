import Kpz.ModeExclusion.BlockShift
import Kpz.ThermalTransport.Wave

/-!
# Exact triangular weights for a microscopic block

Counting pairs of sites at a given separation identifies the
lattice average with a cosine integral at every finite scale.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

lemma separation_count (n : ℕ) (y : ℤ) : cN n y = n - y.natAbs := by
  refine le_antisymm ?_ (by have := cN_ge n y; omega)
  have hc := Finset.card_le_card_of_injOn
    (s := (range n ×ˢ range n).filter fun p : ℕ × ℕ => (p.2:ℤ) - p.1 = y)
    (t := range (n-y.natAbs)) (fun p => min p.1 p.2)
    (fun p hp => by
      simp only [Finset.coe_filter,mem_product,mem_range,Set.mem_ofPred_eq] at hp
      rw [Finset.mem_coe,mem_range]
      change min p.1 p.2 < _
      omega)
    (by
      intro p hp r hr h
      simp only [Finset.coe_filter,mem_product,mem_range,Set.mem_ofPred_eq] at hp hr
      simp only at h
      exact Prod.ext (by omega) (by omega))
  rw [card_range] at hc
  exact hc

lemma separation_tent (N : ℕ) (h : 0 < N) (y : ℤ) :
    (cN N y:ℝ) / (N:ℝ) = Clock.tent 1 (y/(N:ℝ)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast h
  have he : (y.natAbs : ℝ) = |(y:ℝ)| := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [separation_count,Clock.tent,abs_one,abs_div,abs_of_pos hn,
    ← he]
  rcases le_total y.natAbs N with hy|hy
  · have hr : (y.natAbs:ℝ) ≤ (N:ℝ) := by exact_mod_cast hy
    rw [Nat.cast_sub hy,sub_div,div_self (by positivity),
      max_eq_left (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hr))]
  · have hr : (N:ℝ) ≤ (y.natAbs:ℝ) := by exact_mod_cast hy
    rw [Nat.sub_eq_zero_of_le hy,Nat.cast_zero,zero_div,
      max_eq_right (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hr))]

lemma separation_average (g : ℤ → ℝ) (N : ℕ) (h : 0 < N) :
    (∑ i ∈ range N, ∑ j ∈ range N, g ((j:ℤ)-i)) / (N:ℝ) =
      ∑' y : ℤ, Clock.tent 1 (y/(N:ℝ)) * g y := by
  have he : (∑ i ∈ range N, ∑ j ∈ range N, g ((j:ℤ)-i)) =
      ∑' y : ℤ, (cN N y:ℝ) * g y := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_natCast]
    exact Kpz.ThermalTransport.Equilibrium.lag_sum (fun y => g y) _
  rw [he,← tsum_div_const]
  refine tsum_congr fun y => ?_
  rw [← separation_tent N h]
  ring

end Kpz.ModeExclusion.Microscopic
