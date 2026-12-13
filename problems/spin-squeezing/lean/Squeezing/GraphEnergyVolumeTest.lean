module

public import Squeezing.DiagonalPressureTest
public import Squeezing.ProductEnergyGibbs

@[expose] public section

/-!
# A pressure lower bound with a measured record

Tilting the reference probabilities by a positive test gives an
extra logarithmic term beyond the ordinary product trial. Its cost
is the expected penalty for that trial's observed record.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

open ProductEnergy
variable {N : ℕ} {ρ σ H A B : Op N} {β : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι]


def weight (q E : ι → ℝ) := ∑ i, q i * Real.exp (-E i)

theorem weight_pos {q : ι → ℝ} (hq : ∀ i, 0 < q i) (E : ι → ℝ) : 0 < weight q E :=
  sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _)) univ_nonempty

theorem tilt (p q E : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (h : ∑ i, p i = 1) :
    - Real.log (weight q E) ≤
      (∑ i, p i*(Real.log (p i)-Real.log (q i))) + ∑ i, p i*E i := by
  let r := fun i => q i*Real.exp (-E i)/weight q E
  have hw := weight_pos hq E
  have hr : ∀ i, 0 < r i := fun i => div_pos (mul_pos (hq i) (Real.exp_pos _)) hw
  have ht : ∑ i, r i = 1 := by
    unfold r
    rw [←sum_div]
    exact div_self hw.ne'
  have hh := DiagonalPressure.log_sum p r (fun i => (hp i).le) hr ht
  have he (i : ι) : p i*(Real.log (r i)-Real.log (p i)) =
      -p i * Real.log (weight q E) -
        (p i*(Real.log (p i)-Real.log (q i))+p i*E i) := by
    unfold r
    rw [Real.log_div (mul_pos (hq i) (Real.exp_pos _)).ne' hw.ne',
      Real.log_mul (hq i).ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  simp only [he,sum_sub_distrib,sum_add_distrib,←sum_mul,sum_neg_distrib,h,
    Real.log_one,mul_zero] at hh
  linarith only [hh]

theorem relative_test (a : Frame ρ A) (b : Frame σ B)
    (e : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) :
    -Real.log (weight (fun i => expval σ (e i)) E) ≤
      mean ρ (A-B) + ∑ i, expval ρ (e i)*E i := by
  apply (tilt _ _ E (fun i => DiagonalPressure.pos e i a)
    (fun i => DiagonalPressure.pos e i b) (a.density.trace_in e)).trans
  exact add_le_add (DiagonalPressure.relative a b e) le_rfl

theorem pressure_test (a : Frame ρ A) (h : H.toLinearMap.IsSymmetric)
    (e : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (β : ℝ) :
    -mean ρ A - β * mean ρ H - (∑ i, expval ρ (e i)*E i) -
      Real.log (weight (fun i => expval (base H β) (e i)) E) ≤ logZ H β := by
  have hh := relative_test a (gibbsFrame h β) e E
  rw [mean_sub,gibbsLog,mean_sub,←Complex.ofReal_neg,mean_scale,mean_scale,
    mean_one a.trace,mul_one] at hh
  linarith only [hh]

end Squeezing.GraphEnergy.Volume
