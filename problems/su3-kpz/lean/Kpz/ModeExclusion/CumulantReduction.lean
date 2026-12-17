import Kpz.ModeExclusion.BlockCubic
import Kpz.ModeExclusion.BlockCounts

/-!
# From difference cumulants to two measured correlation sums

The fourth cumulant on the full grid is six times the square
correlation, less twelve times the squared spin correlations,
up to terms which vanish in the two successive limits.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Real MeasureTheory Kpz.Profile Kpz.Transport Kpz.Profile.UniformColour
open Kpz.Profile.UniformColour.Certificate Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

variable {G : ℝ → ℝ} {N M t : ℕ}

lemma powerCorr_sum (q : Matrix (Fin d) (Fin d) ℂ) (N t M k l : ℕ) :
    powerCorr q N t M k l =
      (M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, centerProduct q N t i j k l := by
  let a := fun i => blockCenter q N i k
  have he : forward (averageBlock a M) N t = averageBlock (fun i => forward (a i) N t) M := by
    rw [forward,averageBlock,map_smul,map_sum]
    rfl
  rw [powerCorr,powerPulse,powerPulse,he,average_pair,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
  simp only [Complex.re_sum,centerProduct,a]

def correction (q : Matrix (Fin d) (Fin d) ℂ) (N t M : ℕ) :=
  2*(M:ℝ)*((blockMoment q N 4).re - 3) - 4*powerCorr q N t M 3 1 -
    4*powerCorr q N t M 1 3 + 24*powerCorr q N t M 1 1

theorem cumulant_grid (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hN : 0 < N) (hM : 0 < M) (t : ℕ) :
    cumulantGrid q N t M =
      6*observed q N t M - 12*corrGrid q N t M + correction q N t M := by
  have he : observed q N t M = powerCorr q N t M 2 2 := by
    rw [powerCorr,powerPulse_second hh ht hn,observed]
  have hm : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [cumulantGrid,cumulant_expand hh ht hn hN,he,correction,powerCorr_sum,corrGrid,
    sum_sub_distrib,sum_add_distrib,← Finset.mul_sum, sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

lemma fourth_error (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    Tendsto (fun p : ℕ × ℕ => 2*(p.1:ℝ)*((blockMoment q p.2 4).re - 3))
      spatialLimit (𝓝 0) := by
  have hr : Tendsto (fun N => (blockMoment q N 4).re) atTop (𝓝 3) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp (block_fourth hh ht hn)
  refine spatialLimit_of_tendsto (f:=fun M N => 2*(M:ℝ)*((blockMoment q N 4).re-3))
    (.of_forall fun M => ?_)
  simpa using (hr.sub_const 3).const_mul (2*(M:ℝ))

theorem correction_limit (h : StrongLimit q G) (hd : 2 ≤ d) (hh : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hn : chi q = 1) (t : ℕ) :
    Tendsto (fun p : ℕ × ℕ => correction q p.2 t p.1) spatialLimit (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃⟩ := mixed_limits h hd hh h0 ht hn t
  have he := (((fourth_error hh ht hn).sub (h₂.const_mul 4)).sub
    (h₃.const_mul 4)).add (h₁.const_mul 24)
  norm_num at he
  exact he

end Kpz.ModeExclusion.Microscopic
