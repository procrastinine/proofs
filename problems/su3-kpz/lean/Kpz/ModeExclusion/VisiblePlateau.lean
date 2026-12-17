import Kpz.ModeExclusion.MarkTransport
import Kpz.LaxFamily.Exists

/-!
# A finite-scale lower estimate for the measured Wick covariance

The two sides involve only the exchange evolution, the spin direction
and elementary constants. No limiting law is assumed.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


def markScale (d a N : ℕ) : ℝ :=
  Real.sqrt ((((d:ℝ)^2 - 1) / (4*d^2)) * (rowVariance d a (2*N-a)/N^2))

def markOverlap (d a N : ℕ) : ℝ :=
  (1/(d:ℝ)) * (rowVariance d a (2*N-a)/N^2) * (1-1/(N:ℝ)^2)^(N^2)

private lemma sum_time (T : ℕ) :
    ∑ i ∈ range T,(i:ℝ) = (T:ℝ)*(T-1)/2 := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

include ha₁ ha in
theorem visible
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    {N M T : ℕ} (hN : a < 2*N) (hM : 1 ≤ M) (hT : 1 ≤ T) :
    markOverlap d a N ≤
      Real.sqrt (lagAverage (observed q N) T M) * markScale d a N +
      3*Real.sqrt (bound q)*(N:ℝ)^2*(T-1)/Real.sqrt M := by
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d (by omega)
  let X := probe q N M
  let Y := witness hS ha₁ ha N M
  let A := ∑ i ∈ range T,forward X N i
  let C := 6*Real.sqrt (bound q)*(N:ℝ)^2/Real.sqrt M
  have hn' : ‖Y‖ = markScale d a N := by
    rw [markScale,←witness_norm hS ha₁ ha hN hM,Real.sqrt_sq (norm_nonneg _)]
  have ha' : Real.sqrt (lagAverage (observed q N) T M) * T = ‖A‖ := by
    have hp : 0 < (T:ℝ) := by exact_mod_cast hT
    rw [observed_average,Real.sqrt_div (by positivity),Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hp.le,div_mul_cancel₀ _ hp.ne']
  have hi (i : ℕ) : markOverlap d a N ≤ (⟪forward X N i,Y⟫_ℂ).re + C*i := by
    have h₁ : (⟪forward X N i,forward Y N i - Y⟫_ℂ).re ≤ C*i := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      have hv : ‖forward X N i‖ ≤ Real.sqrt (bound q) := by
        rw [forward,Bond.norm_U]
        exact Real.le_sqrt_of_sq_le (norm_probe hh ht hn N M)
      refine (mul_le_mul hv (witness_transport hS ha₁ ha hP hN i) (norm_nonneg _) (by positivity)).trans_eq ?_
      dsimp only [C]
      ring
    rw [inner_sub_right,Complex.sub_re,forward,forward,Bond.inner_U,
      show (⟪X,Y⟫_ℂ).re = markOverlap d a N by
        rw [probe_witness hS ha₁ ha hh ht hN hM,Complex.ofReal_re,hn];rfl] at h₁
    exact sub_le_iff_le_add'.mp h₁
  have h := sum_le_sum (s:=range T) fun i _ => hi i
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,←Complex.re_sum,←sum_inner,
    ←mul_sum,sum_time] at h
  have h' : (⟪A,Y⟫_ℂ).re ≤
      Real.sqrt (lagAverage (observed q N) T M) * T * markScale d a N :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [ha',hn']))
  have hp : 0 < (T:ℝ) := by exact_mod_cast hT
  apply le_of_mul_le_mul_left _ hp
  refine (h.trans (add_le_add_left h' _)).trans_eq ?_
  unfold C
  ring

end Kpz.ModeExclusion.Microscopic
