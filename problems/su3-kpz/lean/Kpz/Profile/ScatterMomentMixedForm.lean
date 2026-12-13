import Kpz.Profile.ScatterMomentGram
import Kpz.Profile.ScatterMomentForm

/-!
# Mixed first spectral moment of two opposite rapidities

After subtracting the two single-row terms, the current pairing is the
first difference of the cut correlation. The two known geometric tails
give the leading term, and the coefficient at zero separation contributes
at most a constant times the squared dispersion.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {q : Matrix (Fin d) (Fin d) ℂ} {k : ℝ}

lemma derivativePair_split {A : Kf d →L[ℂ] Kf d}
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hA : timeInvariant k A) (B : Kf d →L[ℂ] Kf d) :
    (derivativePair q k (ContinuousLinearMap.adjoint A * B)).re =
      (conj (ck k) * ⟪A (xk q k) - xk q k,B (ek q k) - ek q k⟫_ℂ).re -
      (derivativePair q k A).re + (derivativePair q k B).re := by
  have hz := derivativePair_one_re hh h₀ ht k
  have ha := congrArg Complex.re (derivativePair_skew hh h₀ ht hA)
  rw [Complex.neg_re,Complex.conj_re,derivativePair,ContinuousLinearMap.adjoint_inner_right,
    map_smul,inner_smul_left (A (xk q k))] at ha
  rw [derivativePair,one_apply_eq_self,inner_smul_left (xk q k)] at hz
  rw [derivativePair_product,inner_sub_left,inner_sub_right,inner_sub_right,mul_sub,mul_sub,
    mul_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re]
  conv_rhs => arg 2; rw [derivativePair, inner_smul_left (xk q k)]
  linarith

variable (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

lemma lag_transform (hP : S.h = swapM) (hs : 1 ≤ s)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u k : ℝ) :
    let T := fun v => (R.realGate S hS ha.le ha₁ v).Tf k
    let W := rowDenom a s u
    let L := rowLoss R hS ha₁ ha q (-u) u
    let ε := rowLag R hS ha₁ ha q (-u) u 0
    (conj (ck k) * ⟪T (-u) (xk q k)-xk q k,T u (ek q k)-ek q k⟫_ℂ).re =
      Dk k^2 * (ε.re + 2*(2*u/W^2*(L-rowVariance d a s))*rowKernel W k) := by
  intro T W L ε
  have hm (m : ℕ) := rowLag_neg R hS ha₁ ha hP hh h₀ ht (-u) u m
  simp only [rowDenom_neg,neg_mul_neg] at hm
  have h := current_fibre_pair (chi_pos hh h₀) (current_fibre R hS ha₁ ha q (-u) k)
    (charge_fibre R hS ha₁ ha hh ht u k) (two_tails (rowDenom_ge ha₁ hs u)
      (rowLag_pos R hS ha₁ ha hP hh h₀ ht (-u) u) hm k)
  rw [h,rowPhase_ck,←mul_assoc,mul_comm (conj _),rowPhase_product,Complex.re_ofReal_mul,
    Complex.add_re,Complex.ofReal_re]

theorem mixed_current_gram (hP : S.h = swapM) (hs : 1 ≤ s)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (u k : ℝ) :
    let T := fun v => (R.realGate S hS ha.le ha₁ v).Tf k
    let W := rowDenom a s u
    let L := rowLoss R hS ha₁ ha q (-u) u
    let ε := rowLag R hS ha₁ ha q (-u) u 0
    (derivativePair q k (ContinuousLinearMap.adjoint (T (-u)) * T u)).re =
      Dk k^2 * (ε.re + 4*u/W^2*L*rowKernel W k) := by
  have hb (v : ℝ) := derivativePair_row R hS ha₁ ha hP hs hh h₀ ht v k
  dsimp only
  rw [derivativePair_split hh h₀ ht (row_timeInvariant R hS ha₁ ha hP (-u) k),
    lag_transform R hS ha₁ ha hP hs hh h₀ ht u k,hb,hb,rowDenom_neg,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,rowKernel_eq (rowDenom_ge ha₁ hs u)]
  ring

end Kpz.Profile.Optical
