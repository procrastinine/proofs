import Kpz.Profile.ScatterMomentLocal
import Kpz.Profile.ScatterOpticalVariance
import Kpz.Transport.ChargeIndependence

/-!
# A charge attaining the separation bound

The colour used to test the two rows may depend on their representation
and rapidities. Every such choice gives the same normalized physical
spectral measures.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def lossBound (d a s : ℕ) (u : ℝ) :=
  4*u^2*rowVariance d a s / (4*u^2+rowVariance d a s)

omit [NeZero d] in
lemma basis_charge (S : Kpz.LaxFamily.Setting n d) (i : Fin n) :
    chi (S.V.T i) = S.V.cT ∧ S.V.T i ≠ 0 := by
  have h : tauA (S.V.T i * S.V.T i) = (S.V.cT : ℂ) :=
    (S.V.trace_orth i i).trans (ite_eq_left rfl)
  have hχ := congrArg Complex.re h
  rw [tauA_re, Fintype.card_fin, Complex.ofReal_re] at hχ
  refine ⟨hχ,fun hzero => S.cV_pos.ne' ?_⟩
  rw [← hχ,hzero,zero_mul,trace_zero,Complex.zero_re,zero_div]

lemma rowVariance_pos (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) :
    0 < rowVariance d a s := by
  rw [rowVariance_factor]
  have := varianceRatio_pos hd ha₁ ha
  have : 0 < s := hs
  positivity

lemma lossBound_nonneg (hd : 2 ≤ d) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u : ℝ) :
    0 ≤ lossBound d a s u := by
  have := rowVariance_pos hd ha₁ ha hs
  unfold lossBound
  positivity

theorem select_charge (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u : ℝ) :
    ∃ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q ∧ q ≠ 0 ∧ trace q = 0 ∧
      lossBound d a s u ≤ rowLoss R hS ha₁ ha q (-u) u := by
  obtain ⟨U,he⟩ := (R.evaluation ha.le).exists_exchange (R.evaluation ha.le) (-u) u
  obtain ⟨i,hi⟩ := exchange_direction R hS ha.le he
  obtain ⟨hχ,h₀⟩ := basis_charge S i
  have hh := S.V.herm i
  have ht := S.V.trace_T i
  refine ⟨_,hh,h₀,ht,?_⟩
  have hγ := rowVariance_pos S.two_le ha₁ ha hs
  have hm : 0 < 4*u^2+rowVariance d a s := by positivity
  rw [rowLoss,hχ,cut_exact S hS R R ha₁ ha hh ht he,lossBound,
    div_le_div_iff₀ hm S.cV_pos]
  dsimp only at hi
  rw [show (-u-u)^2 = 4*u^2 by ring] at hi
  linear_combination hi / 2

end Kpz.Profile.Optical
