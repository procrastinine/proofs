import Kpz.ThermalRegister.CutCenterBound
import Kpz.ThermalRegister.CutBoxNorm

/-!
# Finite centering with uniform limiting estimates

The choice of the orthogonal residual is independent of all error
tolerances. Thus the finite-box estimate applies to a single sequence
for both halves and for every sufficiently large box.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (W : Train η S)

open Filter

variable [Nonempty α] (β : ℝ) {r : ℕ} {B q M : ℝ}

lemma localCut_of_middle {X : CutSeries α d} (ha : ∀ᶠ n in atTop, Middle n r (X n))
    (hn : T.NormBound β X M) : LocalCut X := by
  refine ⟨⟨r,ha⟩,(T.baseCost β)^(r+1) *
      (freeCost η β T.B ^ 2 * correctionBound η (β/2)^4 * (M+1)),?_⟩
  filter_upwards [ha,hn 1 one_pos,eventually_ge_atTop r] with n h h₁ h₂
  exact (T.rms_to_op_local β h₂ h).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg _) (by positivity)))
    (pow_nonneg (T.baseCost_pos β).le _))

lemma FixedEnds.centered_series {T : Train η R} (h : T.FixedEnds) (hB : T.B ≤ B)
    (hq : 2 ≤ q) (hr : 1 ≤ r) {X : CutSeries α d}
    (ha : ∀ᶠ n in atTop, Middle n r (X n)) (hn : T.NormBound β X M)
    {D : Bool → ℝ} (hd : ∀ b, 0 ≤ D b) (ht : ∀ b, T.HalfBound β b X (D b)) :
    ∃ Y : CutSeries α d, LocalCut Y ∧ (∀ᶠ n in atTop, Middle n r (Y n)) ∧
      T.NormBound β Y M ∧
      T.NormBound β (X-Y) ((D false+D true) * splitCost η β B ^ 2) ∧
      ∀ b, T.HalfBound β b Y (sliceCost η β B q * (1/q)^r * M) := by
  classical
  have hs (n : ℕ) : ∃ Y : Joint α d (edges n+1), r ≤ edges n → Middle n r (X n) →
      Middle n r Y ∧ T.rms β n Y ≤ T.rms β n (X n) ∧
      (∀ D : Bool → ℝ, (∀ b, 0 ≤ D b) → (∀ b, T.TestBound β b (X n) (D b)) →
        T.rms β n (X n-Y) ≤ (D false+D true) * splitCost η β B ^ 2) ∧
      ∀ b, T.TestBound β b Y (sliceCost η β B q * (1/q)^r * T.rms β n Y) := by
    by_cases hu : r ≤ edges n ∧ Middle n r (X n)
    · obtain ⟨Y,hY⟩ := h.centered_all β hB hq hr hu.1 hu.2
      exact ⟨Y,fun _ _ => hY⟩
    · exact ⟨0,fun a b => (hu ⟨a,b⟩).elim⟩
  choose Y hY using hs
  have ha' := (ha.and (eventually_ge_atTop r)).mono fun n h =>
    hY n (by unfold edges; omega) h.1
  have hm := ha'.mono fun n h => h.1
  have hn' : T.NormBound β Y M := by
    intro ε hε
    filter_upwards [ha',hn ε hε] with n he hf using he.2.1.trans hf
  refine ⟨Y,T.localCut_of_middle β hm hn',hm,hn',?_,?_⟩
  · intro ε hε
    have hp := splitCost_pos η β B
    let δ := ε / (2 * splitCost η β B ^ 2)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [ha',ht false δ hδ,ht true δ hδ] with n he hf hg
    refine (he.2.2.1 (fun b => D b + δ) (fun b => add_nonneg (hd _) hδ.le)
      (by rintro (_|_); exact hf; exact hg)).trans ?_
    unfold δ
    exact le_of_eq (by field_simp; ring)
  · intro b ε hε
    let c := sliceCost η β B q * (1/q)^r
    have hc : 0 < c :=
      mul_pos (sliceCost_pos _ _ _ _ (by linarith)) (by positivity)
    filter_upwards [ha',hn' (ε/c) (div_pos hε hc)] with n he hf
    apply (he.2.2.2 b).mono
    refine (mul_le_mul_of_nonneg_left hf hc.le).trans ?_
    rw [mul_add,mul_div_cancel₀ _ hc.ne']

end Train
end Kpz.ThermalTransport
