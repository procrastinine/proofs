import Kpz.ThermalRegister.CutPull

/-!
# Orthogonality on the extended half of a cut

Tests may vary with the length of the interval as long as their
operator norms stay bounded. Such a class is stable under the
finite pullback, including its exponentially small error.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology

def CutBound (A : CutSeries α d) : Prop := ∃ M : ℝ, ∀ᶠ n in atTop, ‖A n‖ ≤ M

lemma Half.relabel {b : Bool} {X : Joint α d (n+1)} (h : Half b k X) (e : α ≃ γ) :
    Half b k (relabel e X) := by
  intro i hi u v
  have he := congrArg (Auxiliary.relabel e) (h i hi u v)
  simpa only [SU_E,map_mul,relabel_site] using he

lemma CutBound.relabel {A : CutSeries α d} (h : CutBound A) (e : α ≃ γ) :
    CutBound (fun n => Auxiliary.relabel e (A n)) := by
  unfold CutBound at h ⊢
  simpa only [relabel_norm] using h

lemma CutBound.insert {A : CutSeries γ d} (h : CutBound A) (R : Gate α d) (b : Bool) :
    CutBound (fun n => insertSide R b (n+2) (A n)) := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,hM.mono fun n hn =>
    (NonUnitalStarAlgHom.norm_apply_le (insertSide R b (n+2)) (A n)).trans hn⟩

end Auxiliary

namespace Train

open Filter
open scoped Topology

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (β : ℝ) (b : Bool)

/-- All tests on the selected half, including all the registers.
Using the raw left factor instead of its adjoint describes exactly
the same collection because the half is closed under adjoints. -/
def HalfZero (T : Train η R) (β : ℝ) (b : Bool) (A : CutSeries α d) : Prop :=
  ∀ B : CutSeries α d, CutBound B → (∀ᶠ n in atTop, Half b (n+2) (B n)) →
    Tendsto (fun n => gibbs (T.cut (edges n) (n+2)) β (B n * A n)) atTop (𝓝 0)

lemma pull_bound {B : CutSeries (α × γ) d} (hb : CutBound B) :
    CutBound (fun n => T.pull W β b n (B n)) := by
  have hp := Auxiliary.price_pos η (-β) T.B
  have hc := remoteCost_pos η (-β) T.B W.B
  have hd : 0 ≤ T.pullCost W β := by unfold pullCost; positivity
  obtain ⟨M,hM⟩ := hb
  exact ⟨T.pullCost W β * M,hM.mono fun n hn =>
    (T.pull_norm W β b n _).trans (mul_le_mul_of_nonneg_left hn hd)⟩

theorem pull_limit {A : CutSeries γ d} {B : CutSeries (α × γ) d}
    (ha : CutBound A) (hb : CutBound B) :
    Tendsto (fun n => gibbs (T.paired W b (edges n) (n+2)) β
        (B n * insertSide R b (n+2) (A n)) -
      gibbs (W.cut (edges n) (n+2)) β (T.pull W β b n (B n) * A n)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := ha
  obtain ⟨N,hN⟩ := hb
  let C := remoteCost η (-β) T.B W.B
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hl := ((h.const_mul C).mul_const (N*M)).const_mul (2*C)
  simp only [mul_zero,zero_mul] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [hM,hN] with n hm hn
  have hc : 0 < C := remoteCost_pos η (-β) T.B W.B
  exact (T.pull_error W β b n _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul hn hm (norm_nonneg _) ((norm_nonneg _).trans hn))
      (by positivity)) (by positivity))

theorem paired_zero {A : CutSeries γ d} (ha : CutBound A) (hz : W.HalfZero β b A)
    {B : CutSeries (α × γ) d} (hb : CutBound B) (hs : ∀ᶠ n in atTop, Half b (n+2) (B n)) :
    Tendsto (fun n => gibbs (T.paired W b (edges n) (n+2)) β
      (B n * insertSide R b (n+2) (A n))) atTop (𝓝 0) := by
  have he := hz _ (T.pull_bound W β b hb) (hs.mono fun _ h => T.pull_half W β b h)
  simpa only [sub_add_cancel,add_zero] using (T.pull_limit W β b ha hb).add he

theorem right_zero {A : CutSeries γ d} (ha : CutBound A) (hz : W.HalfZero β true A) :
    (T.combine W).HalfZero β true (fun n => includeRight R (n+2) (A n)) :=
  fun _ hb hs => T.paired_zero W β true ha hz hb hs

theorem left_zero {A : CutSeries α d} (ha : CutBound A) (hz : T.HalfZero β false A) :
    (T.combine W).HalfZero β false (fun n => includeLeft S (n+2) (A n)) := by
  intro B hb hs
  let e := Equiv.prodComm α γ
  have he := W.paired_zero T β false ha hz (hb.relabel e) (hs.mono fun _ h => h.relabel e)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [e,paired,Bool.false_eq_true,ite_false]
  rw [insertSide_left,← map_mul,append_cut,relabel_gibbs]

end Train
end Kpz.ThermalTransport
