module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Ordered products of small increments

For a fixed bounded generator, a relative error tending to zero
per unit time suffices for convergence to its exponential. The
factors need not commute, and both their number and the partition
of the time interval may vary.
-/

@[expose] public section

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Increments

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

lemma norm_exponential (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum (𝔸 := A) ℝ, exp_eq_tsum (𝔸 := ℝ) ℝ]
  have h := norm_expSeries_summable' (𝕂 := ℝ) X
  apply (norm_tsum_le_tsum_norm h).trans
  refine h.tsum_le_tsum ?_ (expSeries_summable' (𝕂 := ℝ) ‖X‖)
  intro n
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)

lemma line_norm (X : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • X)‖ ≤ Real.exp (t * ‖X‖) := by
  simpa only [norm_smul,Real.norm_of_nonneg ht] using norm_exponential (t • X)

private lemma price (X : A) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • X)‖ + t ≤ Real.exp (t * (‖X‖+1)) := by
  rw [mul_add,mul_one,Real.exp_add]
  have hm := Real.one_le_exp (mul_nonneg ht (norm_nonneg X))
  have he := Real.add_one_le_exp t
  nlinarith only [line_norm X ht, mul_le_mul_of_nonneg_right hm ht,
    mul_le_mul_of_nonneg_left he (Real.exp_pos (t*‖X‖)).le]

lemma factor {X U : A} {t ε : ℝ} (ht : 0 ≤ t) (hε : ε ≤ 1)
    (h : ‖U - exp (t • X)‖ ≤ ε*t) : ‖U‖ ≤ Real.exp (t * (‖X‖ + 1)) := by
  apply le_trans _ (price X ht)
  have hu := norm_add_le (U - exp (t • X)) (exp (t • X))
  rw [sub_add_cancel] at hu
  linarith only [hu,h,mul_le_mul_of_nonneg_right hε ht]

variable {ι : Type*} {t : ι → ℝ} {U : ι → A} {X : A} {ε : ℝ}

def elapsed (L : List ι) (t : ι → ℝ) := (L.map t).sum

lemma time_nonneg {L : List ι} (ht : ∀ i ∈ L, 0 ≤ t i) : 0 ≤ elapsed L t :=
  List.sum_nonneg fun _ h => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ht _ hi

theorem error [CompleteSpace A] {L : List ι} (hε : 0 ≤ ε) (h₁ : ε ≤ 1) (ht : ∀ i ∈ L, 0 ≤ t i)
    (h : ∀ i ∈ L, ‖U i - exp (t i • X)‖ ≤ ε*t i) :
    ‖(L.map U).prod - exp (elapsed L t • X)‖ ≤
      ε * elapsed L t * Real.exp (elapsed L t * (‖X‖+1)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  induction L with
  | nil => simp [elapsed]
  | cons i L ih =>
    have hi : 0 ≤ t i := ht i (by simp)
    have hL : ∀ j ∈ L, 0 ≤ t j := fun j hj => ht j (List.mem_cons_of_mem _ hj)
    have hp := time_nonneg hL
    have he := h i (by simp)
    have hU := factor hi h₁ he
    have hV := (price X hp)
    have hd := ih hL (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hc : Commute (t i • X) (elapsed L t • X) := by
      rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm]
    rw [show elapsed (i::L) t = t i + elapsed L t from rfl,List.map_cons,List.prod_cons,
      add_smul,exp_add_of_commute hc]
    let P := exp (t i • X)
    let Q := exp (elapsed L t • X)
    have hq : ‖Q‖ ≤ Real.exp (elapsed L t * (‖X‖+1)) := by
      unfold Q
      linarith only [hp,hV]
    have hr : 1 ≤ Real.exp (t i * (‖X‖+1)) :=
      Real.one_le_exp (mul_nonneg hi (by positivity))
    rw [show U i * (L.map U).prod - P * Q =
      U i * ((L.map U).prod-Q) + (U i-P)*Q by noncomm_ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    apply (add_le_add (mul_le_mul hU hd (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul he hq (norm_nonneg _) (mul_nonneg hε hi))).trans
    rw [add_mul (t i),Real.exp_add]
    have aux := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (mul_nonneg hε hi) (Real.exp_pos (elapsed L t * (‖X‖+1))).le)
    linarith only [aux]

/-- Only the total time is held fixed. Both the indexing set and
the ordered list of factors are allowed to change. -/
theorem converges [CompleteSpace A] {σ : ℕ → Type*} {L : ∀ j, List (σ j)}
    {τ : ∀ j, σ j → ℝ} {V : ∀ j, σ j → A} {T : ℝ}
    (ht : ∀ j i, i ∈ L j → 0 ≤ τ j i)
    (hs : ∀ j, elapsed (L j) (τ j) = T)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i ∈ L j,
      ‖V j i - exp (τ j i • X)‖ ≤ ε * τ j i) :
    Tendsto (fun j => ((L j).map (V j)).prod) atTop (𝓝 (exp (T • X))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have p : 0 ≤ T := (hs 0) ▸ time_nonneg (ht 0)
  let B := T * Real.exp (T * (‖X‖+1))
  have hB : 0 ≤ B := mul_nonneg p (Real.exp_pos _).le
  let ε := min 1 (δ / (B+1))
  have he : 0 < ε := by unfold ε; positivity
  have hb : ε*(B+1) ≤ δ := (le_div_iff₀ (by linarith only [hB])).mp (min_le_right _ _)
  filter_upwards [h ε he] with j hj
  have hh := error he.le (min_le_left _ _) (ht j) hj
  rw [hs j,mul_assoc] at hh
  rw [dist_eq_norm]
  exact hh.trans_lt (by change ε * B < δ; linarith only [he,hb])

end Kpz.Profile.UniformColour.Certificate.Square.Increments
