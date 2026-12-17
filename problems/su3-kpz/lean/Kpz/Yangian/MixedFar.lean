import Kpz.Yangian.MixedEquations
import Kpz.Yangian.MixedCompatibility

/-!
# Products at the two spectral centers

At nonzero inverse separation the two descriptions are simultaneous
shifts of the same problem. At zero each product reduces to the row
at its own center. The limiting statements allow the unknown auxiliary
matrix to grow without bound.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

namespace Row

variable (A : Row V α) (B : Row V β)

open Filter Topology
open scoped Matrix.Norms.Operator

lemma farA_zero (x : ℝ) : A.farA (β:=β) 0 x = 1 := by simp [farA,Coeff.far]
lemma farB_zero (x : ℝ) : B.farB (α:=α) 0 x = 1 := by simp [farB,Coeff.far]

lemma farA_shift {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    A.farA (β:=β) t x = (t:ℂ)^2 • A.first (x-t⁻¹) := by
  rw [farA,Coeff.far_shift _ _ _ _ (neg_ne_zero.mpr ht),eval_left,inv_neg,← sub_eq_add_neg,
    Complex.ofReal_neg,neg_sq]

lemma farB_shift {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    B.farB (α:=α) t x = (t:ℂ)^2 • B.second (x+t⁻¹) := by
  rw [farB,Coeff.far_shift _ _ _ _ ht,eval_right]

lemma farA_limit {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => A.farA (β:=β) (t n) x) atTop (𝓝 1) := by
  have hc : Continuous (fun t => A.farA (β:=β) t x) := by unfold farA Coeff.far; fun_prop
  simpa only [farA_zero,Function.comp_def] using (hc.tendsto _).comp ht

lemma farB_limit {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => B.farB (α:=α) (t n) x) atTop (𝓝 1) := by
  have hc : Continuous (fun t => B.farB (α:=α) t x) := by unfold farB Coeff.far; fun_prop
  simpa only [farB_zero,Function.comp_def] using (hc.tendsto _).comp ht

lemma ordered_A {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => A.first x * B.farB (t n) x) atTop (𝓝 (A.first x)) ∧
    Tendsto (fun n => B.farB (t n) x * A.first x) atTop (𝓝 (A.first x)) := by
  have h := B.farB_limit (α:=α) ht x
  exact ⟨by simpa only [mul_one] using h.const_mul (A.first x),
    by simpa only [one_mul] using h.mul_const (A.first x)⟩

lemma ordered_B {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => A.farA (t n) x * B.second x) atTop (𝓝 (B.second x)) ∧
    Tendsto (fun n => B.second x * A.farA (t n) x) atTop (𝓝 (B.second x)) := by
  have h := A.farA_limit (β:=β) ht x
  exact ⟨by simpa only [one_mul] using h.mul_const (B.second x),
    by simpa only [mul_one] using h.const_mul (B.second x)⟩

structure CommonExchange (R : ℝ → PairM γ γ) : Prop where
  a : ∀ x y, RTT (A.L x) (A.L y) (R (y-x))
  b : ∀ x y, RTT (B.L x) (B.L y) (R (y-x))
  limit : Tendsto R atBot (𝓝 1)

variable {A B} {R : ℝ → PairM γ γ}

lemma CommonExchange.shift (h : A.CommonExchange B R) {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    RTT (A.first x * B.farB t x) (A.farA t y * B.second y) (R (y-t⁻¹-x)) ∧
    RTT (B.farB t x * A.first x) (B.second y * A.farA t y) (R (y-t⁻¹-x)) := by
  have hb := h.b (x+t⁻¹) y
  rw [show y-(x+t⁻¹) = y-t⁻¹-x by ring] at hb
  have g := ((h.a x (y-t⁻¹)).smul 1 ((t:ℂ)^2)).both (hb.smul ((t:ℂ)^2) 1)
  rw [A.farA_shift ht,B.farB_shift ht]
  simpa only [one_smul,map_smul] using g

lemma CommonExchange.compatible (h : A.CommonExchange B R)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop (𝓝 0))
    (X : ℕ → A.Joint B) {z : Record α β γ}
    (hz : Tendsto (fun n => A.system B (t n) (X n)) atTop (𝓝 z)) :
    Compatible A.L B.L (fun x => Coeff.atA 0 x z.1) (fun y => Coeff.atB 0 y z.1) := by
  intro x y i j k l
  have hp := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht'
    (show ∀ᶠ n in atTop, t n ∈ Set.Ioi (0:ℝ) from .of_forall ht)
  have hi := tendsto_inv_nhdsGT_zero.comp hp
  have hr : Tendsto (fun n => R (y - (t n)⁻¹ - x)) atTop (𝓝 1) := by
    apply h.limit.comp (f:=fun n => y - (t n)⁻¹ - x)
    apply tendsto_atBot.2
    intro b
    filter_upwards [hi.eventually (eventually_ge_atTop (y-x-b))] with n hn
    change y-x-b ≤ (t n)⁻¹ at hn
    linarith
  have hg (n : ℕ) := h.shift (ht n).ne' x y
  have e := RTT.limit (fun n => (X n).val) (fun n => (hg n).1) (fun n => (hg n).2)
    (fun n => A.value_A B (X n) (t n) x) (fun n => A.value_B B (X n) (t n) y)
    (A.ordered_A B ht' x).1 (A.ordered_B B ht' y).1
    (A.ordered_A B ht' x).2 (A.ordered_B B ht' y).2
    (Coeff.limit_A ht' ((continuous_fst.tendsto z).comp hz) x) (Coeff.limit_B ht' ((continuous_fst.tendsto z).comp hz) y) hr i j k l
  rw [entry_extend,entry_extend] at e
  exact e

end Row
end Kpz.Yangian.Mixed
