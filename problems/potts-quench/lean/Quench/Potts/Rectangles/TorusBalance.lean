module

public import Quench.Potts.Rectangles.TorusStability
public import Quench.Potts.Rectangles.TorusTests

/-!
# Excluding a persistent imbalance in two rational comparisons
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

/-- On arbitrarily long chains of rational dilations a bounded quantity
cannot drop by a fixed positive amount per step. -/
theorem bounded_dilation (F : ℕ → ℝ) {B ε : ℝ} (hi : 0 < i) (hj : 0 < j)
    (hB : ∀ n, 0 < n → |F n| ≤ B) (he : 0 < ε) :
    ¬ ∀ᶠ k : ℕ in atTop, ε ≤ F (i*k) - F (j*k) := by
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have ht (a k : ℕ) (hk : N ≤ k) :
      a * ε ≤ F (i^a*k) - F (j^a*k) := by
    induction a generalizing k with
    | zero => simp
    | succ a ih =>
      have h₁ : N ≤ i^a*k :=
        hk.trans (by simpa using Nat.mul_le_mul_right k (show 1 ≤ i^a from pow_pos hi a))
      have h₂ : N ≤ j*k := hk.trans (by simpa using Nat.mul_le_mul_right k hj)
      have hh := hN _ h₁
      rw [pow_succ',pow_succ,mul_assoc i,mul_assoc (j^a),Nat.cast_succ]
      rw [mul_left_comm j (i^a)] at hh
      linarith [ih _ h₂]
  obtain ⟨a,ha⟩ := exists_nat_gt (2*B/ε)
  rw [div_lt_iff₀ he] at ha
  have hv := ht a (N+1) (Nat.le_succ N)
  linarith [(abs_le.mp (hB (i^a*(N+1)) (by positivity))).2,
    (abs_le.mp (hB (j^a*(N+1)) (by positivity))).1]

theorem no_imbalance (F G : ℕ → ℝ) {B ε : ℝ} (hB : ∀ n, 0 < n → |F n| ≤ B)
    (he : 0 < ε) (h : Tendsto (fun n : ℕ => G (100*n) - (F (5*n) - F (7*n))) atTop (𝓝 0)) :
    ¬ ∀ᶠ n : ℕ in atTop, Even n → ε ≤ G n := by
  intro hg
  refine bounded_dilation F (show 0 < 5 by decide) (show 0 < 7 by decide) hB (half_pos he) ?_
  filter_upwards [(times_atTop (show 0 < 100 by decide)).eventually hg,
    h.eventually (gt_mem_nhds (half_pos he))] with n hn ht
  have hh := hn (Even.mul_right (by decide : Even 100) n)
  linarith

namespace ThermalTest

def smallDiff (Z : ℕ → ℝ → ℝ) (n : ℕ) := Z n (5/7) - Z n (7/5)
def largeDiff (Z : ℕ → ℝ → ℝ) (n : ℕ) :=
  Z n (25/49) - Z n (49/25) - 2.54 * smallDiff Z n

end ThermalTest

open ThermalTest

namespace TorusBound
variable (H : TorusBound C P) {ε : ℝ}
include H D

theorem first_balance (he : 0 < ε) :
    ¬ ∀ᶠ n : ℕ in atTop, Even n → ε ≤ smallDiff (torusValue C l) n := by
  obtain ⟨U,hU⟩ := D.torus_bounded (H.bounded_heat D) (show 0 < 5/7 by norm_num)
  refine no_imbalance (fun k => torusValue C l (20*k) (5/7)) _ (B := U)
    (fun n hn => hU _ (by positivity)) he ?_
  have h := (H.integer_exchange D (show 0 < 25 by decide) (show 0 < 35 by decide)).neg
  norm_num at h
  refine h.congr (fun n => ?_)
  rw [smallDiff,← mul_assoc,← mul_assoc]
  norm_num

theorem second_balance (he : 0 < ε) :
    ¬ ∀ᶠ n : ℕ in atTop, Even n → ε ≤ largeDiff (torusValue C l) n := by
  obtain ⟨U,hU⟩ := D.torus_bounded (H.bounded_heat D) (show 0 < 5/7 by norm_num)
  obtain ⟨V,hV⟩ := D.torus_bounded (H.bounded_heat D) (show 0 < 25/49 by norm_num)
  let F (k : ℕ) := torusValue C l (20*k) (25/49) + torusValue C l (28*k) (25/49) -
    2.54 * torusValue C l (20*k) (5/7)
  have hf (k : ℕ) (hk : 0 < k) : |F k| ≤ 2*V+2.54*U := by
    have h₁ := abs_le.mp (hU (20*k) (by positivity))
    have h₂ := abs_le.mp (hV (20*k) (by positivity))
    have h₃ := abs_le.mp (hV (28*k) (by positivity))
    unfold F
    rw [abs_le]
    constructor <;> linarith
  refine no_imbalance F _ hf he ?_
  have h := (H.integer_exchange D (show 0 < 25 by decide) (show 0 < 49 by decide)).neg.sub
    ((H.integer_exchange D (show 0 < 25 by decide) (show 0 < 35 by decide)).neg.const_mul 2.54)
  norm_num at h
  refine h.congr (fun n => ?_)
  unfold F largeDiff smallDiff
  simp only [← mul_assoc]
  norm_num
  ring

end TorusBound

end Quench.Potts
end
