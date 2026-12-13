module

public import Quench.Potts.Columns.Heat
public import Quench.Matrices.GramMinorization
public import Quench.Potts.RowDifferential

/-!
# Uniform control of the spatial transfer at fixed temperature

Over one column the horizontal product lies between one and the
exponential of q times the total time. Removing this product leaves
a rank-one kernel. This gives a temperature-dependent spectral estimate
uniform in the number of time steps and the division into two arcs.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix Real Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ}

theorem column_minorization {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {c : ℝ} (hc : 0 < c) :
    Nonempty (Heat.Minorization (c • column (C := C) d) (exp (q C * ∑ i, d i))) := by
  let w := fun a : Fin n → C => √c * √(columnWeight d a)
  have hn (a) : 0 ≤ w a := by unfold w; positivity
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  have he (a b : Fin n → C) :
      (c • column d) a b = w a * w b *
        ∏ i, (1 + q C * d i * δ (b (finRotate n i)) (a (finRotate n i))) := by
    rw [Matrix.smul_apply, smul_eq_mul]
    unfold column w
    rw [← mul_assoc, mul_mul_mul_comm (√c), Real.mul_self_sqrt hc.le]
  refine ⟨⟨w,hn,?_,Real.one_le_exp_iff.mpr (mul_nonneg hq (sum_nonneg (fun i _ => hd i))),
    ?_,?_⟩⟩
  · obtain ⟨a⟩ := (inferInstance : Nonempty C)
    have hp : 0 < w (fun _ => a) := by
      refine mul_pos (sqrt_pos.mpr hc) (sqrt_pos.mpr (prod_pos fun i _ => ?_))
      rw [δ_self]
      exact add_pos_of_pos_of_nonneg one_pos (hd i)
    exact fun h => hp.ne' (congrFun h _)
  · intro a b
    rw [he]
    exact le_mul_of_one_le_right (mul_nonneg (hn _) (hn _))
      (one_le_prod₀ (fun i _ => le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hq (hd i)) (δ_nonneg _ _))))
  · intro a b
    rw [he, mul_comm (exp _), Finset.mul_sum, Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
      add_nonneg zero_le_one (mul_nonneg (mul_nonneg hq (hd i)) (δ_nonneg _ _))) ?_)
      (mul_nonneg (hn _) (hn _))
    intro i _
    refine (add_le_add_right (mul_le_of_le_one_right (mul_nonneg hq (hd i)) (δ_le_one _ _))
      _).trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp _

namespace Spatial

theorem spacing_sum (t u : ℝ) (k : ℕ) : ∑ i, spacing t u k i = t+u := by
  rw [spacing, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] {t u : ℝ}

theorem comparison (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (k : ℕ) :
    Nonempty (Heat.Minorization (transfer C e t u k) (exp (q C * (t+u)))) := by
  have hd (i : Fin (width k)) : 0 ≤ spacing t u k i := by
    unfold spacing
    induction i using Fin.addCases
    · rw [Fin.append_left]; positivity
    rw [Fin.append_right]; positivity
  simpa only [transfer, spacing_sum] using
    column_minorization (C := C) hd (Real.exp_pos ((t+u)*(e-2)))

theorem peak (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) (k : ℕ) :
    Nonempty (Heat.Peak (transfer C e t u k)) := by
  obtain ⟨D⟩ := comparison C ht hu e k
  exact D.peak (gram C ht hu e k)

def ring (e β : ℝ) (n : ℕ) := trace (heat (C := C) (finRotate n) (n*e) β)

theorem ring_pos (e β : ℝ) (n : ℕ) : 0 < ring C e β n := heat_trace_pos _ _ _

theorem ring_limit (ht : 0 ≤ t) (hu : 0 ≤ u) (e : ℝ) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun k => trace (transfer C e t u k ^ n)) atTop (𝓝 (ring C e (t+u) n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  exact trace_limit ht hu e n

theorem partitions {β : ℝ} (hβ : 0 ≤ β) (e : ℝ) (n : ℕ) :
    ring C e β (n+1)^2 ≤
      (1 + (1 - (exp (q C * β))⁻¹)^n * (exp (q C * β) - 1))^2 * ring C e β (2*(n+1)) := by
  have h₁ := ring_limit C hβ le_rfl e (Nat.succ_pos n)
  have h₂ := ring_limit C hβ le_rfl e (show 0 < 2*(n+1) by omega)
  rw [add_zero] at h₁ h₂
  refine le_of_tendsto_of_tendsto' (h₁.pow 2) (h₂.const_mul _) fun k => ?_
  obtain ⟨D⟩ := comparison C hβ le_rfl e k
  obtain ⟨P⟩ := D.peak (gram C hβ le_rfl e k)
  simpa only [add_zero] using P.partitions (D.tail P n)

end Spatial

end Quench.Potts
