module

public import Mbl.Heisenberg.Budget
public import Mbl.Heisenberg.Spreading

/-!
# Disorder average of the spatial moment at one scale

Only the scalar distance to the first good interval must be measured as a
function of the fields. The operators implementing the corrections can
be chosen separately for each sample.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Filter MeasureTheory

variable {W b g C ε : ℝ} {l l₀ : ℕ}

/-- The total cost of the change of cut and the current at one scale. -/
def cost (l : ℕ) (b ε t : ℝ) : ℝ :=
  2 * ((l:ℝ)^2 * Real.exp (b*l)) + 1 + |t| * ε

theorem cost_pos (l : ℕ) (b t : ℝ) (he : 0 ≤ ε) : 0 < cost l b ε t := by
  unfold cost
  positivity

theorem BlockEstimate.finite (hl : 0 < l) (hb : 0 < b) (he : 0 ≤ ε)
    (h : BlockEstimate W l (Real.exp (-b*l)) (ε * Real.exp (-(l:ℝ))))
    (a d : ℤ) (t : ℝ) (hi : Integrable (fun ω => finiteMoment (Finset.Icc a d) W ω t) disorder) :
    (∫ ω, finiteMoment (Finset.Icc a d) W ω t ∂disorder) ≤
      240 * cubicBudget * (cost l b ε t)^3 := by
  let Λ := Finset.Icc a d
  let L := cost l b ε t
  have hp := cost_pos l b t he
  have hh (x : ℤ) := search_right (P := fun m => m = l) (ε := fun _ => ε)
    (W := W) hb hl (fun _ _ _ => he) (fun m _ hm => hm.symm ▸ h) x
  choose Y hbY hy using hh
  let D (x : ℤ) (ω : ℤ → ℝ) := (1+(Y x ω : ℝ))^3
  have hd (x : ℤ) (_ : x ∈ Λ) : Integrable (D x) disorder := (hbY x).cubic.1
  let A (ω : ℤ → ℝ) := 240 * (∑ x ∈ Λ, D x ω) * L^3 / (Λ.card : ℝ)
  have hiA : Integrable A disorder :=
    (((integrable_finsetSum Λ hd).const_mul 240).mul_const _).div_const _
  have ht : (∫ ω, finiteMoment Λ W ω t ∂disorder) ≤ ∫ ω, A ω ∂disorder := by
    apply integral_mono_ae hi hiA
    filter_upwards [ae_all_iff.mpr hy] with ω hω
    let r := fun x => (Y x ω : ℝ) * (l:ℝ)^2 * Real.exp (b*l)
    let s := fun x => (1+(Y x ω : ℝ)) * L
    have hs (x : ℤ) (_ : x ∈ Λ) : 2 * r x + 1 + |t| * ε ≤ s x := by
      have h₁ : 0 ≤ (l:ℝ)^2 * Real.exp (b*l) := by positivity
      have h₂ : 0 ≤ (Y x ω : ℝ) * (1 + |t| * ε) := by positivity
      unfold r s L cost
      linarith
    have he' (x : ℤ) (hx : x ∈ Λ) : NearCut Λ W ω x (r x) ε :=
      hω x l le_rfl rfl a d hx
    apply (finiteMoment_bound t he hs he').trans_eq
    unfold A s D
    simp only [mul_pow, mul_assoc, Finset.mul_sum, Finset.sum_mul, Λ]
  refine ht.trans ?_
  have hD : (∫ ω, ∑ x ∈ Λ, D x ω ∂disorder) ≤ (Λ.card : ℝ) * cubicBudget := by
    rw [integral_finsetSum _ hd]
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s := Λ)
      (f := fun x => ∫ ω, D x ω ∂disorder) (g := fun _ => cubicBudget)
      (fun x _ => (hbY x).cubic.2))
  unfold A
  rw [integral_div,integral_mul_const,integral_const_mul]
  rcases (Nat.cast_nonneg (α := ℝ) Λ.card).eq_or_lt with hz | hz
  · rw [← hz,div_zero]
    have := cubicBudget_pos
    positivity
  · rw [div_le_iff₀ hz]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD
      (by norm_num : (0:ℝ) ≤ 240)) (show 0 ≤ L^3 from pow_nonneg hp.le _)).trans_eq
    unfold L
    ring

end Mbl.Heisenberg
