import Kpz.Profile.ScatterDisplacement
import Kpz.Profile.ScatterPermutation

/-!
# One interchange in a register of planes

The coupling acts on the entire list even when a gate acts only on a
pair. A test for each unchanged coordinate controls this extra cost.
The same estimate works when the invariant law mixes different ranks.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

scoped instance borelRegister : BorelSpace (α → Plane d) :=
  Pi.borelSpace (ι := α) (X := fun _ => Plane d)

/-- The matrix at one label, viewed as a function on the register. -/
def coord (k : α) (p : α → Plane d) : Matrix d d ℂ := (p k).val

lemma coord_continuous (k : α) : Continuous (coord (d := d) k) :=
  continuous_subtype_val.comp (continuous_apply k)

/-- Sum of the Hilbert–Schmidt distances of corresponding planes. -/
def frameDistance (p : (α → Plane d) × (α → Plane d)) : ℝ :=
  ∑ k, hn (coord k p.1 - coord k p.2)

lemma continuous_frameDistance : Continuous (frameDistance (α := α) (d := d)) :=
  continuous_finsetSum _ fun k _ => continuous_hn
    (((coord_continuous k).comp continuous_fst).sub ((coord_continuous k).comp continuous_snd))

variable {ν : α → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {s : α → RowLabel} (C : Coherent ι (α → Plane d) (Measure.pi ν))
  (J : Interchange ι (α → Plane d) (Measure.pi ν))

lemma register_displacement {D : ℝ}
    (h : ∀ k, C.coupled J.U (fun p => hn (coord k (J.T p.1) - coord k p.2) ^ 2) ≤ D) :
    C.displacement J frameDistance ≤ (Fintype.card α : ℝ) ^ 2 * D := by
  let F (k : α) (p : (α → Plane d) × (α → Plane d)) :=
    hn (coord k (J.T p.1) - coord k p.2) ^ 2
  have hc (k : α) : Continuous (F k) := continuous_hn_sq
    ((((coord_continuous k).comp J.cont).comp continuous_fst).sub
      ((coord_continuous k).comp continuous_snd))
  calc
    _ ≤ C.coupled J.U (fun p => (Fintype.card α : ℝ) * ∑ k, F k p) := by
      refine C.coupled_mono _ ((continuous_frameDistance.comp
        ((J.cont.comp continuous_fst).prodMk continuous_snd)).pow 2)
        (continuous_const.mul (continuous_finsetSum _ (fun i _ => hc i))) ?_
      intro p
      simpa [frameDistance, F] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ => (1 : ℝ)) (fun k => hn (coord k (J.T p.1) - coord k p.2))
    _ ≤ (Fintype.card α : ℝ) * ∑ _ : α, D := by
      rw [C.coupled_const_mul, C.coupled_sum _ _ hc]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) (by positivity)
    _ = _ := by simp [sq, mul_assoc]

/-- Only the two coefficients of the exchanged pair and one matrix for
each spectator are required from the quantum representation. -/
structure GateTests (s : α → RowLabel) (i j : α) (B ε : ℝ) : Prop where
  width_left : 1 ≤ B * (s i).r
  width_right : 1 ≤ B * (s j).r
  gap : 1 ≤ B * |(s j).v - (s i).v|
  update : ∃ hne, J.T = step s i j hne
  root : C.realizes J.U (fun p => input (s i) (s j) (coord i p) (coord j p))
    (fun p => value (s i) (s j) (coord i p) (coord j p)) (rootScale (s i) (s j) ^ 2 * ε)
  coefficient : C.realizes J.U (fun p => slope (s i) (s j) (coord i p) (coord j p))
    (fun p => slope (s i) (s j) (coord i p) (coord j p)) ε
  spectator : ∀ k, k ≠ i → k ≠ j → C.realizes J.U (coord k) (coord k) ε

/-- The dependence on the number of labels is quadratic, including the
contribution of the labels on which the classical map acts as identity. -/
theorem gate_displacement {B ε : ℝ} {i j : α} (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (h : GateTests C J s i j B ε) :
    C.displacement J frameDistance ≤ (Fintype.card α : ℝ) ^ 2 * (128 * B ^ 4 * ε) := by
  obtain ⟨hne, ht⟩ := h.update
  have he (p : α → Plane d) (z : ℂ) :
      (s j).factor (coord j (J.T p)) z * (s i).factor (coord i (J.T p)) z =
      (s i).factor (coord i p) z * (s j).factor (coord j p) z := by
    rw [ht]
    exact step_product s i j hne p z
  have hp := pair_displacement (s i) (s j) C J hB h.width_left h.width_right h.gap
    (coord_continuous i) (coord_continuous j) (fun p => (p i).property)
    (fun p => (p j).property) he h.root h.coefficient
  rw [show 64 * B ^ 4 * (ε + ε) = 128 * B ^ 4 * ε by ring] at hp
  apply register_displacement
  intro k
  by_cases hk : k = i ∨ k = j
  · refine le_trans ?_ hp
    refine C.coupled_mono J.U (continuous_hn_sq
      ((((coord_continuous k).comp J.cont).comp continuous_fst).sub
        ((coord_continuous k).comp continuous_snd)))
      (((continuous_distance (coord_continuous i) (coord_continuous j)).comp
        ((J.cont.comp continuous_fst).prodMk continuous_snd)).pow 2) ?_
    intro p
    apply pow_le_pow_left₀ (hn_nonneg _)
    rcases hk with rfl | rfl
    · exact le_add_of_nonneg_right (hn_nonneg _)
    · exact le_add_of_nonneg_left (hn_nonneg _)
  · obtain ⟨hi, hj⟩ := not_or.mp hk
    obtain ⟨A, H, heq, herr⟩ := h.spectator k hi hj
    have hs (x : α → Plane d) : coord k (J.T x) = coord k x := by
      rw [ht, coord, step_other s i j hne x hi hj]
      rfl
    have hn' (x y : α → Plane d) : hn (coord k (J.T x) - coord k y) =
        hn (coord k y - coord k x) := by rw [hs, ← hn_neg, neg_sub]
    simp_rw [hn']
    refine (C.intertwining_matrix (A := A) (H := H) J.unitary heq (coord_continuous k)
      (coord_continuous k)).trans ?_
    have h₄ := one_le_pow₀ hB (n := 4)
    exact (mul_le_mul_of_nonneg_left herr (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hε)

end Kpz.Profile.Scatter
