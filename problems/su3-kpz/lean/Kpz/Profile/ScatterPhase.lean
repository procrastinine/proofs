import Kpz.Profile.ScatterPhaseChart

/-!
# Rationality in the phase on the entire circle

The denominators of two Cayley charts have disjoint zero sets on the
unit circle. Conjugate weighting combines them into one denominator that
never vanishes there. Its degree and the numerator degree are at most
32md+3 for each real and imaginary coordinate.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Polynomial Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

/-- A quotient of polynomials in the phase with no poles on the circle. -/
def PhaseRatio (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    ∀ θ, q.eval (phasePoint θ) ≠ 0 ∧
      f θ = p.eval (phasePoint θ) / q.eval (phasePoint θ)

variable {n : ℕ} {f : ℝ → ℂ}

lemma PhaseChart.opposite (h : PhaseChart n (-1) (fun θ => f (θ + Real.pi))) :
    PhaseChart n 1 f := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  refine ⟨p.comp (-X), q.comp (-X), by simpa [natDegree_comp] using hp,
    by simpa [natDegree_comp] using hq, ?_⟩
  intro θ
  have he := h (θ - Real.pi)
  simpa only [phase_sub_pi, sub_add_cancel, Ne, neg_inj, eval_comp, eval_neg, eval_X] using he

private lemma sum_abs_sq_ne {x y : ℂ} (h : x ≠ 0 ∨ y ≠ 0) :
    x * conj x + y * conj y ≠ 0 := by
  have hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  rw [Complex.mul_conj', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

lemma PhaseChart.combine (h : PhaseChart n (-1) f) (g : PhaseChart n 1 f) :
    PhaseRatio (n + (n + 1)) f := by
  obtain ⟨p, q, hp, hq, h⟩ := h
  obtain ⟨a, b, ha, hb, g⟩ := g
  let join (P A : ℂ[X]) := P * circleStar n q + A * circleStar n b
  have deg {P A : ℂ[X]} (hP : P.natDegree ≤ n) (hA : A.natDegree ≤ n) :
      (join P A).natDegree ≤ n + (n + 1) :=
    (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hP (circleStar_degree n q)))
      (natDegree_mul_le.trans (Nat.add_le_add hA (circleStar_degree n b))))
  refine ⟨join p a, join q b, deg hp ha, deg hq hb, ?_⟩
  intro θ
  obtain ⟨hp', hq'⟩ := h θ
  obtain ⟨ha', hb'⟩ := g θ
  have hne : q.eval (phasePoint θ) ≠ 0 ∨ b.eval (phasePoint θ) ≠ 0 := by
    by_cases he : phasePoint θ = -1
    · exact Or.inr (hb' (by rw [he]; norm_num))
    exact Or.inl (hq' he)
  have h₀ : (join q b).eval (phasePoint θ) ≠ 0 := by
    unfold join
    rw [eval_add, eval_mul, eval_mul,
      circleStar_eval hq (phase_norm θ), circleStar_eval hb (phase_norm θ),
      ← mul_assoc, ← mul_assoc, ← add_mul]
    exact mul_ne_zero (sum_abs_sq_ne hne) (pow_ne_zero _ (Complex.exp_ne_zero _))
  refine ⟨h₀, (eq_div_iff h₀).mpr ?_⟩
  simp only [join, eval_add, eval_mul, hp', ha']
  ring

variable {α d : Type} [Fintype d] [DecidableEq d] [Nonempty d] [DecidableEq α]

lemma angular_ratio {F : (α → Plane d) → ℂ} (P : α → Plane d) (u : α) (E : Plane d)
    (h : ∀ p, RatioBound n (fun t => F (vary p u E t))) :
    PhaseRatio (n + 1 + (n + 1 + 1)) (fun θ => F (varyAngle P u E θ)) := by
  refine (phase_chart (F := F) P u E (h P)).combine (PhaseChart.opposite ?_)
  have h' := phase_chart (F := F) (varyAngle P u E Real.pi) u E (h _)
  simpa only [varyAngle_add] using h'

variable {s : α → RowLabel} {I R : List α} {T : (α → Plane d) → α → Plane d}

/-- Rationality in exp(iθ), including the omitted points of either
individual Cayley chart. The bound applies to generators of all ranks. -/
theorem permutation_phase (hI : Separated s I) (hT : Reorders s I R T)
    (P : α → Plane d) (u : α) (E : Plane d) {k : α} (hk : k ∈ R) (i j : d) :
    let f (θ : ℝ) := (T (varyAngle P u E θ) k).val i j
    let D := 32 * R.length * Fintype.card d + 3
    PhaseRatio D (fun θ => ((f θ).re : ℂ)) ∧ PhaseRatio D (fun θ => ((f θ).im : ℂ)) := by
  let n := 2 * (8 * R.length * Fintype.card d)
  dsimp only
  rw [show 32 * R.length * Fintype.card d + 3 = n + 1 + (n + 1 + 1) by unfold n; ring]
  exact ⟨angular_ratio (F := fun p => (((T p k).val i j).re : ℂ)) P u E
      (fun p => (permutation_degree s p u E hI hT hk i j).realPart),
    angular_ratio (F := fun p => (((T p k).val i j).im : ℂ)) P u E
      (fun p => (permutation_degree s p u E hI hT hk i j).imagPart)⟩

end Kpz.Profile.Scatter
