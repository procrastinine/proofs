import Kpz.Profile.ScatterRotation
import Kpz.Profile.ScatterSystem
import Kpz.Profile.ScatterPermutation

/-!
# A linear degree bound for the complete permutation

Multiplication of the interpolation system by the common denominator
of the rotating input gives polynomial entries of degree at most two.
The normal equations have degree at most four and the determinant has
size `b d` for a suffix of length `b`. The two suffixes needed to recover
one output plane therefore cost at most `8 m d` in degree.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

section Normal

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k]

/-- Full rank at each parameter value gives a common nonsingular
denominator for every component of a solution. -/
lemma normal_ratio {M : ℝ → Matrix m k ℂ} {x : ℝ → k → ℂ} {y : ℝ → m → ℂ}
    (hm : MatrixBound 2 M) (hy : ∀ i, PolyBound 2 (fun t => y t i))
    (hi : ∀ t, Function.Injective (M t).mulVec) (hs : ∀ t, M t *ᵥ x t = y t) (j : k) :
    RatioBound (Fintype.card k * 4) (fun t => x t j) := by
  have h₁ : MatrixBound 4 (fun t => (M t)ᴴ * M t) := hm.adjoint.mul hm
  have h₂ (i : k) : PolyBound 4 (fun t => ((M t)ᴴ *ᵥ y t) i) :=
    hm.adjoint.mulVec (v := y) hy i
  have h₃ := h₁.updateCol (v := fun t => (M t)ᴴ *ᵥ y t) h₂ j
  exact ⟨_, _, h₃.det, h₁.det, fun t => normal_det_ne_zero (hi t),
    fun t => cramer_normal (hs t) j⟩

end Normal

variable {α d : Type} [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  (s : α → RowLabel) {I A L R : List α} (P : α → Plane d) (u : α) (E : Plane d)

lemma scaled_system_degree (hs : Separated s I) (L : List α) :
    MatrixBound 2 (fun t => scale t • system s L (dual s (vary P u E t) I)) := by
  intro p q
  let z := (nodes s L).get p.1
  have h := (dual_rotation_degree s P u E hs z q.2 p.2).const_mul (z ^ (q.1 : ℕ))
  simp only [system, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_left_comm (scale _) _]
  exact h

lemma scaled_forcing_degree (hs : Separated s I) (L : List α) (i : d) (p : Tests (d := d) s L) :
    PolyBound 2 (fun t => (scale t • forcing s L (dual s (vary P u E t) I) i) p) := by
  let z := (nodes s L).get p.1
  have h := ((dual_rotation_degree s P u E hs z i p.2).const_mul (z ^ L.length)).neg
  simp only [forcing, Pi.smul_apply, smul_eq_mul, mul_neg, mul_left_comm (scale _) _]
  exact h

/-- Dependence of every coefficient of a suffix on one varying input. -/
theorem suffix_degree (hI : Separated s I) (hs : Separated s (A ++ L))
    {Q : ℝ → α → Plane d}
    (ht : ∀ t z, product s I (vary P u E t) z = product s (A ++ L) (Q t) z)
    (i j : d) (k : Fin L.length) :
    RatioBound (L.length * Fintype.card d * 4)
      (fun t => (polyProduct s (Q t) L i j).coeff k) := by
  have hl : 0 < L.length := Nat.zero_lt_of_lt k.isLt
  let M t := system s L (dual s (vary P u E t) I)
  let y t := forcing s L (dual s (vary P u E t) I) i
  let x t := solution s (Q t) L i
  have hi (t : ℝ) : Function.Injective (scale t • M t).mulVec := by
    intro v w he
    rw [smul_mulVec, smul_mulVec] at he
    apply system_injective s hs hl (ht t)
    exact smul_right_injective _ (scale_ne t) he
  have hx (t : ℝ) : (scale t • M t) *ᵥ x t = scale t • y t := by
    rw [smul_mulVec]
    exact congrArg (scale t • ·) (system_solution s hl (ht t) i)
  have h := normal_ratio (M := fun t => scale t • M t) (y := fun t => scale t • y t) (x := x)
    (scaled_system_degree s P u E hI L) (scaled_forcing_degree s P u E hI L i) hi hx (k, j)
  simpa only [x, solution_apply, Fintype.card_prod, Fintype.card_fin] using h

lemma nextCoeff_degree (hI : Separated s I) (hs : Separated s (A ++ L))
    {Q : ℝ → α → Plane d}
    (ht : ∀ t z, product s I (vary P u E t) z = product s (A ++ L) (Q t) z) (i j : d) :
    RatioBound (L.length * Fintype.card d * 4) (fun t => nextCoeff s (Q t) L i j) := by
  cases L with
  | nil => exact RatioBound.const _
  | cons k L =>
    exact suffix_degree s P u E hI hs ht i j ⟨L.length, by simp⟩

lemma recover_plane (p : α → Plane d) (k : α) (L : List α) :
    (p k).val = ((s k).upper - (s k).lower)⁻¹ •
      (nextCoeff s p (k :: L) - nextCoeff s p L - (s k).factor (0 : Matrix d d ℂ) 0) := by
  rw [nextCoeff_cons, add_sub_cancel_right, RowLabel.factor_sub, sub_zero, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr (s k).root_ne), one_smul]

/-- Uniform linear degree for the entry of a plane at any output position.
The input direction may have arbitrary rank. -/
theorem permutation_degree {T : (α → Plane d) → α → Plane d}
    (hI : Separated s I) (hT : Reorders s I R T) {k : α} (hk : k ∈ R) (i j : d) :
    RatioBound (8 * R.length * Fintype.card d) (fun t => (T (vary P u E t) k).val i j) := by
  obtain ⟨A, L, rfl⟩ := List.append_of_mem hk
  let Q t := T (vary P u E t)
  have hs := hI.perm hT.perm
  have ht : ∀ t z, product s I (vary P u E t) z = product s (A ++ k :: L) (Q t) z :=
    fun t z => (hT.factors _ _).symm
  have hs' : Separated s ((A ++ [k]) ++ L) := by simpa only [List.append_assoc, List.singleton_append] using hs
  have ht' : ∀ t z, product s I (vary P u E t) z = product s ((A ++ [k]) ++ L) (Q t) z := by
    simpa only [List.append_assoc, List.singleton_append] using ht
  have h₁ := nextCoeff_degree s P u E hI hs ht i j
  have h₂ := nextCoeff_degree s P u E hI hs' ht' i j
  have hc := RatioBound.const (n := 0) ((s k).factor (0 : Matrix d d ℂ) 0 i j)
  have h := ((h₁.sub h₂).sub hc).const_mul (((s k).upper - (s k).lower)⁻¹)
  change RatioBound _ (fun t => (Q t k).val i j)
  simp_rw [recover_plane s (Q _) k L, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  apply h.mono
  simp only [List.length_append, List.length_cons]
  calc
    _ = (4 * (L.length + 1) + 4 * L.length) * Fintype.card d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Kpz.Profile.Scatter
