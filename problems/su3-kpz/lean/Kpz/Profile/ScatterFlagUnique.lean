import Kpz.Profile.ScatterHighProjector
import Kpz.Profile.CoherentOrbit

/-!
# Uniqueness of the state over a plane

The matrix unit tests of the preserving-block equations force the image
of a marked projector to lie on the highest line. Normalization determines
the projector on that line. Conjugating this characterization transports
uniqueness and the first moment to the full Grassmannian.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s) {F : Plane ι}

lemma marks_unit (h : R.Marks (firstBlock d a) F) (i j : Fin d) (hij : j ≤ i) :
    R.X i j * F.val = (if i = j then (level a s i : ℂ) else 0) • F.val := by
  have hji : j.val < a ∨ a ≤ i.val := by omega
  have g := h.weight (Matrix.single j i 1)
  rwa [preserving_single, ite_eq_left hji, R.action_single, one_smul, test_single,
    one_mul, firstBlock_moment] at g

lemma marks_extremal (h : R.Marks (firstBlock d a) F) (v : ι → ℂ) :
    Extremal R.X (F.val *ᵥ v) (fun i => (level a s i : ℂ)) where
  diag i := by
    rw [mulVec_mulVec, R.marks_unit h i i le_rfl, ite_eq_left rfl, smul_mulVec]
  kill i j hij := by
    rw [mulVec_mulVec, R.marks_unit h i j hij.le, ite_eq_right hij.ne', zero_smul, zero_mulVec]

lemma marks_high_unique (h : R.Marks (firstBlock d a) F) : F = R.highProjector := by
  have left : R.highProjector.val * F.val = F.val := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, highProjector, vecMulVec_mulVec, op_smul_eq_smul]
    exact (R.highest_line (R.marks_extremal h _)).symm
  have right : F.val * R.highProjector.val = F.val := by
    have e := congrArg Matrix.conjTranspose left
    have h₁ : R.highProjector.valᴴ = R.highProjector.val := R.highProjector.property.isSelfAdjoint
    have h₂ : F.valᴴ = F.val := F.property.isSelfAdjoint
    rwa [conjTranspose_mul, h₁, h₂] at e
  have e : R.highProjector.val * F.val * R.highProjector.val =
      (star R.ξ ⬝ᵥ F.val *ᵥ R.ξ) • R.highProjector.val := by
    rw [Matrix.mul_assoc, highProjector, mul_vecMulVec, vecMulVec_mul_vecMulVec,
      vecMulVec_smul]
  rw [left, right] at e
  have ht := h.normalized
  rw [e, trace_smul, R.trace_highProjector, smul_eq_mul, mul_one] at ht
  apply Subtype.ext
  rw [e, ht, one_smul]

variable [Nonempty ι] [NeZero d]
  {P : Plane (Fin d)} {u : unitaryGroup (Fin d) ℂ} {U : unitaryGroup ι ℂ}

section

variable {R}

lemma Lift.transport (h : R.Lift u U) (hf : R.Marks P F) :
    R.Marks (rotatePlane u P) (rotatePlane U F) where
  normalized := (rotate_trace (UnitaryGroup.star_mul_self U) _).trans hf.normalized
  weight M := by
    obtain ⟨N, rfl⟩ : ∃ N, M = rotate u.val N := ⟨_, (unrotate u M).symm⟩
    rw [← rotate_preserving, h]
    change rotate U.val _ * rotate U.val F.val =
      ((s : ℂ) * trace (rotate u.val P.val * rotate u.val N)) • rotate U.val F.val
    rw [← rotate_mul, hf.weight, rotate_pair_trace]
    rw [rotate, rotate, Matrix.mul_smul, Matrix.smul_mul]

lemma Lift.transport_moment (h : R.Lift u U)
    (hf : ∀ M, trace (F.val * R.action M) = (s : ℂ) * trace (P.val * M))
    (M : Matrix (Fin d) (Fin d) ℂ) :
    trace ((rotatePlane U F).val * R.action M) =
      (s : ℂ) * trace ((rotatePlane u P).val * M) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = rotate u.val N := ⟨_, (unrotate u M).symm⟩
  rw [h]
  change trace (rotate U.val F.val * rotate U.val (R.action N)) =
    (s : ℂ) * trace (rotate u.val P.val * rotate u.val N)
  rw [rotate_pair_trace, rotate_pair_trace, hf]

end

lemma rotate_inverse_plane {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (v : unitaryGroup κ ℂ) (Q : Plane κ) : rotatePlane v (rotatePlane v⁻¹ Q) = Q :=
  Subtype.ext (unrotate v Q.val)

lemma lift_fiber (hu : R.Lift u U) (hf : R.Marks (rotatePlane u (firstBlock d a)) F) :
    F = rotatePlane U R.highProjector := by
  have h := hu.inv.transport hf
  have g : rotatePlane u⁻¹ (rotatePlane u (firstBlock d a)) = firstBlock d a := by
    simpa only [inv_inv] using rotate_inverse_plane u⁻¹ (firstBlock d a)
  rw [g] at h
  rw [← R.marks_high_unique h, rotate_inverse_plane]

lemma marks_unique (hp : P ∈ orbit (firstBlock d a)) : ∃! F, R.Marks P F := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨V, h⟩ := R.lift_exists v
  exact ⟨_, h.transport R.marks_high, fun _ hf => R.lift_fiber h hf⟩

lemma marks_moment (hp : P ∈ orbit (firstBlock d a)) (hf : R.Marks P F)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    trace (F.val * R.action M) = (s : ℂ) * trace (P.val * M) := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨V, h⟩ := R.lift_exists v
  rw [R.lift_fiber h hf]
  exact h.transport_moment R.moment_high _

end Kpz.Profile.Scatter.RectangleModule
