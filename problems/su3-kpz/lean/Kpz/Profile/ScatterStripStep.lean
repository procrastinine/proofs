import Kpz.Profile.ScatterStripResolvent
import Kpz.Profile.ScatterHolomorphicStrip

/-!
# Polynomial transport of the two sets of generators

The exchange preserves the total spin. On the difference of the
two spins it acts by a single shifted resolvent. After multiplication
by the common denominator, one transfer therefore increases the
numerator degree by at most the number of poles plus one.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {I : Set ℝ} {z : ℝ → ℂ}

lemma MatrixBound.block {n : ℕ} {B : ℝ → Matrix (ι × Fin d) (ι × Fin d) ℂ}
    (h : MatrixBound n B) (i j : Fin d) :
    MatrixBound n (fun t => flatten.symm (B t) i j) :=
  fun x y => h (x,i) (y,j)

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

def clearedRelative (w : ℂ) :=
  clearedInverse (poles d s) (R.total_hermitian ha.le) w *
    (R.totalSpin - w • 1) * R.relativeSpin

lemma clearedRelative_bound (hz : PolyBound 1 z) :
    MatrixBound ((poles d s).card+1) (fun t => R.clearedRelative ha (z t)) :=
  ((clearedInverse_bound _ _ hz).mul
    ((MatrixBound.const _).sub (MatrixBound.smul_const hz _))).mul_right _

lemma clearedRelative_intertwines {w : ℂ} (hw : |w.re| < 1) :
    Intertwines (R.stripMatrix ha₀ ha w) (poleProduct (poles d s) w • R.pairY)
      (flatten.symm (R.clearedRelative ha w)) := by
  have h := R.strip_spec ha₀ ha hw
  have ht := (h.total.add ((Intertwines.one _).smul w)).flatten_eq
  have he := (h.difference (R.pairA_quadratic ha.le).square
    (R.pairB_quadratic ha.le).square).flatten_eq
  change auxHom _ _ _ * flatten (R.pairZ + w • 1) =
    flatten (R.pairZ + w • 1) * auxHom _ _ _ at ht
  change auxHom _ _ _ * flatten ((R.pairZ + w • 1) * R.pairY) =
    flatten ((R.pairZ - w • 1) * R.pairY) * auxHom _ _ _ at he
  let B := clearedInverse (poles d s) (R.total_hermitian ha.le) w
  have hb : B * flatten (R.pairZ + w • 1) = poleProduct (poles d s) w • 1 := by
    rw [map_add, map_smul, map_one]
    exact clearedInverse_mul _ (R.total_poles ha₀ ha _) w
  have hm := congrArg (fun M => B*M) he
  rw [map_mul, map_mul, ← Matrix.mul_assoc _ (flatten (R.pairZ + _)) _, ht,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, map_sub, map_smul, map_one] at hm
  apply flatten_intertwines
  rw [map_smul, Matrix.mul_smul, AlgEquiv.apply_symm_apply, ← Matrix.smul_mul]
  exact hm

lemma step_matrices (hz : PolyBound 1 z) (hI : ∀ t ∈ I, |(z t).re| < 1)
    (i j : Fin d) :
    ∃ A B : ℝ → Matrix (ι × ι) (ι × ι) ℂ,
      MatrixBound ((poles d s).card+1) A ∧ MatrixBound ((poles d s).card+1) B ∧
      ∀ t ∈ I, let V := R.stripMatrix ha₀ ha (z t)
        let D := poleProduct (poles d s) (z t)
        V * (D • R.pairA i j) = A t * V ∧ V * (D • R.pairB i j) = B t * V := by
  let U := fun t => poleProduct (poles d s) (z t) • R.pairZ i j
  let H := fun t => flatten.symm (R.clearedRelative ha (z t)) i j
  have hu : MatrixBound ((poles d s).card+1) U :=
    MatrixBound.smul_const ((poleProduct_bound _ hz).mono (Nat.le_succ _)) _
  have hh : MatrixBound ((poles d s).card+1) H := (R.clearedRelative_bound ha hz).block i j
  refine ⟨_, _, (hu.add hh).const_smul (1/2), (hu.sub hh).const_smul (1/2), ?_⟩
  intro t ht
  have hs := R.strip_spec ha₀ ha (hI t ht)
  let D := poleProduct (poles d s) (z t)
  have ht' := hs.total.smul D
  have hr := R.clearedRelative_intertwines ha₀ ha (hI t ht)
  have lhsA : (1/2:ℂ) • (D • R.pairZ + D • R.pairY) = D • R.pairA := by
    rw [pairZ,pairY]; module
  have lhsB : (1/2:ℂ) • (D • R.pairZ - D • R.pairY) = D • R.pairB := by
    rw [pairZ,pairY]; module
  constructor
  · have he := ((ht'.add hr).smul (1/2)) i j
    change R.stripMatrix ha₀ ha (z t) * ((1/2:ℂ) • (D • R.pairZ + D • R.pairY)) i j = _ at he
    rw [lhsA] at he
    exact he
  · have he := ((ht'.sub hr).smul (1/2)) i j
    change R.stripMatrix ha₀ ha (z t) * ((1/2:ℂ) • (D • R.pairZ - D • R.pairY)) i j = _ at he
    rw [lhsB] at he
    exact he

end RectangleModule
end Kpz.Profile.Scatter
