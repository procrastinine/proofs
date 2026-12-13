import Kpz.Profile.ScatterPairContent
import Kpz.Profile.ScatterStrip

/-!
# Complex exchange for equal rectangular registers

For spectral differences it in the open strip, the total spin shifted
by t is invertible. This gives a unique normalized operator exchanging
the two spectral parameters, including at t = 0.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s)

def pairTop := pairVector R.ξ R.ξ

lemma pairA_quadratic (ha : a ≤ d) : TwoPoint R.pairA (halfWidth a s) :=
  extend_quadratic (R.centered_quadratic ha) _ conjTranspose_auxHom

lemma pairB_quadratic (ha : a ≤ d) : TwoPoint R.pairB (halfWidth a s) :=
  extend_quadratic (R.centered_quadratic ha) _ conjTranspose_siteHom

lemma pair_joint : JointCyclic R.pairA R.pairB R.pairTop :=
  R.centered_cyclic.pair R.centered_cyclic

lemma pairZ_add_unit (ha₀ : 1 ≤ a) (ha : a < d) {t : ℂ} (ht : |t.re| < 1) :
    IsUnit (R.pairA + R.pairB + t • 1) := by
  have hu := R.pairZ_shift_unit ha₀ ha (z := -t) (by rwa [Complex.neg_re, abs_neg])
  rwa [pairZ, neg_smul, sub_neg_eq_add] at hu

theorem exchange_pair (ha₀ : 1 ≤ a) (ha : a < d) {t : ℂ} (ht : |t.re| < 1) :
    ∃ V, ShiftExchange R.pairA R.pairB R.pairTop t V ∧
      ShiftExchange R.pairA R.pairB R.pairTop (star t) Vᴴ := by
  let A := R.evaluation ha.le
  have hx := R.pairA_quadratic ha.le
  have hy := R.pairB_quadratic ha.le
  apply strip_exchange (twoPoint_adjoint hx) (twoPoint_adjoint hy) hx.square hy.square
    (A.bracket.extend _) (A.bracket.extend _) _ _
    (A.highest.pairLeft R.ξ) (A.highest.pairRight R.ξ) R.pair_joint
    (R.pairZ_add_unit ha₀ ha ht) (R.pairZ_add_unit ha₀ ha (by simpa using ht))
  · intro i j k l
    exact aux_site_comm (A.Z i j) (A.Z k l)
  change star R.pairTop ⬝ᵥ R.pairTop = 1
  rw [pairTop, pairVector_norm, R.unit, one_mul]

def exchangeMatrix (ha₀ : 1 ≤ a) (ha : a < d) {t : ℂ} (ht : |t.re| < 1) :=
  (R.exchange_pair ha₀ ha ht).choose

variable (ha₀ : 1 ≤ a) (ha : a < d) {t : ℂ} (ht : |t.re| < 1)

lemma exchange_spec : ShiftExchange R.pairA R.pairB R.pairTop t (R.exchangeMatrix ha₀ ha ht) :=
  (R.exchange_pair ha₀ ha ht).choose_spec.1

lemma exchange_adjoint (ht' : |(star t).re| < 1) :
    (R.exchangeMatrix ha₀ ha ht)ᴴ = R.exchangeMatrix ha₀ ha ht' :=
  (R.exchange_pair ha₀ ha ht).choose_spec.2.unique (R.exchange_spec ha₀ ha ht')
    (R.pairB_quadratic ha.le).square R.pair_joint (R.pairZ_add_unit ha₀ ha ht')

lemma exchange_real {x : ℝ} (h : |(x : ℂ).re| < 1) :
    (R.exchangeMatrix ha₀ ha h).IsHermitian := by
  have h' : ShiftExchange R.pairA R.pairB R.pairTop (star (x : ℂ))
      (R.exchangeMatrix ha₀ ha h)ᴴ := (R.exchange_pair ha₀ ha h).choose_spec.2
  rw [Complex.star_def, Complex.conj_ofReal] at h'
  exact h'.unique (R.exchange_spec ha₀ ha h)
    (R.pairB_quadratic ha.le).square R.pair_joint (R.pairZ_add_unit ha₀ ha h)

lemma exchange_left_inv (ht' : |(-t).re| < 1) :
    R.exchangeMatrix ha₀ ha ht' * R.exchangeMatrix ha₀ ha ht = 1 :=
  (R.exchange_spec ha₀ ha ht').inv_mul (R.exchange_spec ha₀ ha ht)
    (R.pairB_quadratic ha.le).square R.pair_joint (R.pairZ_add_unit ha₀ ha ht)

lemma exchange_isUnit : IsUnit (R.exchangeMatrix ha₀ ha ht) :=
  IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp
    (R.exchange_left_inv ha₀ ha ht (by rwa [Complex.neg_re, abs_neg])))

lemma exchange_zero : R.exchangeMatrix ha₀ ha (t := 0) (by simp) = 1 := by
  refine (R.exchange_spec ha₀ ha _).unique ?_ (R.pairB_quadratic ha.le).square
    R.pair_joint (R.pairZ_add_unit ha₀ ha (by simp))
  exact ⟨one_mulVec _, fun _ _ => by simp, fun _ _ => by simp⟩

lemma exchange_difference :
    Intertwines (R.exchangeMatrix ha₀ ha ht) ((R.pairZ + t • 1) * R.pairY)
      ((R.pairZ - t • 1) * R.pairY) :=
  (R.exchange_spec ha₀ ha ht).difference (R.pairA_quadratic ha.le).square
    (R.pairB_quadratic ha.le).square

end Kpz.Profile.Scatter.RectangleModule
