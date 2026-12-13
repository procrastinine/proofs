import Kpz.Profile.ScatterHolomorphicGraph

/-!
# The exchange has no poles in the strip

The total generator and both shifted products preserve the subspace
of vectors with holomorphic lifts. Invertibility of the shifted sum
therefore makes this subspace invariant under the two factors, and
the highest vector generates the whole space.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype d] [LinearOrder d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ} {t r : ℂ} {V : ℂ → Matrix ι ι ℂ}

theorem differentiable_exchange (h : ∀ᶠ z in 𝓝 t, ShiftExchange X Y ξ z (V z))
    (hyy : Y * Y = r • 1) (hcyc : JointCyclic X Y ξ) (hu : IsUnit (X + Y + t • 1)) :
    DifferentiableAt ℂ V t := by
  have hs : Stable (liftedVectors V t) (X + Y) := by
    intro i j v hv
    exact lifted_constant (h.mono fun _ hz => hz.total i j) hv
  have hc : Stable (liftedVectors V t) ((X + t • 1) * Y) := by
    intro i j v hv
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply]
    apply lifted_affine (C := (X * Y) i j) (D := X i j) _ hv
    filter_upwards [h] with z hz
    have he := hz.constant i j
    rwa [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply] at he
  have hy : Stable (liftedVectors V t) Y := by
    apply Stable.cancel (hs.add (Stable.one.smul t)) hu
    rw [add_right_comm X Y, Matrix.add_mul, hyy]
    exact hc.add (Stable.one.smul _)
  have hx := hs.sub hy
  rw [add_sub_cancel_right] at hx
  have h₀ : ξ ∈ liftedVectors V t :=
    ⟨fun _ => ξ, fun _ => ξ, differentiableAt_const _, differentiableAt_const _, rfl,
      h.mono fun _ hz => hz.highest⟩
  exact differentiable_of_lifts (hcyc _ h₀ hx hy)

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

def stripMatrix (t : ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  if h : |t.re| < 1 then R.exchangeMatrix ha₀ ha h else 0

lemma stripMatrix_eq (ht : |t.re| < 1) :
    R.stripMatrix ha₀ ha t = R.exchangeMatrix ha₀ ha ht := dite_eq_left ht

lemma strip_spec (ht : |t.re| < 1) :
    ShiftExchange R.pairA R.pairB R.pairTop t (R.stripMatrix ha₀ ha t) := by
  rw [R.stripMatrix_eq ha₀ ha ht]
  exact R.exchange_spec ha₀ ha ht

theorem differentiable_strip (ht : |t.re| < 1) :
    DifferentiableAt ℂ (R.stripMatrix ha₀ ha) t := by
  apply differentiable_exchange _ (R.pairB_quadratic ha.le).square R.pair_joint
    (R.pairZ_add_unit ha₀ ha ht)
  have hmem : ∀ᶠ z : ℂ in 𝓝 t, |z.re| < 1 :=
    (Complex.continuous_re.abs.continuousAt).eventually (gt_mem_nhds ht)
  exact hmem.mono fun _ hz => R.strip_spec ha₀ ha hz

lemma strip_adjoint (ht : |t.re| < 1) :
    (R.stripMatrix ha₀ ha t)ᴴ = R.stripMatrix ha₀ ha (star t) := by
  have h' : |(star t).re| < 1 := by simpa using ht
  rw [R.stripMatrix_eq ha₀ ha ht, R.stripMatrix_eq ha₀ ha h', R.exchange_adjoint]

lemma strip_inverse (ht : |t.re| < 1) :
    R.stripMatrix ha₀ ha (-t) * R.stripMatrix ha₀ ha t = 1 := by
  have h' : |(-t).re| < 1 := by rwa [Complex.neg_re, abs_neg]
  rw [R.stripMatrix_eq ha₀ ha ht, R.stripMatrix_eq ha₀ ha h', R.exchange_left_inv]

lemma strip_unitary (ht : t.re = 0) :
    (R.stripMatrix ha₀ ha t)ᴴ * R.stripMatrix ha₀ ha t = 1 := by
  have h : |t.re| < 1 := by simp [ht]
  have he : star t = -t := by
    apply Complex.ext <;> simp [ht]
  rw [R.strip_adjoint ha₀ ha h, he, R.strip_inverse ha₀ ha h]

end RectangleModule

end Kpz.Profile.Scatter
