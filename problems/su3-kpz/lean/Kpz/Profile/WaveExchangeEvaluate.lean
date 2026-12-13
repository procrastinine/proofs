import Kpz.Profile.WaveExchangeProduct
import Kpz.Profile.ScatterStripPolynomial

/-!
# An exchange and a projection with the same highest vector equation
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


lemma ShiftExchange.shift [NeZero d] {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    {v : ι → ℂ} {z : ℂ} {M : Matrix ι ι ℂ} (h : ShiftExchange X Y v z M) (c : ℂ) :
    ShiftExchange (X+c • 1) (Y+c • 1) v z M := by
  refine ⟨h.highest,?_,?_⟩
  · rw [add_add_add_comm]
    exact h.total.add (((Intertwines.one _).smul c).add ((Intertwines.one _).smul c))
  · have e₁ : (X+c • 1+z • 1)*(Y+c • 1) =
        (X+z • 1)*Y + c • (X+Y) + (c^2+z*c) • 1 := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
      module
    have e₂ : (X+c • 1)*(Y+c • 1+z • 1) =
        X*(Y+z • 1) + c • (X+Y) + (c^2+z*c) • 1 := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
      module
    rw [e₁,e₂]
    exact (h.constant.add (h.total.smul c)).add ((Intertwines.one _).smul _)

namespace RectangleModule

variable (U : RectangleModule ι d a t) (R : RectangleModule κ d a s)

lemma top_projection :
    R.TopEquation (t:ℂ) (U.compressTop (U.joined R).topProjector) := by
  have hi := U.joined_invariant R
  refine ⟨U.compressTop_highest R (U.joined R).topProjector_vector,?_⟩
  intro p
  have he := hi.mixed p
  have h0 : p.src ≠ p.dst := fun e => p.inside.not_ge (e.symm ▸ p.outside)
  rw [U.product_projector R,show ∀ c : ℂ, ∀ A, U.compressTop (c • A) = c • U.compressTop A by
    intros; rw [compressTop, Matrix.mul_smul, Matrix.smul_mul, compressTop],
    hi.aux _ _ p.inside, ite_eq_right h0, zero_add] at he
  rw [residue,step]
  rw [step] at he
  exact eq_sub_of_add_eq (by exact he.symm)

lemma compressTop_mixed_left (p : Transfer d a) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    U.compressTop (U.mixedBlock R p.src p.dst * M) =
      (t:ℂ) • (R.step p * U.compressTop M) := by
  simp only [compressTop, mixedBlock, ← Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul,
    U.topColumn_inside _ _ p.inside]
  rw [sum_eq_single p.src]
  · simp only [ite_true,Matrix.smul_mul,topColumn_site_adjoint,Matrix.mul_assoc,step]
  · intro k _ hk
    simp only [ite_eq_right (Ne.symm hk), Matrix.zero_mul]
  · simp

variable [NeZero d] (ha₀ : 1 ≤ a) (ha : a < d) {z : ℂ}

theorem strip_raw (hz : |z.re| < 1) :
    ShiftExchange ((auxHom κ κ).mapMatrix R.X) ((siteHom κ κ).mapMatrix R.X)
      (pairVector R.ξ R.ξ) z (R.stripMatrix ha₀ ha z) := by
  have h := (R.strip_spec ha₀ ha hz).shift (((s:ℂ)-a)/2)
  simpa only [pairA,pairB,centered,map_sub,map_smul,map_one,sub_add_cancel] using! h

theorem strip_equation (hz : |z.re| < 1) :
    R.TopEquation z (R.compressTop (R.stripMatrix ha₀ ha z)) := by
  let M := R.stripMatrix ha₀ ha z
  have ha' := R.strip_raw ha₀ ha hz
  have hi : R.InvariantPair R M := ha'.total
  refine ⟨R.compressTop_highest R ha'.highest,?_⟩
  intro p
  have h0 : p.src ≠ p.dst := fun e => p.inside.not_ge (e.symm ▸ p.outside)
  have he := ha'.constant p.src p.dst
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply,Matrix.mul_add, Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul] at he
  change M * R.mixedBlock R p.src p.dst + z • (M * siteHom κ κ (R.step p)) =
    R.mixedBlock R p.src p.dst * M + z • (auxHom κ κ (R.step p) * M) at he
  have hs := congrArg R.compressTop he
  have hadd (P Q : Matrix (κ × κ) (κ × κ) ℂ) :
      R.compressTop (P + z • Q) = R.compressTop P + z • R.compressTop Q := by
    simp only [compressTop, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hzero : R.compressTop (auxHom κ κ (R.step p) * M) = 0 := by
    rw [compressTop,step,← Matrix.mul_assoc,R.topColumn_inside _ _ p.inside,
      ite_eq_right h0,Matrix.zero_mul, Matrix.zero_mul]
  rw [hadd,hadd,hi.mixed,R.compressTop_mixed_left,R.compressTop_site_right,hzero,smul_zero,
    add_zero] at hs
  change z • (R.compressTop M * R.step p) = R.residue p (R.compressTop M)
  rw [residue,smul_sub]
  linear_combination (norm := module) hs

end RectangleModule


end Kpz.Profile.Scatter
