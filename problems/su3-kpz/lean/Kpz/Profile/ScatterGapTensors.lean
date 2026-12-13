import Kpz.Profile.ScatterGapForms
import Kpz.Profile.ScatterRecover
import Kpz.Profile.ScatterRTTCovariance

/-!
# A covariant tensor and a unitary quadratic gate

The spin and the gate are the two non-leading coefficients of a
shifted monodromy, after normalizing the gate. The only representation
data needed below are covariance and a vanishing site trace of the
tensor on which the gap is tested.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

abbrev Tensor (ι : Type) (d : ℕ) := Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)
abbrev Index (d : ℕ) := Fin d × Fin d

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

abbrev block (A : Tensor ι d) (i : Index d) := A i.1 i.2

def deriv (S X : Tensor ι d) (i j : Index d) := adM (block S i) (block X j)

structure Covariant (S X : Tensor ι d) : Prop where
  action : Brackets S X
  zero : ∑ i, X i i = 0
  adj : Xᴴ = X

structure Quadratic (W S : Tensor ι d) (ρ L : ℝ) : Prop where
  unit : Wᴴ * W = 1
  size : 1 ≤ L
  nonneg : 0 ≤ ρ
  upper : ρ ≤ L^2
  operator : ‖flatten S‖ ≤ L
  action : Brackets S W
  rtt : ∀ i j k l, (ρ:ℂ) • adM (W i j) (W k l) =
    S k j * W i l - W k j * S i l

variable {W S X : Tensor ι d} {ρ L M ε : ℝ}

lemma Covariant.skew (h : Covariant S X) (p q : Index d) :
    deriv S X p q = -deriv S X q p := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  change S i j * X k l - X k l * S i j = -(S k l * X i j - X i j * S k l)
  rw [h.action, h.action, neg_sub]

lemma Covariant.deriv_eq (h : Covariant S X) (p q : Index d) :
    deriv S X p q = (if p.1 = q.2 then X q.1 p.2 else 0) -
      (if q.1 = p.2 then X p.1 q.2 else 0) :=
  h.action _ _ _ _

lemma Covariant.deriv_adj (h : Covariant S X) (p q : Index d) :
    (deriv S X p q)ᴴ = deriv S X q.swap p.swap := by
  have he (i j) : (X i j)ᴴ = X j i := congrArg (fun M => M j i) h.adj
  rw [h.deriv_eq, h.deriv_eq, conjTranspose_sub]
  simp only [Prod.fst_swap, Prod.snd_swap, eq_comm]
  split_ifs <;> simp [he]

end Kpz.Profile.Scatter.Gap
