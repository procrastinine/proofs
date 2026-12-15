module

public import Kpz.Profile.WavePainleveEvolutionMixed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# From the potential equation to its differentiated form

The source may be the square of the second derivative or the
linearization at a background potential. Only its first derivative
is needed before the outer derivative in divergence form.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

private theorem differentiated {L : ℝ → ℝ → ℝ → ℝ} {J : ℝ → ℝ} {t x : ℝ}
    (hx : ∀ u z, RegularAt (L t) u z)
    (ht : ∀ z, RegularAt (fun u => L u x) t z)
    (hj : Differentiable ℝ J)
    (he : ∀ z, d₁ (d₂ (fun u => L u x)) t z + J z +
      d₂ (d₂ (d₂ (d₂ (L t)))) x z / 12 + d₁ (d₁ (L t)) x z = 0) (r : ℝ) :
    deriv (fun z => d₁ (d₂ (d₂ (fun u => L u x))) t z + deriv J z +
      d₂ (d₂ (d₂ (d₂ (d₂ (L t))))) x z / 12) r +
      d₁ (d₁ (d₂ (d₂ (L t)))) x r = 0 := by
  have h : (fun z => d₁ (d₂ (d₂ (fun u => L u x))) t z + deriv J z +
      d₂ (d₂ (d₂ (d₂ (d₂ (L t))))) x z / 12) =
      -(d₂ (d₁ (d₁ (L t))) x) := by
    funext z
    have h₁ := (ht z).right.left.along_right
    have h₂ := (hx x z).right.right.right.right.along_right
    have h₃ := (hx x z).left.left.along_right
    have hd := ((h₁.add (hj z).hasDerivAt).add (h₂.div_const 12)).add h₃
    have hz : HasDerivAt (fun _ => (0:ℝ)) _ z :=
      hd.congr_of_eventuallyEq (.of_forall (fun k => (he k).symm))
    rw [(ht z).right.commute]
    exact eq_neg_of_add_eq_zero_left (hz.unique (hasDerivAt_const z (0:ℝ)))
  rw [h,(hx x r).left.left.right.along_right.neg.deriv,RegularAt.twice hx]
  exact neg_add_cancel _

/-- Two auxiliary derivatives of a smooth potential identity, written
with the time derivative inside the flux. -/
theorem differentiate_potential {L : ℝ → ℝ → ℝ → ℝ} {J : ℝ → ℝ} {t x : ℝ}
    (hx : ∀ u z, RegularAt (L t) u z)
    (ht : ∀ z, RegularAt (fun u => L u x) t z)
    (hj : Differentiable ℝ J)
    (he : ∀ z, deriv (fun u => deriv (L u x) z) t + J z +
      iteratedDeriv 4 (L t x) z / 12 + iteratedDeriv 2 (fun v => L t v z) x = 0)
    (r : ℝ) :
    deriv (fun z => deriv (fun u => iteratedDeriv 2 (L u x) z) t + deriv J z +
      iteratedDeriv 3 (iteratedDeriv 2 (L t x)) z / 12) r +
    iteratedDeriv 2 (fun v => iteratedDeriv 2 (L t v) r) x = 0 := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at he ⊢
  exact differentiated hx ht hj he r

end Kpz.Profile.Painleve.Evolution
