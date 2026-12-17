import Kpz.Yangian.Infinitesimal

/-!
# The Sutherland identity directly from the microscopic test

A differentiable auxiliary gate with continuous derivative suffices.
The site representation needs neither a known tensor-square
decomposition nor an intertwiner with itself. The gate need not
be unitary for this local identity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker Matrix.Norms.Operator

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Rep G ι} {V : Rep G (Fin d)}

namespace Coincident



variable {U D : ℝ → PairM ι (Fin d)}

lemma product_continuous (hu : Continuous U) (hd : Continuous D) :
    Continuous (fun s => product (U s) (D s)) := by
  have h₁ : Continuous (fun s => emb13 (κ := Fin d) (U s)) :=
    (emb13Hom ι (Fin d) (Fin d)).toLinearMap.continuous_of_finiteDimensional.comp hu
  have h₂ : Continuous (fun s => emb12 (κ' := Fin d) (D s)) :=
    (emb12Hom ι (Fin d) (Fin d)).toLinearMap.continuous_of_finiteDimensional.comp hd
  exact h₁.mul h₂

lemma continuous_remainder (h : Two d) (σ : ℝ) (hu : Continuous U) (hd : Continuous D) :
    Continuous (fun s => remainder h σ (U s) (D s)) := by
  have hc := (adM (emb23 (ι := ι) h)).continuous_of_finiteDimensional
  exact ((continuous_const (y := Complex.I)).smul (hc.comp (product_continuous hu hu))).sub
    ((continuous_const (y := (σ:ℂ)/2)).smul ((product_continuous hd hu).sub (product_continuous hu hd)))

end Coincident

open Coincident

variable [Nonempty ι] [NeZero d] {h : Two d} {σ : ℝ} {y : Fin N → ℝ}

/-- A one-direction test suffices for every auxiliary representation
and every continuously differentiable solution of the pair equations. -/
theorem Test.sutherland {U D : ℝ → PairM ι (Fin d)}
    (ht : Test V h σ (V.act y)) (hi : Invariant V h) (hy : y ≠ 0)
    (hg : ∀ s, GateAt A V s (U s)) (hd : ∀ s, HasDerivAt U (D s) s)
    (hc : Continuous D) (u : ℝ) :
    Complex.I • adM (emb23 h) (emb13 (κ := Fin d) (U u) * emb12 (U u)) =
      ((σ:ℂ)/2) • (emb13 (D u) * emb12 (U u) - emb13 (U u) * emb12 (D u)) := by
  have hu : Continuous U := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have he (a : Fin N) : Test V h σ (V.T a) := by
    simpa only [V.act_single] using ht.all hi hy (Pi.single a 1)
  have h0 := Coincident.zero A V (continuous_remainder h σ hu hc)
    (fun s => trace_remainder h σ (U s) (D s))
    (fun s a => (remainder_equations hg (hd s) hi a (he a)).1)
    (fun s a => (remainder_equations hg (hd s) hi a (he a)).2)
  exact sub_eq_zero.mp (congrFun h0 u)

theorem RealAxisRational.smooth {r : ℝ → ℂ} (hr : RealAxisRational r) (n : ℕ) :
    ContDiff ℝ n r := by
  obtain ⟨P,Q,hQ,hr⟩ := hr
  have poly (p : Polynomial ℂ) : ContDiff ℝ n (fun s : ℝ => p.eval (s : ℂ)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
    | monomial k z =>
      have h : ContDiff ℝ n (fun s : ℝ => (s : ℂ)) := Complex.ofRealCLM.contDiff
      simp only [Polynomial.eval_monomial]
      exact contDiff_const.mul (h.pow _)
  rw [funext hr]
  simp_rw [div_eq_mul_inv]
  exact (poly P).mul ((poly Q).inv hQ)

omit [NeZero d] in
theorem PairSpectrum.Labels.tangent_continuous {J : Type*} [Fintype J]
    {S : PairSpectrum A V J} {z : ℝ → J → ℂ} {root : J} (hs : S.Labels root z) :
    Continuous (fun u => S.op (fun j => deriv (fun v => z v j) u)) := by
  apply S.op_continuous
  intro j
  exact ((hs.rational j).smooth 1).continuous_deriv (by simp)

end Kpz.Yangian
