import Kpz.Yangian.TripleGates

/-!
# The Yang--Baxter equation from continuous pair intertwiners

No condition at infinity, at a distinguished highest weight, or on
invertibility is needed. Along a line of rapidities with slopes
0, 1, 2 the difference of the two products is a continuous traceless
intertwiner. The three site spins can be separated using total spin
and the slope operators, so the finite-dimensional pencil argument
forces this difference to vanish.
-/

noncomputable section

open Matrix Kpz.LaxFamily

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
  {A : Rep G ι} {B : Rep G κ} {C : Rep G ρ}
  {L : ℝ → PairM ι κ} {R : ℝ → PairM ι ρ} {T : ℝ → PairM κ ρ}

lemma braidDiff_continuous (cl : Continuous L) (cr : Continuous R) (ct : Continuous T) :
    Continuous (fun t => braidDiff (L t) (R t) (T t)) := by
  have h₁ : Continuous (fun t => emb12 (κ' := ρ) (L t)) :=
    (emb12Hom ι κ ρ).toLinearMap.continuous_of_finiteDimensional.comp cl
  have h₂ : Continuous (fun t => emb13 (κ := κ) (R t)) :=
    (emb13Hom ι κ ρ).toLinearMap.continuous_of_finiteDimensional.comp cr
  have h₃ : Continuous (fun t => emb23 (ι := ι) (T t)) :=
    (emb23Hom ι κ ρ).toLinearMap.continuous_of_finiteDimensional.comp ct
  exact ((h₁.mul h₂).mul h₃).sub ((h₃.mul h₂).mul h₁)

lemma trace_braidDiff (l : PairM ι κ) (r : PairM ι ρ) (t : PairM κ ρ) :
    trace (braidDiff l r t) = 0 := by
  rw [braidDiff, trace_sub, trace_triangle, sub_self]

/-- A single affine line through the desired rapidity triple suffices. -/
theorem braid_on_line [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {u v w : ℝ} (cl : Continuous L) (cr : Continuous R) (ct : Continuous T)
    (hl : ∀ t, GateAt A B (u-(v+t)) (L t))
    (hr : ∀ t, GateAt A C (u-(w+2*t)) (R t))
    (ht : ∀ t, GateAt B C ((v+t)-(w+2*t)) (T t)) :
    ∀ t, braidDiff (L t) (R t) (T t) = 0 := by
  let X := fun a => spinLinear A B C u v w a + spinTwist A B C a
  let Y := fun a => spinLinear A B C u v w a - spinTwist A B C a
  have h := continuous_intertwiner_zero (X := X) (Y := Y) (spin_separate A B C)
    (braidDiff_continuous cl cr ct)
    (fun t => trace_braidDiff _ _ _) (fun t a => (braid_intertwine (hl t) (hr t) (ht t) a).1)
    (by
      intro t a
      have he := (braid_intertwine (hl t) (hr t) (ht t) a).2
      rw [spinLinear_shift, add_right_comm, add_sub_right_comm] at he
      exact he)
  exact congrFun h

/-- Yang--Baxter on arbitrary finite irreducible sites. Each paired gate
only needs continuity, spin conservation and the two-site intertwining
identity. -/
theorem yang_baxter [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    (cl : Continuous L) (cr : Continuous R) (ct : Continuous T)
    (hl : ∀ u, GateAt A B u (L u))
    (hr : ∀ u, GateAt A C u (R u))
    (ht : ∀ u, GateAt B C u (T u)) (u v w : ℝ) :
    emb12 (L (u-v)) * emb13 (R (u-w)) * emb23 (T (v-w)) =
    emb23 (T (v-w)) * emb13 (R (u-w)) * emb12 (L (u-v)) := by
  have h := braid_on_line (u := u) (v := v) (w := w)
    (L := fun t => L (u-(v+t))) (R := fun t => R (u-(w+2*t)))
    (T := fun t => T ((v+t)-(w+2*t)))
    (cl.comp (by fun_prop)) (cr.comp (by fun_prop)) (ct.comp (by fun_prop))
    (fun _ => hl _) (fun _ => hr _) (fun _ => ht _) 0
  simpa only [add_zero, mul_zero, braidDiff, sub_eq_zero] using h

end Kpz.Yangian
