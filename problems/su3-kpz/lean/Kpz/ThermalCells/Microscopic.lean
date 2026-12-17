import Kpz.ThermalCells.Induce

/-!
# Equilibrium on the lattice of individual sites

A second spatial moment summable on the cell lattice is still
summable on the microscopic lattice. This gives a single equilibrium
representation for all physical momenta, including zero.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

open Offset

lemma Offset.lift_sum (i : Fin m) {f : Fin m → ℤ → ℝ}
    (hs : ∀ j, Summable (fun z : ℤ => (1+(z:ℝ)^2)*f j z)) :
    Summable (fun x : ℤ => (1+(x:ℝ)^2)*|f (slot i x) (carry i x)|) := by
  let g := fun p : Fin m × ℤ => (1+(p.2:ℝ)^2)*|f p.1 p.2|
  have hg : Summable g := by
    refine (summable_prod_of_nonneg (f:=g) (by intro p; dsimp [g]; positivity)).mpr
      ⟨fun j => ?_,(hasSum_fintype _).summable⟩
    have ha (z : ℤ) : |1+(z:ℝ)^2| = 1+(z:ℝ)^2 := abs_of_nonneg (by positivity)
    simpa only [g,abs_mul,ha] using (hs j).abs
  have hp := (hg.mul_left (1+2*(m:ℝ)^2)).comp_injective (travel i).injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hp
  intro x
  have ha := geometry i (travel i x)
  rw [Equiv.symm_apply_apply] at ha
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

theorem induced_decay (a : Fibres m H) (ha : a ∈ E.inducedCore m)
    (b : Fibres m H) (hb : b ∈ E.inducedCore m) (R : ℝ) :
    ∃ g : ℤ → ℝ, Summable (fun x : ℤ => (1+(x:ℝ)^2)*g x) ∧
      ∀ x t, |t| ≤ R → ‖⟪a,E.inducedT m x (E.inducedU m t b)⟫_ℂ‖ ≤ g x := by
  choose f hs hf using fun i j => E.decay (a i) (ha i) (b j) (hb j) R
  refine ⟨fun x => ∑ i, |f i (slot i x) (carry i x)|,?_,?_⟩
  · simp only [Finset.mul_sum]
    exact summable_sum fun i _ => Offset.lift_sum i (hs i)
  · intro x t ht
    rw [PiLp.inner_apply]
    exact norm_sum_le_of_le _ fun i _ =>
      (hf i (slot i x) (carry i x) t ht).trans (le_abs_self _)

/-- The equilibrium system on the original lattice, with all m
choices of origin. -/
def induced (m : ℕ) [NeZero m] : Equilibrium (Fibres m H) where
  T := E.inducedT m
  U := E.inducedU m
  zero := E.inducedT_zero
  add := E.inducedT_add
  group := E.induced_group m
  commute := E.induced_commute
  core := E.inducedCore m
  dense := E.induced_dense m
  shift x a ha i := E.shift (carry i x) (a (slot i x)) (ha _)
  generator := E.induced_generator
  decay := E.induced_decay

lemma induced_mem (v : Fibres m H) : v ∈ (E.induced m).core ↔ ∀ i, v i ∈ E.core :=
  Iff.rfl

theorem induced_pair (a b : Fibres m H) (x : ℤ) (t : ℝ) :
    ⟪a,(E.induced m).T x ((E.induced m).U t b)⟫_ℂ =
      ∑ i, ⟪a i,E.T (carry i x) (E.U t (b (slot i x)))⟫_ℂ :=
  PiLp.inner_apply _ _

end Kpz.ThermalTransport.Equilibrium
