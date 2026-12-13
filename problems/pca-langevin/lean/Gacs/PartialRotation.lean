import Gacs.LabelDrive

/-!
# Solving the rotation through partial reads

Write the wave function in coordinates that retain the original variables.
A read sector may have zero probability. On each sector, the same explicit
time-dependent vector solves the equation, with a generator chosen from
the variables read so far. The solution includes all label amplitudes.
-/

noncomputable section
open Finset Real

namespace Gacs.Feedback

variable {J X D : Type*} [Fintype J] [Fintype X]

def speed (J : Type*) [Fintype J] := Real.sqrt (Fintype.card J : ℝ)

theorem speed_sq : speed J ^ 2 = (Fintype.card J : ℝ) := Real.sq_sqrt (by positivity)

theorem speed_pos [Nonempty J] : 0 < speed J := by
  unfold speed
  positivity

def evolve (a : Wave J X) (h t : ℝ) : Wave J X
  | none => cos (speed J * h * t) • a none
  | some j => (sin (speed J * h * t) / speed J) • a (some j)

def restrictRead (r : X → D) (w : D → ℝ) (a : Wave J X) : Wave J X :=
  fun i x => w (r x) * a i x

omit [Fintype J] [Fintype X] in
theorem restrict_mul (r : X → D) (w z : D → ℝ) (a : Wave J X) :
    restrictRead r w (restrictRead r z a) = restrictRead r (w * z) a := by
  ext
  simp [restrictRead, mul_assoc]

omit [Fintype X] in
theorem restrict_evolve (r : X → D) (w : D → ℝ) (a : Wave J X) (h t : ℝ) :
    restrictRead r w (evolve a h t) = evolve (restrictRead r w a) h t := by
  funext j x
  cases j <;> simp only [evolve, restrictRead, Pi.smul_apply, smul_eq_mul] <;> ring

omit [Fintype X] in
theorem start (a : Wave J X) (h : ℝ) :
    evolve a h 0 = fun i => if i.isSome then 0 else a none := by
  funext i
  cases i <;> simp [evolve]

theorem active_probability [Nonempty J] (a : Wave J X) (h t w : ℝ)
    (ha : ∀ j, mass (a (some j)) = w) :
    ∑ j, mass (evolve a h t (some j)) = sin (speed J * h * t) ^ 2 * w := by
  have hs : speed J ≠ 0 := speed_pos.ne'
  simp only [evolve, mass_smul, ha, sum_const, card_univ, nsmul_eq_mul]
  rw [← speed_sq (J := J)]
  field_simp

variable [DecidableEq J] [Nonempty J]
variable (c : J → Coupling X) (a : Wave J X)
    (hf : ∀ j, (c j).fwd (a none) = a (some j))
    (hr : ∀ j, (c j).rev (a (some j)) = a none)

include hf hr in
theorem solves (h t : ℝ) :
    HasDerivAt (evolve a h) (drive c h (evolve a h t)) t := by
  have hs : speed J ≠ 0 := speed_pos.ne'
  have ht : HasDerivAt (fun u : ℝ => speed J * h * u) (speed J * h) t :=
    hasDerivAt_const_mul _
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro x
  cases i with
  | none =>
    rw [drive_blank]
    simp only [evolve, map_smul, hr, sum_const, card_univ, nsmul_eq_mul,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    convert ht.cos.mul_const (a none x) using 1
    rw [← speed_sq (J := J)]
    field_simp
  | some j =>
    rw [drive_some]
    simp only [evolve, map_smul, hf, Pi.smul_apply, smul_eq_mul]
    convert (ht.sin.div_const (speed J)).mul_const (a (some j) x) using 1
    field_simp

include hf hr in
/-- Uniqueness on each closed interval between reads. -/
theorem continuation (h s t : ℝ) (hst : s ≤ t) (f : ℝ → Wave J X)
    (init : f s = evolve a h s)
    (eqn : ∀ u ∈ Set.Icc s t, HasDerivAt f (drive c h (f u)) u) :
    f t = evolve a h t := by
  have hl := (drive c h).toContinuousLinearMap.lipschitzWith
  have hg := solves c a hf hr h
  have he : Set.EqOn f (evolve a h) (Set.Icc s t) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => drive c h)
      (s := fun _ => Set.univ)
      (fun _ _ => hl.lipschitzOnWith)
      (fun u hu => (eqn u hu).continuousAt.continuousWithinAt)
      (fun u hu => (eqn u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _)
      (fun u _ => (hg u).continuousAt.continuousWithinAt)
      (fun u _ => (hg u).hasDerivWithinAt) (fun _ _ => Set.mem_univ _) init
  exact he ⟨hst, le_rfl⟩

end Gacs.Feedback
