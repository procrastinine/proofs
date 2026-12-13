module

public import Quench.Matrices.PottsHeat
public import Quench.Potts.RingSubspace

/-!
# Thermal traces with ordered insertions

We use imaginary-time intervals in cyclic order. Shifting the origin
of energy multiplies the numerator and denominator by exactly the
same positive factor. The ratio is stable under simultaneous limits
of all the transfer matrices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Filter Topology Matrix

variable {k : ℕ} {C J X : Type*} [Fintype X] [DecidableEq X]

theorem ringProduct_limit {α : Type*} {l : Filter α}
    {A : α → Fin k → Matrix X X ℝ} {B : Fin k → Matrix X X ℝ}
    (h : ∀ i, Tendsto (fun a => A a i) l (𝓝 (B i))) :
    Tendsto (fun a => ringProduct (A a)) l (𝓝 (ringProduct B)) := by
  induction k with
  | zero =>
    simpa only [ringProduct, List.ofFn_zero, List.prod_nil] using
      (tendsto_const_nhds (x := (1 : Matrix X X ℝ)) (f := l))
  | succ k ih =>
    simp only [ringProduct_succ]
    exact (h 0).mul (ih (A := fun a i => A a i.succ) (B := fun i => B i.succ)
      (fun i => h i.succ))

def ratio (A Y : Fin k → Matrix X X ℝ) :=
  trace (ringProduct fun i => A i * Y i) / trace (ringProduct A)

theorem ratio_limit {α : Type*} {l : Filter α}
    {A : α → Fin k → Matrix X X ℝ} {B : Fin k → Matrix X X ℝ}
    (h : ∀ i, Tendsto (fun a => A a i) l (𝓝 (B i)))
    (hp : 0 < trace (ringProduct B)) (Y : Fin k → Matrix X X ℝ) :
    Tendsto (fun a => ratio (A a) Y) l (𝓝 (ratio B Y)) := by
  refine (Heat.trace_limit (ringProduct_limit
    (A := fun a i => A a i * Y i) (B := fun i => B i * Y i)
    (fun i => (h i).mul_const (Y i)))).div ?_ hp.ne'
  exact Heat.trace_limit (ringProduct_limit h)

theorem ratio_smul (A Y : Fin k → Matrix X X ℝ) (d : Fin k → ℝ)
    (h : ∀ i, 0 < d i) : ratio (fun i => d i • A i) Y = ratio A Y := by
  simp only [ratio, Matrix.smul_mul, ringProduct_smul, Matrix.trace_smul, smul_eq_mul]
  exact mul_div_mul_left _ _ (prod_pos (fun i _ => h i)).ne'

variable [Fintype C] [DecidableEq C] [Nonempty C] [Fintype J] [DecidableEq J]

omit [Nonempty C] in
theorem heat_product (s : Equiv.Perm J) (E : ℝ) (t : Fin k → ℝ) :
    ringProduct (fun i => heat (C := C) s E (t i)) = heat s E (∑ i, t i) := by
  induction k with
  | zero => simp [ringProduct, heat_zero]
  | succ k ih => rw [ringProduct_succ, ih, Fin.sum_univ_succ, heat_add]

/-- Gibbs trace of a list of observables separated by imaginary-time
intervals in cyclic order. -/
def thermal (s : Equiv.Perm J) (t : Fin k → ℝ)
    (Y : Fin k → Matrix (J → C) (J → C) ℝ) :=
  trace (ringProduct fun i => heat s 0 (t i) * Y i) /
    trace (heat (C := C) s 0 (∑ i, t i))

theorem thermal_eq (s : Equiv.Perm J) (t : Fin k → ℝ)
    (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    thermal s t Y = ratio (fun i => rawHeat s (t i)) Y := by
  rw [thermal, ← heat_product]
  change ratio (fun i => heat s 0 (t i)) Y = _
  simp only [heat_eq]
  exact ratio_smul _ _ _ (fun _ => Real.exp_pos _)

theorem thermal_limit {α : Type*} {l : Filter α}
    {A : α → Fin k → Matrix (J → C) (J → C) ℝ} {s : Equiv.Perm J} {t : Fin k → ℝ}
    (h : ∀ i, Tendsto (fun a => A a i) l (𝓝 (rawHeat s (t i))))
    (Y : Fin k → Matrix (J → C) (J → C) ℝ) :
    Tendsto (fun a => ratio (A a) Y) l (𝓝 (thermal s t Y)) := by
  rw [thermal_eq]
  apply ratio_limit h
  have he (u : ℝ) : rawHeat (C := C) s u = heat s (2 * Fintype.card J) u := by
    simp [heat_eq]
  simp only [he, heat_product]
  exact heat_trace_pos _ _ _

end Quench.Potts
