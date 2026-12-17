import Kpz.Yangian.DiagramJoin
import Kpz.ThermalRegister.RootMetric

/-!
# Checking a finite Gram table by simple reflections

A short certificate suffices to identify all positive roots from a
list of simple roots. Each row of the proposed table must be generated
by reflecting earlier rows. Conversely, reflection of any row at a
different simple root must still occur in the table. Distinct rows
are distinguished by their pairings with the simple roots.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

open Kpz.ThermalRegister.Casimir

variable {h l t : ℕ} {g : Fin h → Fin h → ℤ} {s : Fin l → Fin h}
    {e : Fin l → K} {i₀ j₀ : Fin h} {a₀ : Fin l}

/-- The row with index j is obtained by reflecting row i at the
simple root with index a, with integer displacement n. -/
def Reflects (g : Fin h → Fin h → ℤ) (a i j : Fin h) (n : ℤ) : Prop :=
  2 * g i a = n * g a a ∧ ∀ b, g j b = g i b - n * g a b

structure Table (g : Fin h → Fin h → ℤ) (s : Fin l → Fin h) : Prop where
  symm : ∀ i j, g i j = g j i
  distinguish : ∀ i j, (∀ a, g i (s a) = g j (s a)) → i = j
  generates : ∃ u : Fin h → ℕ, ∀ i, (∃ a, i = s a) ∨
    ∃ j a n, u j < u i ∧ j ≠ s a ∧ Reflects g (s a) j i n
  closed : ∀ i a, i ≠ s a → ∃ j n, Reflects g (s a) i j n

structure Based (D : SimpleRoots R K) (e : Fin l → K) (t : ℕ)
    (g : Fin h → Fin h → ℤ) (s : Fin l → Fin h) : Prop where
  table : Table g s
  pos : 0 < t
  covers : Function.Surjective e
  simple : ∀ a b, (t:ℝ) * (D.node (e a) ⬝ᵥ D.node (e b)) = g (s a) (s b)

namespace Based

variable (B : D.Based e t g s)

def Match (D : SimpleRoots R K) (e : Fin l → K) (t : ℕ)
    (g : Fin h → Fin h → ℤ) (s : Fin l → Fin h) (i : Fin h) (w : I → ℝ) : Prop :=
  ∀ a, (t:ℝ) * (w ⬝ᵥ D.node (e a)) = g i (s a)

def Row (D : SimpleRoots R K) (e : Fin l → K) (t : ℕ)
    (g : Fin h → Fin h → ℤ) (s : Fin l → Fin h) (i : Fin h) (w : I → ℝ) : Prop :=
  ∀ j z, Match D e t g s j z → (t:ℝ) * (w ⬝ᵥ z) = g i j

include B

lemma simple_match (a : Fin l) : Match D e t g s (s a) (D.node (e a)) := B.simple a

lemma simple_row (a : Fin l) : Row D e t g s (s a) (D.node (e a)) := by
  intro j z hz
  rw [dotProduct_comm,B.table.symm]
  exact hz a

lemma row_match (hi : Row D e t g s i₀ u) : Match D e t g s i₀ u :=
  fun a => hi _ _ (B.simple_match a)

lemma same_index (hu : Match D e t g s i₀ u) (hv : Match D e t g s j₀ u) : i₀ = j₀ :=
  B.table.distinguish i₀ j₀ fun a => Int.cast_injective (α:=ℝ) ((hu a).symm.trans (hv a))

lemma same_vector (hf : FullRank R.rootWeight)
    (hu : Match D e t g s i₀ u) (hv : Match D e t g s i₀ w) : u = w := by
  have hi (i : K) : (u-w) ⬝ᵥ D.node i = 0 := by
    obtain ⟨a,rfl⟩ := B.covers i
    rw [sub_dotProduct,sub_eq_zero]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr B.pos.ne') ((hu a).trans (hv a).symm)
  apply sub_eq_zero.mp
  refine hf _ fun j => ?_
  rw [D.coordinates,dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dotProduct_smul]
  exact smul_eq_zero_of_right _ (hi i)

lemma shift {n : ℤ} {z : ℝ} (hi : Match D e t g s i₀ u)
    (hr : Reflects g (s a₀) i₀ j₀ n)
    (hz : 2 * (D.node (e a₀) ⬝ᵥ u) = z * D.sq (e a₀)) : z = n := by
  have ht := hi a₀
  rw [dotProduct_comm] at ht
  have hs : (t:ℝ) * D.sq (e a₀) = g (s a₀) (s a₀) := B.simple _ _
  have he : 2 * (g i₀ (s a₀):ℝ) = (n:ℝ) * g (s a₀) (s a₀) := by exact_mod_cast hr.1
  rw [← ht,← hs] at he
  apply mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr B.pos.ne') (D.sq_pos (e a₀)).ne' :
    (t:ℝ) * D.sq (e a₀) ≠ 0)
  linear_combination he - (t:ℝ) * hz

lemma reflected_match {n : ℤ} (hi : Match D e t g s i₀ u)
    (hr : Reflects g (s a₀) i₀ j₀ n) :
    Match D e t g s j₀ (u - (n:ℝ) • D.node (e a₀)) := by
  intro b
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_sub,mul_left_comm _ (n:ℝ),
    hi b,B.simple,hr.2,Int.cast_sub,Int.cast_mul]

lemma reflected_row {n : ℤ} (hi : Row D e t g s i₀ u)
    (hr : Reflects g (s a₀) i₀ j₀ n) :
    Row D e t g s j₀ (u - (n:ℝ) • D.node (e a₀)) := by
  intro k v hv
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,mul_sub,mul_left_comm _ (n:ℝ),
    hi _ _ hv,B.simple_row _ _ _ hv,hr.2,Int.cast_sub,Int.cast_mul]

end Based

end Kpz.Yangian.SimpleRoots

