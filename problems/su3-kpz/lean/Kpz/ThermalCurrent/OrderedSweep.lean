import Kpz.ThermalCurrent.VertexOff
import Kpz.ThermalCurrent.VertexNorm

/-!
# Ordered expansion of a sweep on a finite set of sites

The first gate of the interval acts last on observables. Removing it
separates the contribution of the first site from its pairings with
all later sites. Its register trace can therefore be estimated before
any sum over sites is taken.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace OrderedSweep

variable (R : Gate α d) (X : Joint α d n) (Y : Fin n → Joint α d n)

/-- Pass through the selected sites in their physical order. -/
def pass (S : Finset (Fin n)) : Joint α d n :=
  let U := ((S.sort (· ≤ ·)).reverse.map R.Rg).prod
  Uᴴ * X * U

theorem full (Q : Matrix α α ℂ) :
    pass R (auxHom α (Cfg d n) Q) univ = registerSweep R Q n := by
  rw [pass, Fin.sort_univ]
  rfl

theorem empty : pass R X ∅ = X := by simp [pass]

theorem next {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    pass R X (insert i S) = (R.Rg i)ᴴ * pass R X S * R.Rg i := by
  unfold pass
  rw [Finset.sort_insert (· ≤ ·) (fun j hj => (hi j hj).le) (fun h => (hi i h).false),
    List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem outside {i : Fin n} (S : Finset (Fin n)) (hx : VertexOff V i X) (hi : i ∉ S) :
    VertexOff V i (pass R X S) := by
  induction S using Finset.induction_on_min with
  | empty => rwa [empty]
  | insert j S hj ih =>
    rw [next _ _ hj]
    simp only [mem_insert,not_or] at hi
    exact (ih hi.2).conjugate R hi.1

/-- Leading two-site contribution in the untraced product. -/
def pairs (S : Finset (Fin n)) :=
  ∑ j ∈ S, ∑ i ∈ S ∩ Iio j, vertexDelta R i (Y j)

theorem pairs_next {i : Fin n} {S : Finset (Fin n)} (hi : ∀ j ∈ S, i < j) :
    pairs R Y (insert i S) = pairs R Y S + vertexDelta R i (∑ j ∈ S, Y j) := by
  have hn : i ∉ S := fun h => (hi i h).false
  have he : insert i S ∩ Iio i = ∅ := by
    ext j
    simp only [mem_inter,mem_insert,mem_Iio,notMem_empty,iff_false]
    rintro ⟨rfl|hj,h⟩
    · exact h.false
    · exact (hi _ hj).not_gt h
  rw [pairs, sum_insert hn, he, sum_empty, zero_add, pairs, map_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have he' : insert i S ∩ Iio j = insert i (S ∩ Iio j) := by
    ext k
    simp only [mem_inter,mem_insert,mem_Iio]
    constructor
    · rintro ⟨rfl|hk,h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hk,h⟩
    · rintro (rfl|h)
      · exact ⟨Or.inl rfl, hi _ hj⟩
      · exact ⟨Or.inr h.1,h.2⟩
  rw [he', sum_insert (by simp [hn]), add_comm]

theorem pairs_full :
    pairs R Y univ = ∑ j : Fin n, ∑ i ∈ Iio j, vertexDelta R i (Y j) := by
  simp [pairs]

end OrderedSweep

end Kpz.ThermalCurrent
