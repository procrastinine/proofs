import Kpz.ThermalCurrent.VertexNorm

/-!
# A fresh physical site in a register sweep

The difference made by one scattering vertex is linear. If the
input commutes with the physical spin at a given site, any sequence
of differences or conjugations at other sites preserves that property.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

/-- Conjugation by the vertex at i, minus the identity map. -/
def vertexDelta (R : Gate α d) (i : Fin n) : Joint α d n →ₗ[ℂ] Joint α d n where
  toFun M := (R.Rg i)ᴴ * M * R.Rg i - M
  map_add' M D := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' z M := by simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply]

theorem vertexDelta_apply (R : Gate α d) (i : Fin n) (M : Joint α d n) :
    vertexDelta R i M = (R.Rg i)ᴴ * M * R.Rg i - M := rfl

/-- The test at site i is restricted only by the physical spin generators. -/
def VertexOff (V : Rep G (Fin d)) (i : Fin n) (M : Joint α d n) :=
  ∀ b, Commute M (siteHom α _ (loc i (V.T b)))

namespace VertexOff

variable {i j : Fin n} {M P : Joint α d n}

theorem aux (V : Rep G (Fin d)) (i : Fin n) (X : Matrix α α ℂ) :
    VertexOff V i (auxHom α (Cfg d n) X) := fun _ => aux_site_comm _ _

theorem zero (V : Rep G (Fin d)) (i : Fin n) : VertexOff V i (0 : Joint α d n) :=
  fun _ => Commute.zero_left _

theorem mul (hm : VertexOff V i M) (hp : VertexOff V i P) :
    VertexOff V i (M * P) := fun b => (hm b).mul_left (hp b)

theorem add (hm : VertexOff V i M) (hp : VertexOff V i P) :
    VertexOff V i (M + P) := fun b => (hm b).add_left (hp b)

theorem sub (hm : VertexOff V i M) (hp : VertexOff V i P) :
    VertexOff V i (M - P) := fun b => (hm b).sub_left (hp b)

theorem smul (hm : VertexOff V i M) (z : ℂ) :
    VertexOff V i (z • M) := fun b => (hm b).smul_left _

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Joint α d n}
    (hf : ∀ j ∈ s, VertexOff V i (f j)) :
    VertexOff V i (∑ j ∈ s, f j) := fun b => Commute.sum_left _ _ _ (fun j hj => hf j hj b)

theorem vertex (V : Rep G (Fin d)) (hij : i ≠ j)
    (X : Matrix (α × Fin d) (α × Fin d) ℂ) : VertexOff V i (thA j X) :=
  fun b => (commute_siteHom_thA (loc_comm_eu hij (V.T b)) X).symm

theorem conjugate (hm : VertexOff V i M) (R : Gate α d) (hij : i ≠ j) :
    VertexOff V i ((R.Rg j)ᴴ * M * R.Rg j) := by
  intro b
  have h := R.commute_siteHom_Rg (loc_comm_eu hij (V.T b))
  exact (h.2.symm.mul_left (hm b)).mul_left h.1.symm

theorem delta (hm : VertexOff V i M) (R : Gate α d) (hij : i ≠ j) :
    VertexOff V i (vertexDelta R j M) := (hm.conjugate R hij).sub hm

end VertexOff
end Kpz.ThermalCurrent
