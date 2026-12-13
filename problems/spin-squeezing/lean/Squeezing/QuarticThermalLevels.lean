module

public import Squeezing.QuarticThermalModel
public import Squeezing.QuarticThermalFlux

@[expose] public section

/-!
# Axial potentials with operator-valued curvature

Two commuting rotational invariants $K,L$ can be diagonalized together
with the axial spin and the raising intensity. The raising operator
preserves the eigenvalue of $L$. This allows each estimate for a scalar
potential to be applied separately in every eigenspace of $L$.
-/

noncomputable section
namespace Squeezing

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

namespace Axial.Entries

variable {E m r : ι → ℝ}

/-- Restrict to any union of sectors preserved by the ladder. -/
def restrict (d : Entries E m r) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i j, d.a i j ≠ 0 → (p j ↔ p i)) :
    Entries (fun i : Subtype p => E i) (fun i => m i) (fun i => r i) where
  a i j := d.a i j
  nonneg i j := d.nonneg i j
  row i := by
    rw [← d.row]
    exact ((Finset.univ.filter p).sum_subtype (p := p) (by simp) (d.a i)).symm.trans
      (Finset.sum_filter_of_ne (fun j _ h => (hp i j h).mpr i.property))
  col j := by
    rw [← d.col]
    exact ((Finset.univ.filter p).sum_subtype (p := p) (by simp) (fun i => d.a i j)).symm.trans
      (Finset.sum_filter_of_ne (fun i _ h => (hp i j h).mp j.property))
  jump i j h := d.jump i j h

end Axial.Entries

namespace QuarticThermal

variable {N : ℕ} {K L : Op N}

/-- A joint spectral basis, including the ladder restricted to fixed
curvature. The label $b$ is conserved along every transition. -/
structure Levels (K L : Op N) where
  B : OrthonormalBasis (Fin (2^N)) ℂ (Space N)
  E : Fin (2^N) → ℝ
  b : Fin (2^N) → ℝ
  m : Fin (2^N) → ℝ
  r : Fin (2^N) → ℝ
  hE : ∀ i, K (B i) = (E i:ℂ) • B i
  hb : ∀ i, L (B i) = (b i:ℂ) • B i
  hm : ∀ i, jz N (B i) = (m i:ℂ) • B i
  hr : ∀ i, ((jx N - Complex.I • transverse N 1 0) *
      (jx N + Complex.I • transverse N 1 0)) (B i) = (r i:ℂ) • B i
  d : Entries E m r
  fixed : ∀ i j, d.a i j ≠ 0 → b j = b i

private inductive Axis
  | energy
  | curvature
  | charge
  | intensity

theorem levels (hK : Rotational K) (hL : Rotational L) (h : Commute K L) :
    Nonempty (Levels K L) := by
  let R := jx N + Complex.I • transverse N 1 0
  let D := jx N - Complex.I • transverse N 1 0
  let A := D*R
  let T : Axis → Op N
    | .energy => K
    | .curvature => L
    | .charge => jz N
    | .intensity => A
  have ht : ∀ i, (T i).toLinearMap.IsSymmetric := by
    intro i
    cases i
    · exact hK.symmetric
    · exact hL.symmetric
    · exact (spin_ladder N).symmetric
    · exact (spin_ladder N).intensity_symm
  have hkr : Commute K R := hK.x.add_right (commute_scalar hK.y.symm _).symm
  have hlr : Commute L R := hL.x.add_right (commute_scalar hL.y.symm _).symm
  have hka : Commute K A := ((spin_ladder N).commute_lower hK.symmetric hkr).mul_right hkr
  have hla : Commute L A := ((spin_ladder N).commute_lower hL.symmetric hlr).mul_right hlr
  have hqa : Commute (jz N) A := (spin_ladder N).charge_intensity
  have hc : ∀ i j, Commute (T i) (T j) := by
    intro i j
    cases i <;> cases j <;>
      first | exact Commute.refl _ | exact h | exact h.symm | exact hK.z | exact hK.z.symm |
        exact hL.z | exact hL.z.symm | exact hka | exact hka.symm | exact hla |
        exact hla.symm | exact hqa | exact hqa.symm
  have hd : Module.finrank ℂ (Space N) = 2^N := by
    simp [Space,finrank_euclideanSpace,Exchange.Config]
  obtain ⟨B,e,he⟩ := joint_basis hd T ht hc
  let d := (spin_ladder N).entries B (e .energy) (e .charge) (e .intensity)
    hK.symmetric hkr (he .energy) (he .charge) (he .intensity)
  let d' := (spin_ladder N).entries B (e .curvature) (e .charge) (e .intensity)
    hL.symmetric hlr (he .curvature) (he .charge) (he .intensity)
  exact ⟨B,e .energy,e .curvature,e .charge,e .intensity,he .energy,he .curvature,
    he .charge,he .intensity,d,fun i j hij => (d'.jump i j hij).1⟩

namespace Levels

variable (s : Levels K L)

def sector (a : ℝ) :
    Entries (fun i : {i // s.b i = a} => s.E i) (fun i => s.m i) (fun i => s.r i) :=
  s.d.restrict (fun i => s.b i = a)
    (fun i j h => by rw [s.fixed i j h])

theorem sum_sectors (f : Fin (2^N) → ℝ) :
    ∑ a ∈ Finset.univ.image s.b, ∑ i : {i // s.b i = a}, f i = ∑ i, f i := by
  have hs (a : ℝ) : (∑ i : {i // s.b i = a}, f i) =
      ∑ i ∈ Finset.univ.filter (fun i => s.b i = a), f i :=
    (Finset.sum_subtype _ (p := fun i => s.b i = a) (by simp) f).symm
  simp_rw [hs]
  exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem s.b hi) f

end Levels
end QuarticThermal
end Squeezing
