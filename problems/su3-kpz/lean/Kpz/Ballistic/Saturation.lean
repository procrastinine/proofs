import Kpz.Ballistic.Center

/-!
# Attaining the upper bound

At zero field the center is zero. At nonzero field just one positive
direction suffices when the center is one-dimensional. In higher
dimension it suffices to prove positivity on every nonzero vector
in the center.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian

open Kpz.ThermalOrder MeasureTheory
namespace Drude

variable {η : Bond d} {β : ℝ} {ψ q : One d}
variable {N : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {k : Two d} {σ : ℝ} {y p v : Fin N → ℝ}

lemma center_zero (𝔤 : LieAlg N) : center 𝔤 0 = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => ?_
  have hz (i j : Fin N) : ∑ a, 𝔤.f i a j * v a = 0 := by
    have hm : Pi.single i 1 ∈ centralizer 𝔤 0 := by
      rw [mem_centralizer]; ext; simp [lieBracket]
    have ht := congrFun (mem_center.mp hv _ hm) j
    simpa [lieBracket,Pi.single_apply,ite_mul,sum_ite_irrel,mul_comm] using ht
  change v = 0
  ext k
  have ht : (∑ i, ∑ j, 𝔤.f i k j * ∑ a, 𝔤.f i a j * v a) = 0 := by simp [hz]
  simp only [mul_sum,← mul_assoc] at ht
  simp_rw [show ∀ i, ∑ j, ∑ a, 𝔤.f i k j * 𝔤.f i a j * v a =
      ∑ a, ∑ j, 𝔤.f i k j * 𝔤.f i a j * v a from fun _ => sum_comm] at ht
  rw [sum_comm] at ht
  simp only [← sum_mul,𝔤.casimir,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at ht
  exact (mul_eq_zero.mp ht).resolve_left 𝔤.Cadj_pos.ne'

variable {W : Submodule ℝ (Fin N → ℝ)} {Q : QuadraticForm ℝ (Fin N → ℝ)}

theorem full (h : LinearMap.range (operator Q) ≤ W)
    (hp : ∀ x ∈ W, x ≠ 0 → 0 < Q x) : LinearMap.range (operator Q) = W := by
  let L := (operator Q).domRestrict W
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change operator Q x = 0 at hx
    by_contra he
    have hh := hp x x.2 (fun hz => he (Subtype.ext hz))
    rw [← diagonal Q,hx,dotProduct_zero] at hh
    exact hh.false
  apply Submodule.eq_of_le_of_finrank_le h
  rw [← LinearMap.finrank_range_of_inj hi]
  exact Submodule.finrank_mono (show LinearMap.range L ≤ LinearMap.range (operator Q) from
    fun _ ⟨x,hx⟩ => ⟨x,hx⟩)

theorem positive_iff_pair (hn : ∀ x, 0 ≤ Q x) (h : LinearMap.range (operator Q) = W)
    (x : Fin N → ℝ) : 0 < Q x ↔ ∃ y ∈ W, x ⬝ᵥ y ≠ 0 := by
  rw [← h]
  refine ⟨fun hx => ⟨operator Q x,⟨x,rfl⟩,by rw [diagonal]; exact hx.ne'⟩,?_⟩
  rintro ⟨_,⟨y,rfl⟩,hy⟩
  refine lt_of_le_of_ne (hn x) fun hz => hy ?_
  rw [symmetry,(kernel Q hn x).mpr hz.symm,dotProduct_zero]

theorem zero_field (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0)
    (ht : Test V k σ (V.act y)) (β : ℝ) : spin (act_admissible he hi 0) β V = 0 := by
  have hh := range_le he hi hy ht 0 β
  rw [center_zero] at hh
  apply QuadraticMap.ext
  intro x
  have he' : operator (spin (act_admissible he hi 0) β V) x = 0 := hh ⟨x,rfl⟩
  rw [← diagonal,he',dotProduct_zero]
  rfl

theorem one_dimensional (h : LinearMap.range (operator Q) ≤ W)
    (hW : Module.finrank ℝ W = 1) (hx : 0 < Q v) : LinearMap.range (operator Q) = W :=
  Submodule.eq_of_le_of_finrank_le h (hW.le.trans (rank_pos _ hx))

end Drude

end Kpz.Ballistic
