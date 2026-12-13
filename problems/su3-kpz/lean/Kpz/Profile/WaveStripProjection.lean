import Kpz.Profile.WaveModel

/-!
# Testing the joint spectrum on arbitrary vectors

Projecting onto the closed charge space before the spectral transform
gives a bounded map on the full tracial Hilbert space. Because the
charge space is reducing, this map intertwines the real rows with
their multipliers even on inputs outside the charge space.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

namespace ChargeSpectrum

variable (D : ChargeSpectrum Q κ)

def projection : Hs d →L[ℂ] D.space := by
  let : CompleteSpace D.space := D.closed.completeSpace_coe
  exact D.space.orthogonalProjectionOnto

def coefficient : Hs d →L[ℂ] Lp ℂ 2 (brillouin ⊗ₘ κ) :=
  D.transform.toContinuousLinearMap.comp D.projection

lemma projection_of_mem {x : Hs d} (hx : x ∈ D.space) :
    D.projection x = ⟨x,hx⟩ := by
  let : CompleteSpace D.space := D.closed.completeSpace_coe
  exact D.space.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x,hx⟩

lemma inner_projection (x : Hs d) (y : D.space) :
    ⟪D.projection x,y⟫_ℂ = ⟪x,y.val⟫_ℂ := by
  let : CompleteSpace D.space := D.closed.completeSpace_coe
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x

lemma coefficient_of_mem {x : Hs d} (hx : x ∈ D.space) :
    D.coefficient x = D.transform ⟨x,hx⟩ := by
  change D.transform (D.projection x) = _
  rw [D.projection_of_mem hx]

lemma inner_coefficient (x : Hs d) {y : Hs d} (hy : y ∈ D.space) :
    ⟪D.coefficient x,D.coefficient y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [D.coefficient_of_mem hy]
  change ⟪D.transform (D.projection x),D.transform _⟫_ℂ = _
  rw [LinearIsometry.inner_map_map,D.inner_projection]

end ChargeSpectrum

lemma Diagonal.projected {D : ChargeSpectrum Q κ} {T : Hs d →L[ℂ] Hs d}
    {F : ℝ × Ω → ℂ} (h : Diagonal D T F)
    (ha : ∀ v, v ∈ D.space → ContinuousLinearMap.adjoint T v ∈ D.space) (x : Hs d) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (T x) p = F p * D.coefficient x p := by
  have he : D.projection (T x) =
      ⟨T (D.projection x).val,h.stable _ (D.projection x).2⟩ := by
    refine ext_inner_right ℂ fun y => ?_
    rw [D.inner_projection]
    change ⟪T x,y.val⟫_ℂ = ⟪T (D.projection x).val,y.val⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right]
    exact (D.inner_projection x ⟨_,ha y.val y.2⟩).symm
  change ∀ᵐ p ∂brillouin ⊗ₘ κ,
    D.transform (D.projection (T x)) p = F p * D.transform (D.projection x) p
  rw [he]
  exact h.action _

namespace JointRows

variable (J : JointRows hS q Q κ)

theorem coefficient_charge :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (ev q) p = 1 := by
  rw [J.normalized,J.spectrum.coefficient_of_mem J.spectrum.charge]
  exact J.spectrum.normalized

theorem coefficient_row (i : RowIndex d) (u : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ,
      J.spectrum.coefficient (rectangularRows S hS i u (ev q)) p = J.F p i u := by
  filter_upwards [J.coefficient_charge,
    (J.diagonal i u).projected (J.reducing i u) (ev q)] with p hp he
  rw [he,hp,mul_one]

end JointRows
end Kpz.Profile.Cut
