module

public import Quench.Three.Fusion.Frame

/-!
# Integration by parts for the transfer contour

Subtracting the endpoint products removes the derivatives of b and c.
This matters at large height, where either logarithm may grow as its
argument tends to zero.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

def skew (u b : ℂ → ℂ) (z : ℂ) := b z * deriv u (z+1/2) - deriv u z * b (z+1/2)

def flux (z : ℂ) := skew D.u D.b z + skew D.a D.c z

def boundary (z : ℂ) := D.u z * D.b (z+1/2) + D.a z * D.c (z+1/2)

def alongAction (H : (L.recurrence β).Chart) (z : ℂ) :=
  H.action z (D.atPoint z) (D.shifted z) - res (D.boundary z)

variable {D}

theorem Reads.flux_diff (h : D.Reads L β z) (h' : D.Reads L β (z+1/2)) :
    DifferentiableAt ℂ D.flux z := by
  have he : DifferentiableAt ℂ (fun w => w+1/2) z := by fun_prop
  have ha := h.Z.analytic.deriv.differentiableAt
  have hb := h'.Z.analytic.deriv.differentiableAt.comp z he
  have hu := h.drive.analytic.deriv.differentiableAt
  have hv := h'.drive.analytic.deriv.differentiableAt.comp z he
  exact (((h.B.branch.diff.mul hv).sub
    (hu.mul (h'.B.translate.branch.diff)))).add
    ((h.W.branch.diff.mul hb).sub (ha.mul h'.W.translate.branch.diff))

theorem Reads.boundary_deriv (h : D.Reads L β z) (h' : D.Reads L β (z+1/2)) :
    HasDerivAt D.boundary
      (deriv D.u z * D.b (z+1/2) + D.u z * deriv D.b (z+1/2) +
      (deriv D.a z * D.c (z+1/2) + D.a z * deriv D.c (z+1/2))) z := by
  have hb := h'.B.translate.branch.diff.hasDerivAt
  have hc := h'.W.translate.branch.diff.hasDerivAt
  rw [deriv_comp_add_const] at hb hc
  exact (h.drive.branch.diff.hasDerivAt.mul hb).add (h.Z.branch.diff.hasDerivAt.mul hc)

theorem Reads.alongAction_deriv (H : (L.recurrence β).Chart) (hz : z ∈ H.U)
    (h : D.Reads L β z) (h' : D.Reads L β (z+1/2))
    (hc : ∀ i, LogAt (L.field β i) (D.coord i) z)
    (hc' : ∀ i, LogAt (L.field β i) (D.coord i) (z+1/2)) :
    HasLocalDeriv (D.alongAction H) (D.flux z) z := by
  have he := H.action_deriv hz (A := D.coord) (B := fun i w => D.coord i (w+1/2))
    (fun i => (hc i).branch) (fun i => (hc' i).translate.branch)
  have hd := he.sub (HasLocalDeriv.of_deriv (h.boundary_deriv h'))
  have h₁ : deriv (D.coord 3) (z+1/2) =
      deriv D.c (z+1/2) - deriv D.b (z+1/2) :=
    (h'.W.branch.diff.hasDerivAt.sub h'.B.branch.diff.hasDerivAt).deriv
  have hg : (L.recurrence β).graph = chain := rfl
  simp_rw [hg,deriv_comp_add_const,chain_dot,h₁] at hd
  convert hd using 1
  · rfl
  change _ = D.u z * deriv D.b (z+1/2) + D.b z * deriv D.u (z+1/2) +
    D.a z * (deriv D.b (z+1/2)+(deriv D.c (z+1/2) - deriv D.b (z+1/2))) +
    (D.b z + (D.c z-D.b z)) * deriv D.a (z+1/2) - _
  unfold flux skew
  ring

theorem Along.integral (h : D.Along L β t) (ht : t.re = 0)
    (H : (L.recurrence β).Chart) (hs : halfSegment t ⊆ H.U) :
    D.alongAction H t - D.alongAction H (t-1/2) = res (across t D.flux) := by
  refine integrate ht ?_
  intro z hz
  have h₁ := half_sub t hz
  have h₂ := half_shift hz
  have he : ContinuousAt (fun w => w+(1:ℂ)/2) z := by fun_prop
  filter_upwards [H.rect.opens.mem_nhds (hs hz),
    (h.reads _ h₁).nearby,he.eventually (h.reads _ h₂).nearby,
    eventually_all.mpr fun i => (h.coords h₁ i).nearby,
    he.eventually (eventually_all.mpr fun i => (h.coords h₂ i).nearby)]
    with w hw hu hv hu' hv'
  exact ⟨hu.alongAction_deriv H hw hv hu' hv',hu.flux_diff hv⟩

end Frame

end Quench.Potts.Three.Spectral
end
