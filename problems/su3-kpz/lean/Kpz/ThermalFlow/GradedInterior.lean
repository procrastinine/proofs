import Kpz.ThermalRegister.CellInside
import Kpz.ThermalCurrent.GradedEstimates
import Kpz.ThermalCurrent.VertexGradeWindows

/-!
# Repeated sweeps of a finite-range current

The microscopic support of a cell current can be larger than two sites.
It is enough to increase the number of sites in the spin gap test by
the support length. At fixed range this changes two constants.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {N d m : ℕ} [NeZero d] [NeZero m] {S : Kpz.LaxFamily.Setting N d}
    {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)}
    {c : Flows} {β : ℝ} {v : Fin N → ℝ}

open Sparse Turn Kpz.ThermalTransport.Difference

variable {ξ : Bond (d^m)}

private lemma support_scale {N d : ℕ} {G : LieAlg N} (V : Rep G (Fin d))
    {B C σ : ℝ} {s : ℕ} (hB : 0 ≤ B) (hC : 0 ≤ C) (L b J : ℕ)
    (hs : 1 ≤ s) (hσ : 0 < σ) (hr : (s:ℝ) ≤ C * σ) :
    polyCost V B L / σ * ((↑(J+(b+1):ℕ):ℝ)*(4*deg V)) ≤
      ((b:ℝ)+1) * polynomialConstant V B C L * (1+(J:ℝ)) / s := by
  have hp := polyCost_nonneg V hB L
  have hd := deg_nonneg V
  have h := mul_le_mul_of_nonneg_left (polynomial_scale V hB hC L J hs hσ hr)
    (show 0 ≤ (b:ℝ)+1 by positivity)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_left_comm ((b:ℝ)+1),← mul_assoc ((b:ℝ)+1)]
  have he : (↑(J+(b+1):ℕ):ℝ) ≤ ((b:ℝ)+1) * (↑(J+3:ℕ):ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) J]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by positivity))
    (by positivity)

private lemma gap_scale {K : ℝ} {b J s : ℕ} (hK : 0 ≤ K)
    (hh : K * ((b:ℝ)+2)^2 * ((1+J:ℕ):ℝ)^2 ≤ s) :
    K * ((1+(J+(b+1)):ℕ):ℝ)^2 ≤ s := by
  rw [mul_assoc,← mul_pow] at hh
  refine le_trans ?_ hh
  gcongr
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) b]

theorem cell_inside (h : GradedHyp X) (hV : SingleSpin S.V)
    (hc : ∀ i, ξ.Conserves (cellSpin (S.V.T i) m)) (v : Fin N → ℝ) (β : ℝ) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ s in atTop, ∀ hs,
      InsideBound ξ β (cellSpin (S.V.act v) m) (cellGate ((X s hs).gate 0) m) s C θ 4 := by
  obtain ⟨K,θ,hK,hθ,hθ',hgap⟩ := h.gap hV
  obtain ⟨δ,B,L,hδ,hB,hg⟩ := h.clusters
  have hmax := hB.trans (le_max_left B (gradeCost B L))
  have hC := (inv_pos.mpr hδ).le
  have ht := polynomialConstant_nonneg S.V hmax hC L
  obtain ⟨D,ρ,hD,hρ,hρ',hI⟩ := cell_inside_of_control hc v
    (show 0 ≤ K * ((↑(m*2:ℕ):ℝ)+2)^2 by positivity)
    (mul_nonneg (show 0 ≤ (↑(m*2:ℕ):ℝ)+1 by positivity) ht) hθ hθ'
  refine ⟨D,ρ,hD.le,hρ,hρ',?_⟩
  filter_upwards [grade_scale hδ B,hg,hgap] with s hσ hg' hp hs
  obtain ⟨g,hq,_⟩ := hg' hs
  obtain ⟨a,ha,he⟩ := hq.poly hB hσ.1 hσ.2.1
  have H := polynomial_rules hq.rotates hq.valid hσ.1
    ((hq.bound_pair hB).trans (le_max_left B (gradeCost B L))) (L:=L)
    ⟨a,fun j hj => (ha j hj).trans (le_max_right ..),he⟩
  refine hI _ _ s hs ?_ β
  intro r x hx J hsize
  exact H.localRules.control_le ⟨(A s).T,(A s).herm,hq.rotates⟩
    (cellCurrent_adjoint hc hx) (fun _ => cellCurrent_support hx _)
    (sites_size _ _ _) (support_scale S.V hmax hC L _ J hs hσ.1 hσ.2.2)
    hθ (hp hs _ (gap_scale hK hsize))

end Kpz.ThermalFlow
