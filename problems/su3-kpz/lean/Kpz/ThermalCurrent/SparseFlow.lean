import Kpz.ThermalCurrent.SparseComparison
import Kpz.ThermalCurrent.VertexFlowLift
import Kpz.ThermalCurrent.VertexFlowVariation

/-!
# Lifting a rotation by a linear spin generator

A unitary close to the exponential of a linear spin coupling
acts on any adjoint multiplet almost as it does on a spin at one
site. The error depends on the number of sites where that multiplet
is supported and is uniform in the size of the register.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalTransport Kpz.Rows.Finite
namespace Sparse

open Turn
open scoped MatrixOrder ComplexOrder

variable {X : Fin N → Obs d n} {E : Finset (Fin n)} {M ε : ℝ}
  {H : Fin N → Matrix α α ℂ} {c : ℂ} {R : Gate α d}


section
variable {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
  {Z : Matrix τ τ ℂ}

set_option maxHeartbeats 450000 in
theorem flow_frame (hz : Zᴴ = -Z) {K : ℝ} {Y : ℝ → Matrix τ τ ℂ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ D, HasDerivAt Y D t ∧ ‖D - adM (Y t) Z‖ ≤ K) :
    ‖(flow Z 1)ᴴ * Y 0 * flow Z 1 - Y 1‖ ≤ K := by
  let F := fun t => flow Z t * Y t * (flow Z t)ᴴ
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ D, HasDerivAt F D t ∧ ‖D‖ ≤ K := by
    obtain ⟨D,hD,hd⟩ := h t ht
    refine ⟨flow Z t * (D - adM (Y t) Z) * (flow Z t)ᴴ, ?_, ?_⟩
    · refine (((flow_derivative Z t).mul hD).mul (flow_derivative_star hz t)).congr_deriv ?_
      simp only [ad_apply,Pi.mul_apply,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_neg,Matrix.add_mul,
        Matrix.sub_mul]
      abel
    · simpa only [conjTranspose_conjTranspose] using
        (sandwich_norm (U := (flow Z t)ᴴ) (by rw [conjTranspose_conjTranspose,flow_unitary' hz])
          (D - adM (Y t) Z)).trans hd
  choose! D hD hd' using hd
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (s := Set.Icc (0:ℝ) 1)
    (fun t ht => (hD t ht).hasDerivWithinAt) hd' (convex_Icc _ _)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,norm_one,mul_one,norm_sub_rev] at hm
  have he := (sandwich_norm (flow_unitary hz 1) _).trans hm
  have hx := undo (U:=(flow Z 1)ᴴ) (by rw [conjTranspose_conjTranspose,flow_unitary' hz]) (Y 1)
  rw [conjTranspose_conjTranspose] at hx
  rw [Matrix.mul_sub,Matrix.sub_mul,show F 0 = Y 0 by simp [F,flow_zero],
    show (flow Z 1)ᴴ * F 1 * flow Z 1 = Y 1 from hx] at he
  exact he

end

variable [NeZero d] [Nonempty α]
  {Z : Local α d} {z : ℂ} {δ : ℝ}

theorem LocalForm.flow_lift (h : LocalForm V H c Z) (hz : Zᴴ = -Z)
    (hv : 0 < V.cT) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) :
    ‖(flow (∑ i ∈ E, thA i Z) 1)ᴴ * siteHom α _ (X b) * flow (∑ i ∈ E, thA i Z) 1 -
      amplify V X ((flow Z 1)ᴴ * siteHom α _ (V.T b) * flow Z 1)‖ ≤
      liftCost V * M * (2 * Turn.cost V * (ε * Turn.cost V)) * (1 + (E.card:ℝ)) * Turn.cost V := by
  let Y := fun t => (flow Z t)ᴴ * siteHom α _ (V.T b) * flow Z t
  let L := amplify (α:=α) V X
  have hb : ‖V.T b‖ ≤ Turn.cost V :=
    single_le_sum (f := fun j => ‖V.T j‖) (fun _ _ => norm_nonneg _) (mem_univ b)
  have h₀ : L (Y 0) = siteHom α _ (X b) := by
    simp only [Y,L,flow_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact amplify_site hv X b
  rw [← h₀]
  apply flow_frame (Y := fun t => L (Y t)) (skew_sum (skew_vertex hz) E)
  intro t ht
  have h' := (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (flow_frame_derivative hz (siteHom α _ (V.T b)) t)
  refine ⟨L (adM (Y t) Z),h',?_⟩
  have hv' := Turn.cost_nonneg V
  apply h.error_bound ha he hm hx (by positivity)
  intro a
  rw [ad_skew,norm_neg]
  have h₀ : Commute (siteHom α _ (V.T b)) (auxHom α _ (H a)) :=
    (aux_site_comm _ _).symm
  exact (flow_acted_comm hz h₀ ht).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_siteHom _ _).trans hb) (by norm_num)) (h.register_comm hc a)
      (norm_nonneg _) (by positivity))

def flowCost (V : Rep G (Fin d)) :=
  2 + 2 * Turn.cost V ^ 2 + 2 * liftCost V * Turn.cost V ^ 3 + 2 * liftCost V * Turn.cost V

omit [Nonempty α] [NeZero d] in
theorem flowCost_nonneg (V : Rep G (Fin d)) : 0 ≤ flowCost V := by
  have := Turn.cost_nonneg V
  have := liftCost_nonneg V
  unfold flowCost
  positivity

private theorem cost_compare {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    2 * M * (m * δ + m^2 * (ε * a * a)) +
      (b * M * (2 * a * (ε * a)) * (1 + m) * a + b * M * (2 * a * δ)) ≤
     (2 + 2 * a ^ 2 + 2 * b * a ^ 3 + 2 * b * a) * (1 + m)^2 * (δ + ε) * M := by
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem LocalForm.compare_flow (h : LocalForm V H c Z) (hr : Turn.Valid R.R)
    (hz : Zᴴ = -Z) (hu : ‖z‖ = 1) (hp : ‖R.R - z • flow Z 1‖ ≤ δ) (hv : 0 < V.cT)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) :
    ‖path (R.Rg (r:=n)) E (Real.pi/2) (siteHom α _ (X b)) -
      amplify V X (R.Rᴴ * siteHom α _ (V.T b) * R.R)‖ ≤
      flowCost V * (1 + (E.card:ℝ))^2 * (δ + ε) * M := by
  have hδ := (norm_nonneg _).trans hp
  have hs := Turn.cost_nonneg V
  have hl := liftCost_nonneg V
  have hb : ‖V.T b‖ ≤ Turn.cost V :=
    single_le_sum (f := fun j => ‖V.T j‖) (fun _ _ => norm_nonneg _) (mem_univ b)
  have h₁ := path_flow (valid_vertex hr) (skew_vertex hz) hu (embed_flow hp)
    (show 0 ≤ ε * Turn.cost V * Turn.cost V by positivity) ((h.linear n).gate_bound hc)
    E (siteHom α _ (X b))
  have h₂ := h.flow_lift hz hv hc hε ha he hm hx b
  have h₃ := unit_conj_diff (unit_phase_flow hu hz) (norm_unitary hr.2)
    (siteHom α _ (V.T b))
  rw [phase_conj hu,norm_sub_rev (z • _)] at h₃
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans (hx b)) (by norm_num)) (by positivity)))
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ ?_))).trans
        (cost_compare hs hl (Nat.cast_nonneg E.card) hm hδ hε))
  rw [← map_sub]
  exact (amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left (h₃.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans hb)
      (by norm_num)) hp (norm_nonneg _) (by positivity))) (by positivity))

end Sparse
end Kpz.ThermalCurrent
