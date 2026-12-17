import Kpz.ThermalCurrent.SparseRotation
import Kpz.ThermalCurrent.SparseFrame

/-!
# Comparing a sparse sweep with a one-site rotation

The estimate is uniform in all gaps between the selected sites.
Its assumptions concern a single gate and the commutators of its
register matrices. No representation of the register is needed.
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


variable [NeZero d] [Nonempty α]

def rotated (R : Gate α d) (Y : One d) (t : ℝ) :=
  (Turn.gate R.R t)ᴴ * siteHom α _ Y * Turn.gate R.R t

omit [NeZero d] [Nonempty α] in
theorem rotated_derivative (hr : Turn.Valid R.R) (Y : One d) (t : ℝ) :
    HasDerivAt (rotated R Y) (adM (rotated R Y t) R.R) t := by
  unfold rotated
  exact (hr.conjugate_derivative (hasDerivAt_const t (siteHom α _ Y))).congr_deriv (by simp)

theorem LocalForm.rotated_comm (h : LocalForm V H c R.R) (hr : Turn.Valid R.R)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε) (Y : One d) (t : ℝ) (a : Fin N) :
    ‖adM (rotated R Y t) (auxHom α _ (H a))‖ ≤ 2 * ‖Y‖ * (ε * Turn.cost V) := by
  have e := path_comm (Z := fun _ : Fin 1 => R.R) t (fun _ => hr)
    (fun _ => h.register_comm hc a) (show Commute (siteHom α _ Y) (auxHom α _ (H a)) from
      (aux_site_comm _ _).symm) ({0} : Finset (Fin 1))
  simp only [path,product,sort_singleton,List.reverse_singleton,List.map_singleton,
    List.prod_singleton,card_singleton,Nat.cast_one,one_mul] at e
  rw [ad_skew,norm_neg]
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_siteHom _ _) (by norm_num))
    (mul_nonneg hε (Turn.cost_nonneg _)))

def comparisonCost (V : Rep G (Fin d)) :=
  Real.pi * liftCost V * Turn.cost V ^ 3

omit [Nonempty α] [NeZero d] in
theorem comparisonCost_nonneg (V : Rep G (Fin d)) : 0 ≤ comparisonCost V :=
  mul_nonneg (mul_nonneg Real.pi_pos.le (liftCost_nonneg _)) (pow_nonneg (Turn.cost_nonneg _) _)

theorem LocalForm.compare (h : LocalForm V H c R.R) (hr : Turn.Valid R.R)
    (hz : ∀ i : Fin n, Turn.Valid (R.Rg i)) (hv : 0 < V.cT)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) :
    ‖path (R.Rg (r:=n)) E (Real.pi/2) (siteHom α _ (X b)) -
      amplify V X (R.Rᴴ * siteHom α _ (V.T b) * R.R)‖ ≤
      comparisonCost V * (1 + (E.card:ℝ))^2 * ε * M := by
  let Y := rotated R (V.T b)
  let L := amplify (α:=α) V X
  let K := 2 * Turn.cost V * (ε * Turn.cost V)
  have hp := Turn.cost_nonneg V
  have hl := liftCost_nonneg V
  have hk : 0 ≤ K := by unfold K; positivity
  have hb : ‖V.T b‖ ≤ Turn.cost V :=
    single_le_sum (f := fun j => ‖V.T j‖) (fun _ _ => norm_nonneg _) (mem_univ b)
  have hm' (t : ℝ) : ‖L (Y t)‖ ≤ liftCost V * M * Turn.cost V :=
    (amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left
      ((sandwich_norm (hr.unitary t) _).trans ((norm_siteHom _ _).trans hb)) (by positivity))
  have h₀ : L (Y 0) = siteHom α _ (X b) := by
    simp only [Y,L,rotated,at_zero,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
    exact amplify_site hv X b
  have hπ : L (Y (Real.pi/2)) = amplify V X (R.Rᴴ * siteHom α _ (V.T b) * R.R) := by
    simp only [Y,L,rotated,at_half]
  rw [← h₀,← hπ]
  refine (frame_bound (X := fun t => L (Y t))
    (K := (liftCost V * M * K * (1 + (E.card:ℝ))) * Turn.cost V) hz
    (show 0 ≤ ε * Turn.cost V * Turn.cost V by positivity) ((h.linear n).gate_bound hc) E hm'
    (fun t => ⟨L (adM (Y t) R.R),?_,?_⟩)).trans ?_
  · have h' := (L.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (rotated_derivative hr (V.T b) t)
    exact h'
  · apply h.error_bound ha he hm hx hk
    intro a
    exact (h.rotated_comm hr hc hε (V.T b) t a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num)) (mul_nonneg hε hp))
  · unfold K comparisonCost
    have hcard := Nat.cast_nonneg (α:=ℝ) E.card
    apply sub_nonneg.mp
    convert (show 0 ≤ Real.pi / 2 * liftCost V * M * ε * Turn.cost V ^ 3 *
      ((E.card:ℝ)^2 + 2 * E.card) by positivity) using 1
    ring

theorem LocalForm.sweep_mode (h : LocalForm V H c R.R) (hr : Turn.Valid R.R)
    (hz : ∀ i : Fin n, Turn.Valid (R.Rg i)) (hv : 0 < V.cT)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (hε : 0 ≤ ε)
    (ha : Adjoint V X) (he : ∀ a, OnSites E (X a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖X a‖ ≤ M) (b : Fin N) {z : ℂ}
    (hz' : ptrA (R.Rᴴ * siteHom α _ (V.T b) * R.R) = z • V.T b) :
    ‖sweep R E (X b) - z • X b‖ ≤ comparisonCost V * (1 + (E.card:ℝ))^2 * ε * M := by
  have hb := h.compare hr hz hv hc hε ha he hm hx b
  rw [sweep_apply,← amplify_mode hv X b hz',← ptrA_sub']
  exact (norm_ptrA _).trans hb

end Sparse
end Kpz.ThermalCurrent
