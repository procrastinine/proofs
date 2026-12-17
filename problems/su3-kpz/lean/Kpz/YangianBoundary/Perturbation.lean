import Kpz.YangianBoundary.EnergyVariation
import Kpz.YangianBoundary.PressureError

/-!
# A bounded-support perturbation from one inserted line

A constant rotation reduces the new gate to the identity at zero
spectral parameter. It preserves the product field, and its effect
on the Hamiltonian is exactly supported near the probe.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {p i : Fin L} (h : p ≠ i)

def perturbation (l : Word p) (x : Flows) (u : ℝ) :=
  (turn Q h u)ᴴ * interaction Q (added h u::l) x * turn Q h u - interaction Q l x

lemma perturbation_star (l : Word p) (x : Flows) (u : ℝ) :
    (perturbation Q h l x u)ᴴ = perturbation Q h l x u := by
  rw [perturbation,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,interaction_star,interaction_star,mul_assoc]

omit [NeZero d] in
lemma normalized_energy (l : Word p) (u t : ℝ) :
    Complex.I • (deriv (normalized Q h l u) t * (normalized Q h l u t)ᴴ) =
      (turn Q h u)ᴴ * energy Q (added h u::l) t * turn Q h u := by
  have he : deriv (normalized Q h l u) t =
      (turn Q h u)ᴴ * deriv (row Q (added h u::l)) t :=
    ((smooth_diff (smooth_row Q (added h u::l)) t).const_mul _).deriv
  rw [he,normalized,conjTranspose_mul,conjTranspose_conjTranspose,energy,logarithm]
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc]

omit [NeZero d] in
lemma normalized_coeff (l : Word p) (x : Flows) (u : ℝ) :
    coefficients x (fun t => Complex.I •
      (deriv (normalized Q h l u) t * (normalized Q h l u t)ᴴ)) =
        (turn Q h u)ᴴ * interaction Q (added h u::l) x * turn Q h u := by
  let T := ((LinearMap.mul ℝ (ChainOp d L)).flip (turn Q h u)).comp
    (LinearMap.mul ℝ (ChainOp d L) (turn Q h u)ᴴ)
  simp_rw [normalized_energy]
  exact (coefficients_map x (energy_smooth Q _) T).trans (congrArg T (evaluate Q _ x))

theorem perturbation_limit (l : Word p) (x : Flows) :
    Tendsto (fun u : ℝ => u^2 • perturbation Q h l x u) atTop
      (𝓝 (endpoint Q l x (pair h (shiftedPair Q)))) := by
  have he := vary_coefficients (energy_variation Q h l) x
  unfold Expansion at he
  simp only [normalized_coeff,evaluate,response_coeff,smul_zero,sub_zero] at he
  exact he

theorem perturbation_local {l r : Word p} {x : Flows} (hd : (nodes (l++r)).Nodup)
    (hi : i ∉ nodes (l++r)) (hx : width x ≤ ordinary l) (u : ℝ) :
    perturbation Q h (l++r) x u = perturbation Q h l x u := by
  have h₀ := cut Q (k := [added h u]) (l := l) (r := r)
    (show (i::nodes (l++r)).Nodup from List.nodup_cons.mpr ⟨hi,hd⟩) hx
  let X := interaction Q (l++r) x - interaction Q l x
  have es : interaction Q (added h u::(l++r)) x = interaction Q (added h u::l) x + X :=
    eq_add_of_sub_eq' h₀
  have hi' : i ∉ nodes l := fun h' => hi (by rw [nodes_append]; exact List.mem_append.mpr (Or.inl h'))
  have hc : Commute X (turn Q h u) := commute_pair h (probe_free Q hd hx)
    (fun A => (outside Q h.symm hi x A).sub_left (outside Q h.symm hi' x A)) _
  have hu : (turn Q h u)ᴴ * turn Q h u = 1 := (gate_unitary Q (added h u) 0).1
  rw [perturbation,perturbation,es,mul_add,add_mul,mul_assoc _ X,hc.eq,
    ← mul_assoc _ (turn Q h u),hu,one_mul]
  unfold X
  abel

theorem endpoint_local {l r : Word p} {x : Flows} (hd : (nodes (l++r)).Nodup)
    (hx : width x ≤ ordinary l) (A : One d) :
    endpoint Q (l++r) x (loc p A) = endpoint Q l x (loc p A) := by
  have he := ad_eq_zero (probe_free Q hd ((width_lower x).trans hx) A).symm.eq
  rw [map_sub] at he
  rw [endpoint,endpoint,sub_eq_zero.mp he]

variable (v : Fin N → ℝ) (μ : ℝ)

lemma inserted_partition (l : Word p) (x : Flows) (u : ℝ) :
    partition (field v μ V L + interaction Q (added h u::l) x) 1 =
      partition (field v μ V L + interaction Q l x + perturbation Q h l x u) 1 := by
  have hu := gate_unitary Q (added h u) 0
  have hc : Commute (turn Q h u) (field v μ V L) :=
    (gate_spin Q (added h u) 0 v).smul_right _
  refine slide_partition hu.1 hu.2 ?_ |>.symm
  show turn Q h u * _ = _ * turn Q h u
  rw [perturbation,add_assoc,add_sub_cancel,mul_add,add_mul,hc.eq,← mul_assoc,← mul_assoc]
  rw [show turn Q h u * (turn Q h u)ᴴ = 1 from hu.2, one_mul]

end Kpz.Yangian.BoundaryRow
