import Kpz.ThermalCurrent.VertexDerivative

/-!
# A variation bound after projection

The observable seen by a contractive linear map changes only by
the projected commutator and the cost of commuting gates.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

variable [Nonempty τ] {n : ℕ} {Z : Fin n → Matrix τ τ ℂ} {ε K : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem variation (hz : ∀ i, Valid (Z i)) (hε : 0 ≤ ε)
    (hc : ∀ i j, i ≠ j → ‖adM (Z j) (Z i)‖ ≤ ε)
    (L : Matrix τ τ ℂ →ₗ[ℝ] E) (hl : ∀ X, ‖L X‖ ≤ ‖X‖)
    (h : ∀ u, ‖L (adM (path Z univ u X) (∑ i, Z i))‖ ≤ K) :
    ‖L (path Z univ (Real.pi/2) X) - L X‖ ≤ ((n:ℝ)^2 * ‖X‖ * ε + K) * (Real.pi/2) := by
  let f : ℝ → E := fun u => L (path Z univ u X)
  let L' := L.mkContinuous 1 (fun D => by simpa using hl D)
  have hd : ∀ u, ∃ G, HasDerivAt f G u ∧ ‖G‖ ≤ (n:ℝ)^2 * ‖X‖ * ε + K := by
    intro u
    obtain ⟨F,hF,hb⟩ := path_derivative u hz hε hc univ X
    simp only [card_univ, Fintype.card_fin] at hb
    refine ⟨L F, L'.hasFDerivAt.comp_hasDerivAt u hF,?_⟩
    have he := (hl _).trans hb
    rw [map_sub] at he
    exact (norm_le_norm_sub_add _ _).trans (add_le_add he (h u))
  choose G hG hb using hd
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (s := Set.univ) (fun u _ => (hG u).hasDerivWithinAt) (fun u _ => hb u)
    convex_univ (Set.mem_univ 0) (Set.mem_univ (Real.pi/2))
  simpa only [f,path_zero,sub_zero,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < Real.pi/2)]
    using hmvt

end Kpz.ThermalCurrent.Turn
