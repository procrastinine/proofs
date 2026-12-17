import Kpz.ThermalVertex.LinearCost
import Kpz.ThermalVertex.Trace

/-!
# Large-rapidity sweep estimates for an arbitrary Yangian gate

A uniform estimate of the traced remainder follows by applying the
trace gain at the earliest occupied site, with the later conjugations
kept unitary. Only the norms of the auxiliary generators enter.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {u t D : ℝ} {R : Gate α d}
    [NeZero d] [Nonempty α]

theorem charge_bound (hR : GateAt A V u R.R) (hu : u ≠ 0) (ht : 0 ≤ t)
    (hA : ∀ a, ‖A.T a‖ ≤ t) (hD : 1 ≤ D) (v : Fin N → ℝ) (i : Fin n) :
    ‖vertexDelta R i (auxHom α _ (A.act v))‖ ≤ 2 * (D*t/|u|) * direction V v ∧
    ‖linear A V u v i‖ ≤ 2 * (D*t/|u|) * direction V v := by
  have h₁ : t ≤ D*t := le_mul_of_one_le_left ht hD
  have h₂ : t/|u| ≤ 2*(D*t/|u|) :=
    (div_le_div_of_nonneg_right h₁ (abs_nonneg _)).trans
      (le_mul_of_one_le_left (div_nonneg (ht.trans h₁) (abs_nonneg _)) (by norm_num))
  have h₃ := (linear_norm V u v ht hA i).trans
    (mul_le_mul_of_nonneg_right h₂ (direction_nonneg _ _))
  exact ⟨(delta_spin hR hu v i).trans h₃,h₃⟩

theorem linear_bound (V : Rep G (Fin d)) (v : Fin N → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u : ℝ),
      0 ≤ t → (∀ a, ‖A.T a‖ ≤ t) → u ≠ 0 → GateAt A V u R.R →
      ∀ {n : ℕ} (S : Finset (Fin n)),
      ‖OrderedSweep.linearError R (auxHom α _ (A.act v)) (linear A V u v) S‖ ≤
        (S.card:ℝ)^2 * C * t^2 / u^2 := by
  obtain ⟨D,hD,h⟩ := expansion V
  let C := (2*D)^2 * direction V v
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro α _ _ _ A R t u ht hA hu hR n S
  have hd := (h α A R t u ht hA hu hR).2.2.1
  have hδ : 0 ≤ 2 * (D*t/|u|) := by have := zero_le_one.trans hD; positivity
  have hc := charge_bound hR hu ht hA hD v (n := n)
  have he := OrderedSweep.linear_bound hδ (direction_nonneg V v) (fun i => (hc i).1)
    (delta_bound hd) (fun i => delta_error hR hu v i hδ (delta_bound hd i) (hc i).2) S
  refine he.trans ?_
  calc
    _ = (S.card:ℝ)^2 * C * t^2 / u^2 := by
      rw [mul_pow,div_pow,sq_abs]
      unfold C
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem traced_bound (V : Rep G (Fin d)) (v : Fin N → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u : ℝ),
      0 ≤ t → (∀ a, ‖A.T a‖ ≤ t) → u ≠ 0 → GateAt A V u R.R → C*t ≤ |u| →
      ∀ {n : ℕ} (S : Finset (Fin n)),
      ‖ptrA (OrderedSweep.mixedError R (auxHom α _ (A.act v)) (linear A V u v) S)‖ ≤
        (S.card:ℝ)^3 * C * t^3 / u^4 := by
  obtain ⟨D,hD,h⟩ := expansion V
  obtain ⟨E,hE,h'⟩ := traced V
  let C := E * (2*D)^2 * direction V v
  refine ⟨max E C,hE.trans (le_max_left _ _),?_⟩
  intro α _ _ _ A R t u ht hA hu hR hs n S
  have hd := (h α A R t u ht hA hu hR).2.2.1
  have hδ : 0 ≤ 2 * (D*t/|u|) := by have := zero_le_one.trans hD; positivity
  have hc := charge_bound hR hu ht hA hD v (n := n)
  have htrace := h' α A R t u ht hA hu hR
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht).trans hs) (n:=n)
  have hε : 0 ≤ E*t/u^2 := by have := zero_le_one.trans hE; positivity
  have he := OrderedSweep.traced_bound hδ (direction_nonneg V v) (fun i => (hc i).1)
    (delta_bound hd) (fun i => delta_error hR hu v i hδ (delta_bound hd i) (hc i).2)
    hε (fun i => VertexOff.aux V i _) (fun _ _ => linear_off A V u v) htrace S
  refine he.trans ?_
  calc
    _ = (S.card:ℝ)^3 * C * t^3 / u^4 := by
      rw [mul_pow,div_pow,sq_abs]
      unfold C
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Kpz.ThermalVertex
