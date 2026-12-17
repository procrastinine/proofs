import Kpz.YangianBoundary.UniformContinuity

/-!
# Compact families with a fixed interaction range

Compactness bounds the coefficients in one cell and bounds the
positive successor curvature away from zero. The conserved product
on a finite ring therefore yields a common linear floor in time.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] Flows)

variable (hv : V.act v ≠ 0) {S : Set (E × ℝ)} (hs : IsCompact S)
    (hw : ∀ z, width (F z) + 1 ≤ m)

include hv hs hw

theorem compact_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ S,
      Q.CellBounds (hw z.1) v z.2 K ∧ Q.susceptibility v (z.2 • F z.1) ≤ K := by
  let H := (Q.groupLinear m).comp F
  let W := (Q.groupLinear m).comp (shift.comp F)
  let Y := (spinTerm (V.act v) (V.act_herm v) m).bond
  let J := (Q.currentLinear v m).comp F
  let f (z : E × ℝ) := max |z.2| (max ‖H z.1‖ (max ‖W z.1‖
    (max ‖Y‖ (max ‖J z.1‖ (Q.susceptibility v (z.2 • F z.1))))))
  have hh : Continuous (fun z : E × ℝ => ‖H z.1‖) :=
    (H.continuous_of_finiteDimensional.comp continuous_fst).norm
  have hW : Continuous (fun z : E × ℝ => ‖W z.1‖) :=
    (W.continuous_of_finiteDimensional.comp continuous_fst).norm
  have hJ : Continuous (fun z : E × ℝ => ‖J z.1‖) :=
    (J.continuous_of_finiteDimensional.comp continuous_fst).norm
  have hf : Continuous f := continuous_snd.abs.max
    (hh.max (hW.max (continuous_const.max (hJ.max (Q.susceptibility_continuous v F hv)))))
  obtain ⟨K,hK⟩ := hs.bddAbove_image hf.continuousOn
  refine ⟨max 1 K,le_max_left ..,?_⟩
  intro z hz
  have hz' : f z ≤ max 1 K := (hK ⟨z,hz,rfl⟩).trans (le_max_right ..)
  simp only [f,max_le_iff] at hz'
  obtain ⟨hb,h₁,h₂,h₃,h₄,hχ⟩ := hz'
  exact ⟨⟨hb,by rw [Q.grouped_bond]; exact h₁,by rw [Q.grouped_bond]; exact h₂,h₃,h₄⟩,hχ⟩

variable (hne : ∀ z ∈ S, F z.1 ≠ 0)
include hne

omit hw [NeZero m] in
theorem curvature_minimum :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ S, a ≤
      hess (Q.moment v) (z.2 • F z.1) (shift (F z.1)) (shift (F z.1)) := by
  by_cases h : S.Nonempty
  · have R : Regular (Q.moment v) := Q.moment_regular v
    obtain ⟨z,hz,hz'⟩ := hs.exists_isMinOn h (R.hess_continuous F).continuousOn
    exact ⟨_,(Q.successor_response v hv (hne z hz) z.2).1,fun _ hu => hz' hu⟩
  exact ⟨1,one_pos,fun z hz => False.elim (h ⟨z,hz⟩)⟩

theorem compact_floor :
    ∃ k : ℝ, 0 < k ∧ ∃ T : ℝ, ∀ z ∈ S,
      k ≤ hess (Q.moment v) (z.2 • F z.1) (shift (F z.1)) (shift (F z.1)) ∧
      k * |z.2| ≤ |Q.drift v (shift (F z.1)) (z.2 • F z.1) / Q.susceptibility v (z.2 • F z.1)| ∧
      ∀ t : ℝ, T ≤ t → k*t ≤ (Q.physicalCharge (hw z.1) v z.2 hv).correlation.moment 2 t := by
  obtain ⟨K,hK,hb⟩ := Q.compact_bounds v F hv hs hw
  obtain ⟨a,ha,hu⟩ := Q.curvature_minimum v F hv hs hne
  have hC := G.Cadj_pos
  have hk := zero_lt_one.trans_le hK
  let b := G.Cadj/2 * a
  have h₀ : 0 < b := by unfold b; positivity
  have hl (z : S) : 2 * (b/2) ≤ G.Cadj/2 *
      hess (Q.moment v) (z.val.2 • F z.val.1) (shift (F z.val.1)) (shift (F z.val.1)) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (hu z.val z.property) (by positivity)
  obtain ⟨c,hc,he⟩ := Q.uniform_floor (f:=fun z : S => F z.val.1)
    (b:=fun z => z.val.2) v (fun z => hw z.val.1) hv hK
    (fun z => (hb z.val z.property).1) (fun z => (hb z.val z.property).2) (half_pos h₀) hl
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  refine ⟨min a (min (b/K) c),by positivity,max 0 T,?_⟩
  intro z hz
  refine ⟨(min_le_left ..).trans (hu z hz),?_,?_⟩
  · obtain ⟨hA,hB,_⟩ := Q.successor_response v hv (hne z hz) z.2
    have hp := Q.susceptibility_pos v hv (z.2 • F z.1)
    rw [hB,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (mul_pos (by positivity) hA),
      mul_comm |z.2|,mul_div_right_comm _ |z.2|]
    refine mul_le_mul_of_nonneg_right ((min_le_right a _).trans ((min_le_left (b/K) c).trans ?_))
      (abs_nonneg z.2)
    exact (div_le_div_of_nonneg_left h₀.le hp (hb z hz).2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu z hz) (by positivity)) hp.le)
  intro t ht
  have ht' := le_of_max_le_left ht
  have ht'' := le_of_max_le_right ht
  exact (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (min_le_right ..)) ht').trans
    (hT t ht'' ⟨z,hz⟩)

end Kpz.Yangian.RationalSquare
