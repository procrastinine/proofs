import Kpz.WeakField.Continuity
import Kpz.YangianBoundary.UniformCompact

/-!
# A uniform positive minimum of the zero-field curvature

The slope converges uniformly for bounded interactions and spin
directions. Its finite-volume continuity therefore gives joint
continuity of the limiting curvature, including its dependence
on direction.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] {K a : ℝ} {b : ι → ℝ} {f : ι → Flows}
    (hw : ∀ i, width (f i) + 1 ≤ m) (p : ι → Fin N → ℝ)

open Kpz.ThermalTransport Kpz.Singlet

theorem curvature (hp : ∀ i, V.act (p i) ≠ 0)
    (hf : ∀ i, f i ≠ 0) (hK : 1 ≤ K)
    (hb : ∀ i, Q.CellBounds (hw i) (p i) (b i) K)
    (h : Family (fun i => experiment Q (hw i) (p i) (b i))) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, 3*a ≤ G.Cadj/2 * hess (Q.moment (p i))
      (b i • f i) (shift (f i)) (shift (f i)) := by
  let κ (i : ι) := G.Cadj/2 * hess (Q.moment (p i)) (b i • f i) (shift (f i)) (shift (f i))
  have hc : Continuous κ := by
    refine (tendstoUniformlyOn_univ.mp (Q.slope_uniform_family hw p hp hK hb)).continuous ?_
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    let _ : NeZero n := ⟨by omega⟩
    refine (h.continuous hn m).congr fun i => ?_
    rw [slope_exchange Q (hw i) (p i) (b i) hn]
  have hk (i) : 0 < κ i := mul_pos (half_pos G.Cadj_pos)
    (Q.successor_response (p i) (hp i) (hf i) (b i)).1
  by_cases hi : Nonempty ι
  · obtain ⟨i,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    exact ⟨κ i / 3,div_pos (hk i) (by norm_num),fun j => by
      rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
      exact hm (Set.mem_univ j)⟩
  exact ⟨1,one_pos,fun i => False.elim (hi ⟨i⟩)⟩

theorem compact (hp : ∀ i, V.act (p i) ≠ 0) (hf : ∀ i, f i ≠ 0)
    (h : Family (fun i => experiment Q (hw i) (p i) (b i))) :
    ∃ δ k T : ℝ, 0 < δ ∧ 0 < k ∧ 0 < T ∧
      ∀ i, ∀ μ : ℝ, |μ| ≤ δ →
        let A := physical Q (hw i) (p i) (b i) μ (hp i)
        k*μ^2 ≤ (A.spectrum.symm.I 0).real {0} ∧
        ∀ t : ℝ, T ≤ t → k*(t+μ^2*t^2) ≤ A.correlation.moment 2 t := by
  obtain ⟨K,hK,hR⟩ := h.bounds
  have hb (i) : Q.CellBounds (hw i) (p i) (b i) K :=
    ⟨(hR i).temp,(hR i).energy,(hR i).test,(hR i).spin,(hR i).flux⟩
  obtain ⟨a,ha,ha'⟩ := curvature Q hw p hp hf hK hb h
  obtain ⟨δ,k,hδ,hk,ht⟩ := joint_lower Q hw p hp hK hb ha ha'
  obtain ⟨T,hT⟩ := eventually_atTop.mp ht
  refine ⟨δ,k,max 1 T,hδ,hk,lt_max_of_lt_left one_pos,?_⟩
  intro i μ hμ A
  exact ⟨atom A hk.le (ht.mono fun _ h' => h' i μ hμ),
    fun t ht' => hT t ((le_max_right ..).trans ht') i μ hμ⟩


end Kpz.WeakField
