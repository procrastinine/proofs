import Kpz.ThermalCurrent.VertexGradeBuffer
import Kpz.ThermalCurrent.VertexGradeLoss
import Kpz.ThermalCurrent.VertexGradeExchange
import Kpz.ThermalCurrent.VertexGradeBounds

/-!
# Thermal upper estimates from the graded auxiliary family

The small blocks are controlled by the sparse spin gap, and the
current that has left such a block is controlled by the approximate
rotation at zero rapidity. The two estimates apply at each real
inverse temperature, with the same constants.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Sparse Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {τ β : ℝ} {y v : Fin N → ℝ}

variable [NeZero d] {η : Bond d}

theorem graded_windows (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s))
    (he : η.h = toCfg S.h) (hy : y ≠ 0) (ht : Test S.V S.h τ (S.V.act y))
    (hv : S.V.act v ≠ 0) (hV : SingleSpin S.V) (hf : GradedHyp X)
    (hgap : ∃ K θ : ℝ, 0 ≤ K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, ∀ hs m, K * ((1+m:ℕ):ℝ)^2 ≤ s →
        Sparse.Gap ((X s hs).gate 0) S.V m θ) :
    AveragingGates η β S.V v A₀ (fun s hs => (X s hs).gate 0) := by
  obtain ⟨lo,hi,hlo,hA⟩ := hf.growth
  obtain ⟨δ,B,L,hδ,hB,hg⟩ := hf.clusters
  have hC := (inv_pos.mpr hδ).le
  refine ⟨fun _ hs => (X _ hs).rotates 0,hf.slide he hy ht (fun _ => 0),
    fun s t hs ht => hf.commutes s t hs ht (fun _ => 0),hf.buffer he β,
    graded_loss X he hv hV hlo hA,?_,?_⟩
  · obtain ⟨K,θ,hK,hθ,hθ',hp⟩ := hgap
    obtain ⟨D,ρ,hD,hρ,hρ',hd⟩ := graded_inside he v hB hC hK hθ hθ' L
    refine ⟨D,ρ,4,hD.le,hρ,hρ',?_⟩
    filter_upwards [grade_scale hδ B,hg,hp] with s hσ hg' h' hs
    obtain ⟨g,hc,_⟩ := hg' hs
    exact hd hs hσ.1 hσ.2.1 hσ.2.2 hc (h' hs) β
  obtain ⟨D,hD,hd⟩ := graded_outside he v hB hC L
  refine ⟨D,6,hD.le,?_⟩
  filter_upwards [grade_scale hδ B,hg,hA,hf.reality] with s hσ hg' h' hr hs
  obtain ⟨g,hc,_⟩ := hg' hs
  obtain ⟨w,W,U,hw,hW,hU,hh,hq,hX⟩ := hr
  have ha : 0 < (A₀ s).cT := lt_of_lt_of_le (by positivity) h'.1
  have hh' : twist (tp U) η.h = η.h := by
    rw [he,twist_apply,tp_two,cj_toCfg,toCfg_conjTranspose,← toCfg_mul,← toCfg_mul,
      ← twist_apply,hh]
  exact hd hs hσ.1 hσ.2.1 hσ.2.2 hc (X s hs).Sec ha.ne' hw hW hU hh' hq hX β

end Kpz.ThermalCurrent
