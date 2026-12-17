import Kpz.ThermalCurrent.VertexGradeFamily
import Kpz.ThermalCurrent.VertexTrainBound
import Kpz.ThermalRegister.EventualBuffer
import Kpz.ThermalCurrent.GateWindows

/-!
# Uniform transport through a graded row

The local meeting of two neighboring gates controls the boundary
cost at all rapidities. For loss of sensitivity to a distant end
it suffices to estimate the absorption time of the tracial register
at zero rapidity.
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

theorem grade_scale {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ s : ℕ in atTop, 0 < δ*s ∧ 4*B ≤ δ*s ∧ (s:ℝ) ≤ δ⁻¹*(δ*s) := by
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*B/δ))] with s hs h
  exact ⟨by positivity,by rw [mul_comm δ]; exact (div_le_iff₀ hδ).mp h,
    by rw [inv_mul_cancel_left₀ hδ.ne']⟩

variable [NeZero d] {η : Bond d}

theorem GradedHyp.slide (hf : GradedHyp X)
    (he : η.h = toCfg S.h) (hy : y ≠ 0) (ht : Test S.V S.h τ (S.V.act y)) (u : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s hs, ∃ T : Train η ((X s hs).gate (u s)), T.B * s ≤ C := by
  obtain ⟨δ,B,L,hδ,_,hg⟩ := hf.clusters
  let P (s : ℕ) (b : ℝ) := ∀ hs, ∃ T : Train η ((X s hs).gate (u s)), T.B * s ≤ b
  have h (s : ℕ) : ∃ b, P s b := by
    by_cases hs : 1 ≤ s
    · obtain ⟨T⟩ := (X s hs).train he hy ht (u s)
      exact ⟨_,fun _ => ⟨T,le_rfl⟩⟩
    exact ⟨0,fun h => (hs h).elim⟩
  have hm (s : ℕ) : Monotone (P s) := by
    intro b b' h h' hs
    obtain ⟨T,hT⟩ := h' hs
    exact ⟨T,hT.trans h⟩
  have hev : ∀ᶠ s in atTop, P s (4 * |τ| * L / δ) := by
    filter_upwards [grade_scale hδ B,hg] with s hσ h' hs
    obtain ⟨g,hc,hg⟩ := h' hs
    obtain ⟨T,hT⟩ := spectral_train_bound_of_test he S.h_inv hy ht
      (X s hs).labels (u s) hc.size hσ.1 (hc.edge_gap hσ.1 hσ.2.1 hg)
    exact ⟨T,(mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans_eq (by field_simp)⟩
  obtain ⟨C,hC,h'⟩ := GateBounds.of_eventually hev h hm
  exact ⟨C,hC.le,h'⟩

theorem GradedHyp.buffer (hf : GradedHyp X) (he : η.h = toCfg S.h) (β : ℝ) :
    BufferBounds η β (fun s hs => (X s hs).gate 0) := by
  obtain ⟨I,inst,κ,q,hκ,hq,hD⟩ := hf.dual
  obtain ⟨T,hT,hm⟩ := hf.absorption
  obtain ⟨p,hp⟩ := hf.dimension
  refine root_buffer_eventually he β hκ hq hp (A₀:=A₀) ?_ hD hT ?_ ?_
  · intro s hs
    exact ⟨(X s hs).J,inferInstance,(X s hs).P,(X s hs).root,(X s hs).z,
      (X s hs).labels,rfl⟩
  · filter_upwards [hm] with s h hs
    obtain ⟨ha,m,hz,hn,ht,hb⟩ := (X s hs).absorption
    exact ⟨(X s hs).Sec,ha.trans (h hs),m,hz,hn,ht,fun i => (hb i).trans (h hs)⟩
  · exact fun s hs => ⟨_,(X s hs).Sec,(X s hs).absorption⟩

end Kpz.ThermalCurrent
