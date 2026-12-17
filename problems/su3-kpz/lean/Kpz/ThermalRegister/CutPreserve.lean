import Kpz.ThermalRegister.CutHalf

/-!
# Preserving norm bounds through successive insertions

A fixed support suffices for the two finite Gibbs norms to have
the same limit superior. A change of register labels preserves all
pairings exactly.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

open Filter
open scoped Topology

namespace Train

variable [NeZero d] {η : Bond d} {T : Train η R} {W : Train η S}
    {A : CutSeries α d} {D : CutSeries γ d} {M β : ℝ} {b : Bool}

lemma NormBound.nonneg (h : T.NormBound β A M) : 0 ≤ M := by
  by_contra! hm
  obtain ⟨n,hn⟩ := (h (-M/2) (by linarith)).exists
  linarith [T.rms_nonneg β n (A n)]

variable [Nonempty α] [Nonempty γ]

lemma NormBound.transfer (h : T.NormBound β A M)
    (he : Tendsto (fun n => gibbs (W.centre n) β ((D n)ᴴ * D n) -
      gibbs (T.centre n) β ((A n)ᴴ * A n)) atTop (𝓝 0)) : W.NormBound β D M := by
  intro ε hε
  have hm := h.nonneg
  have hs := (Complex.continuous_re.tendsto _).comp he
  simp only [Function.comp_def,Complex.sub_re,Complex.zero_re,← rms_sq] at hs
  have hp : 0 < (M+ε)^2 - (M+ε/2)^2 := by nlinarith
  filter_upwards [hs.eventually (gt_mem_nhds hp),h (ε/2) (by positivity)] with n hn hn'
  have hc := sq_le_sq₀ (T.rms_nonneg β n (A n)) (show 0 ≤ M+ε/2 by positivity) |>.mpr hn'
  apply (sq_le_sq₀ (W.rms_nonneg β n (D n)) (by positivity)).mp
  linarith

theorem NormBound.right (h : W.NormBound β D M) (T : Train η R) (hd : LocalCut D) :
    (T.combine W).NormBound β (fun n => includeRight R (n+2) (D n)) M :=
  h.transfer (T.pair_right W β hd hd)

theorem NormBound.left (h : T.NormBound β A M) (W : Train η S) (ha : LocalCut A) :
    (T.combine W).NormBound β (fun n => includeLeft S (n+2) (A n)) M :=
  h.transfer (T.pair_left W β ha ha)

lemma change_rms (T : Train η R) (e : α ≃ γ) (β : ℝ)
    (n : ℕ) (X : Joint α d (edges n+1)) :
    (T.change e).rms β n (relabel e X) = T.rms β n X := by
  rw [rms,rms,thermalNorm,thermalNorm,centre,centre,← relabel_star,← map_mul,change_expect]

theorem NormBound.change (h : T.NormBound β A M) (e : α ≃ γ) :
    (T.change e).NormBound β (fun n => relabel e (A n)) M := by
  intro ε hε
  simpa only [change_rms] using h ε hε

theorem HalfBound.of_change (e : α ≃ γ)
    (h : (T.change e).HalfBound β b (fun n => relabel e (A n)) M) :
    T.HalfBound β b A M := by
  intro ε hε
  filter_upwards [h ε hε] with n hn B hB
  have he := hn _ (hB.relabel e)
  rw [change_rms,centre,← relabel_star,← map_mul,change_expect] at he
  exact he

theorem left_ortho (W : Train η S) (ha : T.NormBound β A M) (h : T.HalfBound β false A 0) :
    (T.combine W).HalfBound β false (fun n => includeLeft S (n+2) (A n)) 0 := by
  apply HalfBound.of_change (Equiv.prodComm α γ)
  have he := W.prepend_ortho T β ha h
  simp only [insertSide_left] at he
  exact he

theorem NormBound.append (h : T.NormBound β A M) (W : Train η S) (ha : LocalCut A) :
    (T.append W).NormBound β
      (fun n => relabel (Equiv.prodComm γ α) (includeRight S (n+2) (A n))) M :=
  (h.right W ha).change _

theorem NormBound.prepend (h : W.NormBound β D M) (T : Train η R) (hd : LocalCut D) :
    (T.append W).NormBound β (fun n => insertSide R false (n+2) (D n)) M := by
  simp_rw [insertSide_left]
  exact (h.left T hd).change _

end Train
end Kpz.ThermalTransport
