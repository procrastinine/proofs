import Kpz.ThermalCurrent.VertexShiftDeviation

/-!
# Approximating a physical vector by a sequence of cut observables
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


variable {G : GibbsLimit η β} {x : G.form.H}
open Laurent

lemma DevBound.of_limit (h : Tendsto (fun n => deviation (U.centre n) β (A n)) atTop (𝓝 M)) :
    U.DevBound β A M := by
  intro ε hε
  exact (h.eventually (gt_mem_nhds (lt_add_of_pos_right M hε))).mono fun _ hn => le_of_lt hn

lemma DevBound.closed (h : ∀ ε : ℝ, 0 < ε → U.DevBound β A (M + ε)) :
    U.DevBound β A M := by
  intro ε hε
  exact (h (ε/2) (by positivity) (ε/2) (by positivity)).mono fun _ hn => hn.trans (by linarith)

lemma DevBound.chain {X : CutSeries α d}
    (h : U.DevBound β (A - X) D) (h' : U.DevBound β (X - Y) M) :
    U.DevBound β (A - Y) (D + M) := by
  simpa only [sub_add_sub_cancel] using h.add h'

lemma physical_limit (U : Train η R) (G : GibbsLimit η β) (v w : Loc d) :
    Tendsto (fun n => deviation (U.centre n) β (physicalLeft R v n - physicalLeft R w n))
      atTop (𝓝 ‖G.form.embed v - G.form.embed w‖) := by
  have hh := ((U.centre_left G v v).sub (U.centre_left G v w)).sub
    ((U.centre_left G w v).sub (U.centre_left G w w))
  refine centred_norm (G:=G) (X:=physicalLeft R v - physicalLeft R w) ?_
  rw [inner_sub_right,inner_sub_left,inner_sub_left]
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.sub_apply,covariance,connected,Matrix.conjTranspose_sub,
    Matrix.sub_mul,Matrix.mul_sub,gibbs_sub]
  ring

lemma Approximates.of_dense
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : Loc d, ‖x - G.form.embed v‖ ≤ ε ∧
      U.DevBound β (A - physicalLeft R v) (D + ε)) :
    U.Approximates G A x D := by
  intro w
  apply DevBound.closed
  intro ε hε
  obtain ⟨v,hv,ha⟩ := h (ε/2) (by positivity)
  have hb : U.DevBound β (physicalLeft R v - physicalLeft R w)
      ‖G.form.embed v - G.form.embed w‖ := DevBound.of_limit (U.physical_limit G v w)
  have ht := norm_sub_le_norm_sub_add_norm_sub (G.form.embed v) x (G.form.embed w)
  rw [norm_sub_rev _ x] at ht
  exact (ha.chain hb).mono (by linarith)

lemma Approximates.dense (h : U.Approximates G A x D) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Loc d, ‖x - G.form.embed v‖ ≤ ε ∧
      U.DevBound β (A - physicalLeft R v) (D + ε) := by
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp (G.form.dense x) ε hε
  rw [dist_eq_norm] at hv
  exact ⟨v,hv.le,(h v).mono (by linarith)⟩

lemma Approximates.norm (h : U.Approximates G A x D)
    (hm : U.NormBound β A M) : ‖x‖ ≤ M + D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v,hv,ha⟩ := h.dense (show 0 < ε/5 by positivity)
  have ht := (centred_norm (G:=G) (X:=physicalLeft R v) (U.centre_left G v v))
  obtain ⟨n,h₁,h₂,h₃⟩ := ((ht.eventually (lt_mem_nhds
    (sub_lt_self _ (show 0 < ε/5 by positivity)))).and
      ((hm.dev (ε/5) (by positivity)).and (ha (ε/5) (by positivity)))).exists
  have hd := deviation_diff (U.centre n) β (A n) (physicalLeft R v n) (U.centre_herm n)
  change deviation _ _ (A n - physicalLeft R v n) ≤ _ at h₃
  change ‖G.form.embed v‖ - ε/5 < deviation _ _ (physicalLeft R v n) at h₁
  linarith [(abs_le.mp hd).1,norm_le_norm_sub_add x (G.form.embed v)]

end Train
end Kpz.ThermalTransport
