import Kpz.ThermalCurrent.VertexShiftInsert

/-!
# Pairings of observables at a cut

Two sequences of local tests may live on the same growing interval.
If both admit arbitrarily accurate physical approximations, their
connected correlation converges to the physical inner product.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    [Nonempty α] [Nonempty γ] {R : Gate α d} {S : Gate γ d}

namespace Train

variable {T : Train η R} {W : Train η S} {A B : CutSeries α d} {x y : G.form.H}

lemma Approximates.deviation (h : T.Approximates G A x 0) :
    Tendsto (fun n => ThermalTransport.deviation (T.centre n) β (A n)) atTop (𝓝 ‖x‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v,hv,ha⟩ := h.dense (show 0 < ε/5 by positivity)
  have ht := centred_norm (G:=G) (X:=physicalLeft R v) (T.centre_left G v v)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/5) (by positivity),
    ha (ε/5) (by positivity)] with n hn hn'
  have hh := deviation_diff (T.centre n) β (A n) (physicalLeft R v n) (T.centre_herm n)
  rw [Pi.sub_apply] at hn'
  rw [Real.dist_eq] at hn ⊢
  have hx := abs_norm_sub_norm_le x (G.form.embed v)
  rw [abs_lt] at hn ⊢
  constructor <;> linarith [abs_le.mp hh,abs_le.mp (hx.trans hv)]

lemma Approximates.against (h : T.Approximates G A x 0)
    (ht : Tendsto (fun n => ThermalTransport.deviation (T.centre n) β (B n)) atTop (𝓝 ‖y‖))
    (hz' : ∀ z, Tendsto (fun n => covariance (T.centre n) (B n) (physicalLeft R z n) β)
      atTop (𝓝 ⟪y,G.form.embed z⟫_ℂ)) :
    Tendsto (fun n => covariance (T.centre n) (B n) (A n) β) atTop (𝓝 ⟪y,x⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ‖y‖ + 1
  have hM : 0 < M := by unfold M; positivity
  let δ := ε / 5 / M
  have hp : 0 < δ := by unfold δ; positivity
  have hm : M * δ = ε / 5 := by unfold δ; field_simp
  obtain ⟨z,hz,ha⟩ := h.dense hp
  filter_upwards [Metric.tendsto_nhds.mp (hz' z) (ε/5) (by positivity),
    ht.eventually (gt_mem_nhds (show ‖y‖ < M by unfold M; linarith)),
    ha δ hp] with n hn hm' hn'
  have h₁ : dist (covariance (T.centre n) (B n) (A n) β)
      (covariance (T.centre n) (B n) (physicalLeft R z n) β) ≤ M * (2*δ) := by
    rw [dist_eq_norm,← covariance_sub_right]
    refine (deviation_cauchy _ _ _ _ (T.centre_herm n)).trans ?_
    rw [Pi.sub_apply] at hn'
    exact mul_le_mul hm'.le (by linarith) (Real.sqrt_nonneg _) hM.le
  have h₂ : dist ⟪y,x⟫_ℂ ⟪y,G.form.embed z⟫_ℂ ≤ M*δ := by
    rw [dist_eq_norm,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (by unfold M; linarith) hz (norm_nonneg _) hM.le)
  refine lt_of_le_of_lt (dist_triangle _ (covariance (T.centre n) (B n) (physicalLeft R z n) β) _) ?_
  rw [dist_comm] at h₂
  exact lt_of_le_of_lt (add_le_add h₁ ((dist_triangle _ _ _).trans (add_le_add hn.le h₂)))
    (by linarith)

lemma Approximates.limit_left (h : T.Approximates G A x 0) (v : Loc d) :
    Tendsto (fun n => covariance (T.centre n) (physicalLeft R v n) (A n) β)
      atTop (𝓝 ⟪G.form.embed v,x⟫_ℂ) := by
  exact h.against (centred_norm (G:=G) (X:=physicalLeft R v) (T.centre_left G v v))
    (fun z => T.centre_left G z v)

theorem Approximates.pairing (h : T.Approximates G A x 0) (g : T.Approximates G B y 0) :
    Tendsto (fun n => covariance (T.centre n) (A n) (B n) β) atTop (𝓝 ⟪x,y⟫_ℂ) := by
  apply g.against h.deviation
  intro v
  have hc := (Complex.continuous_conj.tendsto _).comp (h.limit_left v)
  rw [inner_conj_symm] at hc
  simpa only [Function.comp_def,covariance_conj _ _ _ _ (T.centre_herm _)] using hc

end Train
end Kpz.ThermalTransport
