import Kpz.YangianCorrected.DoubletGate
import Kpz.YangianCorrected.RectangularTransport

/-!
# Register matrices of a fixed window

For a fixed window the truncated products are analytic and uniformly bounded
on the unit disc. Two windows with the same spin have nearly the same
register matrix, up to an error of the inverse of the register size, and the
matrix of a string is close to the ordered product over its sites.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {q j j' : Triple (Mat α)}
  {M N : ℕ → Block (Mat α)}

theorem Fundamental.Solution.exists_majorant (hm : Solution q j M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n, ‖physical M n‖ ≤ Doublet.majorant D 1 n := by
  let K := ∑ i, ∑ k, (‖coefficientAction (minus q j) i k‖+‖coefficientAction (plus q j) i k‖)
  have hK (i k : Fin 2) : ‖coefficientAction (minus q j) i k‖+‖coefficientAction (plus q j) i k‖ ≤ K :=
    (Finset.single_le_sum (f:=fun k => ‖coefficientAction (minus q j) i k‖+‖coefficientAction (plus q j) i k‖)
      (fun _ _ => by positivity) (mem_univ k)).trans
      (Finset.single_le_sum (f:=fun i => ∑ k, (‖coefficientAction (minus q j) i k‖+‖coefficientAction (plus q j) i k‖))
        (fun _ _ => by positivity) (mem_univ i))
  refine ⟨max 1 (4*K),le_max_left _ _,hm.bound (K:=K) le_rfl (le_max_left _ _) (le_max_right _ _)
    (fun i k => (norm_sub_le _ _).trans (hK i k)) fun i k => by rw [mul_one]; exact hK i k⟩

theorem _root_.Kpz.Yangian.Corrected.Doublet.majorant_mono {D E R : ℝ} (hD : 0 ≤ D) (h : D ≤ E) (hR : 0 ≤ R) (n : ℕ) :
    Doublet.majorant D R n ≤ Doublet.majorant E R n := by
  unfold Doublet.majorant
  gcongr

/-- Every window is controlled on the unit disc by large registers. -/
theorem eventually_controlled_window (hm : Solution q j M) (p : ℕ) : ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D, D₀ ≤ D →
    ∀ᶠ s : ℕ in atTop, Doublet.Controlled (Symmetric.coefficients M s) label (Doublet.order p s) D 1 := by
  obtain ⟨D₀,hD₀,h⟩ := hm.exists_majorant
  refine ⟨D₀,hD₀,fun D hD => ?_⟩
  filter_upwards [Doublet.eventually_controlled p (hD₀.trans hD),eventually_ge_atTop 1] with s hs h₁
  exact hs _ _ le_rfl (Real.one_le_sqrt.mpr (by exact_mod_cast h₁)) bounded_labels (coefficients_initial hm)
    fun i n => (coefficients_bound _ i n).trans ((h n).trans (Doublet.majorant_mono (by linarith) hD zero_le_one n))

/-- The analytic properties of a truncated product. -/
structure Regular (T : ℂ → PairM (SymIdx 2 s) α) (P : PowerSeries (PairM (SymIdx 2 s) α)) (m : ℕ) (K : ℝ) : Prop where
  differentiable : DifferentiableOn ℂ T (Metric.ball 0 1)
  bound : ∀ z : ℂ, ‖z‖ < 1 → ‖T z‖ ≤ K
  initial : T 0 = 1
  jet : Jet m T P

theorem regular_trial (hm : Solution q j M) (p : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ s : ℕ in atTop,
    Regular (trial M p s) (formal M s) (Doublet.order p s) K := by
  obtain ⟨D,hD,h⟩ := eventually_controlled_window hm p
  refine ⟨Real.exp (4*D),Real.one_le_exp (by linarith),?_⟩
  filter_upwards [h D le_rfl] with s hs
  have hf (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖Doublet.fuse (Symmetric.coefficients M s) label (Doublet.order p s) z-1‖ ≤
      Real.exp (4*D*‖z‖)-1 := hs.uniform hz
  refine ⟨?_,fun z hz => ?_,?_,?_⟩
  · exact (contraction α s).differentiable.comp_differentiableOn
      (Doublet.differentiable_fuse _ _ hs.size hs.shifts)
  · refine ((contraction α s).le_of_opNorm_le contraction_le _).trans ?_
    rw [one_mul]
    have h₁ := norm_le_norm_sub_add (Doublet.fuse (Symmetric.coefficients M s) label (Doublet.order p s) z) 1
    rw [norm_one] at h₁
    have h₂ : Real.exp (4*D*‖z‖) ≤ Real.exp (4*D) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith) hz.le)
    linarith [hf z hz.le]
  · have h₀ : Doublet.fuse (Symmetric.coefficients M s) label (Doublet.order p s) 0 = 1 := by
      have := hf 0 (by simp)
      rw [norm_zero,mul_zero,Real.exp_zero,sub_self] at this
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
    rw [trial,h₀]
    exact (corner α s).one
  · exact Jet.fusion hs.size (contraction α s) (Symmetric.coefficients M s) label le_rfl

/-- Only the spin of a window matters at the leading order. -/
theorem trial_difference (hm : Solution q j M) (hn : Solution q j' N) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ s : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖trial M p s z-trial N p s z‖ ≤ C/s := by
  obtain ⟨D₁,hD₁,h₁⟩ := eventually_controlled_window hm p
  obtain ⟨D₂,hD₂,h₂⟩ := eventually_controlled_window hn p
  let D := max D₁ D₂
  have hD : 1 ≤ D := hD₁.trans (le_max_left _ _)
  refine ⟨256*D^2*1*Real.exp (4*D),by positivity,?_⟩
  filter_upwards [h₁ D (le_max_left _ _),h₂ D (le_max_right _ _)] with s a b z hz
  have hc (i : Fin s) : Symmetric.coefficients M s i 1 = Symmetric.coefficients N s i 1 := by
    simp only [Symmetric.coefficients,physical,dilate,Function.comp_apply,hm.first_symbol,hn.first_symbol]
  have hd := a.difference b (Doublet.order_pos p s) hc hz
  rw [trial,trial,← map_sub]
  refine ((contraction α s).le_of_opNorm_le contraction_le _).trans ?_
  rw [one_mul]
  refine hd.trans ?_
  have hz₂ : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have he : Real.exp (4*D*‖z‖) ≤ Real.exp (4*D) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith) hz)
  exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_of_le_one_right (by positivity) hz₂) he
    (Real.exp_nonneg _) (by positivity)) (Nat.cast_nonneg _)

/-- Two regular families with the same series are close on half the disc. -/
theorem Regular.close {s p : ℕ} (hs : 0 < s) {T T' : ℂ → PairM (SymIdx 2 s) α}
    {P : PowerSeries (PairM (SymIdx 2 s) α)} {K K' : ℝ} (h : Regular T P (Doublet.order p s) K)
    (h' : Regular T' P (Doublet.order p s) K') {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖T z-T' z‖ ≤ (K+K')/(s:ℝ)^p := by
  have h₀ : ‖(0:ℂ)‖ < 1 := by simp
  refine Doublet.small_defect one_pos (add_nonneg ((norm_nonneg _).trans (h.bound 0 h₀))
    ((norm_nonneg _).trans (h'.bound 0 h₀))) hs (h.differentiable.sub h'.differentiable)
    (by change T 0-T' 0 = 0; rw [h.initial,h'.initial,sub_self]) (fun a ha => ?_) (h.jet.cancel h'.jet) hz
  exact (norm_sub_le _ _).trans (add_le_add (h.bound a ha) (h'.bound a ha))

omit [Nonempty α] in
theorem Regular.mul {s m : ℕ} {T T' : ℂ → PairM (SymIdx 2 s) α} {P P' : PowerSeries (PairM (SymIdx 2 s) α)}
    {K K' : ℝ} (h : Regular T P m K) (h' : Regular T' P' m K') :
    Regular (fun z => T z*T' z) (P*P') m (K*K') where
  differentiable := h.differentiable.mul h'.differentiable
  bound z hz := (norm_mul_le _ _).trans (mul_le_mul (h.bound z hz) (h'.bound z hz) (norm_nonneg _)
    ((norm_nonneg _).trans (h.bound z hz)))
  initial := by rw [h.initial,h'.initial,mul_one]
  jet := h.jet.mul h'.jet

theorem Regular.one {s m : ℕ} : Regular (fun _ => (1 : PairM (SymIdx 2 s) α)) 1 m 1 where
  differentiable := differentiableOn_const _
  bound _ _ := norm_one.le
  initial := rfl
  jet := Jet.one

/-- A star homomorphism of the window acts on regular families. -/
theorem Regular.image {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (φ : Mat α →⋆ₐ[ℂ] Mat β)
    {s m : ℕ} {T : ℂ → PairM (SymIdx 2 s) α} {P : PowerSeries (PairM (SymIdx 2 s) α)} {K : ℝ}
    (h : Regular T P m K) : Regular (fun z => amplify (SymIdx 2 s) φ (T z))
      (PowerSeries.map (amplify (SymIdx 2 s) φ).toAlgHom.toRingHom P) m K := by
  let L : PairM (SymIdx 2 s) α →L[ℂ] PairM (SymIdx 2 s) β :=
    LinearMap.toContinuousLinearMap (amplify (SymIdx 2 s) φ).toAlgHom.toLinearMap
  refine ⟨L.differentiable.comp_differentiableOn h.differentiable,fun z hz =>
    (NonUnitalStarAlgHom.norm_apply_le (amplify (SymIdx 2 s) φ) _).trans (h.bound z hz),?_,?_⟩
  · change amplify (SymIdx 2 s) φ (T 0) = 1
    rw [h.initial,map_one]
  · have hj : Jet m (fun z => L (T z)) (PowerSeries.map (amplify (SymIdx 2 s) φ).toAlgHom.toRingHom P) :=
      (h.jet.map L).congr fun i _ => by
        rw [PowerSeries.coeff_mk,PowerSeries.coeff_map]
        rfl
    exact hj

namespace Strings
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem regular_along {s m : ℕ} {T : κ → ℂ → ℂ → PairM (SymIdx 2 s) α}
    {P : κ → ℂ → PowerSeries (PairM (SymIdx 2 s) α)} {K : ℝ} (l : Sites κ)
    (h : ∀ a ∈ l, Regular (T a.1 a.2.2) (P a.1 a.2.2) m K) :
    Regular (fun z => along (fun i u => T i u z) l) (along P l) m (K^l.length) := by
  induction l with
  | nil =>
    rw [List.length_nil,pow_zero]
    exact Regular.one
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    have h₁ : Regular (T i u) (P i u) m K := h (i,b,u) List.mem_cons_self
    have h₂ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    cases b
    · rw [List.length_cons,pow_succ]
      exact h₂.mul h₁
    · rw [List.length_cons,pow_succ']
      exact h₁.mul h₂

/-- The register matrix of a string is close to the ordered product over its sites. -/
theorem trial_string (l : Sites κ) (hl : (l.map Prod.fst).Nodup) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ s : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖trial (whole l) p s z-
      along (fun i u => amplify (SymIdx 2 s) (place i)
        (trial (Fundamental.series (T : Triple (Block ℂ)) (u•T)) p s z)) l‖ ≤ C/(s:ℝ)^p := by
  obtain ⟨K,hK,h⟩ := regular_trial (solution_string hl) p
  have hd (l : Sites κ) : ∃ K' : ℝ, 1 ≤ K' ∧ ∀ᶠ s : ℕ in atTop, ∀ a ∈ l, Regular
      (trial (Fundamental.series (T : Triple (Block ℂ)) (a.2.2•T)) p s)
      (formal (Fundamental.series (T : Triple (Block ℂ)) (a.2.2•T)) s) (Doublet.order p s) K' := by
    induction l with
    | nil => exact ⟨1,le_rfl,Eventually.of_forall fun s a ha => absurd ha List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨K₁,hK₁,h₁⟩ := ih
      obtain ⟨K₂,hK₂,h₂⟩ := regular_trial (doublet_solution a.2.2) p
      refine ⟨max K₁ K₂,hK₁.trans (le_max_left _ _),?_⟩
      filter_upwards [h₁,h₂] with s e₁ e₂ b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨e₂.differentiable,fun z hz => (e₂.bound z hz).trans (le_max_right _ _),e₂.initial,e₂.jet⟩
      · have e := e₁ b hb
        exact ⟨e.differentiable,fun z hz => (e.bound z hz).trans (le_max_left _ _),e.initial,e.jet⟩
  obtain ⟨K',hK',h'⟩ := hd l
  refine ⟨K+K'^l.length,by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with s e e' hs z hz
  have hr := regular_along (T:=fun i u z => amplify (SymIdx 2 s) (place i)
      (trial (Fundamental.series (T : Triple (Block ℂ)) (u•T)) p s z))
    (P:=fun i u => PowerSeries.map (amplify (SymIdx 2 s) (place i)).toAlgHom.toRingHom
      (formal (Fundamental.series (T : Triple (Block ℂ)) (u•T)) s)) l fun a ha => (e' a ha).image (place a.1)
  rw [formal_string hs hl] at e
  have hp : (fun (i : κ) (u : ℂ) => PowerSeries.map (amplify (SymIdx 2 s) (place i)).toAlgHom.toRingHom
      (formal (Fundamental.series (T : Triple (Block ℂ)) (u•T)) s)) = fun i u => formal (seriesAt i u) s :=
    funext fun i => funext fun u => (formal_image (place i) _ s).symm
  rw [hp] at hr
  exact e.close hs hr hz

end Strings

end Kpz.Yangian.Corrected
