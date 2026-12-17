import Kpz.ModeExclusion.VisiblePlateau

/-!
# A uniform fourth-order plateau on broad observation windows

The number of lags may grow. The conclusion applies on any sequence
of windows in which the explicit boundary error tends to zero.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical
open Kpz.Profile.Cut.Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)


include ha₁ ha in
lemma markScale_limit : Tendsto (markScale d a) atTop (𝓝 (exchangeSigma d a)) := by
  obtain ⟨S,hS,_,_⟩ := permLaxFamilyExists d (by omega)
  have h := (witness_norm_limit hS ha₁ ha (fun _ => 1) (Eventually.of_forall fun _ => le_rfl)).sqrt
  rw [Real.sqrt_sq (exchangeSigma_pos ha₁ ha).le] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop a] with N hN
  rw [markScale,witness_norm hS ha₁ ha (by omega) le_rfl]

include ha₁ ha in
lemma markOverlap_limit (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) :
    Tendsto (markOverlap d a) atTop (𝓝 (exchangeOverlap d a 1 0 1)) := by
  obtain ⟨S,hS,_,_⟩ := permLaxFamilyExists d (by omega)
  refine (probe_witness_limit hS ha₁ ha hh ht hn (fun _ => 1)
    (Eventually.of_forall fun _ => le_rfl)).congr' ?_
  filter_upwards [eventually_gt_atTop a] with N hN
  rw [markOverlap,probe_witness hS ha₁ ha hh ht (by omega) le_rfl,Complex.ofReal_re,hn]

include ha₁ ha in
theorem wide {X : Type*} {l : Filter X} {N M T : X → ℕ}
    (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1)
    (hN : Tendsto N l atTop)
    (hM : ∀ᶠ x in l, 1 ≤ M x) (hT : ∀ᶠ x in l, 1 ≤ T x)
    (herr : Tendsto (fun x => (N x:ℝ)^2*T x / Real.sqrt (M x)) l (𝓝 0))
    {b : ℝ} (hb : b < exchangeFloor d a / 6) :
    ∀ᶠ x in l, b ≤ lagAverage (observed q (N x)) (T x) (M x) := by
  have hc := exchangeOverlap_pos ha₁ ha (by norm_num : (0:ℝ) < 1) 0 (by norm_num : (0:ℝ) < 1)
  have hs := exchangeSigma_pos ha₁ ha
  have hb' : Real.sqrt b * exchangeSigma d a < exchangeOverlap d a 1 0 1 := by
    by_cases h : 0 ≤ b
    · rw [←exchangeFloor_eq ha₁ ha] at hb
      have e : b * exchangeSigma d a ^ 2 < exchangeOverlap d a 1 0 1 ^ 2 := by
        apply (lt_div_iff₀ (by positivity)).mp
        exact hb.trans_eq (by ring)
      apply (sq_lt_sq₀ (by positivity) hc.le).mp
      rwa [mul_pow,Real.sq_sqrt h]
    rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp h).le,zero_mul]
    exact hc
  have h := (((markScale_limit ha₁ ha).comp hN).const_mul (Real.sqrt b)).add
    (herr.const_mul (3*Real.sqrt (bound q)))
  rw [mul_zero,add_zero] at h
  filter_upwards [hN.eventually (eventually_gt_atTop a),hM,hT,
    h.eventually_lt ((markOverlap_limit ha₁ ha hh ht hn).comp hN) hb'] with x hnx hmx htx he
  simp only [Function.comp_apply] at he
  by_contra! hf
  refine (not_le.mpr he) ((visible ha₁ ha hh ht hn (by omega) hmx htx).trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf.le) (Real.sqrt_nonneg _)) ?_
  rw [←mul_div_assoc,←mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
    (by positivity)) (by positivity)

end Kpz.ModeExclusion.Microscopic
