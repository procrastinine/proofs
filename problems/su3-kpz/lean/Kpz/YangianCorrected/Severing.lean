import Kpz.YangianCorrected.Schedule

/-!
# Localization by independent changes at separated cuts

A change in the distant endpoint of a step, a join or a boundary
interaction gives a small difference whenever an intervening cut is
severed. The analytic bound on all complex multipliers of the crossing
corrections allows one application of Schwarz's lemma per cut. This
turns the smallness on severed configurations into the required
localization estimate at the original parameters.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Finset Metric Filter Topology Asymptotics

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : (ι → ℂ) → E} {R K ε : ℝ}

/-- Each variable scales a separate family of corrections. The estimate
does not depend on the total number of parameters. -/
theorem localization (hR : 1 < R) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hu : ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ R) → ‖F v‖ ≤ K)
    (hd : ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ R) → ∀ i,
      DifferentiableOn ℂ (fun z => F (Function.update v i z)) (ball 0 R))
    (S : Finset ι)
    (he : ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ R) → ∀ i ∈ S, v i = 0 → ‖F v‖ ≤ ε)
    {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ R) (hc : ∀ i ∈ S, ‖v i‖ ≤ 1) :
    ‖F v‖ ≤ K / R^S.card + 2 * S.card * ε := by
  have hr : 0 < R := zero_lt_one.trans hR
  induction S using Finset.induction_on generalizing v with
  | empty => simpa using hu v hv
  | @insert i S hi ih =>
    let f : ℂ → E := fun z => F (Function.update v i z)
    have hz (z : ℂ) (h : ‖z‖ ≤ R) : ∀ j, ‖Function.update v i z j‖ ≤ R := by
      intro j
      by_cases hji : j = i
      · simpa [hji] using h
      · simpa [Function.update_of_ne hji] using hv j
    have h₀ : ‖f 0‖ ≤ ε := he _ (hz 0 (by simpa using hr.le)) i (mem_insert_self ..)
      (Function.update_self ..)
    have hb : Set.MapsTo f (ball 0 R)
        (closedBall (f 0) (K / R^S.card + 2 * S.card * ε + ε)) := by
      intro z h
      rw [mem_ball,dist_zero_right] at h
      rw [mem_closedBall,dist_eq_norm_sub]
      apply (norm_sub_le ..).trans
      apply add_le_add _ h₀
      refine ih (fun w hw j hj => he w hw j (mem_insert_of_mem hj)) (hz z h.le) ?_
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      exact hc _ (mem_insert_of_mem hj)
    have hvi := hc i (mem_insert_self ..)
    have hi₀ : v i ∈ ball (0:ℂ) R := by rw [mem_ball,dist_zero_right]; exact hvi.trans_lt hR
    have hw := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd v hv i) hb hi₀
    rw [dist_zero_right,dist_eq_norm_sub] at hw
    have hfv : f (v i) = F v := by simp [f]
    change ‖f (v i) - f 0‖ ≤ _ at hw
    rw [hfv] at hw
    refine (norm_le_norm_sub_add (F v) (f 0)).trans ((add_le_add hw h₀).trans ?_)
    rw [card_insert_of_notMem hi,Nat.cast_add_one,pow_succ]
    have hd₁ := mul_le_of_le_one_right (show 0 ≤
      (K / R^S.card + 2 * S.card * ε + ε) / R by positivity) hvi
    have hd₂ : (2 * S.card * ε + ε) / R ≤ (2 * S.card * ε + ε) :=
      div_le_self (by positivity) hR.le
    refine (add_le_add hd₁ le_rfl).trans ?_
    rw [add_assoc (K / R^S.card),add_div,div_div]
    linarith only [hd₂]

/-- It suffices to check the formal identities on severed intervals
through logarithmic order in the rapidity variable. The required
number of intervening cuts depends only on the desired final power. -/
theorem support {s p : ℕ} (hs : 1 < s) {b : ℝ} (hb : 0 < b)
    (S : Finset ι) (hS : S.card = 2*p) (hK : 0 ≤ K)
    {G : ℂ → (ι → ℂ) → E}
    (hu : ∀ z : ℂ, ‖z‖ < b → ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ Real.sqrt s) → ‖G z v‖ ≤ K)
    (hd : ∀ z : ℂ, ‖z‖ < b → ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ Real.sqrt s) → ∀ i,
      DifferentiableOn ℂ (fun w => G z (Function.update v i w)) (ball 0 (Real.sqrt s)))
    (he : ∀ v : ι → ℂ, (∀ i, ‖v i‖ ≤ Real.sqrt s) → ∀ i ∈ S, v i = 0 →
      DifferentiableOn ℂ (fun z => G z v) (ball 0 b) ∧ G 0 v = 0 ∧
      (fun z => G z v) =o[𝓝 0] (fun z => ‖z‖ ^ order p s))
    {a : ℂ} (ha : ‖a‖ ≤ b/2)
    {v : ι → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖G a v‖ ≤ (1 + 4 * p) * K / (s:ℝ)^p := by
  have hr : 1 < Real.sqrt s := Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact_mod_cast hs)
  have ha₀ : ‖a‖ < b := by linarith
  have hw : ∀ w : ι → ℂ, (∀ i, ‖w i‖ ≤ Real.sqrt s) → ∀ i ∈ S, w i = 0 →
      ‖G a w‖ ≤ K / (s:ℝ)^p := by
    intro w hw i hi heq
    obtain ⟨hd',h₀,ho⟩ := he w hw i hi heq
    exact small_defect hb hK (by omega : 0 < s) hd' h₀ (fun z hz => hu z hz w hw) ho ha
  refine (localization hr hK (by positivity) (hu a ha₀) (hd a ha₀) S hw
    (fun i => (hv i).trans hr.le) (fun i _ => hv i)).trans_eq ?_
  rw [hS,pow_mul,Real.sq_sqrt (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  ring

end Doublet
end Kpz.Yangian.Corrected
