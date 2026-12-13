module

public import Squeezing.RadiusMoment
public import Squeezing.VelocityDynamics

@[expose] public section

/-!
# Propagation of the excitation estimate for arbitrary initial vectors
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Mixed Velocity
open GraphDynamics (time_norm)

theorem quadratic_growth {f g : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s, 0 < f s)
    (hd : ∀ s, HasDerivAt (fun r => f r ^ 2) (g s) s)
    (hb : ∀ s a, 1 ≤ a → a * |g s| ≤ 2 * f s * (f s + C * a^2)) (t : ℝ) :
    f t ≤ (f 0 + C * |t|) * (1 + |t|) := by
  obtain ⟨a,ha,hat⟩ : ∃ a : ℝ, |a| = 1 ∧ a * |t| = t := by
    rcases le_total 0 t with h | h
    · exact ⟨1,abs_one,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul,neg_neg]⟩
  have hf' (s : ℝ) : HasDerivAt f (g s / (2*f s)) s := by
    have he (r : ℝ) := Real.sqrt_sq (hf r).le
    simpa only [he] using (hd s).sqrt (ne_of_gt (pow_pos (hf s) 2))
  let u := fun s : ℝ => f (a*s) / (1+s) - C*s
  let du := fun s : ℝ =>
    (g (a*s) / (2*f (a*s)) * a * (1+s) - f (a*s)) / (1+s)^2 - C
  have hdu (s : ℝ) (hs : 0 ≤ s) : HasDerivAt u (du s) s := by
    have h1 := (hf' (a*s)).comp s ((hasDerivAt_id' s).const_mul a)
    have h2 := (hasDerivAt_id' s).const_add 1
    have hh := (h1.div h2 (show 1+s ≠ 0 by positivity)).sub
      ((hasDerivAt_id' s).const_mul C)
    simpa only [Function.comp_def,Pi.div_def,Pi.sub_def,mul_one] using hh
  have hneg (s : ℝ) (hs : 0 ≤ s) : du s ≤ 0 := by
    have h1 : g (a*s)*a ≤ |g (a*s)| := by
      simpa only [abs_mul,ha,mul_one] using le_abs_self (g (a*s)*a)
    have h2 := (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+s by positivity)).trans
      (hb (a*s) (1+s) (by linarith))
    dsimp only [du]
    rw [sub_nonpos,div_le_iff₀ (by positivity),sub_le_iff_le_add]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by norm_num) (hf _))]
    linarith only [h2]
  have hm : AntitoneOn u (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (hdu s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdu s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ((hdu _ (interior_subset hs)).deriv).trans_le (hneg _ (interior_subset hs)))
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg t)) (abs_nonneg _)
  simp only [u,hat,mul_zero,add_zero,div_one,sub_zero] at h
  exact (div_le_iff₀ (show 0 < 1+|t| by positivity)).mp (sub_le_iff_le_add.mp h)

def flow (W : Mat N) (Δ : ℝ) (t : ℝ) : Op N := propagator (H W Δ) t

theorem flow_norm (W : Mat N) (Δ t : ℝ) (v : Space N) : ‖flow W Δ t v‖ = ‖v‖ :=
  time_norm (H_symm W Δ) t v

theorem flow_zero (W : Mat N) (Δ : ℝ) : flow W Δ 0 = 1 := by
  rw [flow,propagator,Complex.ofReal_zero,mul_zero]
  exact expo_zero (H W Δ)

theorem flow_G (W : Mat N) (Δ F t : ℝ) (v : Space N) :
    G W Δ F (flow W Δ t v) = flow W Δ t (G W Δ F v) :=
  DFunLike.congr_fun (propagator_commutes (G_commute W Δ F).symm t).symm.eq v

theorem speed_conserved (W : Mat N) (Δ F K t : ℝ) (v : Space N) :
    speed W Δ F K (flow W Δ t v) = speed W Δ F K v := by
  rw [speed,flow_G,flow_norm,flow_norm,speed]

theorem flow_deriv (W : Mat N) (Δ : ℝ) (L : Op N) (v : Space N) (t : ℝ) :
    HasDerivAt (fun s => expval L (flow W Δ s v))
      (expval (torque (H W Δ) L) (flow W Δ t v)) t := by
  let ev := Complex.reCLM.comp
    (((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (Space N) v)).restrictScalars ℝ)
  simp only [flow,←translated_form]
  exact ev.hasFDerivAt.comp_hasDerivAt t (derivative_at (H_symm W Δ) L t)

theorem M_growth (ha : Averages A d) (hb : Mixer B Δ K) (v : Space N) (t : ℝ) :
    ‖M N (N*d) (flow (profile A B) Δ t v)‖ ≤
      (‖M N (N*d) v‖ + rate K * speed (profile A B) Δ (N*d) K v * |t|) * (1+|t|) := by
  by_cases hz : v = 0
  · subst v
    simp [speed]
  let f := fun s : ℝ => ‖M N (N*d) (flow (profile A B) Δ s v)‖
  let g := fun s : ℝ => expval (torque (H (profile A B) Δ) (M N (N*d) * M N (N*d)))
    (flow (profile A B) Δ s v)
  have hf (s) : 0 < f s := by
    refine lt_of_lt_of_le ?_ (M_lower _ _)
    rw [flow_norm]
    exact mul_pos (zero_lt_one.trans_le ha.scale) (norm_pos_iff.mpr hz)
  have hd (s) : HasDerivAt (fun r => f r ^ 2) (g s) s := by
    simpa only [square_form (M_star _ _)] using
      flow_deriv (profile A B) Δ (M N (N*d) * M N (N*d)) v s
  have hh (s a : ℝ) (hc : 1 ≤ a) := moment_bound ha hb hc (flow (profile A B) Δ s v)
  simp only [speed_conserved] at hh
  have h := quadratic_growth hf hd hh t
  simpa only [f,flow_zero,one_apply_eq_self] using h

end Squeezing.Radius
