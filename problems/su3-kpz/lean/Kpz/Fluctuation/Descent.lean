import Kpz.Fluctuation.Physical

/-!
# Reducing a prediction error by extending the measurement window

The number of extra sites is chosen so the fraction of a relaxation
time spent in the new block lies between two fixed multiples of the
square of the current error. Half the guaranteed improvement suffices
to replace the updated prediction by a finite measurement again.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {G : ∀ N, Gate (A N) d} {z : ℕ → ℂ} {ξ : ℂ}
  {P : ∀ N, Colours (A N) d}

def duration (x : ℝ) (N : ℕ) := ⌊x * (N:ℝ)^2⌋₊

lemma duration_scale {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (scale (duration x)) atTop (𝓝 x) := by
  have h₀ : Tendsto (fun N : ℕ => (N:ℝ)⁻¹^2) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2
  have hl := (tendsto_const_nhds (x:=x)).sub h₀
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [scale,duration,le_div_iff₀ (by positivity),sub_mul,inv_pow,inv_mul_cancel₀ (by positivity)]
    linarith [Nat.lt_floor_add_one (x*(N:ℝ)^2)]
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

lemma Weak.short (h : Weak z ξ) {e : ℝ} (he : 0 < e) :
    ∃ R : ℕ → ℕ, Sized R ∧ ∀ᶠ N in atTop,
      e^2/400 ≤ R N*‖z N‖^2 ∧ R N*‖z N‖^2 ≤ e^2/100 := by
  have hp : 0 < ‖ξ‖^2 := pow_pos (norm_pos_iff.mpr h.nonzero) 2
  let x := e^2 / 200 / ‖ξ‖^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hh := h.length (duration_scale hx)
  rw [show x * ‖ξ‖^2 = e^2 / 200 from div_mul_cancel₀ _ hp.ne'] at hh
  refine ⟨duration x,⟨x,duration_scale hx⟩,?_⟩
  exact hh.eventually (Icc_mem_nhds (by nlinarith : e^2/400 < e^2/200) (by nlinarith))

/-- At accuracy `e`, only the sites in a window of bounded rescaled
length are measured, using fixed coefficients and fixed spin directions. -/
def Achievable (G : ∀ N, Gate (A N) d) (e : ℝ) : Prop :=
  ∃ L, Sized L ∧ ∃ F : Physical d L, FiniteTest F ∧ ∀ᶠ N in atTop,
    separation (entries (past (G N) (L N))) (placed (siteHom (A N) _) (F N)) ≤ d*e

lemma achievable_one (G : ∀ N, Gate (A N) d) : Achievable G 1 := by
  let L := fun _ : ℕ => 0
  have hL : Sized L := ⟨0,by unfold scale L; simpa only [Nat.cast_zero,zero_div] using
    (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(0:ℝ)))⟩
  have hF : FiniteTest (L:=L) (d:=d) (fun _ _ _ => 0) :=
    fun _ _ => by simpa only [zero_smul] using ((Basic.one (d:=d) (L:=L)).smul 0)
  refine ⟨L,hL,_,hF,Eventually.of_forall fun N => ?_⟩
  simp only [separation,placed,map_zero,sub_zero,mul_one,entries_energy,le_refl]

lemma promote {e e' : ℝ} (he : e ≤ 1) (hee : e < e') (hL : Sized L)
    {F : Physical d L} (hF : Accessible F)
    (h : ∀ᶠ N in atTop, separation (entries (past (G N) (L N)))
      (placed (siteHom (A N) _) (F N)) ≤ d*e) : Achievable G e' := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  let u := min 1 ((d:ℝ)*(e'-e)/(d+2))
  have hu : 0 < u := lt_min one_pos (by have := sub_pos.mpr hee; positivity)
  obtain ⟨B,hB,h₁⟩ := hF.approximate (sq_pos_of_pos hu)
  refine ⟨_,hL,B,hB,?_⟩
  filter_upwards [h,h₁] with N hN hN'
  refine (replace_prediction hu hN (mul_le_of_le_one_right hd.le he) (min_le_left _ _) ?_).trans ?_
  · rwa [separation_placed _ (fun X => conjTranspose_siteHom X)]
  linarith [(le_div_iff₀ (by positivity : 0 < (d:ℝ)+2)).mp
    (show u ≤ (d:ℝ)*(e'-e)/(d+2) from min_le_right _ _)]

variable (hz : Weak z ξ) (hc : Settles (fun N => means (G N)))
  (hG : ∀ᶠ N in atTop, Carries (G N) (P N) (z N))

include hz hc hG in
theorem Achievable.improve {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (h : Achievable G e) :
    Achievable G (e-e^4/1600) := by
  obtain ⟨L,hL,F,hF,h₁⟩ := h
  obtain ⟨R,hR,h₂⟩ := hz.short he
  let ε := (d:ℝ) * e^2 / 16
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hp : 0 < ε := by unfold ε; positivity
  have hnew := hF.update hL hR hz hc hp (d*(1-e))
  have hp₄ := pow_pos he 4
  refine promote (e:=e-e^4/800) (by linarith) (by linarith) (hL.add hR) hnew ?_
  filter_upwards [h₁,h₂,hG] with N hN hx hGN
  refine (measured_gain hGN hN he.le he' hp le_rfl hx.2).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  linarith only [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg e)]

include hz hc hG in
/-- To any fixed positive relative tolerance, a bounded measurement
of a finite rescaled interval recovers the incoming gate entries.
The same finite expression is used at every scale. -/
theorem recover_gate {u : ℝ} (hu : 0 < u) : Achievable G u := by
  by_contra hf
  have hlow (e : ℝ) (h : Achievable G e) : u < e := by
    by_contra! he
    obtain ⟨L,hL,F,hF,h₁⟩ := h
    exact hf ⟨L,hL,F,hF,h₁.mono fun N hN =>
      hN.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩
  have h (k : ℕ) : ∃ e, Achievable G e ∧ e ≤ 1 - k*(u^4/1600) := by
    induction k with
    | zero => exact ⟨1,achievable_one G,by simp⟩
    | succ k ih =>
      obtain ⟨e,he,he'⟩ := ih
      have h₁ := hlow _ he
      have h₂ := hu.trans h₁
      have h₃ : e ≤ 1 := he'.trans (sub_le_self _ (by positivity))
      refine ⟨_,Achievable.improve hz hc hG h₂ h₃ he,?_⟩
      push_cast
      linarith [pow_le_pow_left₀ hu.le h₁.le 4]
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(u^4/1600))
  obtain ⟨e,he,he'⟩ := h k
  linarith [(div_lt_iff₀ (by positivity)).mp hk,hlow _ he]


end Kpz.Fluctuation
