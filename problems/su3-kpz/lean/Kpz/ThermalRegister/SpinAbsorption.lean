import Kpz.ThermalRegister.SpinRegimes

/-!
# Absorption for a graded cominuscule family at real rapidity

Under finite tensor-product and Levi branching data, the tracial
sector chain has a supersolution of size T s² log(2s). The time
factor and width threshold are independent of the dimensions of the
register, the number of its sectors, and their multiplicities as
Levi representations. They depend on the rapidity through a power of
its angle.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ}

variable {M U : Type} [Fintype M] [Fintype U] {P : PairSpectrum A S.V M}
  {root : M} {z : ℝ → M → ℂ} {Q : PairSpectrum A B U} {D C L₀ : ℝ} {g : U → ℤ}

open Filter

def orbitCost (S : Setting N d) (Γ : LongRoots I L) (δ : J → L → ℝ)
    (ω ρ ρ₀ : L → ℝ) (D : ℝ) :=
  overlapCost S (leviRank Γ) (leviCost Γ δ ρ₀ S.𝔤.Cadj) D (2*(ρ ⬝ᵥ ω))

lemma orbitCost_nonneg (S : Setting N d) (hdm : DominantRay ω ρ) (hd : 0 ≤ D) :
    0 ≤ orbitCost S Γ δ ω ρ ρ₀ D := by
  have h₁ := leviRank_pos Γ
  have h₂ := leviCost_nonneg Γ δ ρ₀ S.𝔤.Cadj
  have h₃ := S.𝔤.Cadj_pos
  have h₄ := hdm.positive
  unfold orbitCost overlapCost
  positivity

def raySize (ω ρ : L → ℝ) := ω ⬝ᵥ ω + 2*(ρ ⬝ᵥ ω)

lemma raySize_positive (hdm : DominantRay ω ρ) : 0 < raySize ω ρ :=
  add_pos_of_pos_of_nonneg hdm.nonzero (mul_nonneg (by norm_num) hdm.positive)

lemma ray_bounds (hdm : DominantRay ω ρ) (hs : 1 ≤ s)
    (hA : N*A.cT = rootCasimir ρ (s • ω)) :
    (ω ⬝ᵥ ω)*s^2 ≤ N*A.cT ∧ N*A.cT ≤ raySize ω ρ*s^2 := by
  rw [hA,rootCasimir_scale,raySize,add_mul]
  have hr := hdm.positive
  have hp : 0 < s := zero_lt_one.trans_le hs
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hs two_ne_zero) (by positivity))⟩

lemma scaled_threshold {r W J K F γ : ℝ} (hr : 1 ≤ r)
    (w : WidthRange S (ω ⬝ᵥ ω) (r^4*W) C L₀ D J K F s γ) :
    128 * (N*S.V.cT) * (Real.sqrt (N*S.V.cT*W) * s) ≤ γ*(s/(2*r))^2 := by
  have he : Real.sqrt (N*S.V.cT*(r^4*W)) = r^2 * Real.sqrt (N*S.V.cT*W) := by
    rw [show N*S.V.cT*(r^4*W) = (r^2)^2 * (N*S.V.cT*W) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  have h := w.threshold
  rw [he] at h
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem real_hit (h : P.Labels root z)
    (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj)
    (hc : 0 ≤ C) (hd : 0 ≤ D) {F r : ℝ} (u : ℝ)
    (w : WidthRange S (ω ⬝ᵥ ω) (r^4*raySize ω ρ) C L₀ D (leviRank Γ)
      (orbitCost S Γ δ ω ρ ρ₀ D) F s (angle s u))
    (hr : SiteGaps P s C L₀ r)
    (hq : AdjointBands Q g s D)
    (hb : IsAdjoint B)
    (T : LeviBranch A B x s Γ δ ω ρ₀ R) (hω : x ⬝ᵥ x = ω ⬝ᵥ ω)
    (hl : WeightLine A s x H) (hw : B.act x*B.act x*B.act x=B.act x)
    (hA : N*A.cT = rootCasimir ρ (s • ω))
    (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (he' : ∀ i, i ≠ 0 → 1 ≤ e i) :
    AbsorbsBoth (A:=A) Sec (spectralGate h u) (spectralGate h (-u))
      (time F (jumpFactor S)*s^2*Real.log (2*s)) := by
  have hw' := raySize_positive G.ray
  have hs := w.width
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hγ := angle_pos hs' u
  have hC : C ≤ s := by linarith [w.edge]
  obtain ⟨hmin,hmax⟩ := ray_bounds G.ray hs hA
  have ha := lt_of_lt_of_le (mul_pos G.ray.nonzero (sq_pos_of_pos hs')) hmin
  have hp := hr.positive
  have hp' : 0 < r := zero_lt_one.trans_le hp
  have hmax' : r^2*(N*A.cT) ≤ r^4*raySize ω ρ*s^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hmax (sq_nonneg r)
    have h₂ : r^2 ≤ r^4 := pow_le_pow_right₀ hp (by norm_num)
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hw'.le (sq_nonneg s))]
  have hbound := (le_mul_of_one_le_left ha.le (one_le_pow₀ hp)).trans hmax'
  rw [← div_one (time _ _ * _ * _)]
  suffices key : ∀ v, angle s v = angle s u → ∀ i, i ≠ 0 →
      MomentBound (chain (A:=A) Sec (spectralGate h v)) e s 1 F i from
    moment_hit_both (spectral_rotates h u) (spectral_rotates h (-u)) he w.positive hs one_pos
      le_rfl w.time_scale (w.size hbound) (key u rfl) (key (-u) (angle_neg s u))
  intro u hu i hi
  rw [← hu] at w hγ
  rcases le_total (4096*(N*S.V.cT)*r^2*e i) ((angle s u*s)^2) with hsmall | hlarge
  · right
    have ht := drift_basic h hr hq hb hs hc hC hd w.bands ha he u i
    refine ⟨average_scale w (eigen_nonneg he i) ht, variance_scale w (he' i hi) ha hbound hγ ?_⟩
    have hv := site_positive S
    have hh : N*S.V.cT*(N*A.cT) ≤ (Real.sqrt (N*S.V.cT*raySize ω ρ)*s)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc (N*S.V.cT) (raySize ω ρ)]
      exact mul_le_mul_of_nonneg_left hmax hv.le
    refine small_variance h (by positivity) hr.gradient hγ.le (angle_le_one s u)
      (fun i j hij => angle_edge hs' u ?_) he ha
      (w.coefficient.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmin S.cV_pos.le) (sq_nonneg _)))
      (by positivity) hh (scaled_threshold hp w) i ?_
    · have := (abs_le.mp (hr.edge hij)).1
      linarith [w.edge]
    · rw [← mul_div_assoc,div_pow,le_div_iff₀ (by positivity)]
      linarith
  left
  have hK : 0 ≤ orbitCost S Γ δ ω ρ ρ₀ D := orbitCost_nonneg S G.ray hd
  exact penalty_scale w G.ray.nonzero (by positivity) (leviRank_pos Γ) hK hc hd
    ((eigen_upper he i).trans (mul_le_mul_of_nonneg_left hbound (by norm_num)))
    (degree_large hp hω G.ray.nonzero (by positivity) hs (by positivity) ha hmax'
      (by linarith only [hlarge]))
    (drift_penalty h hr hq hb hs hc hC hd w.bands ha he u G T hω hl hw hA i)

/-- The angle enters the absorption time through a fixed power. -/
lemma time_angle {L F γ : ℝ} (hF : 0 ≤ F) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    time (F/γ^6) L ≤ time F L/γ^18 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₆ : 0 < γ^6 := pow_pos hγ 6
  have h₁ : γ^6 ≤ 1 := pow_le_one₀ hγ.le hγ₁
  have h₂ : (F/γ^6+1)/Real.log 2+2 ≤ ((F+1)/Real.log 2+2)/γ^6 := by
    rw [le_div_iff₀ h₆]
    have h₃ : ((F/γ^6+1)/Real.log 2+2)*γ^6 = (F+γ^6)/Real.log 2+2*γ^6 := by field_simp
    rw [h₃]
    gcongr
    linarith
  have h₃ : factor (F/γ^6) L = factor F L/γ^12 := by
    unfold factor; field_simp
  have h₄ : 0 ≤ factor F L := by unfold factor; positivity
  unfold time
  rw [h₃]
  calc _ ≤ factor F L/γ^12*(((F+1)/Real.log 2+2)/γ^6) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by field_simp

/-- The width and the angle of the rapidity in the condition of the absorption estimate. -/
lemma range_positive {T : ℝ} (hT : 1 ≤ T) {n : ℕ} {u : ℝ} (h : T ≤ (n:ℝ)*angle n u^18) :
    0 < (n:ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero,zero_mul] at h
    linarith
  exact_mod_cast hn

theorem time_positive (S : Setting N d) {F : ℝ} (hf : 1 ≤ F) :
    0 < time F (jumpFactor S) := by
  have hj : 1 ≤ jumpFactor S := (by norm_num : (1:ℝ) ≤ 2).trans (jumpFactor_lower S)
  have hh := (factor_bounds hf hj).2.2
  have hF := zero_lt_one.trans_le hf
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact mul_pos (zero_lt_one.trans_le hh) (by positivity)

end Casimir

end Kpz.ThermalRegister
