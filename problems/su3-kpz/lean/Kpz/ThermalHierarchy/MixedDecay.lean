import Kpz.ThermalHierarchy.Fourth

/-!
# Decay of an overlap with a conserved charge

Let `X` be a conserved charge and let `A` and `B` be observables of mean zero.
The overlap `⟨A B X⟩` is the derivative of the correlation of `A` and `B` when
`X` is added to the Hamiltonian. If this correlation is at most `ε` for all
small fields, then the derivative is at most a multiple of `‖X‖ √ε`, because
the second derivative is at most a multiple of `‖X‖²`.
-/

noncomputable section

open Matrix Set Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalHierarchy.Mixed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H X : Matrix ι ι ℂ} {β : ℝ}

/-- A function with small values and a bounded second derivative has a small derivative. -/
lemma derivative_small {f f' f'' : ℝ → ℂ} (h₁ : ∀ s, HasDerivAt f (f' s) s)
    (h₂ : ∀ s, HasDerivAt f' (f'' s) s) {ε D : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hD : 1 ≤ D)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ s ∈ Icc (0:ℝ) 1, ‖f s‖ ≤ ε)
    (hf'' : ∀ s ∈ Icc (0:ℝ) 1, ‖f'' s‖ ≤ c*D^2) : ‖f' 0‖ ≤ (2+c)*D*Real.sqrt ε := by
  obtain ⟨h,hh⟩ : ∃ h, h = Real.sqrt ε/D := ⟨_,rfl⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs' : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε'
  have hsq : Real.sqrt ε^2 = ε := Real.sq_sqrt hε.le
  have hh₀ : 0 < h := by rw [hh]; positivity
  have hh₁ : h ≤ 1 := by rw [hh,div_le_one (by linarith)]; linarith
  have h₃ : ∀ s ∈ Icc (0:ℝ) h, ‖f' s - f' 0‖ ≤ c*D^2*h := by
    intro s hs
    have h₄ := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := c*D^2) (fun u _ => (h₂ u).hasDerivWithinAt)
      (fun u (hu : u ∈ Icc (0:ℝ) h) => hf'' u ⟨hu.1,hu.2.trans hh₁⟩)
      (left_mem_Icc.mpr hh₀.le) hs
    refine h₄.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sub_zero,Real.norm_of_nonneg hs.1]; exact hs.2
  have h₄ := (convex_Icc (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s - s • f' 0) (f' := fun s => f' s - f' 0)
    (fun u _ => ((h₁ u).sub (by simpa using (hasDerivAt_id u).smul_const (f' 0))).hasDerivWithinAt)
    h₃ (left_mem_Icc.mpr hh₀.le) (right_mem_Icc.mpr hh₀.le)
  simp only [zero_smul,sub_zero] at h₄
  rw [Real.norm_of_nonneg hh₀.le] at h₄
  have h₅ : ‖h • f' 0‖ ≤ 2*ε + c*D^2*h*h := by
    have h₆ : h • f' 0 = f h - f 0 - (f h - h • f' 0 - f 0) := by abel
    rw [h₆]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) h₄)
    linarith [hf h ⟨hh₀.le,hh₁⟩,hf 0 ⟨le_rfl,zero_le_one⟩]
  rw [norm_smul,Real.norm_of_nonneg hh₀.le] at h₅
  have h₆ : ‖f' 0‖ ≤ (2*ε + c*D^2*h*h)/h := by
    rw [le_div_iff₀ hh₀,mul_comm]; exact h₅
  refine h₆.trans (le_of_eq ?_)
  have hD₀ : D ≠ 0 := by positivity
  rw [hh]
  field_simp
  nth_rewrite 1 [← hsq]
  ring

lemma connected_le (hH : Hᴴ = H) (β : ℝ) (A B : Matrix ι ι ℂ) :
    ‖connected H β A B‖ ≤ 2*‖A‖*‖B‖ := by
  have h₁ := (norm_gibbs_le H (A*B) β hH).trans (norm_mul_le _ _)
  have h₂ : ‖gibbs H β A*gibbs H β B‖ ≤ ‖A‖*‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (norm_gibbs_le _ _ _ hH) (norm_gibbs_le _ _ _ hH) (norm_nonneg _)
      (norm_nonneg _)
  rw [connected]
  linarith [norm_sub_le (gibbs H β (A*B)) (gibbs H β A*gibbs H β B)]

/-- The sizes of the terms in the second derivative of a correlation. -/
lemma second_bound {a b ab D : ℝ} (ha₀ : 0 ≤ a) (hD : 0 ≤ D) (hab : ab ≤ a*b)
    {c₀ c₁ c₂ c₃ c₄ g₁ g₂ : ℂ} (h₀ : ‖c₀‖ ≤ 6*D^2*ab) (h₁ : ‖c₁‖ ≤ 6*D^2*a) (h₂ : ‖c₂‖ ≤ 2*D*a)
    (h₃ : ‖c₃‖ ≤ 6*D^2*b) (h₄ : ‖c₄‖ ≤ 2*D*b) (h₅ : ‖g₁‖ ≤ a) (h₆ : ‖g₂‖ ≤ b) :
    ‖-c₀ + (c₁*g₂ + c₂*(-c₄)) + (-c₂*c₄ + g₁*c₃)‖ ≤ 26*(a*b)*D^2 := by
  have b₁ := h₀.trans (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 6*D^2))
  have b₂ := mul_le_mul h₁ h₆ (norm_nonneg _) (by positivity)
  have b₃ := mul_le_mul h₂ h₄ (norm_nonneg _) (by positivity)
  have b₄ := mul_le_mul h₅ h₃ (norm_nonneg _) ha₀
  have h := (norm_add_le (-c₀ + (c₁*g₂ + c₂*(-c₄))) (-c₂*c₄ + g₁*c₃)).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) (norm_add_le _ _))
  simp only [norm_neg,norm_mul] at h
  linarith

section
variable (hH : Hᴴ = H) (hx : Xᴴ = X) (hc : Commute H X)
include hH hx hc

/-- The correlation of two observables in the field `s`. -/
lemma pair_deriv (A B : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun s => connected (tilt H β X s) 1 A B)
      (-connected (tilt H β X s) 1 X (A*B) + connected (tilt H β X s) 1 X A*
        gibbs (tilt H β X s) 1 B + gibbs (tilt H β X s) 1 A*connected (tilt H β X s) 1 X B) s := by
  have h := (tilt_mean_deriv β hH hx hc (A*B) s).sub
    ((tilt_mean_deriv β hH hx hc A s).mul (tilt_mean_deriv β hH hx hc B s))
  refine h.congr_deriv ?_
  ring

lemma commutes_deriv (Y : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun s => connected (tilt H β X s) 1 X Y)
      (-connected (tilt H β X s) 1 X (X*Y) + connected (tilt H β X s) 1 X X*
        gibbs (tilt H β X s) 1 Y + gibbs (tilt H β X s) 1 X*connected (tilt H β X s) 1 X Y) s :=
  pair_deriv hH hx hc X Y s

omit hc in
lemma commutes_bound {D : ℝ} (hD : ‖X‖ ≤ D) (Y : Matrix ι ι ℂ) (s : ℝ) :
    ‖connected (tilt H β X s) 1 X Y‖ ≤ 2*D*‖Y‖ ∧
    ‖-connected (tilt H β X s) 1 X (X*Y) + connected (tilt H β X s) 1 X X*
        gibbs (tilt H β X s) 1 Y + gibbs (tilt H β X s) 1 X*connected (tilt H β X s) 1 X Y‖ ≤
      6*D^2*‖Y‖ := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hD
  have ht := tilt_herm hH hx β s
  have h (Z W : Matrix ι ι ℂ) : ‖connected (tilt H β X s) 1 Z W‖ ≤ 2*‖Z‖*‖W‖ :=
    connected_le ht _ _ _
  have hg (Z : Matrix ι ι ℂ) : ‖gibbs (tilt H β X s) 1 Z‖ ≤ ‖Z‖ := norm_gibbs_le _ _ _ ht
  have h₁ : ‖connected (tilt H β X s) 1 X Y‖ ≤ 2*D*‖Y‖ := (h X Y).trans (by gcongr)
  refine ⟨h₁,?_⟩
  have h₂ : ‖connected (tilt H β X s) 1 X (X*Y)‖ ≤ 2*D*(D*‖Y‖) := by
    refine (h X _).trans ?_
    have := (norm_mul_le X Y).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    gcongr
  have h₃ : ‖connected (tilt H β X s) 1 X X*gibbs (tilt H β X s) 1 Y‖ ≤ 2*D*D*‖Y‖ := by
    rw [norm_mul]
    refine mul_le_mul ((h X X).trans ?_) (hg Y) (norm_nonneg _) (by positivity)
    gcongr
  have h₄ : ‖gibbs (tilt H β X s) 1 X*connected (tilt H β X s) 1 X Y‖ ≤ D*(2*D*‖Y‖) := by
    rw [norm_mul]
    exact mul_le_mul ((hg X).trans hD) h₁ (norm_nonneg _) hD₀
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

/-- **The overlap with a conserved charge decays with the distance.** -/
theorem overlap_decay {A B : Matrix ι ι ℂ} (ha : gibbs H β A = 0) (hb : gibbs H β B = 0)
    {ε D : ℝ} (hε : 0 < ε) (hD : 1 ≤ D) (hX : ‖X‖ ≤ D)
    (hs : ∀ s ∈ Icc (0:ℝ) 1, ‖connected (tilt H β X s) 1 A B‖ ≤ ε) :
    ‖connected H β X (A*B)‖ ≤ (2+26*(‖A‖*‖B‖))*D*Real.sqrt ε := by
  have hD₀ : 0 ≤ D := by linarith
  rcases le_total 1 ε with hε' | hε'
  · have h₁ := connected_le hH β X (A*B)
    have h₂ := norm_mul_le A B
    have h₃ : 1 ≤ Real.sqrt ε := Real.one_le_sqrt.mpr hε'
    have h₄ : 0 ≤ ‖A‖*‖B‖ := by positivity
    calc _ ≤ 2*D*(‖A‖*‖B‖) := h₁.trans (by gcongr)
      _ ≤ (2+26*(‖A‖*‖B‖))*D := by nlinarith [mul_nonneg hD₀ h₄]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₃
  have h₁ := pair_deriv (β := β) hH hx hc A B
  have h₂ (s : ℝ) := ((commutes_deriv (β := β) hH hx hc (A*B) s).neg.add
    ((commutes_deriv (β := β) hH hx hc A s).mul (tilt_mean_deriv β hH hx hc B s))).add
    ((tilt_mean_deriv β hH hx hc A s).mul (commutes_deriv (β := β) hH hx hc B s))
  have hb₂ (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) := second_bound (norm_nonneg A) hD₀
    (norm_mul_le A B) (commutes_bound (β := β) hH hx hX (A*B) s).2
    (commutes_bound (β := β) hH hx hX A s).2 (commutes_bound (β := β) hH hx hX A s).1
    (commutes_bound (β := β) hH hx hX B s).2 (commutes_bound (β := β) hH hx hX B s).1
    (norm_gibbs_le (tilt H β X s) A 1 (tilt_herm hH hx β s))
    (norm_gibbs_le (tilt H β X s) B 1 (tilt_herm hH hx β s))
  have h := derivative_small h₁ h₂ hε hε' hD (c := 26*(‖A‖*‖B‖)) (by positivity) hs hb₂
  have h₃ (Y Z : Matrix ι ι ℂ) : connected (tilt H β X 0) 1 Y Z = connected H β Y Z := by
    simp only [connected,tilt_gibbs]
  simp only [h₃,tilt_gibbs,ha,hb,mul_zero,zero_mul,add_zero,norm_neg] at h
  exact h

end
end Kpz.ThermalHierarchy.Mixed
