import Kpz.YangianCorrected.AnalyticPolar
import Kpz.YangianCorrected.Fusion

/-!
# Unitary doublet fusion with dimension-independent constants

A contraction compresses the doublet product to the desired symmetric
subspace. Only the finite-order inverse identity is used to correct the
result to an analytic family of exact unitaries on the real axis.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Filter Topology Asymptotics Metric Polar

variable {A B : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B]
    [StarRing B] [StarModule ℂ B] [NormedStarGroup B]
    {s p : ℕ} {D R : ℝ} {M : Fin s → ℕ → A} {c : Fin s → ℂ}
    {κ : A →L[ℂ] B}

def reflected (f : ℂ → B) (a : ℂ) : B × B := (star (f (star a)), f a)

omit [NormOneClass B] in
theorem differentiable_reflected {f : ℂ → B} {b : ℝ}
    (h : DifferentiableOn ℂ f (ball 0 b)) :
    DifferentiableOn ℂ (reflected f) (ball 0 b) := by
  refine DifferentiableOn.prodMk ?_ h
  intro x hx
  have hx' : star x ∈ ball (0:ℂ) b := by simpa [mem_ball] using hx
  exact ((differentiableAt_star_conj_iff (𝕜 := ℂ) (f:=f) (x:=x)).mpr
    (h.differentiableAt (isOpen_ball.mem_nhds hx'))).differentiableWithinAt

omit [NormOneClass B] in
theorem Controlled.trial (h : Controlled M c (order p s) D R)
    (hk : ‖κ‖ ≤ 1) (h₁ : κ 1 = 1)
    (hj : (fun z => delta (reflected (κ ∘ fuse M c (order p s)) z))
      =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order p s)) :
    Trial (reflected (κ ∘ fuse M c (order p s))) 1 (Real.exp (4*D)) p s := by
  have h₀ : fuse M c (order p s) 0 = 1 := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using h.uniform (a:=0) (by simp)) (norm_nonneg _)
  have hb (a : ℂ) (ha : ‖a‖ < 1) : ‖κ (fuse M c (order p s) a)‖ ≤ Real.exp (4*D) := by
    refine (κ.le_of_opNorm_le hk _).trans ?_
    rw [one_mul]
    apply (norm_le_norm_sub_add _ 1).trans
    rw [norm_one]
    have hD := zero_le_one.trans h.constant
    linarith [h.uniform ha.le,Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (by positivity : (0:ℝ) ≤ 4*D) ha.le)]
  refine ⟨one_pos,h.size,?_,?_,?_,hj⟩
  · simp [reflected,h₀,h₁]
  · exact differentiable_reflected (κ.differentiable.comp_differentiableOn
      (differentiable_fuse M _ h.size h.shifts))
  · intro z hz
    simp only [reflected,Prod.norm_def,norm_star,Function.comp_apply]
    exact max_le (hb _ (by rwa [norm_star])) (hb _ hz)

/-- The unitary part of the fused product. -/
def polished (κ : A →L[ℂ] B) (M : Fin s → ℕ → A) (c : Fin s → ℂ) (p : ℕ) (z : ℂ) : B :=
  (normalize (reflected (κ ∘ fuse M c (order p s)) z)).2

variable [CompleteSpace B] [IsDedekindFiniteMonoid B]

theorem Controlled.unitary_fusion (h : Controlled M c (order p s) D R)
    (hk : ‖κ‖ ≤ 1) (h₁ : κ 1 = 1)
    (hj : (fun z => delta (reflected (κ ∘ fuse M c (order p s)) z))
      =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order p s))
    (hs : 2 * (Real.exp (4*D)^2 + 1) ≤ (s:ℝ)^p) :
    let U := polished κ M c p
    DifferentiableOn ℂ U (ball 0 (1/2)) ∧
      (∀ x : ℝ, |x| ≤ 1/2 → star (U x) * U x = 1 ∧ U x * star (U x) = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖U z - κ (fuse M c (order p s) z)‖ ≤
        2 * Real.exp (4*D) * (Real.exp (4*D)^2 + 1) / (s:ℝ)^p) ∧
      (fun z => U z - κ (fuse M c (order p s) z)) =o[𝓝 0] (fun z : ℂ => ‖z‖ ^ order p s) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ T : B, Commute T (κ (fuse M c (order p s) z)) →
        Commute T (star (κ (fuse M c (order p s) (star z)))) → Commute T (U z)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1/2 →
        ‖delta (reflected (κ ∘ fuse M c (order p s)) z)‖ ≤ 1/2) := by
  let F := reflected (κ ∘ fuse M c (order p s))
  dsimp only
  have ht := h.trial hk h₁ hj
  obtain ⟨hd,hb,ho⟩ := ht.normalized hs
  refine ⟨hd.snd,?_,?_,?_,?_,fun z hz => ht.enough hs z hz⟩
  · intro x hx
    have hn : ‖(x:ℂ)‖ ≤ 1/2 := by rwa [Complex.norm_real,Real.norm_eq_abs]
    exact Polar.unitary (ht.enough hs _ hn) (by simp [F,reflected])
  · intro z hz
    exact (norm_snd_le (normalize (F z) - F z)).trans (hb z hz).2
  · apply IsBigO.trans_isLittleO _ ho
    refine isBigO_iff.mpr ⟨1,.of_forall fun z => ?_⟩
    rw [one_mul]
    exact norm_snd_le (normalize (F z) - F z)
  · intro z hz T ha hb
    exact (Polar.commute (ht.enough hs z hz) T hb ha).2

end Doublet
end Kpz.Yangian.Corrected
