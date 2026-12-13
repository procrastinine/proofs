module

public import Squeezing.GraphDynamicsCut

@[expose] public section

/-!
# A uniform bound on escape through a band of high energies
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


variable {D g r : ℝ} {L m : ℕ} {A U : Op N} {x y : Space N}

/-- At most two sectors are crossed by each factor of the Hamiltonian.
The low-deficit input sees a small norm and the high-deficit input a
strictly positive energy. -/
structure Barrier (A : Op N) (L m : ℕ) (D g r : ℝ) : Prop where
  scale : 0 < D
  gap : 0 < g
  room : g ≤ D
  ratio : 0 ≤ r
  contract : D - g/4 ≤ D*r
  symm : A.toLinearMap.IsSymmetric
  band : Band 2 A
  image : ∀ v, Below L (A v)
  low : ∀ v, Below (2*m) v → ‖A v‖ ≤ g/4 * ‖v‖
  high : ∀ v, Below L v → Above (L-(2*m+1)) v →
    g * ‖v‖^2 ≤ expval A v ∧ ‖A v‖^2 ≤ D*g*‖v‖^2

theorem Barrier.drop (h : Barrier A L m D g r)
    (hy : Below L y) (hl : Above (L-(2*m+1)) y) :
    ‖(D:ℂ) • y - A y‖ ≤ (D-g/2)*‖y‖ := by
  obtain ⟨he,hn⟩ := h.high y hy hl
  have hd := h.scale
  have hg := h.gap
  apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hg,h.room]) (norm_nonneg _))
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  change (D*‖y‖)^2-2*(⟪(D:ℂ) • y,A y⟫_ℂ).re+‖A y‖^2 ≤ _
  rw [re_smul_left]
  unfold expval at he
  linarith only [mul_le_mul_of_nonneg_left he hd.le,hn,sq_nonneg (g*‖y‖)]

theorem Barrier.split (h : Barrier A L m D g r) (hc : Commute U A) (x y : Space N) :
    D * ‖⟪y,U x⟫_ℂ‖ ≤ ‖⟪(D:ℂ) • y - A y,U x⟫_ℂ‖ + ‖⟪y,U (A x)⟫_ℂ‖ := by
  have hm : U (A x) = A (U x) := DFunLike.congr_fun hc.eq x
  have he : (D:ℂ)*⟪y,U x⟫_ℂ = ⟪(D:ℂ) • y - A y,U x⟫_ℂ + ⟪y,U (A x)⟫_ℂ := by
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,h.symm.apply_clm,hm,sub_add_cancel]
  have hh := norm_add_le ⟪(D:ℂ) • y - A y,U x⟫_ℂ ⟪y,U (A x)⟫_ℂ
  rwa [←he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.scale] at hh

theorem Barrier.iterate (h : Barrier A L m D g r) (hc : Commute U A)
    (hu : ∀ v, ‖U v‖ ≤ ‖v‖) (hk : k ≤ m)
    (hx : Below (2*(m-k)) x) (hy : Below L y) (hl : Above (L-(2*(m-k)+1)) y) :
    ‖⟪y,U x⟫_ℂ‖ ≤ r^k * (‖y‖ * ‖x‖) := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero,one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _))
  | succ k ih =>
    have hr := h.ratio
    have h₁ := ih (y:=(D:ℂ) • y - A y) (x:=x) (by omega) (hx.mono (by omega))
      (hy.diff (h.image _) _) ((hl.mono (by omega)).diff ((hl.band h.band).mono (by omega)) _)
    have h₂ := ih (y:=y) (x:=A x) (by omega) ((hx.band h.band).mono (by omega))
      hy (hl.mono (by omega))
    have hd := h.drop hy (hl.mono (by omega))
    have hf := h.low x (hx.mono (by omega))
    apply le_of_mul_le_mul_left _ h.scale
    calc
      _ ≤ _ := h.split hc x y
      _ ≤ _ := add_le_add h₁ h₂
      _ ≤ r^k * ((D-g/2)*‖y‖ * ‖x‖) + r^k * (‖y‖ * (g/4*‖x‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (by positivity))
          (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hf (norm_nonneg _)) (by positivity))
      _ = (D-g/4) * (r^k * (‖y‖ * ‖x‖)) := by ring
      _ ≤ D*r * (r^k * (‖y‖ * ‖x‖)) := mul_le_mul_of_nonneg_right h.contract (by positivity)
      _ = _ := by ring

theorem Barrier.decay (h : Barrier A L m D g r) (hc : Commute U A)
    (hu : ∀ v, ‖U v‖ ≤ ‖v‖) (hx : Below 0 x) (hy : Below L y) (hl : Above (L-1) y) :
    ‖⟪y,U x⟫_ℂ‖ ≤ r^m * (‖y‖ * ‖x‖) := by
  exact h.iterate hc hu le_rfl (hx.mono (by omega)) hy (hl.mono (by omega))

end Squeezing.GraphDynamics
