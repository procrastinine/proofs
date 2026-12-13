module

public import Squeezing.GraphDynamicsBlocks

@[expose] public section

/-!
# The energy bounds the second moment of the spin deficit
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


variable {R C a b : ℝ} {A : Op N} {L : ℕ}

def root (N : ℕ) (R : ℝ) : Op N := weight N fun l => Real.sqrt (l + R)

def Below (L : ℕ) (v : Space N) : Prop := ∀ l, L < l → P N l v = 0

theorem Below.rooted {v : Space N} (h : Below L v) (R : ℝ) : Below L (root N R v) := by
  intro l hl
  rw [root,P_weight,h l hl,smul_zero]

theorem root_norm (hR : 0 ≤ R) (v : Space N) :
    ‖root N R v‖^2 = expval (shifted N R) v := by
  rw [root,norm_weight,shifted,form_weight]
  simp only [moment,Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) hR)]

theorem root_form (hR : 0 ≤ R) (v : Space N) :
    expval (shifted N R) (root N R v) = ‖shifted N R v‖^2 := by
  rw [root,shifted,form_weight,norm_weight,moment,moment]
  apply Finset.sum_congr rfl
  intro l _
  rw [P_weight,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) hR)]
  ring

theorem root_difference (hR : 0 ≤ R) (h₁ : l ≤ k+2) (h₂ : k ≤ l+2) :
    (Real.sqrt (l+R) - Real.sqrt (k+R))^2 ≤ 2 := by
  have h₁' : (l:ℝ) ≤ k+2 := by exact_mod_cast h₁
  have h₂' : (k:ℝ) ≤ l+2 := by exact_mod_cast h₂
  have hl := Real.sq_sqrt (add_nonneg (Nat.cast_nonneg l) hR)
  have hk := Real.sq_sqrt (add_nonneg (Nat.cast_nonneg k) hR)
  rcases le_total (Real.sqrt (l+R)) (Real.sqrt (k+R)) with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (l+R))]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (k+R))]

theorem pair_difference (A : Op N) (R : ℝ) (hR : 0 ≤ R) (v : Space N)
    (p : ℕ × ℕ) (hp : p ∈ pairs N) :
    |entry A (shifted N R v) v p.1 p.2 + entry A v (shifted N R v) p.1 p.2 -
     2 * entry A (root N R v) (root N R v) p.1 p.2| ≤ 2 * |entry A v v p.1 p.2| := by
  have he : entry A (shifted N R v) v p.1 p.2 + entry A v (shifted N R v) p.1 p.2 -
      2 * entry A (root N R v) (root N R v) p.1 p.2 =
      (Real.sqrt (p.1+R) - Real.sqrt (p.2+R))^2 * entry A v v p.1 p.2 := by
    simp only [entry,shifted,root,P_weight,map_smul,re_smul_left,re_smul]
    rw [sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hp
  exact mul_le_mul_of_nonneg_right (root_difference hR h₁ h₂) (abs_nonneg _)

theorem Controlled.double_commutator (h : Controlled A R C) (v : Space N) :
    |(⟪shifted N R v,A v⟫_ℂ).re - expval A (root N R v)| ≤
      10*C * (‖v‖ * ‖shifted N R v‖) := by
  have hR : 0 ≤ R := zero_le_one.trans h.radius
  have he : (⟪v,A (shifted N R v)⟫_ℂ).re = (⟪shifted N R v,A v⟫_ℂ).re := by
    rw [←h.symm.apply_clm]
    exact inner_re_symm (𝕜:=ℂ) (A v) _
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (pair_difference A R hR v))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.mul_sum,h.entries,h.entries,h.entries,he] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left (h.absolute v v) (by norm_num))
  rw [abs_le] at hb ⊢
  unfold expval
  constructor <;> linarith only [hb.1,hb.2]

theorem re_inner_le (x y : Space N) : (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))

def Coercive (A : Op N) (L : ℕ) (R a b : ℝ) : Prop :=
  ∀ v : Space N, Below L v → a * expval (shifted N R) v ≤ expval A v + b * R * ‖v‖^2

/-- Bandwidth and a lower energy bound suffice for a bound on the norm
of the deficit, without differentiating that norm in time. -/
theorem Controlled.graph_norm (h : Controlled A R C) (hb : 0 ≤ b)
    (hc : Coercive A L R a b) {v : Space N} (hv : Below L v) :
    a * ‖shifted N R v‖ ≤ ‖A v‖ + (b*R+10*C) * ‖v‖ := by
  have hR := zero_le_one.trans h.radius
  have hC := h.scale
  have hh := hc _ (hv.rooted R)
  rw [root_norm hR,root_form hR] at hh
  have he := (abs_le.mp (h.double_commutator v)).1
  have hs := mul_le_mul_of_nonneg_left (re_inner_le v (shifted N R v))
    (mul_nonneg hb hR)
  by_cases hw : shifted N R v = 0
  · rw [hw,norm_zero,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw)
  change b * R * expval (shifted N R) v ≤ _ at hs
  linarith only [hh,he,hs,re_inner_le (shifted N R v) (A v)]

end Squeezing.GraphDynamics
