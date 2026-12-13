module

public import Squeezing.GraphDynamicsWeight

@[expose] public section

/-!
# Quadratic form estimates on a band of spin sectors
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


variable {R C : ℝ} {A : Op N}

/-- Finite-volume form estimate with bandwidth two. -/
structure Controlled (A : Op N) (R C : ℝ) : Prop where
  radius : 1 ≤ R
  scale : 0 ≤ C
  symm : A.toLinearMap.IsSymmetric
  band : Band 2 A
  form : ∀ v, |expval A v| ≤ C * expval (shifted N R) v

theorem form_plus_minus (T : Op N) (x y : Space N) :
    expval T (x+y) + expval T (x-y) = 2 * (expval T x + expval T y) := by
  simp only [expval,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

theorem form_polarize (h : A.toLinearMap.IsSymmetric) (x y : Space N) :
    expval A (x+y) - expval A (x-y) = 4 * (⟪x,A y⟫_ℂ).re := by
  have he : (⟪y,A x⟫_ℂ).re = (⟪x,A y⟫_ℂ).re := by
    rw [←h.apply_clm y x]
    exact inner_re_symm (𝕜:=ℂ) (A y) x
  simp only [expval,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
    inner_sub_right,Complex.add_re,Complex.sub_re,he]
  ring

theorem Controlled.polarize (h : Controlled A R C) (x y : Space N) :
    2 * |(⟪x,A y⟫_ℂ).re| ≤ C * (expval (shifted N R) x + expval (shifted N R) y) := by
  have ha := (abs_sub (expval A (x+y)) (expval A (x-y))).trans
    (add_le_add (h.form (x+y)) (h.form (x-y)))
  rw [form_polarize h.symm,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
    ←mul_add,form_plus_minus] at ha
  linarith only [ha]

theorem Controlled.sectors (h : Controlled A R C) {x y : Space N}
    (hx : P N l x = x) (hy : P N k y = y) :
    2 * |(⟪x,A y⟫_ℂ).re| ≤ C * ((l:ℝ) + R + ((k:ℝ) + R)) * (‖x‖ * ‖y‖) := by
  by_cases hz : x = 0
  · simp [hz]
  by_cases hw : y = 0
  · simp [hw]
  have hx' : P N l ((‖y‖:ℂ) • x) = (‖y‖:ℂ) • x := by rw [map_smul,hx]
  have hy' : P N k ((‖x‖:ℂ) • y) = (‖x‖:ℂ) • y := by rw [map_smul,hy]
  have hh := h.polarize ((‖y‖:ℂ) • x) ((‖x‖:ℂ) • y)
  rw [shifted,form_fixes _ hx',form_fixes _ hy',map_smul,re_smul_left,re_smul,
    abs_mul,abs_mul,abs_norm,abs_norm,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_norm,abs_norm] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw))
  linarith only [hh]

theorem Controlled.near (h : Controlled A R C) (hk : l ≤ k+2) (u v : Space N) :
    |(⟪P N l u,A (P N k v)⟫_ℂ).re| ≤
    2*C * (‖P N l u‖*((k+R)*‖P N k v‖)) := by
  have hr := h.radius
  have hc := h.scale
  have hl : (l:ℝ) ≤ k + 2 := by exact_mod_cast hk
  have hd : (l:ℝ) + R + (k + R) ≤ 4 * (k + R) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hb := (h.sectors (P_id l u) (P_id k v)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  linarith only [hb]

def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)) ×ˢ (Finset.range (N+1))).filter
    (fun p => p.1 ≤ p.2 + 2 ∧ p.2 ≤ p.1 + 2)

theorem sum_pairs (f : ℕ → ℕ → ℝ) (hf : ∀ l k, l+2 < k ∨ k+2 < l → f l k = 0) :
    (∑ p ∈ pairs N, f p.1 p.2) =
       ∑ l ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), f l k := by
  rw [pairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  dsimp
  split
  · rfl
  exact (hf l k (by omega)).symm

private theorem five (N l : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (N+1), if l ≤ k + 2 ∧ k ≤ l + 2 then x^2 else 0) ≤ 5*x^2 := by
  let s := (Finset.range (N+1)).filter (fun k => l ≤ k+2 ∧ k ≤ l+2)
  have hs : s ⊆ Finset.Icc (l-2) (l+2) := by
    intro k hk
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,h₂⟩
  have hcard := Finset.card_le_card hs
  rw [Nat.card_Icc] at hcard
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ 5 by omega)) (sq_nonneg _)

theorem pair_left (f : ℕ → ℝ) :
    (∑ p ∈ pairs N, f p.1 ^ 2) ≤ 5*∑ l ∈ Finset.range (N+1), f l ^ 2 := by
  rw [pairs,Finset.sum_filter,Finset.sum_product,Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => five N l (f l)

theorem pair_right (f : ℕ → ℝ) :
    (∑ p ∈ pairs N, f p.2 ^ 2) ≤ 5*∑ k ∈ Finset.range (N+1), f k ^ 2 := by
  rw [pairs,Finset.sum_filter,Finset.sum_product,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  simpa only [and_comm] using five N k (f k)

theorem pair_cauchy (R : ℝ) (u v : Space N) :
    (∑ p ∈ pairs N, ‖P N p.1 u‖ * ((p.2+R)*‖P N p.2 v‖)) ≤
    5*‖u‖*‖shifted N R v‖ := by
  let f := fun l => ‖P N l u‖
  let g := fun k => (k+R)*‖P N k v‖
  have hf : ∑ l ∈ Finset.range (N+1), f l^2 = ‖u‖^2 := resolution u
  have hg : ∑ k ∈ Finset.range (N+1), g k^2 = ‖shifted N R v‖^2 := by
    simp only [shifted,norm_weight,moment,g,mul_pow]
  have hh := (Finset.sum_mul_sq_le_sq_mul_sq (pairs N) (fun p => f p.1) (fun p => g p.2)).trans
    (mul_le_mul (pair_left f) (pair_right g) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by rw [hf]; positivity))
  rw [hf,hg] at hh
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans_eq (by ring)


def entry (A : Op N) (u v : Space N) (l k : ℕ) : ℝ := (⟪P N l u,A (P N k v)⟫_ℂ).re

theorem sum_entry (A : Op N) (u v : Space N) :
    (∑ l ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), entry A u v l k)
    = (⟪u,A v⟫_ℂ).re := by
  simp only [entry,←Complex.re_sum,←inner_sum,←map_sum,P_expand,←sum_inner]

theorem Controlled.entries (h : Controlled A R C) (u v : Space N) :
    (∑ p ∈ pairs N, entry A u v p.1 p.2) = (⟪u,A v⟫_ℂ).re := by
  rw [sum_pairs, sum_entry]
  intro l k hl
  have he : P N l (A (P N k v)) = 0 := DFunLike.congr_fun (h.band hl) v
  simp only [entry,P_hermitian,he,inner_zero_right,Complex.zero_re]

theorem Controlled.absolute (h : Controlled A R C) (u v : Space N) :
    (∑ p ∈ pairs N, |entry A u v p.1 p.2|) ≤ 10*C * (‖u‖ * ‖shifted N R v‖) := by
  have hc := h.scale
  calc
    _ ≤ ∑ p ∈ pairs N, 2*C * (‖P N p.1 u‖*((p.2+R)*‖P N p.2 v‖)) :=
      Finset.sum_le_sum fun _ hp => h.near (Finset.mem_filter.mp hp).2.1 u v
    _ ≤ 2*C*(5*‖u‖*‖shifted N R v‖) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (pair_cauchy R u v) (by positivity)
    _ = _ := by ring

theorem Controlled.action (h : Controlled A R C) (v : Space N) :
    ‖A v‖ ≤ 10*C * ‖shifted N R v‖ := by
  have hc := h.scale
  have ht := (Finset.abs_sum_le_sum_abs _ _).trans (h.absolute (A v) v)
  rw [h.entries,Ward.norm_square,abs_of_nonneg (sq_nonneg _)] at ht
  by_cases hz : A v = 0
  · rw [hz,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [ht]

end Squeezing.GraphDynamics
