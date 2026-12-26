import Kpz.ThermalOrder.Nested
import Kpz.ThermalOrder.Cutoffs

/-!
# Separation of three points by smooth functions

A kernel of three positions is multiplied by a function that vanishes when two of the positions are close. The differences of these functions at two scales are supported where the smallest distance is of the order of the scale.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Finset

/-- Zero up to the distance `q` and one from the distance `2q` on. -/
def gap (q : ℕ) (r : ℤ) : ℝ := 1-level q q r

theorem gap_mem (q : ℕ) (r : ℤ) : 0 ≤ gap q r ∧ gap q r ≤ 1 := by
  have h₁ := level_nonneg q q r
  have h₂ := level_le q q r
  unfold gap
  constructor <;> linarith

theorem level_cast (R t : ℕ) (x : ℤ) : cutoff R t x = (level R t x:ℂ) := rfl

theorem gap_zero {q : ℕ} (hq : 0 < q) {r : ℤ} (h : |r| ≤ q) : gap q r = 0 := by
  have := cutoff_one (t:=q) hq h
  rw [level_cast] at this
  rw [gap,show level q q r = 1 by exact_mod_cast this,sub_self]

theorem gap_one {q : ℕ} {r : ℤ} (h : 2*(q:ℤ) ≤ |r|) : gap q r = 1 := by
  have := cutoff_zero (R:=q) (t:=q) (x:=r) (by linarith)
  rw [level_cast] at this
  rw [gap,show level q q r = 0 by exact_mod_cast this,sub_zero]

theorem gap_step (q : ℕ) {r r' : ℤ} (h : |r-r'| ≤ 1) : |gap q r-gap q r'| ≤ (q:ℝ)⁻¹ := by
  have k (x : ℤ) : |level q q x-level q q (x+1)| ≤ (q:ℝ)⁻¹ := by
    have := cutoff_step q q x
    rwa [level_cast,level_cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at this
  have h' := abs_le.mp h
  have e : gap q r-gap q r' = level q q r'-level q q r := by unfold gap; ring
  rw [e]
  rcases (by omega : r' = r ∨ r = r'+1 ∨ r' = r+1) with rfl | rfl | rfl
  · rw [sub_self,abs_zero]
    positivity
  · exact k r'
  · rw [abs_sub_comm]
    exact k r

/-- Zero if two of the three points are closer than `q`, and one if all distances are at least `2q`. -/
def cut (q : ℕ) (p : Fin 3 → ℤ) : ℝ := gap q (p 0-p 1)*gap q (p 0-p 2)*gap q (p 1-p 2)

variable {q : ℕ} {p p' : Fin 3 → ℤ}

theorem cut_mem (q : ℕ) (p : Fin 3 → ℤ) : 0 ≤ cut q p ∧ cut q p ≤ 1 := by
  have h₁ := gap_mem q (p 0-p 1)
  have h₂ := gap_mem q (p 0-p 2)
  have h₃ := gap_mem q (p 1-p 2)
  unfold cut
  exact ⟨mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1,mul_le_one₀ (mul_le_one₀ h₁.2 h₂.1 h₂.2) h₃.1 h₃.2⟩

/-- A property of the three distances follows from the three ordered pairs. -/
theorem three_pairs {Q : Fin 3 → Fin 3 → Prop} (hs : ∀ u v, Q u v → Q v u) (h₁ : Q 0 1) (h₂ : Q 0 2) (h₃ : Q 1 2) (u v : Fin 3) (h : u ≠ v) : Q u v := by
  fin_cases u <;> fin_cases v
  · exact (h rfl).elim
  · exact h₁
  · exact h₂
  · exact hs _ _ h₁
  · exact (h rfl).elim
  · exact h₃
  · exact hs _ _ h₂
  · exact hs _ _ h₃
  · exact (h rfl).elim

theorem cut_support (hq : 0 < q) (h : cut q p ≠ 0) (u v : Fin 3) (huv : u ≠ v) : (q:ℤ) < |p u-p v| := by
  have k {r : ℤ} (h : gap q r ≠ 0) : (q:ℤ) < |r| := by
    by_contra hc
    exact h (gap_zero hq (not_lt.mp hc))
  unfold cut at h
  exact three_pairs (Q:=fun u v => (q:ℤ) < |p u-p v|) (fun u v h => by rwa [abs_sub_comm]) (k (left_ne_zero_of_mul (left_ne_zero_of_mul h))) (k (right_ne_zero_of_mul (left_ne_zero_of_mul h)))
    (k (right_ne_zero_of_mul h)) u v huv

theorem cut_one (h : cut q p ≠ 1) : |p 1-p 0| ≤ 2*q ∨ |p 2-p 0| ≤ 2*q ∨ |p 2-p 1| ≤ 2*q := by
  by_contra hc
  push Not at hc
  refine h ?_
  unfold cut
  rw [gap_one (by rw [abs_sub_comm]; exact hc.1.le),gap_one (by rw [abs_sub_comm]; exact hc.2.1.le),gap_one (by rw [abs_sub_comm]; exact hc.2.2.le)]
  norm_num

theorem cut_step (q : ℕ) (h : ∀ u v, |(p u-p v)-(p' u-p' v)| ≤ 1) : |cut q p-cut q p'| ≤ 3*(q:ℝ)⁻¹ := by
  have h₁ := gap_step q (h 0 1)
  have h₂ := gap_step q (h 0 2)
  have h₃ := gap_step q (h 1 2)
  have a₂ := gap_mem q (p 0-p 2)
  have a₃ := gap_mem q (p 1-p 2)
  have b₁ := gap_mem q (p' 0-p' 1)
  have b₂ := gap_mem q (p' 0-p' 2)
  unfold cut
  generalize gap q (p 0-p 1) = x at *
  generalize gap q (p 0-p 2) = y at *
  generalize gap q (p 1-p 2) = z at *
  generalize gap q (p' 0-p' 1) = x' at *
  generalize gap q (p' 0-p' 2) = y' at *
  generalize gap q (p' 1-p' 2) = z' at *
  have bound {A B c : ℝ} (hA : |A| ≤ c) (hB : 0 ≤ B ∧ B ≤ 1) : |A*B| ≤ c := by
    rw [abs_mul,abs_of_nonneg hB.1]
    exact (mul_le_mul hA hB.2 hB.1 ((abs_nonneg _).trans hA)).trans_eq (mul_one _)
  have e : x*y*z-x'*y'*z' = (x-x')*(y*z)+(y-y')*(x'*z)+(z-z')*(x'*y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (bound h₁ ⟨mul_nonneg a₂.1 a₃.1,mul_le_one₀ a₂.2 a₃.1 a₃.2⟩) (bound h₂ ⟨mul_nonneg b₁.1 a₃.1,mul_le_one₀ b₁.2 a₃.1 a₃.2⟩)))
    (bound h₃ ⟨mul_nonneg b₁.1 b₂.1,mul_le_one₀ b₁.2 b₂.1 b₂.2⟩)).trans_eq ?_)
  ring

/-- One step in one of the positions. -/
def bump (p : Fin 3 → ℤ) (s : Fin 3) : Fin 3 → ℤ := Function.update p s (p s+1)

theorem bump_close (p : Fin 3 → ℤ) (s u v : Fin 3) : |(bump p s u-bump p s v)-(p u-p v)| ≤ 1 := by
  unfold bump
  by_cases hu : u = s <;> by_cases hv : v = s
  · subst hu; subst hv; simp
  · subst hu
    rw [Function.update_self,Function.update_of_ne hv]
    rw [show p u+1-p v-(p u-p v) = 1 by ring,abs_one]
  · subst hv
    rw [Function.update_self,Function.update_of_ne hu]
    rw [show p u-(p v+1)-(p u-p v) = -1 by ring,abs_neg,abs_one]
  · rw [Function.update_of_ne hu,Function.update_of_ne hv,sub_self,abs_zero]
    exact zero_le_one

/-- A bound for unit steps gives a bound for all differences. -/
theorem slope_steps {K : (Fin 3 → ℤ) → ℂ} {ν : ℝ} (h : ∀ p s, ‖K (bump p s)-K p‖ ≤ ν) (p p' : Fin 3 → ℤ) : ‖K p-K p'‖ ≤ ν*∑ s, |((p s-p' s:ℤ):ℝ)| := by
  have up (p : Fin 3 → ℤ) (s : Fin 3) (x : ℤ) (k : ℕ) : ‖K (Function.update p s (x+k))-K (Function.update p s x)‖ ≤ ν*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := h (Function.update p s (x+k)) s
      rw [bump,Function.update_self,Function.update_idem] at h₁
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (K (Function.update p s (x+(k+1:ℕ)))) (K (Function.update p s (x+k))) (K (Function.update p s x))
      rw [show x+((k+1:ℕ):ℤ) = x+k+1 by push_cast; ring] at h₂ ⊢
      push_cast
      linarith
  have line (p : Fin 3 → ℤ) (s : Fin 3) (x y : ℤ) : ‖K (Function.update p s x)-K (Function.update p s y)‖ ≤ ν*|((x-y:ℤ):ℝ)| := by
    rcases le_total y x with hxy | hxy
    · obtain ⟨k,rfl⟩ := Int.le.dest hxy
      have := up p s y k
      rwa [add_sub_cancel_left,Int.cast_natCast,Nat.abs_cast]
    · obtain ⟨k,rfl⟩ := Int.le.dest hxy
      have := up p s x k
      rwa [norm_sub_rev,show x-(x+k) = -(k:ℤ) by ring,Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast]
  let p₁ := Function.update p 0 (p' 0)
  let p₂ := Function.update p₁ 1 (p' 1)
  have e₀ : Function.update p 0 (p 0) = p := Function.update_eq_self _ _
  have e₁ : Function.update p₁ 1 (p 1) = p₁ := by
    have : p₁ 1 = p 1 := by simp [p₁]
    rw [← this]
    exact Function.update_eq_self _ _
  have e₂ : Function.update p₂ 2 (p 2) = p₂ := by
    have : p₂ 2 = p 2 := by simp [p₂,p₁]
    rw [← this]
    exact Function.update_eq_self _ _
  have e₃ : Function.update p₂ 2 (p' 2) = p' := by
    ext i
    fin_cases i <;> simp [p₂,p₁]
  have h₀ := line p 0 (p 0) (p' 0)
  have h₁ := line p₁ 1 (p 1) (p' 1)
  have h₂ := line p₂ 2 (p 2) (p' 2)
  rw [e₀] at h₀
  rw [e₁] at h₁
  rw [e₂,e₃] at h₂
  rw [Fin.sum_univ_three]
  have k₁ := norm_sub_le_norm_sub_add_norm_sub (K p) (K p₁) (K p')
  have k₂ := norm_sub_le_norm_sub_add_norm_sub (K p₁) (K p₂) (K p')
  change ‖K p-K p₁‖ ≤ _ at h₀
  change ‖K p₁-K p₂‖ ≤ _ at h₁
  linarith

/-- A bounded kernel with distances at most `R`. Unit steps change it by at most `ν` where all distances are at least `q`. -/
structure Tame (K : (Fin 3 → ℤ) → ℂ) (k ν : ℝ) (x₀ : ℤ) (a R q : ℕ) : Prop where
  norm : ∀ p, ‖K p‖ ≤ k
  step : ∀ p s, (∀ u v, u ≠ v → (q:ℤ) ≤ |p u-p v|) → ‖K (bump p s)-K p‖ ≤ ν
  region : ∀ p, K p ≠ 0 → Region x₀ a R R p
  nonneg : 0 ≤ ν

variable {K : (Fin 3 → ℤ) → ℂ} {k ν : ℝ} {x₀ : ℤ} {a R q₀ : ℕ}

theorem Tame.cut_steps (h : Tame K k ν x₀ a R q₀) (hq₀ : 0 < q₀) (hq : q₀ ≤ q) (p : Fin 3 → ℤ) (s : Fin 3) : ‖K (bump p s)*cut q (bump p s)-K p*cut q p‖ ≤ ν+3*k*(q:ℝ)⁻¹ := by
  have hk : 0 ≤ k := (norm_nonneg _).trans (h.norm 0)
  have h₁ : ‖K (bump p s)*((cut q (bump p s)-cut q p:ℝ):ℂ)‖ ≤ 3*k*(q:ℝ)⁻¹ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (h.norm _) (cut_step q (bump_close p s)) (abs_nonneg _) hk).trans_eq (by ring)
  have e : K (bump p s)*cut q (bump p s)-K p*cut q p = (K (bump p s)-K p)*cut q p+K (bump p s)*((cut q (bump p s)-cut q p:ℝ):ℂ) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₁)
  by_cases h₀ : cut q p = 0
  · rw [h₀,Complex.ofReal_zero,mul_zero,norm_zero]
    exact h.nonneg
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cut_mem q p).1]
    refine (mul_le_mul (h.step p s fun u v huv => ?_) (cut_mem q p).2 (cut_mem q p).1 h.nonneg).trans_eq (mul_one _)
    have := cut_support (by omega) h₀ u v huv
    omega

/-- The part of a kernel at distances of order `q`. -/
def band (K : (Fin 3 → ℤ) → ℂ) (q : ℕ) (p : Fin 3 → ℤ) : ℂ := K p*cut q p-K p*cut (2*q) p

theorem Tame.band (h : Tame K k ν x₀ a R q₀) (hq₀ : 0 < q₀) (hq : q₀ ≤ q) : Smooth3 (band K q) k (2*ν+6*k*(q:ℝ)⁻¹) x₀ a (4*q) R q := by
  have hk : 0 ≤ k := (norm_nonneg _).trans (h.norm 0)
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hc (p : Fin 3 → ℤ) : cut q p = 0 → cut (2*q) p = 0 := fun h₀ => by
    by_contra h₁
    have h₂ := cut_support (by omega) h₁
    refine absurd h₀ ?_
    unfold cut
    rw [gap_one (by have := h₂ 0 1 (by decide); push_cast at this; omega),gap_one (by have := h₂ 0 2 (by decide); push_cast at this; omega),gap_one (by have := h₂ 1 2 (by decide); push_cast at this; omega)]
    norm_num
  have e (p : Fin 3 → ℤ) : ThermalOrder.band K q p = K p*((cut q p-cut (2*q) p:ℝ):ℂ) := by unfold ThermalOrder.band; push_cast; ring
  refine ⟨fun p => ?_,slope_steps fun p s => ?_,fun p hp => ?_,fun p hp u v huv => ?_,by have := h.nonneg; positivity⟩
  · rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul (h.norm p) (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _) hk).trans_eq (mul_one _) <;> linarith [(cut_mem q p).1,(cut_mem q p).2,(cut_mem (2*q) p).1,(cut_mem (2*q) p).2]
  · have h₁ := h.cut_steps hq₀ hq p s
    have h₂ := h.cut_steps hq₀ (show q₀ ≤ 2*q by omega) p s
    have h₃ : ((2*q:ℕ):ℝ)⁻¹ ≤ (q:ℝ)⁻¹ := inv_anti₀ hq' (by push_cast; linarith)
    unfold ThermalOrder.band
    calc _ = ‖(K (bump p s)*cut q (bump p s)-K p*cut q p)-(K (bump p s)*cut (2*q) (bump p s)-K p*cut (2*q) p)‖ := by congr 1; ring
      _ ≤ (ν+3*k*(q:ℝ)⁻¹)+(ν+3*k*(q:ℝ)⁻¹) := (norm_sub_le _ _).trans (add_le_add h₁ (h₂.trans (by gcongr)))
      _ = _ := by ring
  · rw [e] at hp
    obtain ⟨h₁,h₂,h₃,-⟩ := h.region p (left_ne_zero_of_mul hp)
    refine ⟨h₁,h₂,h₃,?_⟩
    have h₄ : cut (2*q) p ≠ 1 := fun h₅ => by
      have h₆ : cut q p = 1 := by
        have h₇ := cut_support (q:=2*q) (by omega) (by rw [h₅]; exact one_ne_zero)
        unfold cut
        rw [gap_one (by have := h₇ 0 1 (by decide); push_cast at this; omega),gap_one (by have := h₇ 0 2 (by decide); push_cast at this; omega),gap_one (by have := h₇ 1 2 (by decide); push_cast at this; omega)]
        norm_num
      exact hp (by rw [h₅,h₆,sub_self,Complex.ofReal_zero,mul_zero])
    have := cut_one h₄
    push_cast at this ⊢
    refine this.imp (fun h => by linarith) (Or.imp (fun h => by linarith) fun h => by linarith)
  · rw [e] at hp
    have h₁ : cut q p ≠ 0 := fun h₀ => hp (by rw [h₀,hc p h₀,sub_self,Complex.ofReal_zero,mul_zero])
    exact (cut_support (by omega) h₁ u v huv).le

theorem Tame.top (h : Tame K k ν x₀ a R q₀) (hq₀ : 0 < q₀) (hq : q₀ ≤ q) : Smooth3 (fun p => K p*cut q p) k (2*ν+6*k*(q:ℝ)⁻¹) x₀ a R R q := by
  have hk : 0 ≤ k := (norm_nonneg _).trans (h.norm 0)
  have hν := h.nonneg
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  refine ⟨fun p => ?_,slope_steps fun p s => (h.cut_steps hq₀ hq p s).trans ?_,fun p hp => h.region p (left_ne_zero_of_mul hp),fun p hp u v huv => ?_,by positivity⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cut_mem q p).1]
    exact (mul_le_mul (h.norm p) (cut_mem q p).2 (cut_mem q p).1 hk).trans_eq (mul_one _)
  · have : 0 ≤ k*(q:ℝ)⁻¹ := by positivity
    linarith
  · exact (cut_support (by omega) (fun h₀ => right_ne_zero_of_mul hp (by rw [h₀,Complex.ofReal_zero])) u v huv).le

/-- The kernel away from coinciding positions is a sum over dyadic bands. -/
theorem band_sum (K : (Fin 3 → ℤ) → ℂ) (q J : ℕ) (p : Fin 3 → ℤ) : K p*cut q p = ∑ i ∈ range J, ThermalOrder.band K (2^i*q) p+K p*cut (2^J*q) p := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih,sum_range_succ,ThermalOrder.band,← mul_assoc,← pow_succ']
    ring

end Kpz.ThermalOrder
