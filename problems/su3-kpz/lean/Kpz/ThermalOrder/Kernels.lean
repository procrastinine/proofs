import Kpz.ThermalOrder.Nearby
import Kpz.ThermalOrder.Cuts

/-!
# Averages over the size of the cutoff

The coefficients of the products of three separated operators have jumps. An average over the size of the cutoff turns them into slowly varying functions, except where two of the three positions are close.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Finset

variable {r : ℕ}

/-- The average over the sizes between `r` and `2r`. -/
def avg {M : Type*} [AddCommMonoid M] [Module ℂ M] (r : ℕ) (f : ℕ → M) : M := (r:ℂ)⁻¹•∑ R ∈ Ico r (2*r), f R

theorem avg_bound (hr : 0 < r) (f : ℕ → ℂ) {g : ℕ → ℝ} {t : ℝ} (h : ∀ R, r ≤ R → R < 2*r → ‖f R‖ ≤ g R) (hg : ∑ R ∈ Ico r (2*r), g R ≤ r*t) : ‖avg r f‖ ≤ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [avg,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ hr']
  exact (norm_sum_le_of_le _ fun R hR => h R (mem_Ico.mp hR).1 (mem_Ico.mp hR).2).trans hg

theorem avg_const (hr : 0 < r) (f : ℕ → ℂ) {t : ℝ} (h : ∀ R, r ≤ R → R < 2*r → ‖f R‖ ≤ t) : ‖avg r f‖ ≤ t :=
  avg_bound hr f h (by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*r-r = r by omega])

theorem avg_ne {f : ℕ → ℂ} (h : avg r f ≠ 0) : ∃ R, r ≤ R ∧ R < 2*r ∧ f R ≠ 0 := by
  obtain ⟨R,hR,hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact ⟨R,(mem_Ico.mp hR).1,(mem_Ico.mp hR).2,hne⟩

theorem avg_sub (f g : ℕ → ℂ) : avg r f-avg r g = avg r fun R => f R-g R := by
  unfold avg
  rw [← smul_sub,sum_sub_distrib]

/-- A given number is a given multiple of at most one size. -/
theorem jump (hr : 0 < r) (z c : ℤ) (hc : c ≠ 0) : ∑ R ∈ Ico r (2*r), (if z = c*R then (R:ℝ)⁻¹ else 0) ≤ (r:ℝ)⁻¹ := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  by_cases h : ∃ R ∈ Ico r (2*r), z = c*R
  · obtain ⟨R,hR,rfl⟩ := h
    rw [sum_eq_single R (fun R' _ hne => ite_eq_right fun he => hne (by exact_mod_cast (mul_left_cancel₀ hc he).symm)) fun h => (h hR).elim,ite_eq_left rfl]
    exact inv_anti₀ hr' (by exact_mod_cast (mem_Ico.mp hR).1)
  · push Not at h
    rw [sum_eq_zero fun R hR => ite_eq_right (h R hR)]
    positivity

variable {R t : ℕ}

theorem level_mid (hR : 0 < R) {x : ℤ} (h₁ : t ≤ |x|) (h₂ : |x| ≤ t+R) : cutoff R t x = (((t:ℝ)+R-|(x:ℝ)|)/R:ℝ) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h₁' : (t:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast h₁
  have h₂' : |(x:ℝ)| ≤ t+R := by exact_mod_cast h₂
  rw [cutoff,level,min_eq_right ((div_le_one hR').mpr (by linarith)),max_eq_right (div_nonneg (by linarith) hR'.le)]

/-- The change of the cutoff between neighbouring positions. -/
theorem change_value (hR : 0 < R) (s : ℤ) : change (cutoff R t) s = if t ≤ s ∧ s < t+R then (R:ℂ)⁻¹ else if -(t+R:ℤ) ≤ s ∧ s < -t then -(R:ℂ)⁻¹ else 0 := by
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold change
  by_cases h₁ : t ≤ s ∧ s < t+R
  · have a₁ : |s| = s := abs_of_nonneg (by omega)
    have a₂ : |s+1| = s+1 := abs_of_nonneg (by omega)
    have b₁ : |(s:ℝ)| = s := abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ s))
    have b₂ : |((s+1:ℤ):ℝ)| = s+1 := by rw [abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ s+1))]; push_cast; rfl
    rw [ite_eq_left h₁,level_mid hR (by omega) (by omega),level_mid hR (by omega) (by omega),b₁,b₂,← Complex.ofReal_sub,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    congr 1
    field_simp
    ring
  · rw [ite_eq_right h₁]
    by_cases h₂ : -(t+R:ℤ) ≤ s ∧ s < -t
    · have a₁ : |s| = -s := abs_of_nonpos (by omega)
      have a₂ : |s+1| = -(s+1) := abs_of_nonpos (by omega)
      have b₁ : |(s:ℝ)| = -s := abs_of_nonpos (by exact_mod_cast (by omega : s ≤ 0))
      have b₂ : |((s+1:ℤ):ℝ)| = -(s+1) := by rw [abs_of_nonpos (by exact_mod_cast (by omega : s+1 ≤ 0))]; push_cast; rfl
      rw [ite_eq_left h₂,level_mid hR (by omega) (by omega),level_mid hR (by omega) (by omega),b₁,b₂,← Complex.ofReal_sub,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_neg]
      congr 1
      field_simp
      ring
    · rw [ite_eq_right h₂]
      by_contra hc
      obtain ⟨h₃,h₄⟩ := change_support hR hc
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs] at h₃ h₄
        have : s = t+R := by omega
        refine hc ?_
        rw [cutoff_zero (by rw [abs_of_nonneg hs]; omega),cutoff_zero (by rw [abs_of_nonneg (by omega)]; omega),sub_self]
      · rw [abs_of_neg hs] at h₃ h₄
        have : s = -t := by omega
        refine hc ?_
        rw [cutoff_one hR (by rw [abs_of_neg hs]; omega),cutoff_one hR (by rw [abs_of_nonpos (by omega)]; omega),sub_self]

theorem drop_value (hR : 0 < R) (s : ℤ) : drop (cutoff R t) s = if t ≤ s ∧ s < t+R then (R:ℂ)⁻¹ else 0 := by
  by_cases h : 0 ≤ s
  · rw [drop_eq h,change_value hR]
    split
    · rfl
    · exact ite_eq_right (by omega)
  · rw [drop,ite_eq_right h,ite_eq_right (by omega)]

theorem step_norm (R : ℕ) {P Q : Prop} [Decidable P] [Decidable Q] : ‖(if P then (R:ℂ)⁻¹ else 0)-(if Q then (R:ℂ)⁻¹ else 0)‖ ≤ if P ↔ Q then 0 else (R:ℝ)⁻¹ := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ]

/-- The jumps of the drop. -/
theorem drop_jump (hR : 0 < R) (s : ℤ) : ‖drop (cutoff R R) (s+1)-drop (cutoff R R) s‖ ≤ (if s+1 = 1*R then (R:ℝ)⁻¹ else 0)+if s+1 = 2*R then (R:ℝ)⁻¹ else 0 := by
  have hR' : (0:ℝ) ≤ (R:ℝ)⁻¹ := by positivity
  rw [drop_value hR,drop_value hR]
  refine (step_norm R).trans ?_
  split
  · split <;> split <;> linarith
  · rename_i h
    by_cases h₁ : s+1 = 1*R
    · rw [ite_eq_left h₁]
      split <;> linarith
    · rw [ite_eq_right h₁,ite_eq_left (by omega),zero_add]

/-- The jumps of the change. -/
theorem change_jump (hR : 0 < R) (s : ℤ) : ‖change (cutoff R (3*R)) (s+1)-change (cutoff R (3*R)) s‖ ≤ (if s+1 = 3*R then (R:ℝ)⁻¹ else 0)+(if s+1 = 4*R then (R:ℝ)⁻¹ else 0)+
    ((if s+1 = -3*R then (R:ℝ)⁻¹ else 0)+if s+1 = -4*R then (R:ℝ)⁻¹ else 0) := by
  have hR' : (0:ℝ) ≤ (R:ℝ)⁻¹ := by positivity
  have hR₀ : ‖(R:ℂ)⁻¹‖ = (R:ℝ)⁻¹ := by rw [norm_inv,Complex.norm_natCast]
  have h₀ : 0 ≤ (if s+1 = 3*R then (R:ℝ)⁻¹ else 0)+(if s+1 = 4*R then (R:ℝ)⁻¹ else 0)+((if s+1 = -3*R then (R:ℝ)⁻¹ else 0)+if s+1 = -4*R then (R:ℝ)⁻¹ else 0) := by
    split <;> split <;> split <;> split <;> linarith
  have h₁ (h : s+1 = 3*R ∨ s+1 = 4*R ∨ s+1 = -3*R ∨ s+1 = -4*R) : (R:ℝ)⁻¹ ≤ (if s+1 = 3*R then (R:ℝ)⁻¹ else 0)+(if s+1 = 4*R then (R:ℝ)⁻¹ else 0)+((if s+1 = -3*R then (R:ℝ)⁻¹ else 0)+if s+1 = -4*R then (R:ℝ)⁻¹ else 0) := by
    split <;> split <;> split <;> split <;> first | linarith | omega
  rw [change_value hR,change_value hR]
  generalize (if s+1 = 3*R then (R:ℝ)⁻¹ else 0)+(if s+1 = 4*R then (R:ℝ)⁻¹ else 0)+((if s+1 = -3*R then (R:ℝ)⁻¹ else 0)+if s+1 = -4*R then (R:ℝ)⁻¹ else 0) = T at h₀ h₁ ⊢
  push_cast
  split <;> split <;> (try split) <;> (try split) <;> first
    | (simp only [sub_self,norm_zero]; exact h₀)
    | omega
    | (simp only [sub_zero,zero_sub,norm_neg,hR₀]; exact h₁ (by omega))

/-- A function of two differences of positions that varies slowly except at one value of the first difference. -/
structure Profile (k : ℤ → ℤ → ℂ) (k₀ k₁ : ℝ) (s₀ S : ℕ) : Prop where
  norm : ∀ r s, ‖k r s‖ ≤ k₀
  right : ∀ r s : ℤ, r+1 ≠ s₀ → ‖k (r+1) s-k r s‖ ≤ k₁
  third : ∀ r s, ‖k r (s+1)-k r s‖ ≤ k₁
  support : ∀ r s, k r s ≠ 0 → (s₀ ≤ r ∧ r ≤ S) ∧ |s| ≤ S

/-- The average of a product. -/
theorem Profile.average (hr : 0 < r) {a b : ℕ → ℤ → ℂ} {a₀ b₀ a₁ b₁ : ℝ} {s₀ S : ℕ} (hb₀ : 0 ≤ b₀) (ha₀ : 0 ≤ a₀) (ha : ∀ R, r ≤ R → R < 2*r → (∀ x, ‖a R x‖ ≤ a₀) ∧ ∀ x, a R x ≠ 0 → s₀ ≤ x ∧ x ≤ S)
    (hb : ∀ R, r ≤ R → R < 2*r → (∀ x, ‖b R x‖ ≤ b₀) ∧ ∀ x, b R x ≠ 0 → |x| ≤ S) (ja : ∀ x : ℤ, x+1 ≠ s₀ → ∑ R ∈ Ico r (2*r), ‖a R (x+1)-a R x‖ ≤ r*a₁) (jb : ∀ x : ℤ, ∑ R ∈ Ico r (2*r), ‖b R (x+1)-b R x‖ ≤ r*b₁) :
    Profile (fun x y => avg r fun R => a R x*b R y) (a₀*b₀) (max (a₁*b₀) (a₀*b₁)) s₀ S := by
  refine ⟨fun x y => avg_const hr _ fun R h₁ h₂ => ?_,fun x y hx => ?_,fun x y => ?_,fun x y h => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ((ha R h₁ h₂).1 x) ((hb R h₁ h₂).1 y) (norm_nonneg _) ha₀
  · rw [avg_sub]
    refine (avg_bound hr _ (g:=fun R => ‖a R (x+1)-a R x‖*b₀) (fun R h₁ h₂ => ?_) ?_).trans (le_max_left _ _)
    · rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left ((hb R h₁ h₂).1 y) (norm_nonneg _)
    · rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ja x hx) hb₀
  · rw [avg_sub]
    refine (avg_bound hr _ (g:=fun R => a₀*‖b R (y+1)-b R y‖) (fun R h₁ h₂ => ?_) ?_).trans (le_max_right _ _)
    · rw [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right ((ha R h₁ h₂).1 x) (norm_nonneg _)
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (jb y) ha₀).trans_eq (by ring)
  · obtain ⟨R,h₁,h₂,hne⟩ := avg_ne h
    exact ⟨(ha R h₁ h₂).2 x (left_ne_zero_of_mul hne),(hb R h₁ h₂).2 y (right_ne_zero_of_mul hne)⟩

theorem sum_const_le (hr : 0 < r) (f : ℕ → ℝ) {t : ℝ} (h : ∀ R, r ≤ R → R < 2*r → f R ≤ t) : ∑ R ∈ Ico r (2*r), f R ≤ r*t := by
  refine (sum_le_sum fun R hR => h R (mem_Ico.mp hR).1 (mem_Ico.mp hR).2).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show 2*r-r = r by omega]

/-- The kernels in the time derivative, averaged over the size. The last one belongs to the term with the gradient of the weights. -/
def smoothKernel (L r : ℕ) : Fin 4 → ℤ → ℤ → ℂ := ![fun x y => avg r fun R => drop (cutoff R R) (x-1)*cutoff R (3*R) y,fun x y => avg r fun R => drop (cutoff R R) x*cutoff R (3*R) y,
  fun x y => avg r fun R => long L R x*change (cutoff R (3*R)) y,fun x y => avg r fun R => long L R x*cutoff R (3*R) (y+1)]

/-- The size of the averaged kernels. -/
def kernelSize (r : ℕ) (i : Fin 4) : ℝ := if i = 3 then 1 else (r:ℝ)⁻¹

theorem long_step (L R : ℕ) (hL : 0 < L) (x : ℤ) (h : x+1 ≠ (18*L:ℕ)) : ‖long L R (x+1)-long L R x‖ ≤ (R:ℝ)⁻¹ := by
  unfold long longPart positive
  by_cases h₁ : ((18*L:ℕ):ℤ) ≤ x
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left h₁,ite_eq_left (by omega),norm_sub_rev]
    exact cutoff_step R R x
  · rw [ite_eq_right (by omega),ite_eq_right h₁,sub_self,norm_zero]
    positivity

theorem cutoff_step' (R t : ℕ) (x : ℤ) : ‖cutoff R t (x+1)-cutoff R t x‖ ≤ (R:ℝ)⁻¹ := by
  rw [norm_sub_rev]
  exact cutoff_step R t x

theorem smooth_kernel {L : ℕ} (hL : 0 < L) (hr : 200*L ≤ r) (i : Fin 4) : Profile (smoothKernel L r i) (kernelSize r i) (4*(r:ℝ)⁻¹*kernelSize r i) (18*L) (8*r+1) := by
  have hr₀ : 0 < r := by omega
  have hr' : (0:ℝ) < r := by exact_mod_cast hr₀
  have hr₁ : 0 ≤ (r:ℝ)⁻¹ := by positivity
  have hr₂ := mul_nonneg hr₁ hr₁
  have z₀ : kernelSize r 0 = (r:ℝ)⁻¹ := ite_eq_right (by decide)
  have z₁ : kernelSize r 1 = (r:ℝ)⁻¹ := ite_eq_right (by decide)
  have z₂ : kernelSize r 2 = (r:ℝ)⁻¹ := ite_eq_right (by decide)
  have z₃ : kernelSize r 3 = 1 := ite_eq_left rfl
  have inv {R : ℕ} (h : r ≤ R) : (R:ℝ)⁻¹ ≤ (r:ℝ)⁻¹ := inv_anti₀ hr' (by exact_mod_cast h)
  have lift {k : ℤ → ℤ → ℂ} {k₀ k₁ k₁' : ℝ} (h : Profile k k₀ k₁ (18*L) (8*r+1)) (h' : k₁ ≤ k₁') : Profile k k₀ k₁' (18*L) (8*r+1) :=
    ⟨h.norm,fun x y hx => (h.right x y hx).trans h',fun x y => (h.third x y).trans h',h.support⟩
  have cut₀ (R : ℕ) (h₁ : r ≤ R) (h₂ : R < 2*r) : (∀ x, ‖cutoff R (3*R) x‖ ≤ 1) ∧ ∀ x, cutoff R (3*R) x ≠ 0 → |x| ≤ (8*r+1:ℕ) := ⟨cutoff_norm R _,fun x hx => by
    by_contra hc
    exact hx (cutoff_zero (by push_cast at hc ⊢; omega))⟩
  have cut₁ (x : ℤ) : ∑ R ∈ Ico r (2*r), ‖cutoff R (3*R) (x+1)-cutoff R (3*R) x‖ ≤ r*(r:ℝ)⁻¹ := sum_const_le hr₀ _ fun R h₁ _ => (cutoff_step' R _ x).trans (inv h₁)
  have drop₁ (x : ℤ) : ∑ R ∈ Ico r (2*r), ‖drop (cutoff R R) (x+1)-drop (cutoff R R) x‖ ≤ r*(2*(r:ℝ)⁻¹*(r:ℝ)⁻¹) := by
    refine (sum_le_sum fun R hR => drop_jump (by have := (mem_Ico.mp hR).1; omega) x).trans ?_
    rw [sum_add_distrib]
    have h₁ := jump hr₀ (x+1) 1 (by norm_num)
    have h₂ := jump hr₀ (x+1) 2 (by norm_num)
    refine (add_le_add h₁ h₂).trans_eq ?_
    field_simp
    ring
  have long₀ (R : ℕ) (h₁ : r ≤ R) (h₂ : R < 2*r) : (∀ x, ‖long L R x‖ ≤ 1) ∧ ∀ x, long L R x ≠ 0 → ((18*L:ℕ):ℤ) ≤ x ∧ x ≤ (8*r+1:ℕ) := ⟨(Window.cutoff_parts R L).2.2,fun x hx => by
    have := (Window.cutoff_parts R L).2.1 x hx
    push_cast
    omega⟩
  have long₁ (x : ℤ) (hx : x+1 ≠ (18*L:ℕ)) : ∑ R ∈ Ico r (2*r), ‖long L R (x+1)-long L R x‖ ≤ r*(r:ℝ)⁻¹ := sum_const_le hr₀ _ fun R h₁ _ => (long_step L R hL x hx).trans (inv h₁)
  have change₀ (R : ℕ) (h₁ : r ≤ R) (h₂ : R < 2*r) : (∀ x, ‖change (cutoff R (3*R)) x‖ ≤ (r:ℝ)⁻¹) ∧ ∀ x, change (cutoff R (3*R)) x ≠ 0 → |x| ≤ (8*r+1:ℕ) := ⟨fun x => (change_norm R _ x).trans (inv h₁),fun x hx => by
    have := (change_support (by omega) hx).2
    push_cast at this ⊢
    omega⟩
  have change₁ (x : ℤ) : ∑ R ∈ Ico r (2*r), ‖change (cutoff R (3*R)) (x+1)-change (cutoff R (3*R)) x‖ ≤ r*(4*(r:ℝ)⁻¹*(r:ℝ)⁻¹) := by
    refine (sum_le_sum fun R hR => change_jump (by have := (mem_Ico.mp hR).1; omega) x).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    have h₁ := jump hr₀ (x+1) 3 (by norm_num)
    have h₂ := jump hr₀ (x+1) 4 (by norm_num)
    have h₃ := jump hr₀ (x+1) (-3) (by norm_num)
    have h₄ := jump hr₀ (x+1) (-4) (by norm_num)
    refine (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans_eq ?_
    field_simp
    ring
  fin_cases i
  · have k := Profile.average (s₀:=18*L) (S:=8*r+1) hr₀ (a:=fun R x => drop (cutoff R R) (x-1)) (b:=fun R y => cutoff R (3*R) y) zero_le_one hr₁ (fun R h₁ h₂ => ⟨fun x => (drop_norm R R _).trans (inv h₁),fun x hx => by
      have := drop_support (by omega) hx
      push_cast
      omega⟩) cut₀ (fun x _ => by have := drop₁ (x-1); simpa only [sub_add_cancel,add_sub_cancel_right] using this) cut₁
    simp only [mul_one] at k
    change Profile _ (kernelSize r 0) (4*(r:ℝ)⁻¹*kernelSize r 0) _ _
    rw [z₀]
    exact lift k (max_le (by linarith) (by linarith))
  · have k := Profile.average (s₀:=18*L) (S:=8*r+1) hr₀ (a:=fun R x => drop (cutoff R R) x) (b:=fun R y => cutoff R (3*R) y) zero_le_one hr₁ (fun R h₁ h₂ => ⟨fun x => (drop_norm R R _).trans (inv h₁),fun x hx => by
      have := drop_support (by omega) hx
      push_cast
      omega⟩) cut₀ (fun x _ => drop₁ x) cut₁
    simp only [mul_one] at k
    change Profile _ (kernelSize r 1) (4*(r:ℝ)⁻¹*kernelSize r 1) _ _
    rw [z₁]
    exact lift k (max_le (by linarith) (by linarith))
  · have k := Profile.average (s₀:=18*L) (S:=8*r+1) hr₀ (a:=fun R x => long L R x) (b:=fun R y => change (cutoff R (3*R)) y) hr₁ zero_le_one long₀ change₀ long₁ change₁
    simp only [one_mul] at k
    change Profile _ (kernelSize r 2) (4*(r:ℝ)⁻¹*kernelSize r 2) _ _
    rw [z₂]
    exact lift k (max_le (by linarith) (by linarith))
  · have k := Profile.average (s₀:=18*L) (S:=8*r+1) hr₀ (a:=fun R x => long L R x) (b:=fun R y => cutoff R (3*R) (y+1)) zero_le_one zero_le_one long₀ (fun R h₁ h₂ => ⟨fun y => cutoff_norm R _ _,fun y hy => by
      by_contra hc
      refine hy (cutoff_zero ?_)
      have := abs_sub_abs_le_abs_sub y (-1)
      rw [abs_neg,abs_one,sub_neg_eq_add] at this
      push_cast at hc ⊢
      omega⟩) long₁ (fun y => cut₁ (y+1))
    simp only [mul_one,one_mul,max_self] at k
    change Profile _ (kernelSize r 3) (4*(r:ℝ)⁻¹*kernelSize r 3) _ _
    rw [z₃]
    exact lift k (by linarith)

/-- Two of the positions are at a large distance. -/
theorem kernel_wide {L : ℕ} (hr : 0 < r) (i : Fin 4) (hi : i ≠ 3) {x y : ℤ} (h : smoothKernel L r i x y ≠ 0) : (r:ℤ) ≤ |x| ∨ (r:ℤ) ≤ |y| := by
  fin_cases i
  · obtain ⟨R,h₁,h₂,hne⟩ := avg_ne h
    have := drop_support (by omega) (left_ne_zero_of_mul hne)
    exact .inl ((by omega : (r:ℤ) ≤ x).trans (le_abs_self x))
  · obtain ⟨R,h₁,h₂,hne⟩ := avg_ne h
    have := drop_support (by omega) (left_ne_zero_of_mul hne)
    exact .inl ((by omega : (r:ℤ) ≤ x).trans (le_abs_self x))
  · obtain ⟨R,h₁,h₂,hne⟩ := avg_ne h
    have := (change_support (by omega) (right_ne_zero_of_mul hne)).1
    push_cast at this
    exact .inr (by omega)
  · exact (hi rfl).elim

end Kpz.ThermalOrder
