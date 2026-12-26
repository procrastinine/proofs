import Kpz.ThermalOrder.Reach
import Kpz.ThermalOrder.Ends

/-!
# Primitives of the current on a block

The total current on a block of `h` sites is the time derivative of a local operator, up to an error whose mean square is a small multiple of `h`. The operator and the error act near the block.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {q : One d}

/-- The time derivative enlarges the support to the right by one site. -/
theorem dot_right {a : ℝ} {X : Obs d (n+1)} (h : Avoid (fun i => a < (i.val:ℝ)) X) : Avoid (fun i => a+1 < (i.val:ℝ)) (dot (η.HZ 0 (n+1)) X) := by
  rw [bonds_place,dot_bonds]
  refine Avoid.sum _ _ fun j _ => ?_
  by_cases hj : a < j
  · rw [dot_commute]
    · exact Avoid.zero
    · exact (commute_separate (p:=j) (h.mono fun i hi => hj.trans_le (by exact_mod_cast hi)) (place_after η.h n j)).symm
  · have h₁ : Avoid (fun i => a+1 < (i.val:ℝ)) (placeAt η.h n j) := (place_before η.h n j).mono fun i hi => by
      have : (j:ℝ)+1 < i.val := by linarith [not_lt.mp hj]
      have : j+1 < i.val := by exact_mod_cast this
      omega
    have h₂ : Avoid (fun i => a+1 < (i.val:ℝ)) X := h.mono fun i hi => by linarith
    exact ((h₁.mul h₂).sub (h₂.mul h₁)).smul _

/-- The time derivative enlarges the support to the left by one site. -/
theorem dot_left {a : ℝ} {X : Obs d (n+1)} (h : Avoid (fun i => (i.val:ℝ) < a) X) : Avoid (fun i => (i.val:ℝ) < a-1) (dot (η.HZ 0 (n+1)) X) := by
  rw [bonds_place,dot_bonds]
  refine Avoid.sum _ _ fun j _ => ?_
  by_cases hj : (j:ℝ)+1 < a
  · rw [dot_commute]
    · exact Avoid.zero
    · refine commute_separate (p:=j+2) (place_before η.h n j) (h.mono fun i hi => ?_)
      have : (i.val:ℝ)+1 ≤ (j:ℝ)+2 := by exact_mod_cast hi
      linarith
  · have h₁ : Avoid (fun i => (i.val:ℝ) < a-1) (placeAt η.h n j) := (place_after η.h n j).mono fun i hi => by
      have : (i.val:ℝ) < j := by linarith [not_lt.mp hj]
      exact_mod_cast this
    have h₂ : Avoid (fun i => (i.val:ℝ) < a-1) X := h.mono fun i hi => by linarith
    exact ((h₁.mul h₂).sub (h₂.mul h₁)).smul _

theorem energy_norm (η : Bond d) (n : ℕ) : ‖η.HZ 0 (n+1)‖ ≤ n*‖η.h‖ := by
  have h : ∀ j ∈ Ico 0 n, ‖placeAt η.h n (j:ℤ)‖ ≤ ‖η.h‖ := fun j _ => placeAt_norm η.h n j
  rw [bonds_place]
  refine (norm_sum_le_of_le _ h).trans_eq ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_zero]

theorem dot_norm (η : Bond d) (X : Obs d (n+1)) : ‖dot (η.HZ 0 (n+1)) X‖ ≤ 2*(n*‖η.h‖)*‖X‖ := by
  have e : dot (η.HZ 0 (n+1)) X = Complex.I•(η.HZ 0 (n+1)*X-X*η.HZ 0 (n+1)) := rfl
  rw [e,norm_smul,Complex.norm_I,one_mul]
  have h := energy_norm η n
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (norm_mul_le (η.HZ 0 (n+1)) X).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h₂ := (norm_mul_le X (η.HZ 0 (n+1))).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  linarith

/-- A primitive of the current on the block of `h` sites that begins at `x`. The numbers `S` and `e` bound the fluctuations of the primitive and of the error, and `N` bounds the operator norms. -/
structure Primitive (η : Bond d) (β : ℝ) (ψ q : One d) (n h : ℕ) (x : ℤ) (S e N : ℝ) (W E : Obs d (n+1)) : Prop where
  flow : dot (η.HZ 0 (n+1)) W = ∑ y ∈ Ico x (x+h), placeAt (η.jcur2 q) n y+E
  mean : gibbs (fieldEnergy η β ψ n) 1 W = 0
  error_mean : gibbs (fieldEnergy η β ψ n) 1 E = 0
  size : deviation (fieldEnergy η β ψ n) 1 W ≤ S
  error : deviation (fieldEnergy η β ψ n) 1 E ≤ e
  right : Avoid (fun i => (x:ℝ)+2*h < (i.val:ℝ)) W
  left : Avoid (fun i => (i.val:ℝ) < x-h) W
  error_right : Avoid (fun i => (x:ℝ)+3*h < (i.val:ℝ)) E
  error_left : Avoid (fun i => (i.val:ℝ) < x-2*h) E
  norm : ‖W‖ ≤ N
  error_norm : ‖E‖ ≤ N

theorem Smooth.blocks (hψ : Admissible η ψ) (hq : Smooth η β ψ q) (hc : η.Conserves q) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ (n : ℕ) (x : ℤ), n ≤ h^k → h ≤ x → x+2*h ≤ n → ∃ W E : Obs d (n+1), Primitive η β ψ q n h x (ε*h) (ε*√(h:ℝ)) ((h:ℝ)^(3*k+3)) W E := by
  have hlarge : ∀ᶠ h : ℕ in atTop, 4+4*‖η.h‖+‖η.jcur2 q‖ ≤ (h:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hq k 0 (min ε 1) 2 (by positivity) (by norm_num),hlarge,eventually_ge_atTop 1] with h hh hl h₁ n x hn hx hx'
  have hH := hψ.exponent β n
  have h₀ : (1:ℝ) ≤ h := by exact_mod_cast h₁
  let F : ℤ → ℂ := fun y => if y ∈ Ico x (x+h) then 1 else 0
  have hsub : Ico x (x+h) ⊆ box n := fun y hy => by
    have := mem_Ico.mp hy
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcount : ∑ y ∈ box n, ‖F y‖^2 = h := by
    have e (y : ℤ) : ‖F y‖^2 = if y ∈ Ico x (x+h) then (1:ℝ) else 0 := by
      simp only [F]
      split <;> simp
    simp only [e]
    rw [sum_ite_mem,inter_eq_right.mpr hsub,sum_const,Int.card_Ico,nsmul_eq_mul,mul_one]
    simp
  obtain ⟨W,k₁,k₂,k₃,k₄⟩ := hh n F hn (fun y => by simp only [F]; split <;> simp) (fun y hy => by
      have := mem_Ico.mp (by by_contra hc; exact hy (ite_eq_right hc) : y ∈ Ico x (x+h))
      omega) (by rw [hcount]; simp) (fun s => by
      have hp (y : ℤ) : ‖F y-F (y-1)‖^2 ≤ (if y = x then 1 else 0)+if y = x+h then 1 else 0 := by
        simp only [F,mem_Ico]
        by_cases a₁ : y = x
        · rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left a₁,ite_eq_right (by omega)]
          norm_num
        by_cases a₂ : y = x+h
        · rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right a₁,ite_eq_left a₂]
          norm_num
        rw [ite_eq_right a₁,ite_eq_right a₂]
        by_cases a₃ : x ≤ y ∧ y < x+h
        · rw [ite_eq_left a₃,ite_eq_left (by omega)]
          norm_num
        · rw [ite_eq_right a₃,ite_eq_right (by omega)]
          norm_num
      refine (sum_le_sum fun y _ => hp y).trans ?_
      rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',pow_zero,mul_one]
      have a₁ : (if x ∈ s then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
      have a₂ : (if x+h ∈ s then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
      linarith)
  have hJ : ∑ y ∈ box n, F y•placeAt (η.jcur2 q) n y = ∑ y ∈ Ico x (x+h), placeAt (η.jcur2 q) n y := by
    simp only [F,ite_smul,one_smul,zero_smul]
    rw [sum_ite_mem,inter_eq_right.mpr hsub]
  rw [hJ] at k₁
  rw [zero_add,pow_one] at k₁
  rw [zero_add,Real.sqrt_sq (by positivity)] at k₂
  let W' := centered (fieldEnergy η β ψ n) 1 W
  let E := dot (η.HZ 0 (n+1)) W-∑ y ∈ Ico x (x+h), placeAt (η.jcur2 q) n y
  have hdot : dot (η.HZ 0 (n+1)) W' = dot (η.HZ 0 (n+1)) W := dot_centered _ _ _ _
  have hside {P : Fin (n+1) → Prop} (hP : ∀ i, P i → ∀ y, x ≤ y → y < x+h → (h:ℝ) < |(i.val:ℝ)-y|) : Avoid P W := k₃.mono fun i hi y hy => by
    have := mem_Ico.mp (by by_contra hc; exact hy (ite_eq_right hc) : y ∈ Ico x (x+h))
    exact hP i hi y this.1 this.2
  have hr : Avoid (fun i => (x:ℝ)+2*h < (i.val:ℝ)) W := hside fun i hi y _ hy => by
    have : (y:ℝ) < x+h := by exact_mod_cast hy
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hl' : Avoid (fun i => (i.val:ℝ) < x-h) W := hside fun i hi y hy _ => by
    have : (x:ℝ) ≤ y := by exact_mod_cast hy
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hpos : (0:ℝ) < h := by linarith
  have hW : ‖W‖ ≤ (h:ℝ)^(k+1) := k₄.trans (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
  have hJn : ‖∑ y ∈ Ico x (x+h), placeAt (η.jcur2 q) n y‖ ≤ h*‖η.jcur2 q‖ := by
    refine (norm_sum_le_of_le _ fun y _ => placeAt_norm _ _ _).trans_eq ?_
    rw [sum_const,Int.card_Ico,nsmul_eq_mul]
    simp
  have hhn := norm_nonneg η.h
  have hjn := norm_nonneg (η.jcur2 q)
  refine ⟨W',E,⟨by rw [hdot]; simp only [E]; abel,centered_mean hH _,?_,?_,?_,hr.centered _ _,hl'.centered _ _,?_,?_,?_,?_⟩⟩
  · simp only [E]
    rw [gibbs_sub,Kpz.ThermalOrder.dot_mean (hψ.stationary β n).commute,gibbs_sum,sum_eq_zero fun y _ => current_mean hψ hc n y,sub_zero]
  · rw [dev_centered hH]
    exact k₂.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le)
  · exact k₁.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
  · refine ((dot_right hr).mono fun i hi => by linarith).sub (Avoid.sum _ _ fun y hy => Avoid.mono (placeAt_near _ n y) fun i hi => ?_)
    have : (y:ℝ) < x+h := by exact_mod_cast (mem_Ico.mp hy).2
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast
    linarith
  · refine ((dot_left hl').mono fun i hi => by linarith).sub (Avoid.sum _ _ fun y hy => Avoid.mono (placeAt_near _ n y) fun i hi => ?_)
    have : (x:ℝ) ≤ y := by exact_mod_cast (mem_Ico.mp hy).1
    rw [abs_sub_comm]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    push_cast
    linarith
  · refine (centered_norm hH _).trans ?_
    calc _ ≤ (h:ℝ)*(h:ℝ)^(k+1) := mul_le_mul (by linarith) hW (norm_nonneg _) hpos.le
      _ = (h:ℝ)^(k+2) := by ring
      _ ≤ _ := pow_le_pow_right₀ h₀ (by omega)
  · have hn' : (n:ℝ) ≤ (h:ℝ)^k := by exact_mod_cast hn
    have a₁ : ‖dot (η.HZ 0 (n+1)) W‖ ≤ 2*((h:ℝ)^k*‖η.h‖)*(h:ℝ)^(k+1) := (dot_norm η W).trans (by gcongr)
    have a₂ : (1:ℝ) ≤ (h:ℝ)^(2*k) := one_le_pow₀ h₀
    calc _ ≤ 2*((h:ℝ)^k*‖η.h‖)*(h:ℝ)^(k+1)+h*‖η.jcur2 q‖ := (norm_sub_le _ _).trans (add_le_add a₁ hJn)
      _ ≤ (2*‖η.h‖+‖η.jcur2 q‖)*((h:ℝ)^(2*k)*h) := by
        have : h*‖η.jcur2 q‖ ≤ ‖η.jcur2 q‖*((h:ℝ)^(2*k)*h) := by
          calc _ = ‖η.jcur2 q‖*(1*h) := by ring
            _ ≤ _ := by gcongr
        calc _ ≤ 2*((h:ℝ)^k*‖η.h‖)*(h:ℝ)^(k+1)+‖η.jcur2 q‖*((h:ℝ)^(2*k)*h) := by linarith
          _ = _ := by ring
      _ ≤ (h:ℝ)*((h:ℝ)^(2*k)*h) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (h:ℝ)^(2*k+2) := by ring
      _ ≤ _ := pow_le_pow_right₀ h₀ (by omega)

end Kpz.ThermalOrder
