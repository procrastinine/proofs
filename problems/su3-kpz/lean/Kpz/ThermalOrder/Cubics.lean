import Kpz.ThermalOrder.Kernels
import Kpz.ThermalOrder.Shells

/-!
# Products of a current and two charges with averaged kernels

The kernels of the time derivative depend on the first position through the weights and on two differences of positions. Such a product is a time derivative up to an error from the approximate primitives of
currents on short blocks. Triples with two close positions are bounded directly.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

/-- Weights with slowly varying values on an interval. -/
structure Bell (F : ℤ → ℂ) (φ φ' : ℝ) (x₀ : ℤ) (a : ℕ) : Prop where
  norm : ∀ x, ‖F x‖ ≤ φ
  step : ∀ x, ‖F (x+1)-F x‖ ≤ φ'
  support : ∀ x, F x ≠ 0 → x₀ ≤ x ∧ x ≤ x₀+a

/-- The kernel of three positions. -/
def point (F : ℤ → ℂ) (k : ℤ → ℤ → ℂ) (p : Fin 3 → ℤ) : ℂ := F (p 0)*k (p 1-p 0) (p 2-p 0)

variable {F : ℤ → ℂ} {k : ℤ → ℤ → ℂ} {φ φ' k₀ k₁ : ℝ} {x₀ : ℤ} {a s₀ S R q : ℕ}

theorem Bell.tame (hF : Bell F φ φ' x₀ a) (hk : Profile k k₀ k₁ s₀ S) (hS : S ≤ R) (hq : s₀+2 ≤ q) : Tame (point F k) (φ*k₀) (φ'*k₀+2*φ*k₁) x₀ a R q := by
  have hφ : 0 ≤ φ := (norm_nonneg _).trans (hF.norm 0)
  have hφ' : 0 ≤ φ' := (norm_nonneg _).trans (hF.step 0)
  have hk₀ : 0 ≤ k₀ := (norm_nonneg _).trans (hk.norm 0 0)
  have hk₁ : 0 ≤ k₁ := (norm_nonneg _).trans (hk.third 0 0)
  refine ⟨fun p => ?_,fun p s hp => ?_,fun p hp => ?_,by positivity⟩
  · rw [point,norm_mul]
    exact mul_le_mul (hF.norm _) (hk.norm _ _) (norm_nonneg _) hφ
  · have h₁ : (q:ℤ) ≤ |p 1-p 0| := hp 1 0 (by decide)
    have h₂ (u : ℤ) (hu : u = p 1-p 0 ∨ u = p 1-p 0-1) : u+1 ≠ s₀ := by
      intro hc
      rcases le_total 0 (p 1-p 0) with h | h
      · rw [abs_of_nonneg h] at h₁
        omega
      · rw [abs_of_nonpos h] at h₁
        omega
    have small : φ*k₁ ≤ φ'*k₀+2*φ*k₁ := by
      have : 0 ≤ φ*k₁ := by positivity
      have : 0 ≤ φ'*k₀ := by positivity
      linarith
    fin_cases s
    · have e : point F k (bump p 0)-point F k p = (F (p 0+1)-F (p 0))*k (p 1-p 0-1) (p 2-p 0-1)-F (p 0)*((k (p 1-p 0) (p 2-p 0)-k (p 1-p 0-1) (p 2-p 0))+(k (p 1-p 0-1) (p 2-p 0)-k (p 1-p 0-1) (p 2-p 0-1))) := by
        unfold point bump
        rw [Function.update_self,Function.update_of_ne (by decide),Function.update_of_ne (by decide),← sub_sub,← sub_sub]
        ring
      change ‖point F k (bump p 0)-point F k p‖ ≤ _
      rw [e]
      have a₁ := hk.right (p 1-p 0-1) (p 2-p 0) (h₂ _ (.inr rfl))
      have a₂ := hk.third (p 1-p 0-1) (p 2-p 0-1)
      rw [sub_add_cancel] at a₁ a₂
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have b₁ := mul_le_mul (hF.step (p 0)) (hk.norm (p 1-p 0-1) (p 2-p 0-1)) (norm_nonneg _) hφ'
      have b₂ := mul_le_mul (hF.norm (p 0)) ((norm_add_le _ _).trans (add_le_add a₁ a₂)) (norm_nonneg _) hφ
      linarith
    · change ‖point F k (bump p 1)-point F k p‖ ≤ _
      have e : point F k (bump p 1)-point F k p = F (p 0)*(k (p 1-p 0+1) (p 2-p 0)-k (p 1-p 0) (p 2-p 0)) := by
        unfold point bump
        rw [Function.update_self,Function.update_of_ne (by decide),Function.update_of_ne (by decide),mul_sub,show p 1+1-p 0 = p 1-p 0+1 by ring]
      rw [e,norm_mul]
      exact (mul_le_mul (hF.norm _) (hk.right _ _ (h₂ _ (.inl rfl))) (norm_nonneg _) hφ).trans small
    · change ‖point F k (bump p 2)-point F k p‖ ≤ _
      have e : point F k (bump p 2)-point F k p = F (p 0)*(k (p 1-p 0) (p 2-p 0+1)-k (p 1-p 0) (p 2-p 0)) := by
        unfold point bump
        rw [Function.update_self,Function.update_of_ne (by decide),Function.update_of_ne (by decide),mul_sub,show p 2+1-p 0 = p 2-p 0+1 by ring]
      rw [e,norm_mul]
      exact (mul_le_mul (hF.norm _) (hk.third _ _) (norm_nonneg _) hφ).trans small
  · obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hk.support _ _ (right_ne_zero_of_mul hp)
    have hS' : (S:ℤ) ≤ R := by exact_mod_cast hS
    refine ⟨hF.support _ (left_ne_zero_of_mul hp),?_,h₃.trans hS',.inl ?_⟩ <;>
    · rw [abs_of_nonneg (by omega)]
      omega

theorem sum_three {M : Type*} [AddCommMonoid M] (X : Finset ℤ) (g : (Fin 3 → ℤ) → M) : ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => X, g p = ∑ q ∈ X ×ˢ (X ×ˢ X), g ![q.1,q.2.1,q.2.2] := by
  refine sum_nbij' (fun p => (p 0,p 1,p 2)) (fun q => ![q.1,q.2.1,q.2.2]) (fun p hp => ?_) (fun q hq => ?_) (fun p _ => ?_) (fun q _ => rfl) (fun p _ => ?_)
  · have h := Fintype.mem_piFinset.mp hp
    exact mem_product.mpr ⟨h 0,mem_product.mpr ⟨h 1,h 2⟩⟩
  · obtain ⟨h₀,h⟩ := mem_product.mp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    refine Fintype.mem_piFinset.mpr fun i => ?_
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · ext i; fin_cases i <;> rfl
  · congr 1
    ext i; fin_cases i <;> rfl

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ Λ N b ϑ : ℝ} {f j : Fin 3 → ℤ → Obs d (n+1)} {ê : ℕ → ℝ} {l L m P J J₁ g G q₀ : ℕ} {lo hi : ℤ} {t : Fin 3}

/-- Triples with two close positions. -/
theorem close_triples (hR : Rates H β C κ) (hf : ∀ s, Field H β l b (f s)) (hb : 0 < b) (hF : Bell F φ φ' x₀ a) (hk : Profile k k₀ k₁ s₀ S) (hS : S ≤ R) (hl : 8*l < L) (hL : tail κ l n L ≤ 1) (hLs : L ≤ s₀) (hLq : L ≤ q₀) (hq₀ : 0 < q₀)
    (ha : 0 < a) (hqR : 2*q₀ ≤ R) :
    deviation H β (cubic L F k (f 0) (f 1) (f 2)-∑ p ∈ Fintype.piFinset fun _ : Fin 3 => box n, (point F k p*cut q₀ p)•triple (fun s => f s (p s))) ≤ 2*C*(l+1)^3*b^3*(√(54*(a*(2*q₀)*R))*(φ*k₀)) := by
  classical
  have hφ : 0 ≤ φ := (norm_nonneg _).trans (hF.norm 0)
  have hk₀ : 0 ≤ k₀ := (norm_nonneg _).trans (hk.norm 0 0)
  have hC := hR.one_le
  let B := box n ×ˢ (box n ×ˢ box n)
  let v : ℤ × ℤ × ℤ → Fin 3 → ℤ := fun q => ![q.1,q.2.1,q.2.2]
  let e : ℤ × ℤ × ℤ → ℂ := fun q => if L ≤ |q.2.2-q.1| ∧ L ≤ |q.2.2-q.2.1| then point F k (v q)*(1-cut q₀ (v q)) else 0
  have h₁ : cubic L F k (f 0) (f 1) (f 2) = ∑ q ∈ B, if L ≤ |q.2.2-q.1| ∧ L ≤ |q.2.2-q.2.1| then point F k (v q)•(f 0 q.1*f 1 q.2.1*f 2 q.2.2) else 0 := by
    rw [cubic,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_product]
    refine sum_congr rfl fun y _ => ?_
    rw [far,sum_filter]
    rfl
  have h₂ : cubic L F k (f 0) (f 1) (f 2)-∑ p ∈ Fintype.piFinset fun _ : Fin 3 => box n, (point F k p*cut q₀ p)•triple (fun s => f s (p s)) = ∑ q ∈ B, e q•(f 0 q.1*f 1 q.2.1*f 2 q.2.2) := by
    rw [h₁,sum_three,← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    change _-(point F k (v q)*cut q₀ (v q))•(f 0 q.1*f 1 q.2.1*f 2 q.2.2) = _
    by_cases h : L ≤ |q.2.2-q.1| ∧ L ≤ |q.2.2-q.2.1|
    · simp only [e,ite_eq_left h]
      rw [← sub_smul]
      congr 1
      ring
    · have : cut q₀ (v q) = 0 := by
        by_contra hc
        have h₃ : (q₀:ℤ) < |q.2.2-q.1| := cut_support hq₀ hc 2 0 (by decide)
        have h₄ : (q₀:ℤ) < |q.2.2-q.2.1| := cut_support hq₀ hc 2 1 (by decide)
        exact h ⟨by omega,by omega⟩
      simp only [e,ite_eq_right h,this]
      simp
  obtain ⟨T,hT,hT'⟩ := region_card (ρ:=1) (a:=a) (e:=2*q₀) (R:=R) one_pos ha (by omega) hqR x₀
  have hsum : ∑ q ∈ B, ‖e q‖^2 ≤ (54*(a*(2*q₀)*R))*(φ*k₀)^2 := by
    have h₃ (q : ℤ × ℤ × ℤ) : ‖e q‖^2 ≤ if v q ∈ T then (φ*k₀)^2 else 0 := by
      by_cases hq : e q = 0
      · rw [hq,norm_zero,zero_pow two_ne_zero]
        split
        · positivity
        · exact le_rfl
      · have h₄ : L ≤ |q.2.2-q.1| ∧ L ≤ |q.2.2-q.2.1| := by
          by_contra hc
          exact hq (ite_eq_right hc)
        simp only [e,ite_eq_left h₄] at hq ⊢
        have hc := cut_mem q₀ (v q)
        have h₅ : ‖point F k (v q)*(1-cut q₀ (v q))‖ ≤ φ*k₀ := by
          rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (by linarith),point,norm_mul]
          refine (mul_le_mul (mul_le_mul (hF.norm _) (hk.norm _ _) (norm_nonneg _) hφ) (by linarith : 1-cut q₀ (v q) ≤ 1) (by linarith) (by positivity)).trans_eq (mul_one _)
        have h₆ : v q ∈ T := by
          refine hT _ ?_
          have h₇ := left_ne_zero_of_mul hq
          obtain ⟨⟨a₁,a₂⟩,a₃⟩ := hk.support _ _ (right_ne_zero_of_mul h₇)
          have a₄ : cut q₀ (v q) ≠ 1 := fun hc => right_ne_zero_of_mul hq (by rw [hc]; simp)
          have hS' : (S:ℤ) ≤ R := by exact_mod_cast hS
          have a₅ : |v q 1-v q 0| ≤ R := by rw [abs_of_nonneg (by omega)]; omega
          simp only [Nat.cast_one,one_mul]
          refine ⟨hF.support _ (left_ne_zero_of_mul h₇),a₅,a₃.trans hS',?_⟩
          push_cast
          exact cut_one a₄
        rw [ite_eq_left h₆]
        exact pow_le_pow_left₀ (norm_nonneg _) h₅ 2
    refine (sum_le_sum fun q _ => h₃ q).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h₄ : (B.filter fun q => v q ∈ T).card ≤ T.card := card_le_card_of_injOn v (fun q hq => (mem_filter.mp hq).2) fun q _ q' _ h => by
      have a₀ : q.1 = q'.1 := congrFun h 0
      have a₁ : q.2.1 = q'.2.1 := congrFun h 1
      have a₂ : q.2.2 = q'.2.2 := congrFun h 2
      exact Prod.ext a₀ (Prod.ext a₁ a₂)
    rw [one_pow,mul_one] at hT'
    exact_mod_cast h₄.trans hT'
  have hsep (q : ℤ × ℤ × ℤ) (hq : e q ≠ 0) : (L:ℝ) ≤ |((q.1-q.2.1:ℤ):ℝ)| ∧ (L:ℝ) ≤ |((q.1-q.2.2:ℤ):ℝ)| ∧ (L:ℝ) ≤ |((q.2.1-q.2.2:ℤ):ℝ)| := by
    have h₄ : L ≤ |q.2.2-q.1| ∧ L ≤ |q.2.2-q.2.1| := by
      by_contra hc
      exact hq (ite_eq_right hc)
    simp only [e,ite_eq_left h₄] at hq
    have h₅ : (s₀:ℤ) ≤ q.2.1-q.1 := (hk.support _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hq))).1.1
    refine ⟨?_,?_,?_⟩
    · have : (L:ℤ) ≤ |q.1-q.2.1| := by rw [abs_sub_comm,abs_of_nonneg (by omega)]; omega
      exact_mod_cast this
    · have := h₄.1
      rw [abs_sub_comm] at this
      exact_mod_cast this
    · have := h₄.2
      rw [abs_sub_comm] at this
      exact_mod_cast this
  have key := hR.triple (hf 0) (hf 1) (hf 2) hb (S:=L) (by exact_mod_cast hl) B e (fun q _ hq => hsep q hq) (by
    refine le_trans (le_of_eq ?_) hL
    rw [card_product,card_product,box_card,tail]
    push_cast
    ring)
  rw [h₂]
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

/-- The square root of the number of triples in the support of a kernel, up to a constant. -/
def reach (a q₁ : ℕ) : ℝ := √(1458*65*(a*(65*q₁:ℕ)*q₁))

theorem reach_size (a q₁ : ℕ) : reach a q₁ ≤ 2500*(√a*q₁) := by
  rw [reach,Real.sqrt_le_left (by positivity),mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg a)]
  push_cast
  have : 0 ≤ (a:ℝ)*q₁^2 := by positivity
  nlinarith

/-- The exponentially small part for one kernel. -/
def faint (C κ N b k : ℝ) (m P J J₁ g q₁ a : ℕ) : ℝ := tiny C κ N b k m P J J₁ g q₁ (reach a q₁)

/-- **A product of a current and two charges is close to a time derivative.** -/
theorem cubic_shells (hR : Rates H β C κ) (ht : Trio H₀ H β l b t f j) (hS : Supply H₀ H β C κ j Λ ê N m P J g G q₀ (2^J₁*q₀) lo hi l ϑ) (hb : 1 ≤ b) (hF : Bell F φ φ' x₀ a) {r : ℕ} (hr : r = 8*(2^J₁*q₀))
    (hk : Profile k k₀ (4*(r:ℝ)⁻¹*k₀) s₀ (8*r+1)) (hs : s₀+2 ≤ q₀) (hl : 8*l < L) (hL : tail κ l n L ≤ 1) (hLs : L ≤ s₀) (hφ : φ'*(2^J₁*q₀:ℕ) ≤ 9*φ) (hqa : 2^J₁*q₀ ≤ a) (hlo : lo+66*(2^J₁*q₀:ℕ) ≤ x₀)
    (hhi : x₀+a+66*(2^J₁*q₀:ℕ) ≤ hi) (hlo' : -1 ≤ lo) (hhi' : hi ≤ n+1) (hdecay : ∀ i ≤ J₁, ê (2^i*q₀) ≤ (6/5)^(J₁-i)*ê (2^J₁*q₀)) (hê : 0 ≤ ê (2^J₁*q₀)) (hsmall : reach a (2^J₁*q₀)^2*Real.exp (-(κ*g)) ≤ 1) :
    ∃ W E : Obs d (n+1), deviation H β (cubic L F k (f 0) (f 1) (f 2)-(dot H₀ W-E)) ≤ 2*C*(l+1)^3*b^3*((J₁+1)*(reach a (2^J₁*q₀)*(78*G*(φ*k₀)/q₀))+√(54*(a*(2*q₀)*(65*(2^J₁*q₀):ℕ)))*(φ*k₀)) ∧
      ((∃ M, Cloud H β (Placements (point F k) g (2^J₁*q₀)) M W ∧ M ≤ (J₁+1)*((J+1)*(reach a (2^J₁*q₀)^2*(4*(φ*k₀)*cellNorm N b m P (2^J₁*q₀))))) ∧
        ∃ M, Cloud H β (Placements (point F k) g (2^J₁*q₀)) M E ∧ M ≤ (J₁+1)*((J+1)*(reach a (2^J₁*q₀)^2*(4*(φ*k₀)*cellNorm N b m P (2^J₁*q₀))))) ∧
      deviation H β W ≤ 24320*slotCost C b l^3*reach a (2^J₁*q₀)*(φ*k₀)*((2^J₁*q₀:ℕ)*(Λ/m))+faint C κ N b (φ*k₀) m P J J₁ g (2^J₁*q₀) a ∧
      deviation H β E ≤ 60800*slotCost C b l^3*reach a (2^J₁*q₀)*(φ*k₀)*(ê (2^J₁*q₀)+ϑ)+faint C κ N b (φ*k₀) m P J J₁ g (2^J₁*q₀) a := by
  have hb₀ : 0 < b := by linarith
  have hC := hR.one_le
  have hq₀ : 0 < q₀ := by omega
  have hφ₀ : 0 ≤ φ := (norm_nonneg _).trans (hF.norm 0)
  have hk₀ : 0 ≤ k₀ := (norm_nonneg _).trans (hk.norm 0 0)
  have hq₁ : q₀ ≤ 2^J₁*q₀ := Nat.le_mul_of_pos_left _ (by positivity)
  let q₁ := 2^J₁*q₀
  have hq₁' : (0:ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hS' : 8*r+1 ≤ 65*q₁ := by omega
  have hT := hF.tame hk hS' (q:=q₀) hs
  have hν : (φ'*k₀+2*φ*(4*(r:ℝ)⁻¹*k₀))*(2^J₁*q₀:ℕ) ≤ 10*(φ*k₀) := by
    have h₁ : (r:ℝ)⁻¹*q₁ = 1/8 := by
      rw [hr]
      push_cast
      have : ((2:ℝ)^J₁*q₀) = q₁ := by simp [q₁]
      rw [this]
      field_simp
    calc _ = (φ'*q₁)*k₀+8*φ*k₀*((r:ℝ)⁻¹*q₁) := by ring
      _ ≤ (9*φ)*k₀+8*φ*k₀*(1/8) := by rw [h₁]; exact add_le_add (mul_le_mul_of_nonneg_right hφ hk₀) le_rfl
      _ = _ := by ring
  have c₁ : ((65*q₁:ℕ):ℤ) = 65*((2^J₁*q₀:ℕ):ℤ) := Nat.cast_mul 65 q₁
  have c₂ : ((65*q₁:ℕ):ℝ) = 65*((2^J₁*q₀:ℕ):ℝ) := Nat.cast_mul 65 q₁
  obtain ⟨W,E,Q,h₁,h₂,h₃,h₄,h₅⟩ := shells (X:=box n) (R:=65*q₁) (c₁:=65) (U:=reach a q₁) hR ht hS hb hq₀ hT hν (by norm_num) c₂.le (by omega) hqa (by rw [c₁]; linarith) (by rw [c₁]; linarith)
    (Icc_subset_Icc hlo' hhi') hdecay hê (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) hsmall
  have h₆ := close_triples (q₀:=q₀) hR ht.field hb₀ hF hk hS' hl hL hLs (by omega) hq₀ (by omega) (by omega)
  refine ⟨W,E,?_,h₂,h₃,h₄⟩
  generalize ∑ p ∈ Fintype.piFinset fun _ : Fin 3 => box n, (point F k p*cut q₀ p)•triple (fun s => f s (p s)) = Y at h₁ h₆
  generalize cubic L F k (f 0) (f 1) (f 2) = Z at h₆ ⊢
  rw [h₁,show Z-(Y+E-Q-E) = (Z-Y)+Q by abel]
  refine (deviation_sum _ _ _ _ hR.herm).trans ((add_le_add h₆ h₅).trans_eq ?_)
  ring

end Kpz.ThermalOrder
