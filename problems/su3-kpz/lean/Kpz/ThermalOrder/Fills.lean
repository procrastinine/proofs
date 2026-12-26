import Kpz.ThermalOrder.Slots

/-!
# Approximate primitives on consecutive blocks

Suppose that the total current on every block of `h` sites in a range is a time derivative up to an error, by operators near the block. A sum over consecutive blocks with bounded coefficients then has the same
property. The mean squares add up because operators on distant blocks are nearly uncorrelated.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H₀ H : Obs d (n+1)} {β C κ A e N b : ℝ} {j D : ℤ → Obs d (n+1)} {h l : ℕ} {lo hi : ℤ}

/-- An approximate primitive of the total current on the block of `h` sites that begins at `x`. -/
structure Fill (H₀ H : Obs d (n+1)) (β : ℝ) (j : ℤ → Obs d (n+1)) (x : ℤ) (h : ℕ) (A e N : ℝ) (W E : Obs d (n+1)) : Prop where
  flow : dot H₀ W = ∑ y ∈ Ico x (x+h), j y+E
  mean : gibbs H β W = 0 ∧ gibbs H β E = 0
  size : deviation H β W ≤ A ∧ deviation H β E ≤ e
  right : Avoid (fun i => (x:ℝ)+2*h < (i.val:ℝ)) W ∧ Avoid (fun i => (x:ℝ)+2*h < (i.val:ℝ)) E
  left : Avoid (fun i => (i.val:ℝ) < x-h) W ∧ Avoid (fun i => (i.val:ℝ) < x-h) E
  norm : ‖W‖ ≤ N ∧ ‖E‖ ≤ N

/-- Every block of `h` sites between two positions has an approximate primitive. -/
def Filled (H₀ H : Obs d (n+1)) (β : ℝ) (j : ℤ → Obs d (n+1)) (A e N : ℝ) (h : ℕ) (lo hi : ℤ) : Prop := ∀ x : ℤ, lo ≤ x → x+h ≤ hi → ∃ W E : Obs d (n+1), Fill H₀ H β j x h A e N W E

/-- The mean square of a sum of operators on consecutive blocks. -/
theorem consecutive (hR : Rates H β C κ) (hh : 0 < h) {K : ℕ} (x₀ : ℤ) {X : ℕ → Obs d (n+1)} (c : ℕ → ℂ) (hc : ∀ i < K, ‖c i‖ ≤ 1) (hz : ∀ i < K, gibbs H β (X i) = 0) (hA : ∀ i < K, deviation H β (X i) ≤ A)
    (hN : ∀ i < K, ‖X i‖ ≤ N) (hr : ∀ i < K, Avoid (fun k => (x₀:ℝ)+i*h+2*h < (k.val:ℝ)) (X i)) (hl : ∀ i < K, Avoid (fun k => (k.val:ℝ) < (x₀:ℝ)+i*h-h) (X i)) (hs : (K+8)*(C*Real.exp (-(κ*h))*N^2) ≤ A^2) :
    deviation H β (∑ i ∈ range K, c i•X i) ≤ 3*√K*A := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [range_zero,sum_empty,dev_zero hR.herm]; simp
  have hH := hR.herm
  have hA₀ : 0 ≤ A := (dev_nonneg _ _ _).trans (hA 0 hK)
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have one : gibbs H β ((1 : Obs d (n+1))ᴴ*1) = 1 := by rw [conjTranspose_one,Matrix.one_mul,gibbs_one _ _ hH]
  have k := product_sum (β:=β) (K:=K) (J:=4) (X:=fun i => c i•X i) (Y:=fun _ => 1) (s:=A^2) (t:=1) (S:=N) (T:=1) hR hh' (by norm_num) (fun i hi => by rw [gibbs_smul,hz i hi,mul_zero]) (fun i hi => by
      have hz' : gibbs H β (c i•X i) = 0 := by rw [gibbs_smul,hz i hi,mul_zero]
      rw [dev_sq hH hz',dev_smul hH]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (dev_nonneg _ _ _)) ((mul_le_mul (hc i hi) (hA i hi) (dev_nonneg _ _ _) zero_le_one).trans_eq (one_mul _)) 2) (fun i hi => by rw [one,Complex.one_re])
    (fun i hi => by
      rw [norm_smul]
      exact (mul_le_mul (hc i hi) (hN i hi) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (fun i hi => norm_one.le) (fun i hi => ⟨_,_,le_rfl,.inl ⟨(hr i hi).smul _,by rintro _ rfl; exact Avoid.one⟩⟩)
    (fun i hi j hj hij => .inl ⟨(x₀:ℝ)+i*h+2*h,(x₀:ℝ)+j*h-h,by
      have : ((i:ℝ)+4)*h ≤ j*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh'.le
      linarith,.inl ⟨(hr i hi).smul _,by
        intro Y hY
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hY
        rcases hY with rfl | rfl | rfl
        · exact Avoid.one
        · exact (hl j hj).smul _
        · exact Avoid.one⟩⟩)
  simp only [Matrix.mul_one] at k
  refine le_of_sq_le_sq (k.trans ?_) (by positivity)
  have hK' : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have e₁ : (3*√(K:ℝ)*A)^2 = K*(9*A^2) := by rw [mul_pow,mul_pow,Real.sq_sqrt hK']; ring
  rw [e₁]
  refine mul_le_mul_of_nonneg_left ?_ hK'
  push_cast
  calc _ = 8*A^2+(K+8)*(C*Real.exp (-(κ*h))*N^2) := by ring
    _ ≤ _ := by linarith

/-- Approximate primitives for a sum over consecutive blocks with coefficients. -/
theorem Filled.sum (hR : Rates H β C κ) (hF : Filled H₀ H β j A e N h lo hi) (hh : 0 < h) (K : ℕ) (c : ℕ → ℂ) (hc : ∀ i < K, ‖c i‖ ≤ 1) (x₀ : ℤ) (h₁ : lo ≤ x₀) (h₂ : x₀+K*h ≤ hi) (heA : e ≤ A) (he₀ : 0 ≤ e)
    (hs : (K+8)*(C*Real.exp (-(κ*h))*N^2) ≤ e^2) : ∃ W E : Obs d (n+1), dot H₀ W = ∑ i ∈ range K, c i•∑ y ∈ Ico (x₀+i*h) (x₀+i*h+h), j y+E ∧ (gibbs H β W = 0 ∧ gibbs H β E = 0) ∧
      (deviation H β W ≤ 3*√K*A ∧ deviation H β E ≤ 3*√K*e) ∧ (Avoid (fun i => (x₀:ℝ)+K*h+h < (i.val:ℝ)) W ∧ Avoid (fun i => (x₀:ℝ)+K*h+h < (i.val:ℝ)) E) ∧
      (Avoid (fun i => (i.val:ℝ) < x₀-h) W ∧ Avoid (fun i => (i.val:ℝ) < x₀-h) E) ∧ ‖W‖ ≤ K*N ∧ ‖E‖ ≤ K*N := by
  have hex (i : ℕ) : ∃ W E : Obs d (n+1), i < K → Fill H₀ H β j (x₀+i*h) h A e N W E := by
    by_cases hi' : i < K
    · have a₁ : (0:ℤ) ≤ i*h := by positivity
      have a₂ : (i:ℤ)*h+h ≤ K*h := by
        have : (i+1)*h ≤ K*h := Nat.mul_le_mul_right h hi'
        have h' : ((i:ℤ)+1)*h ≤ K*h := by exact_mod_cast this
        linarith
      obtain ⟨W,E,hWE⟩ := hF (x₀+i*h) (by linarith) (by linarith)
      exact ⟨W,E,fun _ => hWE⟩
    · exact ⟨0,0,fun hc => (hi' hc).elim⟩
  choose W E hWE using hex
  have hr₀ (i : ℕ) (hi : i < K) : (x₀:ℝ)+i*h+2*h ≤ x₀+K*h+h := by
    have : ((i:ℝ)+1)*h ≤ K*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg h)
    linarith
  have hl₀ (i : ℕ) : (x₀:ℝ)-h ≤ x₀+i*h-h := by
    have : (0:ℝ) ≤ i*h := by positivity
    linarith
  have cst (i : ℕ) : (((x₀+i*h:ℤ)):ℝ) = (x₀:ℝ)+i*h := by push_cast; ring
  have rW (i : ℕ) (hi : i < K) : Avoid (fun k => (x₀:ℝ)+i*h+2*h < (k.val:ℝ)) (W i) ∧ Avoid (fun k => (x₀:ℝ)+i*h+2*h < (k.val:ℝ)) (E i) := by
    have := (hWE i hi).right
    rwa [cst] at this
  have lW (i : ℕ) (hi : i < K) : Avoid (fun k => (k.val:ℝ) < (x₀:ℝ)+i*h-h) (W i) ∧ Avoid (fun k => (k.val:ℝ) < (x₀:ℝ)+i*h-h) (E i) := by
    have := (hWE i hi).left
    rwa [cst] at this
  have hA₀ : 0 ≤ A := he₀.trans heA
  refine ⟨∑ i ∈ range K, c i•W i,∑ i ∈ range K, c i•E i,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [map_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul,(hWE i (mem_range.mp hi)).flow,smul_add]
  · rw [gibbs_sum]
    exact sum_eq_zero fun i hi => by rw [gibbs_smul,(hWE i (mem_range.mp hi)).mean.1,mul_zero]
  · rw [gibbs_sum]
    exact sum_eq_zero fun i hi => by rw [gibbs_smul,(hWE i (mem_range.mp hi)).mean.2,mul_zero]
  · exact consecutive hR hh x₀ c hc (fun i hi => (hWE i hi).mean.1) (fun i hi => (hWE i hi).size.1) (fun i hi => (hWE i hi).norm.1) (fun i hi => (rW i hi).1) (fun i hi => (lW i hi).1) (hs.trans (pow_le_pow_left₀ he₀ heA 2))
  · exact consecutive hR hh x₀ c hc (fun i hi => (hWE i hi).mean.2) (fun i hi => (hWE i hi).size.2) (fun i hi => (hWE i hi).norm.2) (fun i hi => (rW i hi).2) (fun i hi => (lW i hi).2) hs
  · exact Avoid.sum _ _ fun i hi => ((rW i (mem_range.mp hi)).1.mono fun k hk => (hr₀ i (mem_range.mp hi)).trans_lt hk).smul _
  · exact Avoid.sum _ _ fun i hi => ((rW i (mem_range.mp hi)).2.mono fun k hk => (hr₀ i (mem_range.mp hi)).trans_lt hk).smul _
  · exact Avoid.sum _ _ fun i hi => ((lW i (mem_range.mp hi)).1.mono fun k hk => lt_of_lt_of_le hk (hl₀ i)).smul _
  · exact Avoid.sum _ _ fun i hi => ((lW i (mem_range.mp hi)).2.mono fun k hk => lt_of_lt_of_le hk (hl₀ i)).smul _
  · refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    rw [norm_smul]
    exact (mul_le_mul (hc i (mem_range.mp hi)) (hWE i (mem_range.mp hi)).norm.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine (norm_sum_le_of_le _ fun i hi => ?_).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])
    rw [norm_smul]
    exact (mul_le_mul (hc i (mem_range.mp hi)) (hWE i (mem_range.mp hi)).norm.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Kpz.ThermalOrder
