import Kpz.ThermalOrder.Products

/-!
# Sums of products with nearly orthogonal factors

Each term is the product of an operator with mean zero near a site and of a second operator on one side of it. If the operators near the sites have exponentially decaying correlations, the mean square of the sum is
bounded by the sum of the mean squares of the second factors, without a loss that depends on the separation.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d n} {β C κ g : ℝ}

/-- Expectations of products of two commuting pairs of separated operators nearly factor. -/
theorem pairs_apart (hr : Rates H β C κ) (hg : 0 < g) {U U' V V' : Obs d n} {S T : ℝ} (hU : ‖U‖ ≤ S) (hU' : ‖U'‖ ≤ S) (hV : ‖V‖ ≤ T) (hV' : ‖V'‖ ≤ T)
    (h : ∃ a b : ℝ, a+g ≤ b ∧ ((Avoid (fun i => a < (i.val:ℝ)) U ∧ Avoid (fun i => a < (i.val:ℝ)) U' ∧ Avoid (fun i => (i.val:ℝ) < b) V ∧ Avoid (fun i => (i.val:ℝ) < b) V') ∨
      (Avoid (fun i => (i.val:ℝ) < b) U ∧ Avoid (fun i => (i.val:ℝ) < b) U' ∧ Avoid (fun i => a < (i.val:ℝ)) V ∧ Avoid (fun i => a < (i.val:ℝ)) V'))) :
    ‖gibbs H β ((U*V)ᴴ*(U'*V'))-gibbs H β (Uᴴ*U')*gibbs H β (Vᴴ*V')‖ ≤ C*Real.exp (-(κ*g))*(S^2*T^2) := by
  have hC := hr.one_le
  have hS : 0 ≤ S := (norm_nonneg _).trans hU
  have hT : 0 ≤ T := (norm_nonneg _).trans hV
  have h₁ : Alone g (Uᴴ*U') {Vᴴ*V'} ∧ Commute Vᴴ (Uᴴ*U') := by
    obtain ⟨a,b,hab,⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩⟩ := h
    · exact ⟨⟨a,b,hab,.inl ⟨h₁.adjoint.mul h₂,by rintro _ rfl; exact h₃.adjoint.mul h₄⟩⟩,(commute_real (by linarith) (h₁.adjoint.mul h₂) h₃.adjoint).symm⟩
    · exact ⟨⟨a,b,hab,.inr ⟨h₁.adjoint.mul h₂,by rintro _ rfl; exact h₃.adjoint.mul h₄⟩⟩,commute_real (by linarith) h₃.adjoint (h₁.adjoint.mul h₂)⟩
  have e : (U*V)ᴴ*(U'*V') = (Uᴴ*U')*(Vᴴ*V') := by
    rw [conjTranspose_mul]
    calc _ = Vᴴ*(Uᴴ*U')*V' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁.2.eq]; simp only [Matrix.mul_assoc]
  rw [e]
  refine (h₁.1.connected hr hg).trans ?_
  have hU₂ : ‖Uᴴ*U'‖ ≤ S^2 := (norm_mul_le _ _).trans (by rw [l2_opNorm_conjTranspose,sq]; exact mul_le_mul hU hU' (norm_nonneg _) hS)
  have hV₂ : ‖Vᴴ*V'‖ ≤ T^2 := (norm_mul_le _ _).trans (by rw [l2_opNorm_conjTranspose,sq]; exact mul_le_mul hV hV' (norm_nonneg _) hT)
  gcongr

theorem norm_three {X A B D : Obs d n} {x a b c : ℝ} (hX : ‖X‖ ≤ x) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hD : ‖D‖ ≤ c) : ‖X‖*‖A*B*D‖ ≤ x*(a*b*c) := by
  have hx := (norm_nonneg _).trans hX
  have ha := (norm_nonneg _).trans hA
  have hb := (norm_nonneg _).trans hB
  have h₁ : ‖A*B‖ ≤ a*b := (norm_mul_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)
  have h₂ : ‖A*B*D‖ ≤ a*b*c := (norm_mul_le _ _).trans (mul_le_mul h₁ hD (norm_nonneg _) (mul_nonneg ha hb))
  exact mul_le_mul hX h₂ (norm_nonneg _) hx

theorem Alone.star {X : Obs d n} {S : Set (Obs d n)} (h : Alone g X S) : Alone g Xᴴ S := by
  obtain ⟨a,b,hab,h | h⟩ := h
  · exact ⟨a,b,hab,.inl ⟨h.1.adjoint,h.2⟩⟩
  · exact ⟨a,b,hab,.inr ⟨h.1.adjoint,h.2⟩⟩

theorem Alone.three {X A B D : Obs d n} (h : Alone g X {A,B,D}) : Alone g X {Bᴴ*D*A} ∧ Alone g X {Aᴴ*Bᴴ*D} := by
  obtain ⟨a,b,hab,h | h⟩ := h
  · have hA := h.2 A (by simp)
    have hB := h.2 B (by simp)
    have hD := h.2 D (by simp)
    exact ⟨⟨a,b,hab,.inl ⟨h.1,by rintro _ rfl; exact (hB.adjoint.mul hD).mul hA⟩⟩,⟨a,b,hab,.inl ⟨h.1,by rintro _ rfl; exact (hA.adjoint.mul hB.adjoint).mul hD⟩⟩⟩
  · have hA := h.2 A (by simp)
    have hB := h.2 B (by simp)
    have hD := h.2 D (by simp)
    exact ⟨⟨a,b,hab,.inr ⟨h.1,by rintro _ rfl; exact (hB.adjoint.mul hD).mul hA⟩⟩,⟨a,b,hab,.inr ⟨h.1,by rintro _ rfl; exact (hA.adjoint.mul hB.adjoint).mul hD⟩⟩⟩

/-- The expectation of a product of two terms vanishes nearly if one of the operators with mean zero is far from all others. -/
theorem pairs_far (hr : Rates H β C κ) (hg : 0 < g) {U U' V V' : Obs d n} {S T : ℝ} (hU : ‖U‖ ≤ S) (hU' : ‖U'‖ ≤ S) (hV : ‖V‖ ≤ T) (hV' : ‖V'‖ ≤ T) (z : gibbs H β V = 0) (z' : gibbs H β V' = 0)
    (h : Alone g V {V',U,U'} ∨ Alone g V' {V,U,U'}) : ‖gibbs H β ((U*V)ᴴ*(U'*V'))‖ ≤ C*Real.exp (-(κ*g))*(S^2*T^2) := by
  have hC := hr.one_le
  have hE : 0 ≤ C*Real.exp (-(κ*g)) := by positivity
  have hUs : ‖Uᴴ‖ ≤ S := (l2_opNorm_conjTranspose U).trans_le hU
  have hVs : ‖Vᴴ‖ ≤ T := (l2_opNorm_conjTranspose V).trans_le hV
  rcases h with h | h
  · have hz : gibbs H β Vᴴ = 0 := by rw [← gibbs_star H V β hr.herm,z,map_zero]
    have e : (U*V)ᴴ*(U'*V') = Vᴴ*(Uᴴ*U'*V') := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    refine (h.three.1.star.small hr hg hz).trans (mul_le_mul_of_nonneg_left ?_ hE)
    exact (norm_three hVs hUs hU' hV').trans_eq (by ring)
  · have e : (U*V)ᴴ*(U'*V') = V'*(Vᴴ*Uᴴ*U') := by
      rw [conjTranspose_mul,(h.three.2.commute hg).eq]; simp only [Matrix.mul_assoc]
    rw [e]
    refine (h.three.2.small hr hg z').trans (mul_le_mul_of_nonneg_left ?_ hE)
    exact (norm_three hV' hVs hUs hU').trans_eq (by ring)

/-- The second factors are all to the left or all to the right of the first ones, at a distance of at least `6g`. -/
def Aside (g : ℝ) (s : Finset ℤ) (U : ℤ → Obs d n) : Prop := (∀ y ∈ s, Avoid (fun i => (y:ℝ)-6*g < (i.val:ℝ)) (U y)) ∨ ∀ y ∈ s, Avoid (fun i => (i.val:ℝ) < y+6*g) (U y)

theorem separated_sum (hr : Rates H β C κ) (hg : 0 < g) {s : Finset ℤ} {U V : ℤ → Obs d n} {S T ε Λ : ℝ} {G : ℤ → ℝ} (hS : ∀ y ∈ s, ‖U y‖ ≤ S) (hT : ∀ y ∈ s, ‖V y‖ ≤ T) (hz : ∀ y ∈ s, gibbs H β (V y) = 0)
    (hε : 0 ≤ ε) (hG₀ : ∀ z, 0 ≤ G z) (hG : ∀ y, ∑ y' ∈ s, G (y'-y) ≤ Λ) (hG' : ∀ y, ∑ y' ∈ s, G (y-y') ≤ Λ) (hV : ∀ y ∈ s, ∀ y' ∈ s, ‖gibbs H β ((V y)ᴴ*V y')‖ ≤ G (y'-y)+ε)
    (hn : ∀ y ∈ s, Near g y (V y)) (hU : Aside g s U) :
    (gibbs H β ((∑ y ∈ s, U y*V y)ᴴ*∑ y ∈ s, U y*V y)).re ≤ Λ*∑ y ∈ s, (gibbs H β ((U y)ᴴ*U y)).re+(s.card:ℝ)^2*(ε*S^2+C*Real.exp (-(κ*g))*(S^2*T^2)) := by
  have hH := hr.herm
  let u (y : ℤ) := (gibbs H β ((U y)ᴴ*U y)).re
  let E := C*Real.exp (-(κ*g))*(S^2*T^2)
  have hE : 0 ≤ E := by have := hr.one_le; positivity
  have hu (y : ℤ) : 0 ≤ u y := gibbs_nonneg H _ β hH
  have term (y : ℤ) (hy : y ∈ s) (y' : ℤ) (hy' : y' ∈ s) : ‖gibbs H β ((U y*V y)ᴴ*(U y'*V y'))‖ ≤ (u y+u y')/2*G (y'-y)+(ε*S^2+E) := by
    have hS₀ : 0 ≤ S := (norm_nonneg _).trans (hS y hy)
    have hGu : 0 ≤ (u y+u y')/2*G (y'-y) := mul_nonneg (by linarith [hu y,hu y']) (hG₀ _)
    have hεS : 0 ≤ ε*S^2 := by positivity
    have near (y : ℤ) (hy : y ∈ s) : Avoid (fun i => (y:ℝ)+g < (i.val:ℝ)) (V y) ∧ Avoid (fun i => (i.val:ℝ) < y-g) (V y) :=
      ⟨(hn y hy).mono fun i hi => lt_of_lt_of_le (by linarith) (le_abs_self _),(hn y hy).mono fun i hi => by rw [abs_sub_comm]; exact lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
    by_cases hclose : |(y:ℝ)-y'| ≤ 3*g
    · obtain ⟨h₁,h₂⟩ := abs_le.mp hclose
      have h : ∃ a b : ℝ, a+g ≤ b ∧ ((Avoid (fun i => a < (i.val:ℝ)) (U y) ∧ Avoid (fun i => a < (i.val:ℝ)) (U y') ∧ Avoid (fun i => (i.val:ℝ) < b) (V y) ∧ Avoid (fun i => (i.val:ℝ) < b) (V y')) ∨
          (Avoid (fun i => (i.val:ℝ) < b) (U y) ∧ Avoid (fun i => (i.val:ℝ) < b) (U y') ∧ Avoid (fun i => a < (i.val:ℝ)) (V y) ∧ Avoid (fun i => a < (i.val:ℝ)) (V y'))) := by
        rcases hU with hU | hU
        · exact ⟨max (y:ℝ) y'-6*g,min (y:ℝ) y'-g,by
              rcases le_total (y:ℝ) y' with h | h
              · rw [max_eq_right h,min_eq_left h]; linarith
              · rw [max_eq_left h,min_eq_right h]; linarith,
            .inl ⟨(hU y hy).mono fun i hi => lt_of_le_of_lt (by linarith [le_max_left (y:ℝ) y']) hi,(hU y' hy').mono fun i hi => lt_of_le_of_lt (by linarith [le_max_right (y:ℝ) y']) hi,
              (near y hy).2.mono fun i hi => lt_of_lt_of_le hi (by linarith [min_le_left (y:ℝ) y']),(near y' hy').2.mono fun i hi => lt_of_lt_of_le hi (by linarith [min_le_right (y:ℝ) y'])⟩⟩
        · exact ⟨max (y:ℝ) y'+g,min (y:ℝ) y'+6*g,by
              rcases le_total (y:ℝ) y' with h | h
              · rw [max_eq_right h,min_eq_left h]; linarith
              · rw [max_eq_left h,min_eq_right h]; linarith,
            .inr ⟨(hU y hy).mono fun i hi => lt_of_lt_of_le hi (by linarith [min_le_left (y:ℝ) y']),(hU y' hy').mono fun i hi => lt_of_lt_of_le hi (by linarith [min_le_right (y:ℝ) y']),
              (near y hy).1.mono fun i hi => lt_of_le_of_lt (by linarith [le_max_left (y:ℝ) y']) hi,(near y' hy').1.mono fun i hi => lt_of_le_of_lt (by linarith [le_max_right (y:ℝ) y']) hi⟩⟩
      have h₃ := pairs_apart hr hg (hS y hy) (hS y' hy') (hT y hy) (hT y' hy') h
      have h₄ : ‖gibbs H β ((U y)ᴴ*U y')‖ ≤ (u y+u y')/2 := by
        have h₅ := gibbs_cauchy H (U y) (U y') β hH
        refine le_of_sq_le_sq (h₅.trans ?_) (by linarith [hu y,hu y'])
        change u y*u y' ≤ _
        nlinarith [sq_nonneg (u y-u y')]
      have h₅ : ‖gibbs H β ((U y)ᴴ*U y')‖ ≤ S^2 := (norm_gibbs_le _ _ _ hH).trans ((norm_mul_le _ _).trans (by
        rw [l2_opNorm_conjTranspose,sq]
        exact mul_le_mul (hS y hy) (hS y' hy') (norm_nonneg _) hS₀))
      have h₆ : ‖gibbs H β ((U y)ᴴ*U y')*gibbs H β ((V y)ᴴ*V y')‖ ≤ (u y+u y')/2*G (y'-y)+S^2*ε := by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (hV y hy y' hy') (norm_nonneg _)).trans ?_
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right h₄ (hG₀ _)) (mul_le_mul_of_nonneg_right h₅ hε)
      have h₇ := norm_sub_norm_le (gibbs H β ((U y*V y)ᴴ*(U y'*V y'))) (gibbs H β ((U y)ᴴ*U y')*gibbs H β ((V y)ᴴ*V y'))
      linarith [h₇.trans h₃]
    · have hfar : Alone g (V y) {V y',U y,U y'} ∨ Alone g (V y') {V y,U y,U y'} := by
        push Not at hclose
        have side {y y' : ℤ} (hy : y ∈ s) (hy' : y' ∈ s) (h : (y:ℝ)+3*g < y') : Alone g (V y) {V y',U y,U y'} ∨ Alone g (V y') {V y,U y,U y'} := by
          rcases hU with hU | hU
          · refine .inr ⟨y'-2*g,y'-g,by linarith,.inr ⟨(near y' hy').2,?_⟩⟩
            rintro X (rfl | rfl | rfl)
            · exact (near y hy).1.mono fun i hi => lt_of_le_of_lt (by linarith) hi
            · exact (hU y hy).mono fun i hi => lt_of_le_of_lt (by linarith) hi
            · exact (hU y' hy').mono fun i hi => lt_of_le_of_lt (by linarith) hi
          · refine .inl ⟨y+g,y+2*g,by linarith,.inl ⟨(near y hy).1,?_⟩⟩
            rintro X (rfl | rfl | rfl)
            · exact (near y' hy').2.mono fun i hi => lt_of_lt_of_le hi (by linarith)
            · exact (hU y hy).mono fun i hi => lt_of_lt_of_le hi (by linarith)
            · exact (hU y' hy').mono fun i hi => lt_of_lt_of_le hi (by linarith)
        have swap (X : Obs d n) : ({X,U y',U y} : Set (Obs d n)) = {X,U y,U y'} := by rw [Set.pair_comm]
        rcases lt_abs.mp hclose with h | h
        · have := side hy' hy (by linarith)
          rw [swap,swap] at this
          exact this.symm
        · exact side hy hy' (by linarith)
      have := pairs_far hr hg (hS y hy) (hS y' hy') (hT y hy) (hT y' hy') (hz y hy) (hz y' hy') hfar
      linarith
  have e : gibbs H β ((∑ y ∈ s, U y*V y)ᴴ*∑ y ∈ s, U y*V y) = ∑ y ∈ s, ∑ y' ∈ s, gibbs H β ((U y*V y)ᴴ*(U y'*V y')) := by
    rw [conjTranspose_sum,Finset.sum_mul,gibbs_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum,gibbs_sum]
  rw [e]
  refine (Complex.re_le_norm _).trans ((norm_sum_le_of_le _ fun y hy => norm_sum_le_of_le _ fun y' hy' => term y hy y' hy').trans ?_)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  have h₁ : ∑ y ∈ s, ∑ y' ∈ s, (u y+u y')/2*G (y'-y) ≤ Λ*∑ y ∈ s, u y := by
    have h₂ : ∑ y ∈ s, ∑ y' ∈ s, u y*G (y'-y) ≤ Λ*∑ y ∈ s, u y := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_right (hG y) (hu y)
    have h₃ : ∑ y ∈ s, ∑ y' ∈ s, u y'*G (y'-y) ≤ Λ*∑ y ∈ s, u y := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_right (hG' y) (hu y)
    have h₄ (y y' : ℤ) : (u y+u y')/2*G (y'-y) = u y*G (y'-y)/2+u y'*G (y'-y)/2 := by ring
    simp only [h₄,sum_add_distrib,← sum_div]
    linarith
  have h₅ : (s.card:ℝ)*(s.card*(ε*S^2)+s.card*E) = (s.card:ℝ)^2*(ε*S^2+E) := by ring
  change _ ≤ Λ*∑ y ∈ s, u y+(s.card:ℝ)^2*(ε*S^2+E)
  linarith

end Kpz.ThermalOrder
