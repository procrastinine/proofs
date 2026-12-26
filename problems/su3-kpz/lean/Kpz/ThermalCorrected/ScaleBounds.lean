import Kpz.ThermalCorrected.BlockInputs
import Kpz.ThermalCorrected.Scales

/-!
# The bounds of the averaged current as powers of the base

With the radius of the locality of the order of the logarithm of the base, all exponential factors of the wave estimate are single powers of the base. The bound for the averaged
current is then the decay of the amplitudes, up to a power of the base that is small on the scale of the length.
-/

noncomputable section
open Finset Filter
namespace Kpz.ThermalCorrected

/-- An exponential of the radius with a shifted exponent. -/
theorem radius_pow {l b : ℝ} {u i j : ℕ} (hl : 1 ≤ l) (hb : 0 ≤ b) (h : l^u ≤ l*b) : l^(i*u+j) ≤ l^(i+j)*b^i := by
  calc _ = (l^u)^i*l^j := by rw [pow_add,mul_comm i u,pow_mul]
    _ ≤ (l*b)^i*l^j := by gcongr
    _ = _ := by rw [mul_pow,pow_add]; ring

/-- The size of the current for the chosen scales. -/
theorem current_bound {Λ A₀ A₁ c Bm C₁ Cν Cq : ℝ} (hΛ : 1 ≤ Λ) (hA₀ : 1 ≤ A₀) (hA₁ : 1 ≤ A₁) (hc : 1 ≤ c) (hBm : 1 ≤ Bm) (hC₁ : 0 ≤ C₁) (hCν : 0 ≤ Cν) (hCq : 0 ≤ Cq) {A : ℕ} (hA : 1 ≤ A) (w g F : ℕ)
    (Bf : ℝ) (hBf : 0 ≤ Bf) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b u r : ℕ} {ξ : ℝ}, 1 ≤ b → u ≤ b → (r:ℝ) ≤ (b:ℝ)^(3*A^2) → Λ^u ≤ Λ*b → A₀^u ≤ A₀*b → A₁^u ≤ A₁*b → ξ ≤ 1/(b:ℝ)^(32*(3*A^2)) →
      let x := (b:ℝ)^A/(b:ℝ)^(A^2)
      let s₁ := (1+(b:ℝ))*(1+Real.sqrt (r^4 : ℕ))
      let θ := 1/(b:ℝ)^(4*(3*A^2))
      let σ := 1/(b:ℝ)^(16*(3*A^2))
      (2*c*(b:ℝ)^2)^A*(levelSize Λ A₀ (u+g) w A (Cν*x)+s₁*(c^(3*A+3)*θ)) ≤ K*((b:ℝ)^(2*A+3)*x) ∧
      currentSize Λ A₀ A₁ c Bm A (u+g) w (2*u+F) (r^4) (Cν*x) (C₁/(b:ℝ)^(A*A)) σ b s₁ θ*Real.sqrt (r^4 : ℕ)+σ*((r^4 : ℕ)*(4*(1*Bf)+A*(A₀*1)))+(r^4 : ℕ)*(Cq*ξ+A*(22*Bm*θ^8)) ≤
        K*((b:ℝ)^(2*A+4)*x)*Real.sqrt (r^4 : ℕ) := by
  obtain ⟨K₁,hK₁⟩ : ∃ K, K = Λ^(2+(2*g+3*w*A+2)) := ⟨_,rfl⟩
  obtain ⟨K₂,hK₂⟩ : ∃ K, K = A₀^(1+(g+3*w*A+1)) := ⟨_,rfl⟩
  obtain ⟨K₅,hK₅⟩ : ∃ K, K = A₁^(1+(g+3*w*A+1)) := ⟨_,rfl⟩
  have p₁ : 0 ≤ K₁ := by rw [hK₁]; positivity
  have p₂ : 0 ≤ K₂ := by rw [hK₂]; positivity
  have p₅ : 0 ≤ K₅ := by rw [hK₅]; positivity
  obtain ⟨K₃,hK₃⟩ : ∃ K, K = K₁*((A+2)*(K₂*(30000*5^A*Cν))) := ⟨_,rfl⟩
  obtain ⟨K₄,hK₄⟩ : ∃ K, K = A*(K₂*(6000*5^A*Cν)) := ⟨_,rfl⟩
  have p₃ : 0 ≤ K₃ := by rw [hK₃]; positivity
  have p₄ : 0 ≤ K₄ := by rw [hK₄]; positivity
  obtain ⟨K₆,hK₆⟩ : ∃ K, K = (2*c)^A*(K₃+4*c^(3*A+3)) := ⟨_,rfl⟩
  have p₆ : 0 ≤ K₆ := by rw [hK₆]; positivity
  obtain ⟨K₇,hK₇⟩ : ∃ K : ℝ, K = 2*(2*A*(2+F)+(1+g+3*w*A+w+1)) := ⟨_,rfl⟩
  have p₇ : 0 ≤ K₇ := by rw [hK₇]; positivity
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = A₁*(1+A*(A₀*1)) := ⟨_,rfl⟩
  have pZ : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨K₈,hK₈⟩ : ∃ K, K = Real.sqrt K₇*(K₅*(C₁+K₄)+Z+K₆) := ⟨_,rfl⟩
  have p₈ : 0 ≤ K₈ := by rw [hK₈]; positivity
  obtain ⟨K₉,hK₉⟩ : ∃ K, K = (c^(3*A+1))^4*Real.sqrt (Z+Bm) := ⟨_,rfl⟩
  have p₉ : 0 ≤ K₉ := by rw [hK₉]; positivity
  obtain ⟨K₀,hK₀⟩ : ∃ K, K = (4*(1*Bf)+A*(A₀*1))+(Cq+A*(22*Bm)) := ⟨_,rfl⟩
  have p₀ : 0 ≤ K₀ := by rw [hK₀]; positivity
  refine ⟨K₆+K₈+K₉+K₀,by positivity,fun {b u r ξ} hb hu hr hΛu hA₀u hA₁u hξ => ?_⟩
  intro x s₁ θ σ
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have hub : (u:ℝ) ≤ b := by exact_mod_cast hu
  have hx : 0 < x := by positivity
  obtain ⟨G,hG⟩ : ∃ G, G = 3*A^2 := ⟨_,rfl⟩
  have hAG : A^2 ≤ G := by rw [hG]; omega
  have hsq : Real.sqrt (r^4 : ℕ) = (r:ℝ)^2 := by
    rw [Nat.cast_pow,show (r:ℝ)^4 = ((r:ℝ)^2)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨R,hR⟩ : ∃ R, R = (r:ℝ)^2 := ⟨_,rfl⟩
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hR₁ : R ≤ (b:ℝ)^(2*G) := by
    rw [hR,mul_comm 2 G,pow_mul,hG]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2
  have hN : ((r^4 : ℕ):ℝ) = R*R := by rw [hR]; push_cast; ring
  -- negative powers of the base
  have small (y z : ℕ) (hy : z+A^2 ≤ y) : (b:ℝ)^z/(b:ℝ)^y ≤ x := by
    simp only [x]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (b:ℝ)^(z+A^2) := (pow_add _ _ _).symm
      _ ≤ (b:ℝ)^y := pow_le_pow_right₀ hb₁ hy
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb₁)
  have hσ : σ ≤ x ∧ 0 ≤ σ := ⟨by have h₀ := small (16*(3*A^2)) 0 (by nlinarith); rw [pow_zero] at h₀; exact h₀,by positivity⟩
  have hRσ : R*σ ≤ x := by
    calc _ ≤ (b:ℝ)^(2*G)*(1/(b:ℝ)^(16*(3*A^2))) := by gcongr
      _ = (b:ℝ)^(2*G)/(b:ℝ)^(16*(3*A^2)) := by ring
      _ ≤ x := small _ _ (by rw [← hG]; omega)
  have hθ₀ : 0 ≤ θ := by positivity
  have hθ₈ : θ^8 = 1/(b:ℝ)^(32*(3*A^2)) := by simp only [θ]; rw [div_pow,one_pow,← pow_mul]; congr 2; ring
  have hθ₄ : θ^4 = σ := by simp only [θ,σ]; rw [div_pow,one_pow,← pow_mul]; congr 2; ring
  have hRξ : R*(1/(b:ℝ)^(32*(3*A^2))) ≤ x := by
    calc _ ≤ (b:ℝ)^(2*G)*(1/(b:ℝ)^(32*(3*A^2))) := by gcongr
      _ = (b:ℝ)^(2*G)/(b:ℝ)^(32*(3*A^2)) := by ring
      _ ≤ x := small _ _ (by rw [← hG]; omega)
  have hRθ : R*θ ≤ x := by
    calc _ ≤ (b:ℝ)^(2*G)*(1/(b:ℝ)^(4*(3*A^2))) := by gcongr
      _ = (b:ℝ)^(2*G)/(b:ℝ)^(4*(3*A^2)) := by ring
      _ ≤ x := small _ _ (by rw [← hG]; omega)
  have hθx : θ ≤ x := by have h₀ := small (4*(3*A^2)) 0 (by nlinarith); rw [pow_zero] at h₀; exact h₀
  have hs₁ : s₁*θ ≤ 4*((b:ℝ)*x) := by
    simp only [s₁]
    rw [hsq,← hR]
    calc _ = (1+(b:ℝ))*(θ+R*θ) := by ring
      _ ≤ (2*(b:ℝ))*(x+x) := by gcongr; linarith
      _ = _ := by ring
  -- exponentials
  have q₁ : Λ^(2*(u+g)+3*w*A+2) ≤ K₁*(b:ℝ)^2 := by
    rw [hK₁,show 2*(u+g)+3*w*A+2 = 2*u+(2*g+3*w*A+2) by ring]
    exact radius_pow hΛ hb₀.le hΛu
  have q₂ : A₀^(u+g+3*w*A+1) ≤ K₂*(b:ℝ) := by
    rw [hK₂,show u+g+3*w*A+1 = 1*u+(g+3*w*A+1) by ring]
    simpa only [pow_one] using radius_pow (i:=1) (j:=g+3*w*A+1) hA₀ hb₀.le hA₀u
  have q₅ : A₁^(u+g+3*w*A+1) ≤ K₅*(b:ℝ) := by
    rw [hK₅,show u+g+3*w*A+1 = 1*u+(g+3*w*A+1) by ring]
    simpa only [pow_one] using radius_pow (i:=1) (j:=g+3*w*A+1) hA₁ hb₀.le hA₁u
  have l₁ : levelSize Λ A₀ (u+g) w A (Cν*x) ≤ K₃*((b:ℝ)^3*x) := by
    unfold levelSize
    calc _ ≤ (K₁*(b:ℝ)^2)*((A+2)*((K₂*(b:ℝ))*(30000*5^A*(Cν*x)))) := by gcongr
      _ = _ := by rw [hK₃]; ring
  have l₀ : 0 ≤ levelSize Λ A₀ (u+g) w A (Cν*x) := by unfold levelSize; positivity
  have l₂ : restSize A₀ (u+g) w A (Cν*x) A ≤ K₄*((b:ℝ)*x) := by
    unfold restSize
    calc _ ≤ (A:ℝ)*((K₂*(b:ℝ))*(6000*5^A*(Cν*x))) := by gcongr
      _ = _ := by rw [hK₄]; ring
  have l₂₀ : 0 ≤ restSize A₀ (u+g) w A (Cν*x) A := by unfold restSize; positivity
  have hs₀ : 0 ≤ s₁ := by positivity
  have hω : (2*c*(b:ℝ)^2)^A*(levelSize Λ A₀ (u+g) w A (Cν*x)+s₁*(c^(3*A+3)*θ)) ≤ K₆*((b:ℝ)^(2*A+3)*x) := by
    have h₁ : s₁*(c^(3*A+3)*θ) ≤ 4*c^(3*A+3)*((b:ℝ)^3*x) := by
      have h₂ : (b:ℝ)*x ≤ (b:ℝ)^3*x := mul_le_mul_of_nonneg_right (le_self_pow₀ hb₁ (by norm_num)) hx.le
      calc _ = c^(3*A+3)*(s₁*θ) := by ring
        _ ≤ c^(3*A+3)*(4*((b:ℝ)^3*x)) := by
          refine mul_le_mul_of_nonneg_left (hs₁.trans ?_) (by positivity)
          linarith
        _ = _ := by ring
    calc _ ≤ (2*c*(b:ℝ)^2)^A*(K₃*((b:ℝ)^3*x)+4*c^(3*A+3)*((b:ℝ)^3*x)) := by gcongr
      _ = _ := by rw [hK₆,mul_pow,← pow_mul]; ring
  obtain ⟨ω,hωe⟩ : ∃ ω, ω = (2*c*(b:ℝ)^2)^A*(levelSize Λ A₀ (u+g) w A (Cν*x)+s₁*(c^(3*A+3)*θ)) := ⟨_,rfl⟩
  have hω₀ : 0 ≤ ω := by rw [hωe]; positivity
  have hle : (b:ℝ)^(2*A+3)*x ≤ (b:ℝ)^(2*A+4)*x := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ (by omega)) hx.le
  have hpos : 0 ≤ (b:ℝ)^(2*A+3)*x := by positivity
  refine ⟨hω.trans (mul_le_mul_of_nonneg_right (by linarith) hpos),?_⟩
  rw [← hωe] at hω
  have hcount : Real.sqrt (2*((2*A*(2*u+F)+(u+g+3*w*A+w+1) : ℕ):ℝ)) ≤ Real.sqrt K₇*(b:ℝ) := by
    rw [← Real.sqrt_sq hb₀.le,← Real.sqrt_mul p₇]
    refine Real.sqrt_le_sqrt ?_
    have h₁ : (1:ℝ) ≤ b := hb₁
    have h₂ : (b:ℝ) ≤ (b:ℝ)^2 := le_self_pow₀ hb₁ (by norm_num)
    have h₃ : 2*((2*A*(2*u+F)+(u+g+3*w*A+w+1) : ℕ):ℝ) ≤ K₇*b := by
      rw [hK₇]
      push_cast
      have h₄ : (F:ℝ) ≤ F*b := le_mul_of_one_le_right (Nat.cast_nonneg _) h₁
      have h₅ : (g+3*w*A+w+1:ℝ) ≤ (g+3*w*A+w+1)*b := le_mul_of_one_le_right (by positivity) h₁
      have h₆ : (2*A:ℝ)*(2*u+F) ≤ 2*A*((2+F)*b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact h₃.trans (mul_le_mul_of_nonneg_left h₂ p₇)
  have hμ : C₁/(b:ℝ)^(A*A) ≤ C₁*((b:ℝ)*x) := by
    rw [div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ hC₁
    have h₁ : 1/(b:ℝ)^(A*A) ≤ x := by simpa using small (A*A) 0 (by rw [sq]; omega)
    exact h₁.trans (le_mul_of_one_le_left hx.le hb₁)
  have hμ₀ : 0 ≤ C₁/(b:ℝ)^(A*A) := by positivity
  have hone : (b:ℝ)^2*x ≤ (b:ℝ)^(2*A+3)*x := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb₁ (by omega)) hx.le
  have hone' : x ≤ (b:ℝ)^(2*A+3)*x := le_mul_of_one_le_left hx.le (one_le_pow₀ hb₁)
  have t₁ : Real.sqrt (2*((2*A*(2*u+F)+(u+g+3*w*A+w+1) : ℕ):ℝ))*(A₁^(u+g+3*w*A+1)*(C₁/(b:ℝ)^(A*A)+restSize A₀ (u+g) w A (Cν*x) A)+σ*(A₁*(1+A*(A₀*1)))+ω) ≤
      K₈*((b:ℝ)^(2*A+4)*x) := by
    rw [← hZ]
    have h₁ : A₁^(u+g+3*w*A+1)*(C₁/(b:ℝ)^(A*A)+restSize A₀ (u+g) w A (Cν*x) A) ≤ K₅*(C₁+K₄)*((b:ℝ)^(2*A+3)*x) := by
      calc _ ≤ (K₅*(b:ℝ))*(C₁*((b:ℝ)*x)+K₄*((b:ℝ)*x)) := by gcongr
        _ = K₅*(C₁+K₄)*((b:ℝ)^2*x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
    have h₂ : σ*Z ≤ Z*((b:ℝ)^(2*A+3)*x) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hσ.1.trans hone') pZ
    calc _ ≤ (Real.sqrt K₇*(b:ℝ))*(K₅*(C₁+K₄)*((b:ℝ)^(2*A+3)*x)+Z*((b:ℝ)^(2*A+3)*x)+K₆*((b:ℝ)^(2*A+3)*x)) := by gcongr
      _ = _ := by rw [hK₈]; ring
  have t₂ : Real.sqrt ((r^4 : ℕ)*((c^(3*A+1)*θ)^8*(A₁*(1+A*(A₀*1))+Bm))) ≤ K₉*x := by
    rw [← hZ,hN,show R*R*((c^(3*A+1)*θ)^8*(Z+Bm)) = (R*((c^(3*A+1))^4*θ^4))^2*(Z+Bm) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),hθ₄,hK₉]
    calc _ = (c^(3*A+1))^4*Real.sqrt (Z+Bm)*(R*σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRσ (by positivity)
  have hone'' : x ≤ (b:ℝ)^(2*A+4)*x := le_mul_of_one_le_left hx.le (one_le_pow₀ hb₁)
  have t₃ : σ*((r^4 : ℕ)*(4*(1*Bf)+A*(A₀*1)))+(r^4 : ℕ)*(Cq*ξ+A*(22*Bm*θ^8)) ≤ K₀*((b:ℝ)^(2*A+4)*x)*R := by
    rw [hN,hθ₈]
    have h₁ : R*ξ ≤ x := (mul_le_mul_of_nonneg_left hξ hR₀).trans hRξ
    calc _ = ((4*(1*Bf)+A*(A₀*1))*(R*σ)+(Cq*(R*ξ)+A*(22*Bm)*(R*(1/(b:ℝ)^(32*(3*A^2))))))*R := by ring
      _ ≤ ((4*(1*Bf)+A*(A₀*1))*x+(Cq*x+A*(22*Bm)*x))*R := by gcongr
      _ = K₀*x*R := by rw [hK₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hone'' p₀) hR₀
  have hcur : currentSize Λ A₀ A₁ c Bm A (u+g) w (2*u+F) (r^4) (Cν*x) (C₁/(b:ℝ)^(A*A)) σ b s₁ θ ≤ (K₆+K₈+K₉)*((b:ℝ)^(2*A+4)*x) := by
    unfold currentSize
    dsimp only
    rw [← hωe]
    calc _ ≤ K₆*((b:ℝ)^(2*A+4)*x)+(K₈*((b:ℝ)^(2*A+4)*x)+K₉*((b:ℝ)^(2*A+4)*x)) :=
          add_le_add (hω.trans (mul_le_mul_of_nonneg_left hle p₆)) (add_le_add t₁ (t₂.trans (mul_le_mul_of_nonneg_left hone'' p₉)))
      _ = _ := by ring
  rw [add_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right hcur (Real.sqrt_nonneg _)) t₃).trans (le_of_eq ?_)
  rw [hsq,← hR]
  ring

end Kpz.ThermalCorrected
