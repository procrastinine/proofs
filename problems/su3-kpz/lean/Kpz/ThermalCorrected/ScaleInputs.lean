import Kpz.ThermalCorrected.ScaleBounds

/-!
# Numerical conditions on the scales

For a large base, the errors of the rows, of the end terms and of the exchange relations are small powers of the base, and all registers fit between the ends of the chain and the
cuts.
-/

noncomputable section
open Finset Filter
open Kpz.ThermalState (edges)
namespace Kpz.ThermalCorrected

theorem small_frac {K b : ℝ} {x y z : ℕ} (h : K*b^x/b^y ≤ 1/b^z) {X : ℝ} (hX : X ≤ K*b^x/b^y) : X ≤ 1/b^z := hX.trans h

/-- The conditions on the errors. -/
theorem scale_errors {A o : ℕ} (hA : 10 ≤ A) (ho : 180*A^2 ≤ o) {C D₀ E₁ E₂ χ s₂ β' : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hχ : 0 ≤ χ) (hs : 0 ≤ s₂) (hβ : 0 ≤ β') :
    ∀ᶠ b : ℕ in atTop, ∀ {r : ℕ}, (r:ℝ) ≤ (b:ℝ)^(3*A^2) →
      A*(b:ℝ)^(2*A+1)*((2*(edges (r^4)+1 : ℕ)+1)*D₀/(b:ℝ)^(2*o+2))+χ*((edges (r^4)+1 : ℕ)^2*(2*(C*A/(b:ℝ)^3)^(2*o+1+1))) ≤ 1/(b:ℝ)^(52*(3*A^2)) ∧
      χ^2*(C*A/(b:ℝ)^3) ≤ 1 ∧ (C*A/(b:ℝ)^3)^(2*o+1) ≤ 1/(b:ℝ)^(32*(3*A^2)) ∧
      (A*(b:ℝ)^(2*A+1))^2*((2*(edges (r^4)+1 : ℕ)+1)*(E₂/(b:ℝ)^(2*o))) ≤ 1/(b:ℝ)^(32*(3*A^2)) ∧
      E₁*(A*(b:ℝ)^(2*A+1))^2*((edges (r^4) : ℕ)+2)/(b:ℝ)^o ≤ 1/(b:ℝ)^(52*(3*A^2)) ∧
      2*β'*(5*(1/(b:ℝ)^(52*(3*A^2))))*((r^4 : ℕ)*((b:ℝ)^((A+2)*(A+1))+2*((edges (r^4)+1 : ℕ)*s₂)))^2 ≤ 1 ∧
      5*(1/(b:ℝ)^(52*(3*A^2)))*((r^4 : ℕ):ℝ)^4 ≤ 1 ∧ 8*(β'*(1/(b:ℝ)^(52*(3*A^2)))) ≤ (1/(b:ℝ)^(16*(3*A^2)))^2 ∧
      1/(b:ℝ)^(52*(3*A^2))+1/(b:ℝ)^(32*(3*A^2)+1)+1/(b:ℝ)^(32*(3*A^2)+1) ≤ (1/(b:ℝ)^(4*(3*A^2)))^8 := by
  obtain ⟨G,hG⟩ : ∃ G, G = 3*A^2 := ⟨_,rfl⟩
  rw [← hG]
  have ho' : 60*G ≤ o := by omega
  have hAG : 30*A ≤ G := by rw [hG]; nlinarith
  have htop : (A+2)*(A+1) ≤ G := by rw [hG]; nlinarith
  have e₁ := power_small (2*(A*(11*D₀))) (x:=2*A+1+4*G) (y:=2*o+2) (z:=52*G) (by omega)
  have e₂ := power_small (2*(χ*(25*(2*(C*A)^(2*o+1+1))))) (x:=8*G) (y:=3*(2*o+1+1)) (z:=52*G) (by omega)
  have e₃ := power_small (χ^2*(C*A)) (x:=0) (y:=3) (z:=0) (by omega)
  have e₄ := power_small ((C*A)^(2*o+1)) (x:=0) (y:=3*(2*o+1)) (z:=32*G) (by omega)
  have e₅ := power_small (A^2*(11*E₂)) (x:=2*(2*A+1)+4*G) (y:=2*o) (z:=32*G) (by omega)
  have e₆ := power_small (E₁*A^2*6) (x:=2*(2*A+1)+4*G) (y:=o) (z:=52*G) (by omega)
  have e₇ := power_small (10*β'*(1+10*s₂)^2) (x:=16*G) (y:=52*G) (z:=0) (by omega)
  have e₈ := power_small 5 (x:=16*G) (y:=52*G) (z:=0) (by omega)
  have e₉ := power_small (8*β') (x:=0) (y:=52*G) (z:=32*G) (by omega)
  filter_upwards [e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉,eventually_ge_atTop 3] with b e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ hb r hr
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have hN : ((r^4 : ℕ):ℝ) ≤ (b:ℝ)^(4*G) := by
    rw [Nat.cast_pow,mul_comm 4 G,pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hr 4
  have hone : (1:ℝ) ≤ (b:ℝ)^(4*G) := one_le_pow₀ hb₁
  have hn : ((edges (r^4) : ℕ):ℝ) = 2*(r^4 : ℕ)+2 := by unfold edges; push_cast; ring
  have n₁ : ((edges (r^4)+1 : ℕ):ℝ) ≤ 5*(b:ℝ)^(4*G) := by rw [Nat.cast_add,Nat.cast_one,hn]; linarith
  have n₂ : ((edges (r^4) : ℕ):ℝ)+2 ≤ 6*(b:ℝ)^(4*G) := by rw [hn]; linarith
  have n₃ : 2*((edges (r^4)+1 : ℕ):ℝ)+1 ≤ 11*(b:ℝ)^(4*G) := by linarith
  have hhalf (z : ℕ) : 1/(b:ℝ)^z = 1/2*(1/(b:ℝ)^z)+1/2*(1/(b:ℝ)^z) := by ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hhalf]
    refine add_le_add ?_ ?_
    · have : A*(b:ℝ)^(2*A+1)*((2*(edges (r^4)+1 : ℕ)+1)*D₀/(b:ℝ)^(2*o+2)) ≤ 1/2*(2*(A*(11*D₀))*(b:ℝ)^(2*A+1+4*G)/(b:ℝ)^(2*o+2)) := by
        calc _ ≤ A*(b:ℝ)^(2*A+1)*((11*(b:ℝ)^(4*G))*D₀/(b:ℝ)^(2*o+2)) := by gcongr
          _ = _ := by rw [pow_add _ (2*A+1)]; ring
      linarith
    · have : χ*((edges (r^4)+1 : ℕ)^2*(2*(C*A/(b:ℝ)^3)^(2*o+1+1))) ≤ 1/2*(2*(χ*(25*(2*(C*A)^(2*o+1+1))))*(b:ℝ)^(8*G)/(b:ℝ)^(3*(2*o+1+1))) := by
        calc _ ≤ χ*((5*(b:ℝ)^(4*G))^2*(2*(C*A/(b:ℝ)^3)^(2*o+1+1))) := by gcongr
          _ = _ := by rw [div_pow (C*A),← pow_mul (b:ℝ) 3,show 8*G = 4*G*2 by ring,pow_mul _ (4*G) 2]; ring
      linarith
  · rw [pow_zero,mul_one,div_one,mul_div_assoc] at e₃
    exact e₃
  · rw [pow_zero,mul_one] at e₄
    rwa [div_pow,← pow_mul]
  · refine le_trans ?_ e₅
    calc _ ≤ (A*(b:ℝ)^(2*A+1))^2*((11*(b:ℝ)^(4*G))*(E₂/(b:ℝ)^(2*o))) := by gcongr
      _ = _ := by rw [pow_add _ (2*(2*A+1)),mul_comm 2 (2*A+1),pow_mul]; ring
  · refine le_trans ?_ e₆
    calc _ ≤ E₁*(A*(b:ℝ)^(2*A+1))^2*(6*(b:ℝ)^(4*G))/(b:ℝ)^o := by gcongr
      _ = _ := by rw [pow_add _ (2*(2*A+1)),mul_comm 2 (2*A+1),pow_mul]; ring
  · rw [pow_zero,div_one] at e₇
    refine le_trans ?_ e₇
    have h₁ : (b:ℝ)^((A+2)*(A+1)) ≤ (b:ℝ)^(4*G) := pow_le_pow_right₀ hb₁ (by omega)
    calc _ ≤ 2*β'*(5*(1/(b:ℝ)^(52*G)))*((b:ℝ)^(4*G)*((b:ℝ)^(4*G)+2*(5*(b:ℝ)^(4*G)*s₂)))^2 := by gcongr
      _ = _ := by rw [show 16*G = 4*G*4 by ring,pow_mul _ (4*G) 4]; ring
  · rw [pow_zero,div_one] at e₈
    refine le_trans ?_ e₈
    calc _ ≤ 5*(1/(b:ℝ)^(52*G))*((b:ℝ)^(4*G))^4 := by gcongr
      _ = _ := by rw [show 16*G = 4*G*4 by ring,pow_mul _ (4*G) 4]; ring
  · refine le_trans (le_of_eq ?_) (e₉.trans (le_of_eq ?_))
    · ring
    · rw [div_pow,one_pow,← pow_mul]
      congr 2
      ring
  · rw [div_pow,one_pow,← pow_mul,show 4*G*8 = 32*G by ring]
    have h₁ : 1/(b:ℝ)^(52*G) ≤ 1/(b:ℝ)^(32*G+1) := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb₁ (by omega))
    have h₂ : 3*(1/(b:ℝ)^(32*G+1)) ≤ 1/(b:ℝ)^(32*G) := by
      rw [pow_succ,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by linarith : (0:ℝ) < b) (32*G)]
    linarith

/-- The registers and the locality are short compared to the length. -/
theorem scale_lengths {A : ℕ} (hA : 10 ≤ A) (K : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ {r : ℕ}, Scales A b r →
    K*b^((A+2)*(A+1)) ≤ r ∧ K*(A*b^(2*A+1)) ≤ r ∧ K*b ≤ r ∧ r^4 ≤ 2^b := by
  obtain ⟨G,hG⟩ : ∃ G, G = 3*A^2 := ⟨_,rfl⟩
  have hAG : 30*A ≤ G := by rw [hG]; nlinarith
  have htop : (A+2)*(A+1)+1 ≤ G := by rw [hG]; nlinarith
  have hp : ∀ᶠ b : ℕ in atTop, ((b:ℝ)^(4*G)) ≤ 2^b := by
    have h₁ := (tendsto_pow_const_div_const_pow_of_one_lt (4*G) (one_lt_two : (1:ℝ) < 2)).eventually_le_const zero_lt_one
    filter_upwards [h₁] with b hb
    rwa [div_le_one (by positivity)] at hb
  filter_upwards [power_small ((K+1)*(A+1)*2^G) (x:=G-1) (y:=G) (z:=0) (by omega),hp,eventually_ge_atTop 1] with b h₁ h₂ hb r hr
  have hb₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hl := hr.lower
  have hu := hr.upper
  rw [← hG] at hl hu
  have h₃ : (K+1)*(A+1)*(b:ℝ)^(G-1) ≤ r := by
    rw [pow_zero,div_one,div_le_one (by positivity)] at h₁
    have h₄ : (2:ℝ)^G*((K+1)*(A+1)*(b:ℝ)^(G-1)) ≤ 2^G*r := by
      calc _ = (K+1)*(A+1)*2^G*(b:ℝ)^(G-1) := by ring
        _ ≤ _ := h₁.trans hl
    exact le_of_mul_le_mul_left h₄ (by positivity)
  have key (x : ℕ) (hx : x ≤ G-1) : (K:ℝ)*(A*(b:ℝ)^x) ≤ r ∧ (K:ℝ)*(b:ℝ)^x ≤ r := by
    have h₄ : (b:ℝ)^x ≤ (b:ℝ)^(G-1) := pow_le_pow_right₀ hb₁ hx
    have h₅ : 0 ≤ (b:ℝ)^x := by positivity
    constructor
    · refine le_trans ?_ h₃
      calc _ = (K:ℝ)*A*(b:ℝ)^x := by ring
        _ ≤ _ := by gcongr <;> linarith
    · refine le_trans ?_ h₃
      calc (K:ℝ)*(b:ℝ)^x = (K:ℝ)*1*(b:ℝ)^x := by ring
        _ ≤ _ := by gcongr <;> linarith [(Nat.cast_nonneg A : (0:ℝ) ≤ A)]
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (key ((A+2)*(A+1)) (by omega)).2
  · exact_mod_cast (key (2*A+1) (by omega)).1
  · have := (key 1 (by omega)).2
    rw [pow_one] at this
    exact_mod_cast this
  · have h₄ : ((r:ℝ))^4 ≤ 2^b := by
      refine le_trans ?_ h₂
      rw [mul_comm 4 G,pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
    exact_mod_cast h₄

end Kpz.ThermalCorrected
