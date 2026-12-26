import Kpz.ThermalOrder.Supplies
import Kpz.ThermalOrder.Choice

/-!
# Numerical estimates for one step of the induction

With the lengths chosen as powers of one number, the operator norms are bounded by an exponential that increases more slowly than all inverse exponentials from the separations. The remaining errors are small powers of the
length, or small multiples of the error for the shorter blocks.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {η : Bond d}

/-- The bound for the operator norm of the primitive on a block of `s` sites. -/
def growth (s : ℕ) : ℝ := Real.exp ((s:ℝ)^(1/8:ℝ))

theorem growth_mono : Monotone growth := fun s t h => Real.exp_le_exp.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num))

theorem growth_nonneg (s : ℕ) : 0 ≤ growth s := (Real.exp_pos _).le

variable {u : ℝ} {m M k₁ k₂ h L a₀ P q₀ w J₁ : ℕ}

set_option maxRecDepth 4000 in
/-- The norms on much shorter blocks. -/
theorem growth_short (hh : (h:ℝ) = u^160) {k s : ℕ} (hk : 0 < k) (hs : k^8*s ≤ h) : growth s ≤ Real.exp (1/k*u^20) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine Real.exp_le_exp.mpr ?_
  have h₁ : (k:ℝ)^8*s ≤ h := by exact_mod_cast hs
  have h₂ : (s:ℝ) ≤ (1/k*u^20)^8 := by
    rw [mul_pow,← pow_mul,div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,← hh]
    exact h₁
  have h₃ : 0 ≤ 1/(k:ℝ)*u^20 := by positivity
  calc _ ≤ ((1/k*u^20)^8)^(1/8:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h₂ (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul h₃]
      norm_num

namespace Lengths
variable (S : Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁)
include S

set_option maxRecDepth 4000 in
theorem natural : (0:ℝ) < h ∧ (2^J₁*q₀:ℕ) ≤ (h:ℝ) ∧ (w:ℝ) ≤ h := by
  have hu : 0 < u := lt_of_lt_of_le one_pos S.large
  have h₀ : (0:ℝ) < h := by rw [S.height]; exact pow_pos hu _
  have h₁ : 0 < h := by exact_mod_cast h₀
  have h₂ : 0 < k₂ := by
    rcases Nat.eq_zero_or_pos k₂ with hk | hk
    · have := S.size.2
      rw [hk] at this
      omega
    · exact hk
  have h₃ : 0 < k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with hk | hk
    · have := S.edge.2
      rw [hk] at this
      omega
    · exact hk
  exact ⟨h₀,by exact_mod_cast (Nat.le_mul_of_pos_left _ h₂).trans S.size.1,by exact_mod_cast (Nat.le_mul_of_pos_left _ h₃).trans S.edge.1⟩

end Lengths

set_option maxRecDepth 4000 in
/-- The operator norms at one length. -/
theorem norm_bound (η : Bond d) {b : ℝ} (hb : 0 ≤ b) (hm : 3 ≤ m) (M k₁ : ℕ) (hk₂ : 8^8 ≤ k₂) (hk₁ : 2 ≤ k₁) : ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) →
    fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀) ≤ Real.exp (1/4*u^20) ∧ stageNorm (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b m P (2^J₁*q₀) J₁ (h+2*w) (2^J₁*q₀) ≤ Real.exp (7/16*u^20) := by
  let c₁ := 2*(1+‖η.h‖)+b
  have hc₁ : 0 ≤ c₁ := by positivity
  filter_upwards [exponential_dominates c₁ 1 (show (0:ℝ) < 1/8 by norm_num) 160 (show 5 < 20 by norm_num) (by norm_num),
    exponential_dominates (320*2*24640200*2*256*c₁^3) 3 (show (0:ℝ) < 1/16 by norm_num) 977 (show 5 < 20 by norm_num) (by norm_num)] with u d₁ d₂ h L a₀ P q₀ w J₁ S n hn
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  have hup (k : ℕ) : 1 ≤ u^k := one_le_pow₀ hu
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hh := S.height
  let Q := 2^J₁*q₀
  change (Q:ℝ) ≤ h at hQ
  rw [hh] at hQ
  have hQ₀ : (0:ℝ) ≤ Q := Nat.cast_nonneg _
  let E := Real.exp (u^5)
  let G := Real.exp (1/8*u^20)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hG : 1 ≤ G := Real.one_le_exp (by positivity)
  have hgr : growth Q ≤ G := by
    have := growth_short (k:=8) hh (by norm_num) (s:=Q) ((Nat.mul_le_mul_right _ hk₂).trans S.size.1)
    exact_mod_cast this
  have hgr₀ := growth_nonneg Q
  have hη := norm_nonneg η.h
  have hEG : 1 ≤ E*G := one_le_mul_of_one_le_of_one_le hE hG
  have e₁ : fillNorm η b n (growth Q) Q ≤ c₁*u^160*(E*G) := by
    have a₁ : 1+n*‖η.h‖ ≤ (1+‖η.h‖)*E := by
      have : (n:ℝ)*‖η.h‖ ≤ E*‖η.h‖ := mul_le_mul_of_nonneg_right (by linarith) hη
      linarith
    have a₂ : (1+n*‖η.h‖)*growth Q ≤ (1+‖η.h‖)*E*G := mul_le_mul a₁ hgr hgr₀ (by positivity)
    have a₃ : (1+‖η.h‖)*E*G ≤ (1+‖η.h‖)*E*G*u^160 := le_mul_of_one_le_right (by positivity) (hup 160)
    have a₄ : Q*b ≤ u^160*b*(E*G) := (mul_le_mul_of_nonneg_right hQ hb).trans (le_mul_of_one_le_right (by positivity) hEG)
    unfold fillNorm
    calc _ = 2*((1+n*‖η.h‖)*growth Q)+Q*b := by ring
      _ ≤ 2*((1+‖η.h‖)*E*G*u^160)+u^160*b*(E*G) := by linarith
      _ = _ := by simp only [c₁]; ring
  let N' := fillNorm η b n (growth Q) Q
  have hN' : 0 ≤ N' := by simp only [N']; unfold fillNorm; positivity
  refine ⟨e₁.trans ?_,?_⟩
  · calc _ = c₁*u^160*Real.exp (1*u^5)*G := by rw [one_mul]; ring
      _ ≤ Real.exp (1/8*u^20)*G := mul_le_mul_of_nonneg_right d₁ (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · have e₂ : slotNorm N' b m P Q ≤ 4*c₁*u^164*(E*G) := by
      have a₁ : (m:ℝ)^P*N' ≤ u^4*(c₁*u^160*(E*G)) := mul_le_mul S.steps.1 e₁ hN' (by positivity)
      have a₂ : Q*b ≤ u^4*(c₁*u^160*(E*G)) := by
        have hbc : b ≤ c₁ := by simp only [c₁]; linarith
        calc _ ≤ u^160*c₁ := mul_le_mul hQ hbc hb (by positivity)
          _ ≤ u^160*c₁*(u^4*(E*G)) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (hup 4) hEG)
          _ = _ := by ring
      unfold slotNorm
      calc _ ≤ 2*(u^4*(c₁*u^160*(E*G))+u^4*(c₁*u^160*(E*G))) := by linarith
        _ = _ := by ring
    have hslot : 0 ≤ slotNorm N' b m P Q := by unfold slotNorm; positivity
    have e₃ : cellNorm N' b m P Q ≤ 256*c₁^3*u^496*(E*G)^3 := by
      have a₁ : (3:ℝ)^P ≤ u^4 := (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) P).trans S.steps.1
      unfold cellNorm
      calc _ ≤ 4*u^4*(4*c₁*u^164*(E*G))^3 := by gcongr
        _ = _ := by ring
    have hcell : 0 ≤ cellNorm N' b m P Q := by unfold cellNorm; positivity
    have e₄ : ((h+2*w:ℕ):ℝ) ≤ 2*u^160 := by
      have : 2*w ≤ h := (Nat.mul_le_mul_right _ hk₁).trans S.edge.1
      have : ((h+2*w:ℕ):ℝ) ≤ ((2*h:ℕ):ℝ) := by exact_mod_cast (by omega : h+2*w ≤ 2*h)
      push_cast at this ⊢
      linarith
    have e₅ : (Q:ℝ)+1 ≤ 2*u^160 := by linarith [hup 160]
    have e₆ : (E*G)^3 = Real.exp (3*u^5)*Real.exp (3/8*u^20) := by
      rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    unfold stageNorm
    calc _ ≤ 320*u*((2*u^160)*(24640200*(2*u^160*u^160)*(256*c₁^3*u^496*(E*G)^3))) := by
          have := S.levels.2
          gcongr
      _ = 320*2*24640200*2*256*c₁^3*u^977*Real.exp (3*u^5)*Real.exp (3/8*u^20) := by rw [e₆]; ring
      _ ≤ Real.exp (1/16*u^20)*Real.exp (3/8*u^20) := mul_le_mul_of_nonneg_right d₂ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxRecDepth 4000 in
/-- The error decreases more slowly than the first power of `1/u`. -/
theorem loss_lower {K₀ B δ : ℝ} (hK : 1 ≤ K₀) (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/160) (hu : 1 ≤ u) (hh : (h:ℝ) = u^160) : u⁻¹ ≤ loss K₀ B δ h := by
  have hu₀ : 0 < u := by linarith
  have hh₀ : (0:ℝ) < h := by rw [hh]; exact pow_pos hu₀ _
  have h₁ : u⁻¹ = (h:ℝ)^(-(1/160):ℝ) := by
    rw [Real.rpow_neg hh₀.le,hh,← Real.rpow_natCast,← Real.rpow_mul hu₀.le]
    norm_num
  have hh₁ : (1:ℝ) ≤ h := by rw [hh]; exact one_le_pow₀ hu
  have h₂ : (h:ℝ)^(-(1/160):ℝ) ≤ (B/h)^δ := by
    calc _ ≤ (h:ℝ)^(-δ) := Real.rpow_le_rpow_of_exponent_le hh₁ (by linarith)
      _ = (1/h)^δ := by rw [one_div,Real.inv_rpow hh₀.le,Real.rpow_neg hh₀.le]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by gcongr) hδ
  rw [h₁,loss]
  exact h₂.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) hK)

set_option maxRecDepth 4000 in
/-- The conditions for the grids. -/
theorem mesh_exists (η : Bond d) {b C κ Λ K₀ δ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K₀) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/160) (hm : 6*Λ ≤ m) (hmδ : ((100*m:ℕ):ℝ)^δ ≤ 2) (l M k₁ : ℕ) (hk₂ : 8^8 ≤ k₂) (hk₁ : 2 ≤ k₁) :
    ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) → ∀ B : ℝ, 1 ≤ B → B ≤ h →
      Mesh η C κ b Λ K₀ B δ l growth n h m P a₀ q₀ (2^J₁*q₀) (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) := by
  have hm₃ : 3 ≤ m := by
    have : (3:ℝ) ≤ m := by linarith
    exact_mod_cast this
  filter_upwards [norm_bound η hb hm₃ M k₁ hk₂ hk₁,power_dominates 8 (show 0 < 35 by norm_num),power_dominates (2*l) (show 0 < 39 by norm_num),power_dominates 100 (show 40 < 80 by norm_num),power_dominates K₀ (show 0 < 34 by norm_num),
    exponential_dominates (10*C) (1/2) hκ 6 (show 20 < 35 by norm_num) (by norm_num)] with u d₁ d₂ d₃ d₄ d₅ d₆ h L a₀ P q₀ w J₁ S n hn B hB hBh
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  have hh₀ : (0:ℝ) < h := S.natural.1
  have hm₀ : (0:ℝ) < m := by linarith
  have hfine := S.finest
  have hlow := loss_lower hK hB hδ hδ' hu S.height
  rw [pow_zero,mul_one] at d₂ d₃ d₅
  have cast₁ : ((m^(a₀-P):ℕ):ℝ) = (m:ℝ)^(a₀-P) := by push_cast; rfl
  refine ⟨hm,hΛ,hmδ,S.finer.1,S.finer.2,?_,?_,?_,by exact_mod_cast S.natural.2.1,le_rfl,?_,?_⟩
  · have : (8:ℝ) ≤ (m:ℝ)^(a₀-P) := d₂.trans hfine
    exact_mod_cast this
  · have : 2*(l:ℝ) ≤ (m:ℝ)^a₀ := d₃.trans S.grid.1
    exact_mod_cast this
  · have : 100*(m:ℝ)^a₀ ≤ q₀ := (mul_le_mul_of_nonneg_left S.grid.2 (by norm_num)).trans (d₄.trans S.start.1)
    exact_mod_cast this
  · have hN := (d₁ h L a₀ P q₀ w J₁ S n hn).1
    have hN₀ : 0 ≤ fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀) := by
      have := growth_nonneg (2^J₁*q₀)
      unfold fillNorm
      positivity
    have h₁ : Real.exp (-(κ*(m^(a₀-P):ℕ))) ≤ Real.exp (-(κ*u^35)) := Real.exp_le_exp.mpr (by rw [cast₁]; nlinarith)
    have h₂ : (2*(m:ℝ)^P+8) ≤ 10*u^4 := by
      have := S.steps.1
      have : 1 ≤ u^4 := one_le_pow₀ hu
      linarith
    have h₃ : fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)^2 ≤ Real.exp (1/2*u^20) := by
      refine (pow_le_pow_left₀ hN₀ hN 2).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h₄ : u⁻¹^2 ≤ loss K₀ B δ h^2 := pow_le_pow_left₀ (by positivity) hlow 2
    refine le_trans ?_ h₄
    calc _ ≤ 10*u^4*(C*Real.exp (-(κ*u^35))*Real.exp (1/2*u^20)) := by gcongr
      _ = u⁻¹^2*(10*C*u^6*Real.exp (1/2*u^20)*Real.exp (-(κ*u^35))) := by field_simp
      _ ≤ u⁻¹^2*(Real.exp (κ*u^35)*Real.exp (-(κ*u^35))) := by gcongr
      _ = _ := by rw [← Real.exp_add]; simp
  · rw [cast₁]
    refine le_trans ?_ hfine
    have h₁ : (B/(1:ℕ))^δ ≤ u := by
      calc _ ≤ (h:ℝ)^(1/160:ℝ) := by
            rw [Nat.cast_one,div_one]
            exact (Real.rpow_le_rpow (by linarith) hBh hδ).trans (Real.rpow_le_rpow_of_exponent_le (hB.trans hBh) hδ')
        _ = u := by
          rw [S.height,← Real.rpow_natCast,← Real.rpow_mul hu₀.le]
          norm_num
    calc _ ≤ u^34*u := mul_le_mul d₅ h₁ (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = _ := by ring

set_option maxRecDepth 4000 in
/-- The other conditions on the lengths. -/
theorem stage_conditions {κ : ℝ} (hκ : 0 < κ) (l m₁ M : ℕ) (hk₁ : 320 ≤ k₁) (hk₂ : 32*k₁ ≤ k₂) : ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) →
    8*l < L ∧ tail κ l n L ≤ 1 ∧ 25*L+m₁+2 ≤ q₀ ∧ 16*(2^J₁*q₀) ≤ w ∧ 320*w ≤ h ∧ 0 < h ∧ reach (h+2*w) (2^J₁*q₀)^2*Real.exp (-(κ*(m^a₀:ℕ))) ≤ 1 := by
  filter_upwards [power_dominates (8*l+1) (show 0 < 10 by norm_num),exponential_dominates (Real.exp (2*κ*l)) 3 (show 0 < κ/4 by positivity) 0 (show 5 < 10 by norm_num) (by norm_num),power_dominates (52+m₁) (show 10 < 80 by norm_num),
    exponential_dominates (6160050*2) 0 hκ 480 (show 0 < 39 by norm_num) (by norm_num)] with u d₁ d₂ d₃ d₄ h L a₀ P q₀ w J₁ S n hn
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hh := S.height
  have hup (k : ℕ) : 1 ≤ u^k := one_le_pow₀ hu
  have hedge := S.edge
  have hsize := S.size
  have h₀ : 0 < h := by exact_mod_cast hh₀
  have h320 : 320*w ≤ h := (Nat.mul_le_mul_right _ hk₁).trans hedge.1
  refine ⟨?_,?_,?_,?_,h320,h₀,?_⟩
  · rw [pow_zero,mul_one] at d₁
    have : 8*(l:ℝ) < L := by linarith [S.spacing.1]
    exact_mod_cast this
  · unfold tail
    have h₁ : ((n:ℝ)+3)^3 ≤ Real.exp (3*u^5) := (pow_le_pow_left₀ (by positivity) hn 3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    have h₂ : Real.exp (-(κ*((L:ℝ)/4-2*l))) ≤ Real.exp (2*κ*l)*Real.exp (-(κ/4*u^10)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [S.spacing.1])
    rw [pow_zero,mul_one] at d₂
    calc _ ≤ Real.exp (3*u^5)*(Real.exp (2*κ*l)*Real.exp (-(κ/4*u^10))) := by gcongr
      _ = Real.exp (2*κ*l)*Real.exp (3*u^5)*Real.exp (-(κ/4*u^10)) := by ring
      _ ≤ Real.exp (κ/4*u^10)*Real.exp (-(κ/4*u^10)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; simp
  · have : 25*(L:ℝ)+m₁+2 ≤ q₀ := by
      have h₁ : (m₁:ℝ) ≤ m₁*u^10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (hup 10)
      calc _ ≤ (52+(m₁:ℝ))*u^10 := by linarith [S.spacing.2,hup 10]
        _ ≤ _ := d₃.trans S.start.1
    exact_mod_cast this
  · have hk : 0 < k₂ := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hk
    calc _ = 16*(k₂*(2^J₁*q₀)) := by ring
      _ ≤ 16*h := Nat.mul_le_mul_left _ hsize.1
      _ ≤ 16*(2*k₁*w) := Nat.mul_le_mul_left _ hedge.2
      _ = 32*k₁*w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk₂
  · rw [reach_sq]
    have h₁ : ((h+2*w:ℕ):ℝ) ≤ 2*u^160 := by
      have : ((h+2*w:ℕ):ℝ) ≤ ((2*h:ℕ):ℝ) := by exact_mod_cast (by omega : h+2*w ≤ 2*h)
      push_cast at this ⊢
      linarith
    have h₂ : ((2^J₁*q₀:ℕ):ℝ) ≤ u^160 := hQ.trans_eq hh
    have h₃ : Real.exp (-(κ*(m^a₀:ℕ))) ≤ Real.exp (-(κ*u^39)) := Real.exp_le_exp.mpr (by push_cast; nlinarith [S.grid.1])
    rw [zero_mul,Real.exp_zero,mul_one] at d₄
    calc _ ≤ 6160050*(2*u^160*(u^160)^2)*Real.exp (-(κ*u^39)) := by gcongr
      _ = 6160050*2*u^480*Real.exp (-(κ*u^39)) := by ring
      _ ≤ Real.exp (κ*u^39)*Real.exp (-(κ*u^39)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; simp

set_option maxRecDepth 4000 in
/-- The exponentially small terms. -/
theorem faint_small (η : Bond d) {b C κ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hκ : 0 < κ) (hm : 3 ≤ m) (M k₁ : ℕ) (hk₂ : 8^8 ≤ k₂) (hk₁ : 2 ≤ k₁) : ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) →
    stageFaint C κ (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b m P (2^J₁*q₀) J₁ (m^a₀) (h+2*w) (2^J₁*q₀) ≤ 1 ∧
      √(4*C*Real.exp (-(κ*(m^a₀:ℕ))))*stageNorm (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b m P (2^J₁*q₀) J₁ (h+2*w) (2^J₁*q₀) ≤ 1 := by
  filter_upwards [norm_bound η hb hm M k₁ hk₂ hk₁,exponential_dominates (4*C*192^2) (7/8) hκ 0 (show 20 < 39 by norm_num) (by norm_num)] with u d₁ d₂ h L a₀ P q₀ w J₁ S n hn
  obtain ⟨-,hT⟩ := d₁ h L a₀ P q₀ w J₁ S n hn
  have hu := S.large
  have hT₀ : 0 ≤ stageNorm (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b m P (2^J₁*q₀) J₁ (h+2*w) (2^J₁*q₀) := by
    have := growth_nonneg (2^J₁*q₀)
    unfold stageNorm cellNorm slotNorm fillNorm
    positivity
  have hexp : Real.exp (-(κ*(m^a₀:ℕ))) ≤ Real.exp (-(κ*u^39)) := Real.exp_le_exp.mpr (by push_cast; nlinarith [S.grid.1])
  have key : 4*C*Real.exp (-(κ*(m^a₀:ℕ))) ≤ (Real.exp (-(7/16*u^20))/192)^2 := by
    rw [pow_zero,mul_one] at d₂
    have h₁ : (Real.exp (-(7/16*u^20)))^2 = Real.exp (-(7/8*u^20)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [div_pow,h₁,le_div_iff₀ (by norm_num)]
    calc _ ≤ 4*C*Real.exp (-(κ*u^39))*192^2 := by gcongr
      _ = 4*C*192^2*Real.exp (7/8*u^20)*(Real.exp (-(κ*u^39))*Real.exp (-(7/8*u^20))) := by
        have : Real.exp (7/8*u^20)*Real.exp (-(7/8*u^20)) = 1 := by rw [← Real.exp_add]; simp
        calc _ = 4*C*192^2*Real.exp (-(κ*u^39))*1 := by ring
          _ = _ := by rw [← this]; ring
      _ ≤ Real.exp (κ*u^39)*(Real.exp (-(κ*u^39))*Real.exp (-(7/8*u^20))) := by gcongr
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; simp
  have hr : √(4*C*Real.exp (-(κ*(m^a₀:ℕ)))) ≤ Real.exp (-(7/16*u^20))/192 := (Real.sqrt_le_left (by positivity)).mpr key
  have hone : Real.exp (-(7/16*u^20))*Real.exp (7/16*u^20) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · unfold stageFaint
    have hr' : √(2*(C*Real.exp (-(κ*(m^a₀:ℕ))))) ≤ Real.exp (-(7/16*u^20))/192 := (Real.sqrt_le_sqrt (by have := Real.exp_pos (-(κ*(m^a₀:ℕ))); nlinarith [mul_nonneg hC this.le])).trans hr
    calc _ ≤ 192*Real.exp (7/16*u^20)*(Real.exp (-(7/16*u^20))/192) := by gcongr
      _ = Real.exp (-(7/16*u^20))*Real.exp (7/16*u^20) := by ring
      _ ≤ _ := hone.le
  · calc _ ≤ Real.exp (-(7/16*u^20))/192*Real.exp (7/16*u^20) := by gcongr
      _ = Real.exp (-(7/16*u^20))*Real.exp (7/16*u^20)/192 := by ring
      _ ≤ _ := by rw [hone]; norm_num

/-- The constant for the size of the primitive in one step. -/
def stepCost (C b K : ℝ) (l V : ℕ) : ℝ := 34*primCost C b K l V+5*(V*b)

set_option maxRecDepth 4000 in
/-- The size of the primitive after one step. -/
theorem size_A (η : Bond d) {b C κ K θ Λ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hκ : 0 < κ) (hK : 0 ≤ K) (hΛ : 1 ≤ Λ) (hm : 3 ≤ m) (l V M : ℕ) (hk₂ : 8^8 ≤ k₂) (hk₁ : 2 ≤ k₁) (h₁ : 48*(V*b*K) ≤ θ*k₁) (h₂ : 1216000000*(V*b*slotCost C b l^3) ≤ θ*k₂) :
    ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) →
      stageA C κ (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b K Λ (Λ*(2*w:ℕ)*√(2*w:ℕ)) l L m P (2^J₁*q₀) J₁ (m^a₀) (h+2*w) (2^J₁*q₀) V ≤ (stepCost C b K l V+θ*Λ)*h*√h := by
  filter_upwards [faint_small η hb hC hκ hm M k₁ hk₂ hk₁,power_dominates 48 (show 30 < 80 by norm_num)] with u d₁ d₂ h L a₀ P q₀ w J₁ S n hn
  obtain ⟨hf,-⟩ := d₁ h L a₀ P q₀ w J₁ S n hn
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hroot : √(h:ℝ) = u^80 := by
    rw [S.height,show u^160 = (u^80)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hsc : 0 ≤ slotCost C b l := by unfold slotCost; positivity
  have hp : 0 ≤ primCost C b K l V := by unfold primCost nearCost; positivity
  have hk₁' : (0:ℝ) < k₁ := by exact_mod_cast (by omega : 0 < k₁)
  have hk₂' : (0:ℝ) < k₂ := by exact_mod_cast (by omega : 0 < k₂)
  let Q := 2^J₁*q₀
  have hw₁ : ((2*w:ℕ):ℝ) ≤ 2*h/k₁ := by
    rw [le_div_iff₀ hk₁']
    have : (k₁:ℝ)*w ≤ h := by exact_mod_cast S.edge.1
    push_cast
    linarith
  have hw₂ : ((2*w:ℕ):ℝ) ≤ h := by exact_mod_cast (Nat.mul_le_mul_right _ hk₁).trans S.edge.1
  have hQ₁ : (Q:ℝ) ≤ h/k₂ := by
    rw [le_div_iff₀ hk₂']
    have : (k₂:ℝ)*Q ≤ h := by exact_mod_cast S.size.1
    linarith
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have ha : ((h+2*w:ℕ):ℝ) ≤ 2*h := by push_cast at hw₂ ⊢; linarith
  have hsa : √((h+2*w:ℕ):ℝ) ≤ 2*√h := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hh₀.le]
    linarith
  have hh₁ : (1:ℝ) ≤ h := by rw [S.height]; exact one_le_pow₀ hu
  have hrh : 1 ≤ √(h:ℝ) := Real.one_le_sqrt.mpr hh₁
  let X := (h:ℝ)*√h
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hh₁ hrh
  have a₁ : V*(b*(12*K*(Λ*(2*w:ℕ)*√(2*w:ℕ)))) ≤ θ/2*Λ*X := by
    calc _ ≤ V*(b*(12*K*(Λ*(2*h/k₁)*√h))) := by gcongr
      _ = 48*(V*b*K)*(Λ*X)/(2*k₁) := by simp only [X]; ring
      _ ≤ θ*k₁*(Λ*X)/(2*k₁) := by gcongr
      _ = _ := by field_simp
  have a₂ : V*(b*(5*(60800000*slotCost C b l^3*√(h+2*w:ℕ)*(Q*(Λ/m))))) ≤ θ/2*Λ*X := by
    have : Λ/m ≤ Λ := div_le_self (by linarith) hm₁
    calc _ ≤ V*(b*(5*(60800000*slotCost C b l^3*(2*√h)*(h/k₂*Λ)))) := by gcongr
      _ = 1216000000*(V*b*slotCost C b l^3)*(Λ*X)/(2*k₂) := by simp only [X]; ring
      _ ≤ θ*k₂*(Λ*X)/(2*k₂) := by gcongr
      _ = _ := by field_simp
  have a₃ : V*(b*(5*stageFaint C κ (fillNorm η b n (growth Q) Q) b m P Q J₁ (m^a₀) (h+2*w) Q)) ≤ 5*(V*b)*X := by
    calc _ ≤ V*(b*(5*1)) := by gcongr
      _ = 5*(V*b)*1 := by ring
      _ ≤ _ := by gcongr
  have a₄ : 16*Q*√(h+2*w:ℕ)+L^3*√(16*((h+2*w:ℕ)*Q))+1 ≤ 34*X := by
    have b₁ : 16*Q*√(h+2*w:ℕ) ≤ 32*X := by
      calc _ ≤ 16*h*(2*√h) := by gcongr
        _ = _ := by simp only [X]; ring
    have b₂ : L^3*√(16*((h+2*w:ℕ)*Q)) ≤ X := by
      have c₁ : √(16*(((h+2*w:ℕ):ℝ)*Q)) ≤ 6*h := by
        rw [Real.sqrt_le_left (by positivity)]
        have : ((h+2*w:ℕ):ℝ)*Q ≤ 2*h*h := by gcongr
        nlinarith
      calc _ ≤ (2*u^10)^3*(6*h) := by have := S.spacing.2; gcongr
        _ = 48*u^30*h := by ring
        _ ≤ u^80*h := by gcongr
        _ = _ := by simp only [X]; rw [hroot]; ring
    linarith
  have a₅ := mul_le_mul_of_nonneg_left a₄ hp
  unfold stageA stepCost
  calc _ = V*(b*(12*K*(Λ*(2*w:ℕ)*√(2*w:ℕ))))+V*(b*(5*(60800000*slotCost C b l^3*√(h+2*w:ℕ)*(Q*(Λ/m)))))+V*(b*(5*stageFaint C κ (fillNorm η b n (growth Q) Q) b m P Q J₁ (m^a₀) (h+2*w) Q))+
        primCost C b K l V*(16*Q*√(h+2*w:ℕ)+L^3*√(16*((h+2*w:ℕ)*Q))+1) := by ring
    _ ≤ θ/2*Λ*X+θ/2*Λ*X+5*(V*b)*X+primCost C b K l V*(34*X) := by linarith
    _ = _ := by simp only [X]; ring

end Kpz.ThermalOrder
