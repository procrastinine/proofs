import Kpz.ThermalOrder.Numbers

/-!
# The error and the operator norm after one step

The error after one step is a small multiple of the error at the shorter lengths, extrapolated to the full length. The operator norm is a small multiple of its bound at the full length.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {u : ℝ} {m M k₁ k₂ h L a₀ P q₀ w J₁ : ℕ}

/-- The error at a comparable length. -/
theorem loss_near {K₀ B δ y : ℝ} (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) {s : ℕ} (hs : 0 < s) (hh : 0 < h) (hy : (h:ℝ) ≤ y*s) (hyδ : y^δ ≤ 2) : loss K₀ B δ s ≤ 2*loss K₀ B δ h := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [loss_ratio (t:=h) hB hs hh]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hs').mpr hy) hδ).trans hyδ) (loss_nonneg hK hB h)

set_option maxRecDepth 4000 in
/-- The part of the error that is a small power of the length. -/
theorem small_part (C b K : ℝ) (l V : ℕ) (hC : 0 ≤ C) (hb : 0 ≤ b) (hK : 0 ≤ K) (M k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ →
    V*(b*(5*stageLoss C b l (m^a₀) q₀ J₁ (J₁-6*M) (h+2*w)))+stageFlow C b K l L q₀ (h+2*w) V+10*(V*b) ≤ θ*u^79 := by
  let c₁ := 2*C*(l+1)^3*b^3
  have hc₁ : 0 ≤ c₁ := by positivity
  let c₂ := 124800000+168*√(4*k₂*64^M)
  have hc₂ : 0 ≤ c₂ := by positivity
  let c₃ := flowCost C b K V+nearCost C b K V
  have hf : 0 ≤ flowCost C b K V := by unfold flowCost; positivity
  have hn : 0 ≤ nearCost C b K V := by unfold nearCost; positivity
  have hc₃ : 0 ≤ c₃ := add_nonneg hf hn
  let c := V*(b*(5*(c₁*c₂)))+17*c₃+10*(V*b)
  filter_upwards [power_dominates (c/θ) (show 78 < 79 by norm_num)] with u d₁ h L a₀ P q₀ w J₁ S
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  have hup (i j : ℕ) (hij : i ≤ j) : u^i ≤ u^j := pow_le_pow_right₀ hu hij
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hq₀ : (0:ℝ) < q₀ := lt_of_lt_of_le (pow_pos hu₀ 80) S.start.1
  have hw₂ : ((2*w:ℕ):ℝ) ≤ h := by exact_mod_cast (Nat.mul_le_mul_right _ hk₁).trans S.edge.1
  have ha : ((h+2*w:ℕ):ℝ) ≤ 2*u^160 := by rw [← S.height]; push_cast at hw₂ ⊢; linarith
  have hsa : √((h+2*w:ℕ):ℝ) ≤ 2*u^80 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ _ := ha
      _ ≤ 4*u^160 := by have : 0 ≤ u^160 := by positivity
                        linarith
      _ = _ := by ring
  have hpow : 1/(2:ℝ)^(J₁-6*M) ≤ 4*k₂*64^M*(u⁻¹)^80 := by
    have h₁ : (h:ℝ) ≤ 2*k₂*(2^J₁*q₀) := by exact_mod_cast S.size.2
    have h₂ : (2:ℝ)^J₁ = 2^(J₁-6*M)*64^M := by
      rw [show (64:ℝ) = 2^6 by norm_num,← pow_mul,← pow_add]
      congr 1
      have := S.levels.1
      omega
    rw [h₂,S.height] at h₁
    have h₃ : u^160 ≤ 4*k₂*64^M*u^80*2^(J₁-6*M) := by
      calc _ ≤ _ := h₁
        _ ≤ 2*k₂*(2^(J₁-6*M)*64^M*(2*u^80)) := by have := S.start.2; gcongr
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    calc (1:ℝ) = u^160*(u⁻¹)^160 := by rw [← mul_pow,mul_inv_cancel₀ hu₀.ne',one_pow]
      _ ≤ 4*k₂*64^M*u^80*2^(J₁-6*M)*(u⁻¹)^160 := by gcongr
      _ = 4*k₂*64^M*(u⁻¹)^80*2^(J₁-6*M)*(u^80*(u⁻¹)^80) := by ring
      _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hu₀.ne',one_pow,mul_one]
  have hroot : √(1/(2:ℝ)^(J₁-6*M)) ≤ √(4*k₂*64^M)*(u⁻¹)^40 := by
    refine (Real.sqrt_le_sqrt hpow).trans_eq ?_
    rw [Real.sqrt_mul (by positivity),show (u⁻¹)^80 = ((u⁻¹)^40)^2 by ring,Real.sqrt_sq (by positivity)]
  have inv (i j : ℕ) : u^(i+j)*(u⁻¹)^j = u^i := by rw [pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hu₀.ne',one_pow,mul_one]
  have e₁ : stageLoss C b l (m^a₀) q₀ J₁ (J₁-6*M) (h+2*w) ≤ c₁*c₂*u^78 := by
    have h₁ : (J₁+1)*(195000*(m^a₀:ℕ)/q₀) ≤ 62400000*(u⁻¹)^39 := by
      calc _ ≤ 320*u*(195000*u^40/u^80) := by
            have := S.levels.2
            have := S.start.1
            have := S.grid.2
            push_cast
            gcongr
        _ = 62400000*(u^(1+40)*(u⁻¹)^80) := by rw [inv_pow]; field_simp; ring
        _ = 62400000*(u^(0+41)*(u⁻¹)^41*(u⁻¹)^39) := by ring
        _ = _ := by rw [inv]; ring
    have h₂ : √((h+2*w:ℕ):ℝ)*((J₁+1)*(195000*(m^a₀:ℕ)/q₀)+84*√(1/2^(J₁-6*M))) ≤ c₂*u^78 := by
      calc _ ≤ 2*u^80*(62400000*(u⁻¹)^39+84*(√(4*k₂*64^M)*(u⁻¹)^40)) := by gcongr
        _ = 124800000*(u^(41+39)*(u⁻¹)^39)+168*√(4*k₂*64^M)*(u^(40+40)*(u⁻¹)^40) := by ring
        _ = 124800000*u^41+168*√(4*k₂*64^M)*u^40 := by rw [inv,inv]
        _ ≤ 124800000*u^78+168*√(4*k₂*64^M)*u^78 := by
          have := hup 41 78 (by norm_num)
          have := hup 40 78 (by norm_num)
          gcongr
        _ = _ := by simp only [c₂]; ring
    unfold stageLoss
    calc _ ≤ c₁*(c₂*u^78) := mul_le_mul_of_nonneg_left h₂ hc₁
      _ = _ := by ring
  have e₂ : stageFlow C b K l L q₀ (h+2*w) V ≤ 17*c₃*u^78 := by
    have h₁ : √(((h+2*w:ℕ):ℝ)/q₀) ≤ 2*u^40 := by
      rw [Real.sqrt_le_left (by positivity),div_le_iff₀ hq₀]
      calc _ ≤ _ := ha
        _ ≤ (2*u^40)^2*u^80 := by have : 0 ≤ u^160 := by positivity
                                  nlinarith
        _ ≤ _ := by have := S.start.1; gcongr
    have h₂ : (L:ℝ)^3 ≤ 8*u^30 := (pow_le_pow_left₀ (Nat.cast_nonneg _) S.spacing.2 3).trans_eq (by ring)
    have h₃ : 1 ≤ u^78 := one_le_pow₀ hu
    have h₄ : L^3*√(((h+2*w:ℕ):ℝ)/q₀)+1 ≤ 17*u^78 := by
      have : (L:ℝ)^3*√(((h+2*w:ℕ):ℝ)/q₀) ≤ 8*u^30*(2*u^40) := by gcongr
      have := hup 70 78 (by norm_num)
      have : 8*u^30*(2*u^40) = 16*u^70 := by ring
      linarith
    have h₅ : 2*(L:ℝ)^3+1 ≤ 17*u^78 := by
      have := hup 30 78 (by norm_num)
      linarith
    unfold stageFlow
    calc _ ≤ flowCost C b K V*(17*u^78)+nearCost C b K V*(17*u^78) := by gcongr
      _ = _ := by simp only [c₃]; ring
  have e₃ : 10*(V*b) ≤ 10*(V*b)*u^78 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
  calc _ ≤ V*(b*(5*(c₁*c₂*u^78)))+17*c₃*u^78+10*(V*b)*u^78 := by gcongr
    _ = θ*(c/θ*u^78) := by simp only [c]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left d₁ hθ.le

namespace Lengths
variable (S : Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁)
include S

set_option maxRecDepth 4000 in
theorem ratios (hk₂ : 0 < k₂) (hk₁ : 2 ≤ k₁) : √((h+2*w:ℕ):ℝ) ≤ 2*√h ∧ √((2*w:ℕ):ℝ) ≤ √(2/k₁)*√h ∧ ((2^J₁*q₀:ℕ):ℝ)/w ≤ 2*(k₁/k₂) ∧ 0 < w ∧ 0 < q₀ := by
  have hu₀ : 0 < u := by linarith [S.large]
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hk₁' : (0:ℝ) < k₁ := by exact_mod_cast (by omega : 0 < k₁)
  have hk₂' : (0:ℝ) < k₂ := by exact_mod_cast hk₂
  have hw₀ : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h₀ | h₀
    · have := S.edge.2
      rw [h₀] at this
      have : 0 < h := by exact_mod_cast hh₀
      omega
    · exact h₀
  have hw₀' : (0:ℝ) < w := by exact_mod_cast hw₀
  have hq₀ : 0 < q₀ := by
    have : (0:ℝ) < q₀ := lt_of_lt_of_le (pow_pos hu₀ 80) S.start.1
    exact_mod_cast this
  have hedge : (h:ℝ) ≤ 2*k₁*w := by exact_mod_cast S.edge.2
  have hedge' : (k₁:ℝ)*w ≤ h := by exact_mod_cast S.edge.1
  have hsize' : (k₂:ℝ)*(2^J₁*q₀:ℕ) ≤ h := by exact_mod_cast S.size.1
  have hw₂ : ((2*w:ℕ):ℝ) ≤ h := by exact_mod_cast (Nat.mul_le_mul_right _ hk₁).trans S.edge.1
  refine ⟨?_,?_,?_,hw₀,hq₀⟩
  · rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt hh₀.le]
    push_cast at hw₂ ⊢
    linarith
  · rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hk₁']
    push_cast
    linarith
  · rw [div_le_iff₀ hw₀',← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hk₂']
    linarith

set_option maxRecDepth 4000 in
/-- The remainder after all refinements of the grids is a power of the length. -/
theorem remainder {Λ : ℝ} (hΛ : 1 ≤ Λ) (hm : 0 < m) (hmΛ : (2*Λ)^2 ≤ m) (hmu : √m ≤ u) : (2*(Λ/m))^P ≤ u⁻¹ := by
  have hu₀ : 0 < u := by linarith [S.large]
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hr₀ : 0 < √(m:ℝ) := Real.sqrt_pos.mpr hm₀
  have h₄ : 2*(Λ/m) ≤ (√(m:ℝ))⁻¹ := by
    have : 2*Λ ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le hmΛ
    rw [← mul_div_assoc,div_le_iff₀ hm₀]
    calc _ ≤ √(m:ℝ) := this
      _ = (√(m:ℝ))⁻¹*(√(m:ℝ)*√m) := by field_simp
      _ = _ := by rw [Real.mul_self_sqrt hm₀.le]
  have h₅ : u^2 ≤ √(m:ℝ)^(P+1) := by
    refine le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) ?_
    calc _ = u^4 := by ring
      _ ≤ (m:ℝ)^(P+1) := S.steps.2
      _ = _ := by rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt hm₀.le]
  calc _ ≤ ((√(m:ℝ))⁻¹)^P := pow_le_pow_left₀ (by positivity) h₄ P
    _ ≤ u⁻¹ := by
      rw [inv_pow]
      refine inv_anti₀ hu₀ (le_of_mul_le_mul_right ?_ hu₀)
      calc u*u = u^2 := by ring
        _ ≤ √(m:ℝ)^P*√m := h₅.trans_eq (pow_succ _ _)
        _ ≤ _ := by gcongr

/-- The errors at the lengths that occur in one step. -/
theorem losses {K₀ B δ : ℝ} (hK : 0 ≤ K₀) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hk₂ : 0 < k₂) (hk₁ : 2 ≤ k₁) (hδ₁ : (k₁:ℝ)^δ ≤ 2) (hδ₂ : (2*k₂*64^M:ℝ)^δ ≤ 2) :
    loss K₀ B δ (2*w) ≤ 2*loss K₀ B δ h ∧ ∀ J, J₁-6*M ≤ J → loss K₀ B δ (2^J*q₀) ≤ 2*loss K₀ B δ h := by
  obtain ⟨-,-,-,hw,hq⟩ := S.ratios hk₂ hk₁
  have hh : 0 < h := by exact_mod_cast S.natural.1
  have h₂ : loss K₀ B δ (2^(J₁-6*M)*q₀) ≤ 2*loss K₀ B δ h := loss_near hK hB hδ (by positivity) hh (y:=2*k₂*64^M) (by
    have hsize : (h:ℝ) ≤ 2*k₂*(2^J₁*q₀) := by exact_mod_cast S.size.2
    refine hsize.trans_eq ?_
    have : (2:ℝ)^J₁ = 2^(J₁-6*M)*64^M := by
      rw [show (64:ℝ) = 2^6 by norm_num,← pow_mul,← pow_add]
      congr 1
      have := S.levels.1
      omega
    push_cast
    rw [this]
    ring) hδ₂
  refine ⟨loss_near hK hB hδ (by omega) hh (y:=k₁) (by have : (h:ℝ) ≤ 2*k₁*w := by exact_mod_cast S.edge.2
                                                       push_cast; linarith) hδ₁,fun J hJ => (loss_anti hK hB hδ (by positivity) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hJ))).trans h₂⟩

end Lengths

set_option maxRecDepth 4000 in
/-- The error after one step. -/
theorem size_E (η : Bond d) {b C κ K θ Λ K₀ δ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hκ : 0 < κ) (hK : 0 ≤ K) (hΛ : 1 ≤ Λ) (hθ : 0 < θ) (hK₀ : 1 ≤ K₀) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/160) (hm : 3 ≤ m) (hmΛ : (2*Λ)^2 ≤ m) (l V : ℕ) (hM : 0 < M) (hk₂ : 8^8 ≤ k₂) (hk₁ : 2 ≤ k₁)
    (hδ₁ : (k₁:ℝ)^δ ≤ 2) (hδ₂ : (2*k₂*64^M:ℝ)^δ ≤ 2) (h₁ : 192*(V*b*K)*√(2/k₁) ≤ θ) (h₂ : 87552000000*(V*b*slotCost C b l^3)/√M ≤ θ) (h₃ : 43776000000*(V*b*slotCost C b l^3)*(k₁/k₂) ≤ θ) :
    ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) → ∀ B : ℝ, 1 ≤ B →
      stageE C b K (loss K₀ B δ (2*w)*√(2*w:ℕ)) l L (m^a₀) q₀ J₁ (J₁-6*M) (h+2*w) V+V*(b*stageRest C κ (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b (4*loss K₀ B δ (2^(J₁-6*M)*q₀)) ((2*(Λ/m))^P) l m P (2^J₁*q₀) J₁ (m^a₀) (h+2*w) (2^J₁*q₀) w M) ≤
        θ*loss K₀ B δ h*√h := by
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  filter_upwards [faint_small η hb hC hκ hm M k₁ hk₂ hk₁,small_part (m:=m) C b K l V hC hb hK M k₁ k₂ hk₁ (show 0 < θ/2 by positivity),power_dominates √m (show 0 < 1 by norm_num)] with u d₁ d₂ d₃ h L a₀ P q₀ w J₁ S n hn B hB
  obtain ⟨hf,hf'⟩ := d₁ h L a₀ P q₀ w J₁ S n hn
  have hsm := d₂ h L a₀ P q₀ w J₁ S
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hroot : √(h:ℝ) = u^80 := by
    rw [S.height,show u^160 = (u^80)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hlow := loss_lower (δ:=δ) hK₀ hB hδ hδ' hu S.height
  have hsc : 0 ≤ slotCost C b l := by unfold slotCost; positivity
  let Q := 2^J₁*q₀
  let Y := loss K₀ B δ h
  have hY : 0 ≤ Y := loss_nonneg (by linarith) (by linarith) h
  have hY₁ : 0 ≤ loss K₀ B δ (2*w) := loss_nonneg (by linarith) (by linarith) _
  have hY₂ : 0 ≤ loss K₀ B δ (2^(J₁-6*M)*q₀) := loss_nonneg (by linarith) (by linarith) _
  obtain ⟨hsa,b₂,b₅,-,-⟩ := S.ratios (by omega) hk₁
  obtain ⟨b₁,b₃'⟩ := S.losses (K₀:=K₀) (B:=B) (by linarith) (by linarith) hδ (by omega) hk₁ hδ₁ hδ₂
  have b₃ := b₃' _ le_rfl
  rw [pow_zero,mul_one,pow_one] at d₃
  have b₄ : (2*(Λ/m))^P ≤ Y := (S.remainder hΛ (by omega) hmΛ d₃).trans hlow
  have b₆ : 0 ≤ (2*(Λ/m))^P := by positivity
  change (Q:ℝ)/w ≤ _ at b₅
  have hroot₀ : 0 < √(M:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have f₁ : V*(b*(12*K*(loss K₀ B δ (2*w)*√(2*w:ℕ)))) ≤ θ/8*(Y*√h) := by
    calc _ ≤ V*(b*(12*K*(2*Y*(√(2/k₁)*√h)))) := by gcongr
      _ = 192*(V*b*K)*√(2/k₁)*(Y*√h)/8 := by ring
      _ ≤ θ*(Y*√h)/8 := by gcongr
      _ = _ := by ring
  have f₂ : V*(b*((152000000*slotCost C b l^3*√(h+2*w:ℕ)*(4*loss K₀ B δ (2^(J₁-6*M)*q₀)+(2*(Λ/m))^P))*(4/√M+Q/w))) ≤ θ/4*(Y*√h) := by
    calc _ ≤ V*(b*((152000000*slotCost C b l^3*(2*√h)*(4*(2*Y)+Y))*(4/√M+2*(k₁/k₂)))) := by gcongr
      _ = (87552000000*(V*b*slotCost C b l^3)/√M+43776000000*(V*b*slotCost C b l^3)*(k₁/k₂))*(Y*√h)/8 := by ring
      _ ≤ (θ+θ)*(Y*√h)/8 := by gcongr
      _ = _ := by ring
  have f₃ : θ/2*u^79 ≤ θ/2*(Y*√h) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hroot]
    calc _ = u⁻¹*u^80 := by field_simp
      _ ≤ _ := by gcongr
  have f₄ : V*(b*(5*(stageFaint C κ (fillNorm η b n (growth Q) Q) b m P Q J₁ (m^a₀) (h+2*w) Q+√(4*C*Real.exp (-(κ*(m^a₀:ℕ))))*stageNorm (fillNorm η b n (growth Q) Q) b m P Q J₁ (h+2*w) Q))) ≤ 10*(V*b) := by
    calc _ ≤ V*(b*(5*(1+1))) := by gcongr
      _ = _ := by ring
  have hpos : 0 ≤ Y*√h := by positivity
  unfold stageE stageRest
  calc _ = V*(b*(12*K*(loss K₀ B δ (2*w)*√(2*w:ℕ))))+V*(b*((152000000*slotCost C b l^3*√(h+2*w:ℕ)*(4*loss K₀ B δ (2^(J₁-6*M)*q₀)+(2*(Λ/m))^P))*(4/√M+Q/w)))+
        V*(b*(5*(stageFaint C κ (fillNorm η b n (growth Q) Q) b m P Q J₁ (m^a₀) (h+2*w) Q+√(4*C*Real.exp (-(κ*(m^a₀:ℕ))))*stageNorm (fillNorm η b n (growth Q) Q) b m P Q J₁ (h+2*w) Q)))+
        (V*(b*(5*stageLoss C b l (m^a₀) q₀ J₁ (J₁-6*M) (h+2*w)))+stageFlow C b K l L q₀ (h+2*w) V) := by ring
    _ ≤ θ/8*(Y*√h)+θ/4*(Y*√h)+θ/2*(Y*√h) := by linarith
    _ ≤ θ*(Y*√h) := by nlinarith [mul_nonneg hθ.le hpos]
    _ = _ := by ring

set_option maxRecDepth 4000 in
/-- The operator norm after one step. -/
theorem size_N (η : Bond d) {b K θ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hθ : 0 < θ) (hm : 3 ≤ m) (V M : ℕ) (hk₂ : 8^8 ≤ k₂) (hk₁ : 512 ≤ k₁) : ∀ᶠ u : ℝ in atTop, ∀ h L a₀ P q₀ w J₁ : ℕ, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ → ∀ n : ℕ, (n:ℝ)+3 ≤ Real.exp (u^5) →
    stageN (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b K (growth (2*w)) n w m P (2^J₁*q₀) J₁ (h+2*w) (2^J₁*q₀) V ≤ θ*growth h := by
  filter_upwards [norm_bound η hb hm M k₁ hk₂ (by omega),exponential_dominates (2*(162*(1+V)*b^4)/θ) 1 (show (0:ℝ) < 1 by norm_num) 320 (show 5 < 20 by norm_num) (by norm_num),
    exponential_dominates (2*(V*(b*(12*K+5)))/θ) 0 (show (0:ℝ) < 1/2 by norm_num) 0 (show 5 < 20 by norm_num) (by norm_num)] with u d₁ d₂ d₃ h L a₀ P q₀ w J₁ S n hn
  have hT := (d₁ h L a₀ P q₀ w J₁ S n hn).2
  have hu := S.large
  have hu₀ : 0 < u := by linarith
  obtain ⟨hh₀,hQ,hw⟩ := S.natural
  have hgr : growth h = Real.exp (u^20) := by
    unfold growth
    congr 1
    rw [S.height,← Real.rpow_natCast,← Real.rpow_mul hu₀.le,← Real.rpow_natCast]
    norm_num
  have hg₂ : growth (2*w) ≤ Real.exp (1/2*u^20) := by
    have h₀ : 2^8*(2*w) ≤ h := by
      calc _ = 512*w := by ring
        _ ≤ k₁*w := Nat.mul_le_mul_right _ hk₁
        _ ≤ _ := S.edge.1
    have := growth_short (k:=2) S.height (by norm_num) h₀
    exact_mod_cast this
  have hT' := hT.trans (Real.exp_le_exp.mpr (show 7/16*u^20 ≤ 1/2*u^20 by have : 0 ≤ u^20 := by positivity
                                                                          linarith))
  have h₁ : V*(b*(12*K*growth (2*w)+5*stageNorm (fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)) b m P (2^J₁*q₀) J₁ (h+2*w) (2^J₁*q₀))) ≤ θ/2*Real.exp (u^20) := by
    rw [pow_zero,mul_one,zero_mul,Real.exp_zero,mul_one] at d₃
    calc _ ≤ V*(b*(12*K*Real.exp (1/2*u^20)+5*Real.exp (1/2*u^20))) := by gcongr
      _ = θ/2*(2*(V*(b*(12*K+5)))/θ*Real.exp (1/2*u^20)) := by field_simp
      _ ≤ θ/2*(Real.exp (1/2*u^20)*Real.exp (1/2*u^20)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h₂ : (n+3)*(2*(1+V)*(8*w+1)^2*b^4) ≤ θ/2*Real.exp (u^20) := by
    have a₁ : 8*(w:ℝ)+1 ≤ 9*u^160 := by
      have := one_le_pow₀ hu (n:=160)
      rw [S.height] at hw
      linarith
    rw [one_mul,one_mul] at d₂
    calc _ ≤ Real.exp (u^5)*(2*(1+V)*(9*u^160)^2*b^4) := by gcongr
      _ = θ/2*(2*(162*(1+V)*b^4)/θ*u^320*Real.exp (u^5)) := by field_simp; ring
      _ ≤ _ := by gcongr
  unfold stageN
  rw [hgr]
  linarith

end Kpz.ThermalOrder
