import Kpz.ThermalOrder.SlowVector
import Kpz.ThermalOrder.Superdiffusion

/-!
# A lower power from an end response

With a power saving in blocks, the cutoff of the ordered pairs can be a power of the time smaller than one. The variance of the integrated current then grows faster than linearly by a power.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

/-- The lengths at the time `τ` for a cutoff of order `τ^(2/(2+α))`. -/
theorem power_scales {S α : ℝ} (hS : 1 ≤ S) (hα : 0 < α) (hα' : α ≤ 1/2) (m₁ : ℕ) {P Q : ℕ → Prop} (hP : ∀ᶠ h in atTop, P h) (hQ : ∀ᶠ r in atTop, Q r) :
    ∀ᶠ τ : ℝ in atTop, ∃ h r K : ℕ, 1 ≤ h ∧ Fits S τ m₁ (h^3*h) h r K ∧ K*h ≤ 2*r^4 ∧ 2*h^3 ≤ K ∧ edges (r^4+4*r+4) ≤ h^25 ∧ τ^2*((h:ℝ)^(-(2*α)))^2 ≤ ((h:ℝ)^4)^2 ∧ (h:ℝ)^4 ≤ 16*τ^(2/(2+α)) ∧ P h ∧ Q r := by
  let ρ := 1/(2*(2+α))
  have hρ : 0 < ρ := by positivity
  have lx : Tendsto (fun τ : ℝ => τ^ρ) atTop atTop := tendsto_rpow_atTop hρ
  have lh : Tendsto (fun τ : ℝ => ⌈τ^ρ⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp lx
  have lr : Tendsto (fun τ : ℝ => ⌈2*S*τ⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have hy : 0 < α/(2+α) := by positivity
  filter_upwards [lh.eventually hP,lr.eventually hQ,lh.eventually_ge_atTop (⌈4*S⌉₊+20),lr.eventually_ge_atTop (m₁+10),eventually_ge_atTop 1,lx.eventually_ge_atTop 1,(tendsto_rpow_atTop hy).eventually_ge_atTop 160] with τ h₁ h₂ h₃ h₄ hτ hx hbig
  generalize hh : ⌈τ^ρ⌉₊ = h at h₁ h₃
  generalize hr : ⌈2*S*τ⌉₊ = r at h₂ h₄
  have hτ₀ : 0 < τ := by linarith
  let x := τ^ρ
  have hx₀ : 0 < x := by linarith
  have e₁ : x ≤ h := by rw [← hh]; exact Nat.le_ceil _
  have e₂ : (h:ℝ) ≤ 2*x := by
    have := Nat.ceil_lt_add_one hx₀.le
    change ((⌈τ^ρ⌉₊:ℕ):ℝ) < _ at this
    rw [hh] at this
    linarith
  have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ : (0:ℝ) < h := by linarith
  have x₄ : x^4 = τ^(2/(2+α)) := by
    simp only [x,ρ]
    rw [← Real.rpow_natCast,← Real.rpow_mul hτ₀.le]
    congr 1
    push_cast
    field_simp
    norm_num
  have xτ : x^(2*(2+α)) = τ := by
    simp only [x,ρ]
    rw [← Real.rpow_mul hτ₀.le,one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have e₃ : (h:ℝ)^4 ≤ 16*τ^(2/(2+α)) := by
    rw [← x₄]
    calc _ ≤ (2*x)^4 := pow_le_pow_left₀ hh₀.le e₂ 4
      _ = _ := by ring
  have e₄ : 10*(h:ℝ)^4 ≤ τ := by
    have : τ^(2/(2+α))*τ^(α/(2+α)) = τ := by
      rw [← Real.rpow_add hτ₀,← add_div,div_self (by positivity),Real.rpow_one]
    have h₀ : 0 < τ^(2/(2+α)) := Real.rpow_pos_of_pos hτ₀ _
    calc _ ≤ τ^(2/(2+α))*160 := by linarith
      _ ≤ τ^(2/(2+α))*τ^(α/(2+α)) := mul_le_mul_of_nonneg_left hbig h₀.le
      _ = τ := this
  have e₅ : 2*S*τ ≤ r := by rw [← hr]; exact Nat.le_ceil _
  have hSτ : τ ≤ S*τ := le_mul_of_one_le_left hτ₀.le hS
  have e₆ : 2*τ ≤ r := by linarith
  have e₇ : (r:ℝ) ≤ 4*(S*τ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*S*τ by positivity)
    rw [hr] at this
    linarith
  have e₈ : 10*h^4 ≤ r := by
    have : 10*(h:ℝ)^4 ≤ r := by linarith
    exact_mod_cast this
  have e₉ : h ≤ h^4 := Nat.le_self_pow (by norm_num) h
  have e₁₀ : h^3*h = h^4 := by ring
  have hr₂ : 10*r ≤ r^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right r (by omega)
  have hr₄ : r^2 ≤ r^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hh₂ : 0 < h := by omega
  have hdiv := Nat.div_add_mod (r^4) h
  have hmod := Nat.mod_lt (r^4) hh₂
  have hK : (r^4/h+5)*h = h*(r^4/h)+5*h := by ring
  refine ⟨h,r,r^4/h+5,hh₂,⟨e₅,e₆,?_,?_,by omega,by omega,by omega⟩,by omega,?_,?_,?_,e₃,h₁,h₂⟩
  · rw [e₁₀]
    calc 2*h ≤ h*h := Nat.mul_le_mul_right h (by omega)
      _ = h^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hh₂ (by norm_num)
  · rw [e₁₀]
    omega
  · have : 2*h^3 ≤ r^4/h := by
      rw [Nat.le_div_iff_mul_le hh₂,mul_assoc,e₁₀]
      omega
    omega
  · have k₁ : τ ≤ (h:ℝ)^5 := by
      calc τ = x^(2*(2+α)) := xτ.symm
        _ ≤ (h:ℝ)^(2*(2+α)) := Real.rpow_le_rpow hx₀.le e₁ (by positivity)
        _ ≤ (h:ℝ)^(5:ℝ) := Real.rpow_le_rpow_of_exponent_le hh₁ (by linarith)
        _ = _ := by rw [← Real.rpow_natCast]; norm_num
    have k₂ : 4*S ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4*S⌉₊ ≤ h))
    have k₃ : (r:ℝ) ≤ (h:ℝ)^6 := by
      calc _ ≤ 4*S*τ := e₇.trans_eq (by ring)
        _ ≤ h*(h:ℝ)^5 := by gcongr
        _ = _ := by ring
    have k₄ : r ≤ h^6 := by exact_mod_cast k₃
    have k₅ : 20*r^4 ≤ h^25 := by
      calc _ ≤ h*(h^6)^4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left k₄ 4)
        _ = _ := by ring
    change 2*(r^4+4*r+4+1) ≤ _
    omega
  · have k₁ : τ ≤ (h:ℝ)^(2*(2+α)) := by
      calc τ = x^(2*(2+α)) := xτ.symm
        _ ≤ _ := Real.rpow_le_rpow hx₀.le e₁ (by positivity)
    calc _ ≤ ((h:ℝ)^(2*(2+α)))^2*((h:ℝ)^(-(2*α)))^2 := by gcongr
      _ = ((h:ℝ)^(2*(2+α)+-(2*α)))^2 := by rw [← mul_pow,← Real.rpow_add hh₀]
      _ = _ := by
        congr 1
        rw [show 2*(2+α)+-(2*α) = ((4:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]

/-- The arithmetic of the power bound. -/
theorem power_arithmetic {τ ℓ χ B D₀ V N K h y Q G c₁ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ) (hχ : 0 < χ) (hB : 0 < B) (hN : 0 < N) (hh : 0 < h) (hK : 0 ≤ K) (hV : 0 ≤ V) (hQ : 0 < Q) (hKN : K*h ≤ 2*N) (hτN : τ^2 ≤ N)
    (hy : τ^2*y^2 ≤ (h^4)^2) (hhQ : h^4 ≤ 16*Q) (hQG : Q*G = τ^3) (hG : τ^2 ≤ G) (hc : c₁*(6144*B^2*χ) = ℓ^2) (hc₀ : 0 < c₁) (hτD : 4*D₀^2 ≤ c₁*τ)
    (hbound : τ^3*(ℓ/(2*χ))^2 ≤ 12*(2*B^2*h^4*N/(N*χ)+τ^2*((2*B^2*h^4+2*B^2*y^2*(K/h^3))/(N*χ)))*(V+2*τ*D₀^2)) : c₁/2*G ≤ V := by
  have hU : 0 ≤ V+2*τ*D₀^2 := by positivity
  have h₀ : 0 < h^4 := by positivity
  have hcost : 2*B^2*h^4*N/(N*χ)+τ^2*((2*B^2*h^4+2*B^2*y^2*(K/h^3))/(N*χ)) ≤ 8*B^2*h^4/χ := by
    have e₁ : 2*B^2*h^4*N/(N*χ) = 2*B^2*h^4/χ := by field_simp
    have e₂ : τ^2*(2*B^2*h^4/(N*χ)) ≤ 2*B^2*h^4/χ := by
      calc _ ≤ N*(2*B^2*h^4/(N*χ)) := by gcongr
        _ = _ := by field_simp
    have e₃ : K/h^3 ≤ 2*N/h^4 := by
      rw [div_le_div_iff₀ (by positivity) h₀]
      calc _ = K*h*h^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKN (by positivity)
    have e₄ : τ^2*(2*B^2*y^2*(K/h^3)/(N*χ)) ≤ 4*B^2*h^4/χ := by
      calc _ ≤ τ^2*(2*B^2*y^2*(2*N/h^4)/(N*χ)) := by gcongr
        _ = 4*B^2*(τ^2*y^2)/(h^4*χ) := by field_simp; ring
        _ ≤ 4*B^2*(h^4)^2/(h^4*χ) := by gcongr
        _ = _ := by field_simp
    calc _ = 2*B^2*h^4*N/(N*χ)+τ^2*(2*B^2*h^4/(N*χ))+τ^2*(2*B^2*y^2*(K/h^3)/(N*χ)) := by ring
      _ ≤ 2*B^2*h^4/χ+2*B^2*h^4/χ+4*B^2*h^4/χ := by rw [e₁]; linarith
      _ = _ := by ring
  have h₁ : τ^3*(ℓ/(2*χ))^2 ≤ 12*(8*B^2*(16*Q)/χ)*(V+2*τ*D₀^2) := hbound.trans (by gcongr; exact hcost.trans (by gcongr))
  have h₂ : c₁*G ≤ V+2*τ*D₀^2 := by
    have e₁ : τ^3*(ℓ/(2*χ))^2 = c₁*G*(1536*B^2*Q/χ) := by
      rw [div_pow,← hc,← hQG]
      field_simp
      ring
    have e₂ : 12*(8*B^2*(16*Q)/χ)*(V+2*τ*D₀^2) = (V+2*τ*D₀^2)*(1536*B^2*Q/χ) := by ring
    rw [e₁,e₂] at h₁
    exact le_of_mul_le_mul_right h₁ (by positivity)
  have h₃ : 2*τ*D₀^2 ≤ c₁/2*τ^2 := by nlinarith
  have h₄ : c₁/2*τ^2 ≤ c₁/2*G := mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

variable {d w m₁ : ℕ} [NeZero d] {η : Bond d} {β δ : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d w} {q : One d}

/-- The variance of the current grows by a power faster than linearly if the operator at the left end is correlated with the total charge. -/
theorem EndConserved.power_growth (he : EndConserved η D c Z L R m₁) (hC : Charges η β ψ D) (hs : Saved η β ψ D δ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hp : 0 < G.susceptibility q)
    (hq : qᴴ = q) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hend : ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ T : ℝ in atTop, a*T^(2+δ/4/(2+δ/4)) ≤ ∫ s in (0:ℝ)..T, (G.charge q hc hp).spectrum.symm.variance 0 s := by
  obtain ⟨S,D₀,ε₀,hS,hD₀,hε₀,hbound⟩ := he.response_bound hC G hc hqψ hp hq hz hℓ hend
  obtain ⟨B,hB,htest⟩ := (he.local_form hC.conserved).test_power hC hs hδ.le hδ' 25
  obtain ⟨h₀,r₀,hbound⟩ := hbound 25
  let X := (G.charge q hc hp).spectrum.symm
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  let α := δ/4
  have hα : 0 < α := by positivity
  let y := 2+α/(2+α)
  have hy : 0 < y := by positivity
  let c₁ := ℓ^2/(6144*B^2*χ)
  have hc₁ : 0 < c₁ := by positivity
  suffices key : ∀ᶠ τ : ℝ in atTop, c₁/2*τ^y ≤ ∫ s in (0:ℝ)..2*τ, X.variance 0 s by
    refine ⟨c₁/2*(1/2)^y,by positivity,?_⟩
    filter_upwards [(tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num)).eventually key,eventually_gt_atTop 0] with T hT hT₀
    simp only [id_eq] at hT
    rw [show 2*(T/2) = T by ring] at hT
    refine le_trans (le_of_eq ?_) hT
    rw [show T/2 = 1/2*T by ring,Real.mul_rpow (by norm_num) hT₀.le]
    ring
  have hB' : ∀ᶠ h : ℕ in atTop, B*(h:ℝ)⁻¹ ≤ ε₀ := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul B
    rw [mul_zero] at this
    exact this.eventually_le_const hε₀
  have hsc := power_scales hS hα (by simp only [α]; linarith) (m₁+w+3) ((htest.and hB').and (eventually_ge_atTop h₀)) (eventually_ge_atTop r₀)
  filter_upwards [hsc,eventually_ge_atTop 1,eventually_ge_atTop (4*D₀^2/c₁)] with τ ⟨h,r,K,hh,c₁',c₉,c₁₀,c₁₁,c₁₂,c₁₃,⟨⟨t₁,t₃⟩,t₂⟩,t₄⟩ hτ hτ'
  have hτ₀ : 0 < τ := by linarith
  have hh₀ : (0:ℝ) < h := by exact_mod_cast hh
  let N := r^4
  let n₁ := N+4*r+4
  let n := edges n₁
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hn : n = 2*(n₁+1) := rfl
  obtain ⟨-,c₄,-,c₅,c₆,c₇,c₈⟩ := id c₁'
  have hN₀ : (0:ℝ) < N := by
    have : (0:ℝ) < r := by linarith
    simp only [N]
    push_cast
    positivity
  let a : ℤ := (n₁+1:ℕ)-2*h
  have hKh : ((K:ℤ)+2*(h:ℤ)^3)*h = (K*h:ℕ)+2*(h^3*h:ℕ) := by push_cast; ring
  obtain ⟨Y,k₁,k₂,k₃⟩ := t₁ n K a c₁₁ c₁₀ (by simp only [a]; push_cast; omega) (by rw [hKh]; simp only [a]; generalize h^3*h = M at c₅ ⊢; push_cast; omega)
  let z := (h:ℝ)^(-(δ/2))
  have hKN : (K:ℝ)*h ≤ 2*N := by exact_mod_cast c₉
  have e₄ : (h:ℝ)^3*h = (h:ℝ)^4 := by ring
  rw [e₄] at k₁ k₂
  have hsize : deviation H 1 Y^2 ≤ 2*B^2*(h:ℝ)^4*N := by
    calc _ ≤ (B*√(K*h*(h:ℝ)^4))^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) k₂ 2
      _ = B^2*(K*h*(h:ℝ)^4) := by rw [mul_pow,Real.sq_sqrt (by positivity)]
      _ ≤ B^2*(2*N*(h:ℝ)^4) := by gcongr
      _ = _ := by ring
  have hmove : deviation H 1 (dot H₀ Y)^2 ≤ 2*B^2*(h:ℝ)^4+2*B^2*z^2*(K/(h:ℝ)^3) := by
    calc _ ≤ (B*√((h:ℝ)^4)+B*z*√((K:ℝ)/(h:ℝ)^3))^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) k₁ 2
      _ ≤ 2*(B*√((h:ℝ)^4))^2+2*(B*z*√((K:ℝ)/(h:ℝ)^3))^2 := by linarith [sq_nonneg (B*√((h:ℝ)^4)-B*z*√((K:ℝ)/(h:ℝ)^3))]
      _ = _ := by rw [mul_pow B,mul_pow (B*z),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; ring
  have hb := hbound τ _ _ (h^3*h) h r K _ (taper_cutoff (by positivity)) t₂ t₄ hτ₀ c₁' c₁₁ Y hsize hmove fun x X' hX => (k₃ x X' (hX.mono (by push_cast; linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w]))).trans (mul_le_mul_of_nonneg_right t₃ (norm_nonneg _))
  have hτN : τ^2 ≤ N := by
    have h₁ : τ ≤ r := by linarith
    have h₂ : (r:ℝ)^2 ≤ N := by
      have : 0 < r := by
        have : (0:ℝ) < r := by linarith
        exact_mod_cast this
      exact_mod_cast Nat.pow_le_pow_right this (by norm_num : 2 ≤ 4)
    exact (pow_le_pow_left₀ hτ₀.le h₁ 2).trans h₂
  have hz' : z = (h:ℝ)^(-(2*α)) := by simp only [z,α]; congr 1; ring
  refine power_arithmetic (Q:=τ^(2/(2+α))) hτ₀ hℓ hχ hB hN₀ hh₀ (Nat.cast_nonneg K) (intervalIntegral.integral_nonneg (by linarith) fun s _ => X.variance_nonneg 0 s) (Real.rpow_pos_of_pos hτ₀ _) hKN hτN (by rw [hz']; exact c₁₂) c₁₃ ?_ ?_ ?_ hc₁ ?_ hb
  · simp only [y]
    rw [← Real.rpow_add hτ₀,← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
    ring
  · calc _ = τ^(2:ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hτ (by simp only [y]; linarith [show 0 < α/(2+α) by positivity])
  · simp only [c₁]
    field_simp
  · rw [div_le_iff₀ hc₁] at hτ'
    linarith

end Kpz.ThermalOrder
