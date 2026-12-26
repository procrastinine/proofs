import Kpz.ThermalOrder.Closing
import Kpz.ThermalOrder.Average

/-!
# One step of the induction over the length

Approximate primitives for all shorter blocks give approximate primitives for a block of `h` sites, with a smaller constant in the error.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

/-- A small power of a fixed number is close to one. -/
theorem small_exponent (y : ℝ) {a : ℝ} (ha : 1 < a) (hy : 1 ≤ y) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → y^δ ≤ a := by
  have h₁ := Real.log_pos ha
  have h₂ := Real.log_nonneg hy
  refine ⟨Real.log a/(Real.log y+1),by positivity,fun δ h₀ hδ => ?_⟩
  rw [Real.rpow_def_of_pos (by linarith),← Real.exp_log (show 0 < a by linarith)]
  refine Real.exp_le_exp.mpr ?_
  have h₃ := (le_div_iff₀ (by linarith)).mp hδ
  nlinarith

/-- The constants for one step. -/
theorem step_constants {X Y θ Λ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hθ : 0 < θ) (hΛ : 1 ≤ Λ) : ∃ k₁ k₂ m M : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ 512 ≤ k₁ ∧ 8^8 ≤ k₂ ∧ 32*k₁ ≤ k₂ ∧ 3 ≤ m ∧ 0 < M ∧ 6*Λ ≤ m ∧ (2*Λ)^2 ≤ m ∧ 48*X ≤ θ*k₁ ∧ 192*X*√(2/k₁) ≤ θ ∧
    1216000000*Y ≤ θ*k₂ ∧ 43776000000*Y*(k₁/k₂) ≤ θ ∧ 87552000000*Y/√M ≤ θ ∧ δ₀ ≤ 1/160 ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ((100*m:ℕ):ℝ)^δ ≤ 2 ∧ (k₁:ℝ)^δ ≤ 2 ∧ (2*k₂*64^M:ℝ)^δ ≤ 2 ∧ (2:ℝ)^δ ≤ 6/5 := by
  obtain ⟨k₁,hk₁⟩ := exists_nat_ge (512+48*X/θ+2*((192*X+1)/θ)^2)
  have p₁ : 0 ≤ 48*X/θ := by positivity
  have p₂ : 0 ≤ 2*((192*X+1)/θ)^2 := by positivity
  have hk₁' : (512:ℝ) ≤ k₁ := by linarith
  have hk₀ : (0:ℝ) < k₁ := by linarith
  obtain ⟨k₂,hk₂⟩ := exists_nat_ge (8^8+32*k₁+1216000000*Y/θ+43776000000*Y*k₁/θ)
  have p₃ : 0 ≤ 1216000000*Y/θ := by positivity
  have p₄ : 0 ≤ 43776000000*Y*k₁/θ := by positivity
  have hk₂' : (0:ℝ) < k₂ := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge (6*Λ+(2*Λ)^2)
  have p₅ := sq_nonneg (2*Λ)
  obtain ⟨M,hM⟩ := exists_nat_ge (1+(87552000000*Y/θ)^2)
  have p₆ := sq_nonneg (87552000000*Y/θ)
  have hM₀ : (0:ℝ) < M := by linarith
  have hm₀ : 3 ≤ m := by
    have : (3:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hk₂₀ : 1 ≤ k₂ := by
    have : (1:ℝ) ≤ k₂ := by linarith
    exact_mod_cast this
  obtain ⟨δ₁,q₁,r₁⟩ := small_exponent ((100*m:ℕ):ℝ) (show (1:ℝ) < 2 by norm_num) (by exact_mod_cast (by omega : 1 ≤ 100*m))
  obtain ⟨δ₂,q₂,r₂⟩ := small_exponent (k₁:ℝ) (show (1:ℝ) < 2 by norm_num) (by linarith)
  obtain ⟨δ₃,q₃,r₃⟩ := small_exponent (2*k₂*64^M:ℝ) (show (1:ℝ) < 2 by norm_num) (by
    have a₁ : (1:ℝ) ≤ k₂ := by exact_mod_cast hk₂₀
    have a₂ : (1:ℝ) ≤ 64^M := one_le_pow₀ (by norm_num)
    nlinarith)
  obtain ⟨δ₄,q₄,r₄⟩ := small_exponent 2 (show (1:ℝ) < 6/5 by norm_num) (by norm_num)
  refine ⟨k₁,k₂,m,M,min (1/160) (min (min δ₁ δ₂) (min δ₃ δ₄)),by positivity,by exact_mod_cast hk₁',?_,?_,hm₀,by exact_mod_cast hM₀,by linarith,by linarith,?_,?_,?_,?_,?_,min_le_left _ _,fun δ h₀ h₁ => ?_⟩
  · have : (8:ℝ)^8 ≤ k₂ := by linarith
    exact_mod_cast this
  · have : 32*(k₁:ℝ) ≤ k₂ := by linarith
    exact_mod_cast this
  · have : 48*X/θ ≤ k₁ := by linarith
    rw [div_le_iff₀ hθ] at this
    linarith
  · have h₁ : √(2/(k₁:ℝ)) ≤ θ/(192*X+1) := by
      rw [Real.sqrt_le_left (by positivity),div_le_iff₀ hk₀]
      have h₂ : 2*((192*X+1)/θ)^2 ≤ k₁ := by linarith
      calc (2:ℝ) = (θ/(192*X+1))^2*(2*((192*X+1)/θ)^2) := by field_simp
        _ ≤ _ := by gcongr
    calc _ ≤ 192*X*(θ/(192*X+1)) := by gcongr
      _ = θ*(192*X/(192*X+1)) := by ring
      _ ≤ θ := mul_le_of_le_one_right hθ.le ((div_le_one (by positivity)).mpr (by linarith))
  · have : 1216000000*Y/θ ≤ k₂ := by linarith
    rw [div_le_iff₀ hθ] at this
    linarith
  · have : 43776000000*Y*k₁/θ ≤ k₂ := by linarith
    rw [← mul_div_assoc,div_le_iff₀ hk₂']
    rw [div_le_iff₀ hθ] at this
    linarith
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hM₀),← div_le_iff₀' hθ]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have a₁ := h₁.trans (min_le_right _ _)
    have a₂ := a₁.trans (min_le_left _ _)
    have a₃ := a₁.trans (min_le_right _ _)
    exact ⟨r₁ δ h₀ (a₂.trans (min_le_left _ _)),r₂ δ h₀ (a₂.trans (min_le_right _ _)),r₃ δ h₀ (a₃.trans (min_le_left _ _)),r₄ δ h₀ (a₃.trans (min_le_right _ _))⟩

variable {d w w' m₁ : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- **One step.** The constant `C₁` depends on the model only. -/
theorem Conserved.step (hZ : Conserved η D c Z U m₁) (h : Charges η β ψ D) (G : GibbsLimit η β ψ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ θ Λ K₀ : ℝ, 0 < θ → 1 ≤ Λ → 1 ≤ K₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ᶠ u : ℝ in atTop, ∀ (s n : ℕ) (B : ℝ), (s:ℝ) = u^160 → (n:ℝ)+3 ≤ Real.exp (u^5) →
    1 ≤ B → B ≤ s → Solved (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (fun i => placeAt (η.jcur2 (D i)) n) Λ (loss K₀ B δ) growth s → ∀ (e : ι) (x : ℤ), s ≤ x → x+2*s ≤ n →
      Prim (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (Out x s) ((C₁+θ*Λ)*s*√s) (θ*loss K₀ B δ s*√s) (θ*growth s) (∑ p : ι × ι, (2*(c p:ℂ)*(covariance₀ G (D p.2) (D e):ℂ))•lump (placeAt (η.jcur2 (D p.1)) n) x s) := by
  obtain ⟨C,κ,K,hK,hu⟩ := h.uniform hZ G
  have hC := (hu 0).1.one_le
  have hκ := (hu 0).1.pos
  let b := scaleOf η D c Z U
  obtain ⟨hb,hbj,-⟩ := scaleOf_bounds η D c Z U
  have hb₀ : 0 < b := by linarith
  let l := w+w'+3
  let V := Fintype.card (ι × ι)
  have hsc : 0 ≤ slotCost C b l := by unfold slotCost; positivity
  refine ⟨stepCost C b K l V,by unfold stepCost primCost nearCost; positivity,fun θ Λ K₀ hθ hΛ hK₀ => ?_⟩
  obtain ⟨k₁,k₂,m,M,δ₀,hδ₀,hk₁,hk₂,hk₃,hm,hM,hmΛ,hmΛ',c₁,c₂,c₃,c₄,c₅,hδ₁,hδ₂⟩ := step_constants (X:=V*b*K) (Y:=V*b*slotCost C b l^3) (by positivity) (by positivity) hθ hΛ
  refine ⟨δ₀,hδ₀,fun δ h₀ hδ => ?_⟩
  obtain ⟨s₁,s₂,s₃,s₄⟩ := hδ₂ δ h₀ hδ
  have hδ' : δ ≤ 1/160 := hδ.trans hδ₁
  filter_upwards [lengths_exist (by omega : 2 ≤ m) M (by omega : 0 < k₁) (by omega : 0 < k₂),mesh_exists η (l:=l) (b:=b) (C:=C) hb₀.le (by linarith) hκ hΛ hK₀ h₀ hδ' hmΛ s₁ M k₁ hk₂ (by omega),stage_conditions hκ l m₁ M (m:=m) (by omega : 320 ≤ k₁) hk₃,
    size_A η hb₀.le (by linarith) hκ hK hΛ hm l V M hk₂ (by omega) c₁ c₃,size_E η hb₀.le (by linarith) hκ hK hΛ hθ hK₀ h₀ hδ' hm hmΛ' l V hM hk₂ (by omega) s₂ s₃ c₂ c₅ c₄,size_N η hb₀.le hK hθ hm V M hk₂ hk₁] with u t₁ t₂ t₃ t₄ t₅ t₆ s n B hs hn hB hBs hS e x hx hx'
  obtain ⟨L,a₀,P,q₀,v,J₁,S⟩ := t₁ s hs
  have mesh := t₂ s L a₀ P q₀ v J₁ S n hn B hB hBs
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩ := t₃ s L a₀ P q₀ v J₁ S n hn
  have hB₀ : 0 ≤ B := by linarith
  have hK₁ : 0 ≤ K₀ := by linarith
  have hq₀ : 0 < q₀ := by omega
  have hQ : 2^J₁*q₀ ≤ v := by omega
  have hlo : ((2^J₁*q₀:ℕ):ℤ)+1 ≤ x-80*v := by
    have hQ' : ((2^J₁*q₀:ℕ):ℤ) ≤ v := by exact_mod_cast hQ
    generalize ((2^J₁*q₀:ℕ):ℤ) = Q at hQ' ⊢
    omega
  have hhi : x+s+80*v+((2^J₁*q₀:ℕ):ℤ) ≤ n := by
    have hQ' : ((2^J₁*q₀:ℕ):ℤ) ≤ v := by exact_mod_cast hQ
    generalize ((2^J₁*q₀:ℕ):ℤ) = Q at hQ' ⊢
    omega
  let N' := fillNorm η b n (growth (2^J₁*q₀)) (2^J₁*q₀)
  have hN' : 0 ≤ N' := by
    have := growth_nonneg (2^J₁*q₀)
    simp only [N']
    unfold fillNorm
    positivity
  have stage : Stage (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 C κ l L b K (fun i => spinAt (D i) n) (fun i => placeAt (η.jcur2 (D i)) n) (fun p => (c p:ℂ)) (placeAt Z n) (fun x => placeAt U n (x-1)) m₁ (fun i e => (covariance₀ G (D i) (D e):ℂ)) x s v (x-80*v) (x+s+80*v) Λ
      (fun q => 4*loss K₀ B δ q) N' m P (2^J₁*q₀) (m^a₀) (m^a₀) q₀ J₁ ((2*(Λ/m))^P) (Λ*(2*v:ℕ)*√(2*v:ℕ)) (loss K₀ B δ (2*v)*√(2*v:ℕ)) (growth (2*v)) (Out x s) := by
    refine ⟨(hu n).1,(h.field.stationary β n).commute,h.pairing hZ n,fun R hR => (hu n).2 L R g₁ hR,hb,hK,g₁,g₂,g₃,g₄,by omega,by omega,by omega,by omega,fun i => ?_,fun p e i => ?_,fun J₂ hJ₂ i hi => ?_,fun q => ?_,g₇,⟨pow_pos (by omega) _,?_⟩,fun i hi y hy hy' => ?_⟩
    · exact hS.short hK₁ hB₀ h₀ (by linarith) (by linarith) growth_mono i (k:=2*v) (by omega) g₆ (by omega) (by omega) hx hx'
    · exact hS.supply h.field mesh (by linarith) hκ hK₁ hB₀ h₀ growth_mono growth_nonneg h.conserved (fun i => (hbj i).2) hb₀.le hlo hhi p e i
    · have e₁ : loss K₀ B δ (2^i*q₀) = ((2:ℝ)^δ)^(J₂-i)*loss K₀ B δ (2^J₂*q₀) := by
        rw [loss_ratio (t:=2^J₂*q₀) hB₀ (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm δ,Real.rpow_mul (by norm_num),Real.rpow_natCast]
        congr 1
        have : (q₀:ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
        push_cast
        rw [mul_div_mul_right _ _ this,div_eq_iff (by positivity),← pow_add]
        congr 1
        omega
      have h₁ := loss_nonneg (δ:=δ) hK₁ hB₀ (2^J₂*q₀)
      simp only [e₁]
      calc _ ≤ 4*((6/5)^(J₂-i)*loss K₀ B δ (2^J₂*q₀)) := by gcongr
        _ = _ := by ring
    · exact mul_nonneg (by norm_num) (loss_nonneg hK₁ hB₀ q)
    · have := mesh.start
      omega
    · have hv : 320*(v:ℝ) ≤ s := by exact_mod_cast g₅
      have hs₀ : (0:ℝ) < s := by exact_mod_cast g₆
      have a₁ : (x:ℝ) ≤ y := by exact_mod_cast hy
      have a₂ : (y:ℝ) ≤ x+(s+2*v) := by exact_mod_cast hy'
      rcases hi with hi | hi
      · rw [abs_sub_comm]
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have key := stage.sizes hN' (by linarith) (by positivity) (J₀:=J₁-6*M) (M:=M) hM (by have := S.levels.1; omega) (ê₁:=4*loss K₀ B δ (2^(J₁-6*M)*q₀)) (fun J₂ hJ _ => mul_le_mul_of_nonneg_left (loss_anti hK₁ hB₀ h₀ (by positivity)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hJ))) (by norm_num)) e
  exact key.mono (t₄ s L a₀ P q₀ v J₁ S n hn) (t₅ s L a₀ P q₀ v J₁ S n hn B hB) (t₆ s L a₀ P q₀ v J₁ S n hn)

end Kpz.ThermalOrder
