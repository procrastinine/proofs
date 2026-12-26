import Kpz.ThermalOrder.ExchangeTime

/-!
# A slowly moving vector from averages over time

The products of a current with the charge at the distance of a smooth cutoff are replaced by their average over a time that is a small part of this distance. With this choice the derivative of the corrected
ordered pairs is bounded by the time integral of the currents.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {q p : One d}

theorem deviation_relaxed {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H₀ H : Matrix ι ι ℂ} (hS : Stationary H₀ H) (X : Matrix ι ι ℂ) (β : ℝ) {t : ℝ} (ht : 0 < t) : deviation H β (relaxed H₀ X t) ≤ deviation H β X*t := by
  have hH := hS.state
  have h := deviation_integral H β hH (drift_continuous H₀ X) ht.le fun s hs hs' => (deviation_drift H X β hS hs).trans (mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _))
  have e : deviation H β (relaxed H₀ X t) = t⁻¹*deviation H β (∫ s in (0:ℝ)..t, drift H₀ X s) := by
    have hz : centered H β (relaxed H₀ X t) = (-((t⁻¹:ℝ):ℂ))•centered H β (∫ s in (0:ℝ)..t, drift H₀ X s) := by
      rw [relaxed,centered,centered,gibbs_smul,smul_sub,smul_smul]
    rw [deviation_eq _ _ _ hH,deviation_eq _ _ _ hH,hz,map_smul,norm_smul,relaxed_norm ht,mul_div_assoc]
  rw [e,inv_mul_le_iff₀ ht]
  linarith

/-- The exponentially small errors for chains whose length is a power of the cutoff. -/
theorem time_errors {κ : ℝ} (hκ : 0 < κ) (a₀ l : ℕ) : ∀ᶠ w : ℕ in atTop, ((w:ℝ)^(a₀+1)+3)^4*Real.exp (-(κ*w)) ≤ 1 ∧ ((w:ℝ)^(a₀+1)+3)^2*Real.exp (-(κ*w))*(w:ℝ)^2 ≤ 1 ∧
    ((w:ℝ)^(a₀+1)+3)^2*Real.exp (-(κ*((w:ℝ)/4-2*l))) ≤ 1 := by
  have h₁ := ((power_exp (4*(a₀+1)) hκ).const_mul 256).eventually_le_const (show 256*(0:ℝ) < 1 by norm_num)
  have h₂ := ((power_exp (2*(a₀+1)+2) hκ).const_mul 16).eventually_le_const (show 16*(0:ℝ) < 1 by norm_num)
  have h₃ := ((power_exp (2*(a₀+1)) (show 0 < κ/4 by positivity)).const_mul (16*Real.exp (κ*(2*l)))).eventually_le_const (show 16*Real.exp (κ*(2*l))*(0:ℝ) < 1 by norm_num)
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop 1] with w h₁ h₂ h₃ hw
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hp : (1:ℝ) ≤ (w:ℝ)^(a₀+1) := one_le_pow₀ hw₁
  have hP : (w:ℝ)^(a₀+1)+3 ≤ 4*(w:ℝ)^(a₀+1) := by linarith
  refine ⟨le_trans ?_ h₁,le_trans ?_ h₂,le_trans ?_ h₃⟩
  · calc _ ≤ (4*(w:ℝ)^(a₀+1))^4*Real.exp (-(κ*w)) := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm (a₀+1) 4]; ring
  · calc _ ≤ (4*(w:ℝ)^(a₀+1))^2*Real.exp (-(κ*w))*(w:ℝ)^2 := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul,mul_comm (a₀+1) 2,pow_add _ (2*(a₀+1))]; ring
  · calc _ ≤ (4*(w:ℝ)^(a₀+1))^2*Real.exp (-(κ*((w:ℝ)/4-2*l))) := by gcongr
      _ = 16*(w:ℝ)^(2*(a₀+1))*(Real.exp (κ*(2*l))*Real.exp (-(κ/4*w))) := by
        rw [mul_pow,← pow_mul,mul_comm (a₀+1) 2,← Real.exp_add]
        congr 2
        · norm_num
        · ring
      _ = _ := by ring

/-- The size of the products of a current with the charge at the distance of a smooth cutoff. -/
theorem exchange_size (hψ : Admissible η ψ) (hq : η.Conserves q) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x) = 0) {l : ℕ} (hl : 3 ≤ l) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (w n : ℕ) (X : Finset ℤ) (σ t₀ b₀ : ℤ) (M : ℕ) (P : ℝ),
    8*l+2 ≤ w → Sign σ → 0 ≤ t₀ → (X.card:ℝ) ≤ P → (M:ℝ) ≤ P → P^2*Real.exp (-(κ*((w:ℝ)/4-2*l))) ≤ 1 →
      deviation (fieldEnergy η β ψ n) 1 (exchangeSum η q p n (fun r => (fall (profile w) r:ℂ)) X (Ico b₀ (b₀+M)) σ t₀) ≤ C*(√(X.card:ℝ)/√(w:ℝ)) := by
  obtain ⟨C₀,κ₀,hC₀,hκ₀,hr⟩ := rates_exist η β hψ
  let b := 1+‖η.jcur2 q‖+‖p‖
  have hb : 0 < b := by positivity
  have hb₁ : ‖η.jcur2 q‖ ≤ b := by simp only [b]; linarith [norm_nonneg p]
  have hb₂ : ‖p‖ ≤ b := by simp only [b]; linarith [norm_nonneg (η.jcur2 q)]
  refine ⟨2*C₀*(l+1)^2*(b*b)*2,κ₀,by positivity,hκ₀,fun w n X σ t₀ b₀ M P hw hσ ht₀ hXP hMP r₃ => ?_⟩
  have hw₀ : (0:ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hP : 0 ≤ P := (Nat.cast_nonneg _).trans hXP
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  obtain ⟨⟨a₁,a₂⟩,-⟩ := weight_facts (w:=w) (by omega) hσ
  let g (r : ℤ) : ℂ := (fall (profile w) r:ℂ)
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have fj : Field H 1 l b (placeAt (η.jcur2 q) n) := ⟨fun x => (placeAt_near _ n x).mono (by push_cast; linarith),fun x => (placeAt_norm _ _ _).trans hb₁,current_mean hψ hq n⟩
  have fD : Field H 1 l b (spinAt p n) := ⟨fun x => spinAt_near p n l x,fun x => (spinAt_norm _ _ _).trans hb₂,hz n⟩
  have hF : exchangeSum η q p n g X (Ico b₀ (b₀+M)) σ t₀ = ∑ z ∈ X ×ˢ Ico b₀ (b₀+M), g (σ*(z.2-z.1)-t₀)•(placeAt (η.jcur2 q) n z.1*spinAt p n z.2) := by
    rw [sum_product]
    rfl
  have k₁ := (hr n).pair fj fD hb hb (S:=w) (by exact_mod_cast (by omega : 8*l < w)) (X ×ˢ Ico b₀ (b₀+M)) (fun z => g (σ*(z.2-z.1)-t₀)) (fun z _ hz' => by
    have k₂ := (a₁ _ fun h₀ => hz' (by simp only [g]; rw [h₀,Complex.ofReal_zero])).1
    have k₃ : (w:ℤ) ≤ |z.1-z.2| := by
      rcases hσ with rfl | rfl
      · rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _)
      · exact le_trans (by omega) (le_abs_self _)
    exact_mod_cast k₃) (by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) r₃
    rw [card_product,Int.card_Ico,show (b₀+M-b₀).toNat = M by omega,Nat.cast_mul,sq]
    exact mul_le_mul hXP hMP (Nat.cast_nonneg _) hP)
  have k₂ : √(∑ z ∈ X ×ˢ Ico b₀ (b₀+M), ‖g (σ*(z.2-z.1)-t₀)‖^2) ≤ 2*(√(X.card:ℝ)/√(w:ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sum_product]
    have k₃ (x : ℤ) : ∑ y ∈ Ico b₀ (b₀+M), ‖g (σ*(y-x)-t₀)‖^2 ≤ 4/w := by
      have h₂ := square_window (φ:=fun y => σ*(y-x)-t₀) (by rcases hσ with rfl | rfl <;> intro y y' hy <;> simp only at hy <;> omega) a₁ a₂ (Ico b₀ (b₀+M))
      have h₃ (y : ℤ) : ‖g (σ*(y-x)-t₀)‖^2 = fall (profile w) (σ*(y-x)-t₀)^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simp only [h₃]
      refine h₂.trans_eq ?_
      push_cast
      field_simp
    refine (sum_le_sum fun x _ => k₃ x).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hw₀.le]
    ring
  change deviation H 1 (exchangeSum η q p n g X (Ico b₀ (b₀+M)) σ t₀) ≤ _
  rw [hF]
  exact (k₁.trans (mul_le_mul_of_nonneg_left k₂ (by positivity))).trans_eq (by ring)

/-- The arithmetic of the error of the average. -/
theorem primitive_error {C C₂ Q v w τ e : ℝ} (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hQ : 0 ≤ Q) (hv : 1 ≤ v) (hw : v*v = w) (hτ : 1 ≤ τ) (hτw : τ ≤ w) (he : e ≤ 1) : C*(Q/v+τ^2/v+e) ≤ τ*((2*C+C₂)*(v+Q/(v*τ))) := by
  have hv₀ : 0 < v := by linarith
  have hτ₀ : 0 < τ := by linarith
  have k₁ : τ^2/v ≤ τ*v := by
    rw [div_le_iff₀ hv₀,mul_assoc,hw,sq]
    exact mul_le_mul_of_nonneg_left hτw hτ₀.le
  have k₂ : e ≤ τ*v := he.trans (by nlinarith)
  have k₃ : Q/v = τ*(Q/(v*τ)) := by field_simp
  have k₄ : 0 ≤ τ*(Q/(v*τ)) := by positivity
  calc _ ≤ C*(τ*(Q/(v*τ))+τ*v+τ*v) := by rw [k₃]; gcongr
    _ ≤ C*(2*(τ*(Q/(v*τ)))+2*(τ*v)) := mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 2*C*(τ*(v+Q/(v*τ))) := by ring
    _ ≤ (2*C+C₂)*(τ*(v+Q/(v*τ))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- **An approximate primitive from an average over time.** Its derivative differs from the products of the current with the distant charge by a term that is controlled by the time integral of the current. -/
theorem time_primitive (hψ : Admissible η ψ) (hq : η.Conserves q) (hp : η.Conserves p) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x) = 0) {l : ℕ} (hl : 3 ≤ l) : ∃ B k : ℝ, 0 < B ∧ 1 ≤ k ∧ ∀ a₀ : ℕ, ∀ᶠ w : ℕ in atTop,
    ∀ (n : ℕ) (X : Finset ℤ) (σ t₀ b₀ : ℤ) (M : ℕ) (τ μ : ℝ), Sign σ → 0 ≤ t₀ → X ⊆ Ico 0 (n:ℤ) → n ≤ w^a₀ → M ≤ n+3 → 1 ≤ τ → k*τ ≤ w → 0 ≤ μ →
      (∀ s, 0 ≤ s → s ≤ τ → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, placeAt (η.jcur2 q) n x) s) ≤ μ) → ∃ V : Obs d (n+1),
        deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-exchangeSum η q p n (fun r => (fall (profile w) r:ℂ)) X (Ico b₀ (b₀+M)) σ t₀) ≤ B*(√(w:ℝ)+(μ+√(X.card:ℝ))/(√(w:ℝ)*τ)) ∧
        deviation (fieldEnergy η β ψ n) 1 V ≤ B*√(X.card*w) ∧
        ∀ (x : ℤ) (Z : Obs d (n+1)), Near l x Z → ‖Z‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (Z*V)‖ ≤ B*(w:ℝ)⁻¹ := by
  obtain ⟨C,κ,k,hC,hκ,hk,w₀,h⟩ := exchange_average (β:=β) hψ hq hp hz hl
  obtain ⟨C₂,κ₀,hC₂,hκ₀,hsize⟩ := exchange_size (β:=β) hψ hq hz hl
  refine ⟨2*C+C₂,k,by positivity,hk,fun a₀ => ?_⟩
  filter_upwards [time_errors hκ a₀ l,time_errors hκ₀ a₀ l,eventually_ge_atTop (w₀+8*l+10)] with w ⟨r₁,r₂,_⟩ ⟨_,_,r₃⟩ hw n X σ t₀ b₀ M τ μ hσ ht₀ hX hn hM hτ hkτ hμ hs
  obtain ⟨hw₁,h⟩ := h w (by omega)
  have hw₂ : (1:ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hw₀ : (0:ℝ) < w := by linarith
  have hτ₀ : 0 < τ := by linarith
  have hτw : τ ≤ w := (le_mul_of_one_le_left hτ₀.le hk).trans hkτ
  let P := (w:ℝ)^(a₀+1)+3
  have hpow : (w:ℝ)^a₀ ≤ (w:ℝ)^(a₀+1) := pow_le_pow_right₀ hw₂ (by omega)
  have hn' : (n:ℝ) ≤ (w:ℝ)^(a₀+1) := (show (n:ℝ) ≤ (w:ℝ)^a₀ by exact_mod_cast hn).trans hpow
  have hwP : (w:ℝ) ≤ P := by
    have := le_self_pow₀ hw₂ (show a₀+1 ≠ 0 by omega)
    simp only [P]
    linarith
  have hXn : X.card ≤ n := by
    have := card_le_card hX
    rwa [Int.card_Ico,sub_zero,Int.toNat_natCast] at this
  have hXP : (X.card:ℝ) ≤ P := by
    have : (X.card:ℝ) ≤ n := by exact_mod_cast hXn
    simp only [P]
    linarith
  have hMP : (M:ℝ) ≤ P := by
    have : (M:ℝ) ≤ n+3 := by exact_mod_cast hM
    simp only [P]
    linarith
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hH : Hᴴ = H := hψ.exponent β _
  let F := exchangeSum η q p n (fun r => (fall (profile w) r:ℂ)) X (Ico b₀ (b₀+M)) σ t₀
  obtain ⟨h₁,h₂⟩ := h n X σ t₀ b₀ M τ μ P hσ ht₀ hX hτ₀.le hkτ hμ hwP hXP hMP
  have h₃ := h₁ hs
  let v := √(w:ℝ)
  have hv₁ : 1 ≤ v := Real.one_le_sqrt.mpr hw₂
  have hv : 0 < v := by linarith
  have hv₂ : v*v = w := Real.mul_self_sqrt hw₀.le
  refine ⟨relaxed H₀ F τ,?_,?_,fun x Z hZ hZ' => ?_⟩
  · have e₁ : dot H₀ (relaxed H₀ F τ)-F = -((τ⁻¹:ℝ):ℂ)•drift H₀ F τ := relaxed_flow H₀ F hτ₀
    change deviation H 1 (dot H₀ (relaxed H₀ F τ)-F) ≤ _
    rw [e₁,dev_smul hH,relaxed_norm hτ₀,inv_mul_le_iff₀ hτ₀]
    refine h₃.trans ?_
    exact primitive_error hC.le hC₂.le (add_nonneg hμ (Real.sqrt_nonneg _)) hv₁ hv₂ hτ hτw r₁
  · refine (deviation_relaxed (hψ.stationary β n) F 1 hτ₀).trans ?_
    have k₁ := hsize w n X σ t₀ b₀ M P (by omega) hσ ht₀ hXP hMP r₃
    have hX₀ : 0 ≤ √(X.card:ℝ) := Real.sqrt_nonneg _
    calc _ ≤ C₂*(√(X.card:ℝ)/v)*w := mul_le_mul k₁ hτw hτ₀.le (by positivity)
      _ = C₂*(√(X.card:ℝ)*v) := by
        rw [← hv₂]
        field_simp
      _ = C₂*√(X.card*w) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · refine (relaxed_pair H F 1 Z hτ₀ fun s h₀ h₁ => h₂ x Z hZ hZ' s h₀ h₁).trans ?_
    have k₁ : P^2*Real.exp (-(κ*w))*w ≤ (w:ℝ)⁻¹ := by
      rw [← one_div,le_div_iff₀ hw₀]
      calc _ = P^2*Real.exp (-(κ*w))*(w:ℝ)^2 := by ring
        _ ≤ 1 := r₂
    calc _ ≤ C*(P^2*Real.exp (-(κ*w)))*w := mul_le_mul_of_nonneg_left hτw (by positivity)
      _ = C*(P^2*Real.exp (-(κ*w))*w) := by ring
      _ ≤ C*(w:ℝ)⁻¹ := mul_le_mul_of_nonneg_left k₁ hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

variable {v v' m₁ : ℕ} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z : Obs d v} {U : Obs d v'}

/-- **The slowly moving vector.** The number `μ` bounds the time integrals of all currents on the two blocks. -/
theorem Conserved.test_time (hZ : Conserved η D c Z U m₁) (h : Charges η β ψ D) : ∃ B k : ℝ, 0 < B ∧ 1 ≤ k ∧ ∀ a₀ : ℕ, ∀ᶠ w : ℕ in atTop, ∀ (n K : ℕ) (a : ℤ) (τ μ : ℝ), n ≤ w^a₀ → 6 ≤ K → w+m₁ ≤ a → a+(K+6)*w+2*w+m₁ ≤ n → 1 ≤ τ → k*τ ≤ w → 0 ≤ μ →
    (∀ i : ι, ∀ s, 0 ≤ s → s ≤ τ → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ Ico a (a+(K*w:ℕ)), placeAt (η.jcur2 (D i)) n x) s) ≤ μ ∧
      deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ Ico a (a+((K+6)*w:ℕ)), placeAt (η.jcur2 (D i)) n x) s) ≤ μ) → ∃ Y : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) Y) ≤ B*(√(w:ℝ)+(μ+√((K:ℝ)*w))/(√(w:ℝ)*τ)) ∧ deviation (fieldEnergy η β ψ n) 1 Y ≤ B*√((K:ℝ)*w*w) ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (v+v'+3:ℕ) x X → ‖gibbs (fieldEnergy η β ψ n) 1 (X*(Y-truncated D c Z n (softCutoff w) (Ico a (a+(K*w:ℕ)))))‖ ≤ B*(w:ℝ)⁻¹*‖X‖ := by
  obtain ⟨B₀,hB₀,hY⟩ := hZ.assemble h
  let l := v+v'+3
  choose B k hB hk hex using fun p : ι × ι => time_primitive (β:=β) h.field (h.conserved p.1) (h.conserved p.2) (fun n => (spin_field h l n p.2 (le_refl ‖D p.2‖)).mean) (l:=l) (by omega)
  let B₁ := 1+∑ p, B p
  let k₁ := 1+∑ p, k p
  have hB₁ (p : ι × ι) : B p ≤ B₁ := (single_le_sum (f:=B) (fun p _ => (hB p).le) (mem_univ p)).trans (by simp only [B₁]; linarith)
  have hk₁ (p : ι × ι) : k p ≤ k₁ := (single_le_sum (f:=k) (fun p _ => (zero_le_one.trans (hk p))) (mem_univ p)).trans (by simp only [k₁]; linarith)
  have hB₁₀ : 0 < B₁ := by
    have : 0 ≤ ∑ p, B p := sum_nonneg fun p _ => (hB p).le
    simp only [B₁]
    linarith
  have hk₁₀ : 1 ≤ k₁ := by
    have : 0 ≤ ∑ p, k p := sum_nonneg fun p _ => zero_le_one.trans (hk p)
    simp only [k₁]
    linarith
  refine ⟨2*B₀+2*B₀*B₁,k₁,by positivity,hk₁₀,fun a₀ => ?_⟩
  filter_upwards [eventually_all.mpr fun p => hex p a₀,hY a₀,eventually_ge_atTop 1] with w he hY hw n K a τ μ hn hK ha hn' hτ hkτ hμ hs
  have hw₀ : (0:ℝ) < w := by exact_mod_cast hw
  have hτ₀ : 0 < τ := by linarith
  have hkp (p : ι × ι) : k p*τ ≤ w := (mul_le_mul_of_nonneg_right (hk₁ p) hτ₀.le).trans hkτ
  have hz₁ : (0:ℤ) ≤ m₁ := Int.natCast_nonneg m₁
  have hz₂ : (0:ℤ) ≤ w := Int.natCast_nonneg w
  let V := √(w:ℝ)
  have hV : 0 < V := Real.sqrt_pos.mpr hw₀
  have hK' : (6:ℝ) ≤ K := by exact_mod_cast hK
  let e := V+(μ+2*√((K:ℝ)*w))/(V*τ)
  have he₀ : 0 ≤ e := by positivity
  have hdrop : drop (softCutoff w) = fun r => (fall (profile w) r:ℂ) := funext (softCutoff_drop hw)
  have hcard (L : ℕ) : ((Ico a (a+(L:ℕ))).card:ℝ) = L := by rw [Int.card_Ico]; congr 1; omega
  have hsub (L : ℕ) (hL : L ≤ (K+6)*w) : Ico a (a+(L:ℕ)) ⊆ Ico 0 (n:ℤ) := by
    have h₁ : (L:ℤ) ≤ (K+6)*w := by exact_mod_cast hL
    intro x hx
    have := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega,by linarith⟩
  have root (L : ℕ) (hL : L ≤ (K+6)*w) : √((L:ℕ):ℝ) ≤ 2*√((K:ℝ)*w) ∧ √(((L:ℕ):ℝ)*w) ≤ 2*√((K:ℝ)*w*w) := by
    have h₁ : (L:ℝ) ≤ (K+6)*w := by exact_mod_cast hL
    have h₂ : (L:ℝ) ≤ 4*(K*w) := by nlinarith
    constructor
    · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      linarith
    · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      calc (L:ℝ)*w ≤ 4*(K*w)*w := mul_le_mul_of_nonneg_right h₂ hw₀.le
        _ = _ := by ring
  have hprim (p : ι × ι) (σ t₀ b₀ : ℤ) (L M : ℕ) (hσ : Sign σ) (ht₀ : 0 ≤ t₀) (hL : L ≤ (K+6)*w) (hM : M ≤ n+3)
      (hs : ∀ s, 0 ≤ s → s ≤ τ → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ Ico a (a+(L:ℕ)), placeAt (η.jcur2 (D p.1)) n x) s) ≤ μ) : ∃ V : Obs d (n+1),
        deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-exchangeSum η (D p.1) (D p.2) n (fun r => (fall (profile w) r:ℂ)) (Ico a (a+(L:ℕ))) (Ico b₀ (b₀+M)) σ t₀) ≤ B₁*e ∧
        deviation (fieldEnergy η β ψ n) 1 V ≤ B₁*(2*√((K:ℝ)*w*w)) ∧ ∀ (x : ℤ) (X : Obs d (n+1)), Near (v+v'+3:ℕ) x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ B₁*(w:ℝ)⁻¹ := by
    obtain ⟨V,i₁,i₂,i₃⟩ := he p n (Ico a (a+(L:ℕ))) σ t₀ b₀ M τ μ hσ ht₀ (hsub L hL) hn hM hτ (hkp p) hμ hs
    obtain ⟨j₁,j₂⟩ := root L hL
    rw [hcard] at i₁ i₂
    refine ⟨V,i₁.trans (mul_le_mul (hB₁ p) ?_ (by positivity) hB₁₀.le),i₂.trans (mul_le_mul (hB₁ p) j₂ (Real.sqrt_nonneg _) hB₁₀.le),fun x X hX hX' => (i₃ x X hX hX').trans (mul_le_mul_of_nonneg_right (hB₁ p) (by positivity))⟩
    simp only [e]
    gcongr
  obtain ⟨Y,y₁,y₂,y₃⟩ := hY n 3 K (softCutoff w) a (softCutoff_taper hw) hn (by norm_num) ha (by push_cast; linarith) (B₁*e) (B₁*(2*√((K:ℝ)*w*w))) (B₁*(w:ℝ)⁻¹) (by positivity) (by positivity) (by positivity)
    (fun p => by
      obtain ⟨V,i₁,i₂,i₃⟩ := hprim p 1 1 (-1) (K*w) (n+3) (.inl rfl) (by norm_num) (Nat.mul_le_mul_right _ (by omega)) le_rfl fun s h₀ h₁ => (hs p.1 s h₀ h₁).1
      refine ⟨V,?_,i₂,i₃⟩
      have e₁ : rightSum η (D p.1) (D p.2) n (drop (softCutoff w)) a (K*w) = exchangeSum η (D p.1) (D p.2) n (fun r => (fall (profile w) r:ℂ)) (Ico a (a+(K*w:ℕ))) (Ico (-1) (-1+(n+3:ℕ))) 1 1 := by
        rw [hdrop,rightSum,exchangeSum,show (-1:ℤ)+(n+3:ℕ) = (n:ℤ)+2 by push_cast; ring]
      rw [e₁]
      exact i₁)
    (fun p => by
      obtain ⟨V,i₁,i₂,i₃⟩ := hprim p.swap (-1) 0 a ((K+2*3)*w) (K*w) (.inr rfl) le_rfl le_rfl (by
        have h₁ : (K*w:ℕ) ≤ (n:ℤ) := by push_cast; nlinarith
        have : K*w ≤ n := by exact_mod_cast h₁
        omega) fun s h₀ h₁ => (hs p.2 s h₀ h₁).2
      exact ⟨V,by rw [hdrop]; exact i₁,i₂,i₃⟩)
  have hroot₃ : √(((3:ℕ):ℝ)*w) ≤ 2*V := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hw₀.le]
    push_cast
    linarith
  have hroot₄ : √((K:ℝ)*w*(((3:ℕ):ℝ)*w)) ≤ 2*√((K:ℝ)*w*w) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    nlinarith [show 0 ≤ (K:ℝ)*w*w by positivity]
  let e' := V+(μ+√((K:ℝ)*w))/(V*τ)
  have hee : e ≤ 2*e' := by
    have h₁ : (μ+2*√((K:ℝ)*w))/(V*τ) ≤ 2*((μ+√((K:ℝ)*w))/(V*τ)) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    simp only [e,e']
    linarith
  have he'₀ : 0 ≤ e' := by positivity
  have hVe : V ≤ e' := le_add_of_nonneg_right (by positivity)
  refine ⟨Y,y₁.trans ?_,y₂.trans ?_,fun x X hX => (y₃ x X hX).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  · change B₀*√(((3:ℕ):ℝ)*w)+B₀*(B₁*e) ≤ (2*B₀+2*B₀*B₁)*e'
    calc _ ≤ B₀*(2*e')+B₀*(B₁*(2*e')) := by gcongr; linarith
      _ = _ := by ring
  · calc _ ≤ B₀*(2*√((K:ℝ)*w*w))+B₀*(B₁*(2*√((K:ℝ)*w*w))) := by gcongr
      _ = _ := by ring
  · have : 0 ≤ B₀*(w:ℝ)⁻¹ := by positivity
    have : 0 ≤ B₀*B₁*(w:ℝ)⁻¹ := by positivity
    linarith

end Kpz.ThermalOrder
