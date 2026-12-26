import Kpz.ThermalOrder.ByParts

/-!
# The time average of a current times a distant charge

The time integral of the products of a current with the charge at the distance of a smooth cutoff is bounded by the time integral of the total current. This replaces an approximate primitive of the current.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Setting Kpz.Singlet Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {q p : One d}

/-- The products of a current with the charge at the distance of a cutoff. -/
def exchangeSum (η : Bond d) (q p : One d) (n : ℕ) (g : ℤ → ℂ) (X Y : Finset ℤ) (σ t₀ : ℤ) : Obs d (n+1) := ∑ x ∈ X, ∑ y ∈ Y, g (σ*(y-x)-t₀)•(placeAt (η.jcur2 q) n x*spinAt p n y)

theorem exchangeSum_rows (n : ℕ) (g : ℤ → ℂ) (X Y : Finset ℤ) (σ t₀ : ℤ) : exchangeSum η q p n g X Y σ t₀ = ∑ y ∈ Y, (∑ x ∈ X, g (σ*(y-x)-t₀)•placeAt (η.jcur2 q) n x)*spinAt p n y := by
  rw [exchangeSum,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  exact sum_congr rfl fun x _ => (smul_mul_assoc _ _ _).symm

/-- The arithmetic of the four contributions. -/
theorem average_arithmetic {B C₁ C₃ Q v P E τ w T₁ T₂ : ℝ} (hB : 0 ≤ B) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hQ : 0 ≤ Q) (hv : 0 < v) (hE : 0 ≤ E) (hτ : 0 ≤ τ) (hw : 0 < w) (hw₁ : 1 ≤ w) (hτw : τ ≤ w) (hP : w ≤ P)
    (h₁ : T₁ ≤ B*(C₁*Q)+B*(P^2*τ*E)) (h₂ : T₂ ≤ (2*(B*(τ*(C₃/v))+B*(P^2*τ*E))+(B*(C₁*Q/w)+B*(P^2*τ*E)))*τ) : T₁+T₂ ≤ (2*B*C₁+2*B*C₃+4*B)*(Q+τ^2/v+P^4*E) := by
  have hP₁ : 1 ≤ P := hw₁.trans hP
  have hτP : τ ≤ P := hτw.trans hP
  have k₁ : B*(C₁*Q/w)*τ ≤ B*(C₁*Q) := by
    calc _ = B*(C₁*Q)*(τ/w) := by ring
      _ ≤ B*(C₁*Q)*1 := mul_le_mul_of_nonneg_left ((div_le_one hw).mpr hτw) (by positivity)
      _ = _ := mul_one _
  have k₂ : B*(P^2*τ*E) ≤ B*(P^4*E) := by
    calc _ ≤ B*(P^2*P*E) := by gcongr
      _ = B*(P^3*1*E) := by ring
      _ ≤ B*(P^3*P*E) := by gcongr
      _ = _ := by ring
  have k₃ : B*(P^2*τ*E)*τ ≤ B*(P^4*E) := by
    calc _ ≤ B*(P^2*P*E)*P := by gcongr
      _ = _ := by ring
  have k₄ : 0 ≤ B*C₃*Q := by positivity
  have k₅ : 0 ≤ B*Q := by positivity
  have k₆ : 0 ≤ B*C₁*(τ^2/v) := by positivity
  have k₇ : 0 ≤ B*(τ^2/v) := by positivity
  have k₈ : 0 ≤ B*C₁*(P^4*E) := by positivity
  have k₉ : 0 ≤ B*C₃*(P^4*E) := by positivity
  have e : B*(τ*(C₃/v))*τ = B*C₃*(τ^2/v) := by ring
  nlinarith

/-- **The time integral of a current times a distant charge.** The bound involves the time integral of the total current on the block. The second part bounds correlations with local operators. -/
theorem exchange_average (hψ : Admissible η ψ) (hq : η.Conserves q) (hp : η.Conserves p) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt p n x) = 0) {l : ℕ} (hl : 3 ≤ l) : ∃ C κ k : ℝ, 0 < C ∧ 0 < κ ∧ 1 ≤ k ∧ ∃ w₀ : ℕ, ∀ w ≥ w₀, 10 ≤ w ∧
    ∀ (n : ℕ) (X : Finset ℤ) (σ t₀ b₀ : ℤ) (M : ℕ) (τ μ P : ℝ), Sign σ → 0 ≤ t₀ → X ⊆ Ico 0 (n:ℤ) → 0 ≤ τ → k*τ ≤ w → 0 ≤ μ → w ≤ P → (X.card:ℝ) ≤ P → (M:ℝ) ≤ P →
      let F := exchangeSum η q p n (fun r => (fall (profile w) r:ℂ)) X (Ico b₀ (b₀+M)) σ t₀
      ((∀ s, 0 ≤ s → s ≤ τ → deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ X, placeAt (η.jcur2 q) n x) s) ≤ μ) →
        deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) F τ) ≤ C*((μ+√(X.card:ℝ))/√(w:ℝ)+τ^2/√(w:ℝ)+P^4*Real.exp (-(κ*w)))) ∧
      ∀ (x : ℤ) (Z : Obs d (n+1)), Near l x Z → ‖Z‖ ≤ 1 → ∀ s, 0 ≤ s → s ≤ τ → ‖gibbs (fieldEnergy η β ψ n) 1 (Z*evo (η.HZ 0 (n+1)) s F)‖ ≤ C*(P^2*Real.exp (-(κ*w))) := by
  obtain ⟨C₀,κ₀,hC₀,hκ₀,hr⟩ := rates_exist η β hψ
  let b := 1+‖η.jcur2 q‖+‖η.jcur2 p‖+‖p‖
  have hb : 1 ≤ b := by simp only [b]; linarith [norm_nonneg (η.jcur2 q),norm_nonneg (η.jcur2 p),norm_nonneg p]
  have hb₀ : 0 < b := by linarith
  obtain ⟨B,κ,k,hB,hκ,hk,hev⟩ := evolved_sum η β hψ l hb
  obtain ⟨C₁,hC₁,hfam⟩ := weighted_families (β:=β) hψ hq
  let C₃ := 4*C₀*(l+1)*b*2
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨2*B*C₁+2*B*C₃+4*B,κ/10,max 1 (10*k),by positivity,by positivity,le_max_left _ _,5*l+10,fun w hw => ⟨by omega,?_⟩⟩
  intro n X σ t₀ b₀ M τ μ P hσ ht₀ hX hτ hτw hμ hP hXP hMP F
  have hw₀ : (0:ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (by omega : 1 ≤ w)
  have hP₁ : 1 ≤ P := hw₁.trans hP
  have hτ₁ : τ ≤ w := (le_mul_of_one_le_left hτ (le_max_left _ _)).trans hτw
  let r := w/5
  have hr₀ : 0 < r := by simp only [r]; omega
  have hr₁ : 15*r ≤ 3*w := by simp only [r]; omega
  have hr₂ : (w:ℝ)/10 ≤ r := by
    have h₁ : w ≤ 10*r := by simp only [r]; omega
    have h₂ : (w:ℝ) ≤ 10*r := by exact_mod_cast h₁
    linarith
  have hkτ : k*τ ≤ r := by
    have : 10*k*τ ≤ max 1 (10*k)*τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ
    linarith
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hH : Hᴴ = H := hψ.exponent β _
  let j := placeAt (η.jcur2 q) n
  let j' := placeAt (η.jcur2 p) n
  let D := spinAt p n
  have hl' : (3:ℝ) ≤ l := by exact_mod_cast hl
  have fj : Field H 1 l b j := ⟨fun x => (placeAt_near _ n x).mono (by push_cast; linarith),fun x => (placeAt_norm _ _ _).trans (by simp only [b]; linarith [norm_nonneg (η.jcur2 p),norm_nonneg p]),current_mean hψ hq n⟩
  have fD : Field H 1 l b D := ⟨fun x => spinAt_near p n l x,fun x => (spinAt_norm _ _ _).trans (by simp only [b]; linarith [norm_nonneg (η.jcur2 p),norm_nonneg (η.jcur2 q)]),hz n⟩
  have norm' (x : ℤ) : ‖j' x‖ ≤ b := (placeAt_norm _ _ _).trans (by simp only [b]; linarith [norm_nonneg (η.jcur2 q),norm_nonneg p])
  have fj' : Field H 1 l b j' := ⟨fun x => (placeAt_near _ n x).mono (by push_cast; linarith),norm',current_mean hψ hp n⟩
  have fs : Field H 1 l b fun x => j' (x-1) := ⟨fun x => Avoid.mono (placeAt_near (η.jcur2 p) n (x-1)) fun i hi => by
    have h₁ := abs_sub_abs_le_abs_sub (((i.val:ℕ):ℝ)-(x:ℝ)) (-1)
    rw [abs_neg,abs_one] at h₁
    push_cast
    rw [show ((i.val:ℕ):ℝ)-(x:ℝ)- -1 = ((i.val:ℕ):ℝ)-((x:ℝ)-1) by ring] at h₁
    linarith,fun x => norm' _,fun x => current_mean hψ hp n _⟩
  have in₂ {q : One d} (x : ℤ) (h : placeAt (η.jcur2 q) n x ≠ 0) : 0 ≤ x ∧ x ≤ n := by
    by_contra hc
    exact h (placeAt_outside _ (by push_cast; omega))
  have inD (x : ℤ) (h : D x ≠ 0) : 0 ≤ x ∧ x ≤ n := by
    by_contra hc
    exact h (spinAt_outside _ hc)
  have inS (x : ℤ) (h : j' (x-1) ≠ 0) : 0 ≤ x ∧ x ≤ n := by
    by_contra hc
    exact h (placeAt_outside _ (by push_cast; omega))
  obtain ⟨⟨a₁,a₂⟩,-,⟨c₁,c₂⟩,-⟩ := weight_facts (w:=w) (by omega) hσ
  let g (r : ℤ) : ℂ := (fall (profile w) r:ℂ)
  let g₁ (r : ℤ) : ℂ := (step₁ w σ r:ℂ)
  have gn (r : ℤ) : ‖g r‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact (a₂ r).trans (inv_le_one_of_one_le₀ hw₁)
  have gn₁ (r : ℤ) : ‖g₁ r‖ ≤ 1 := by
    rw [Complex.norm_real]
    refine (c₂ r).trans ((div_le_one (by positivity)).mpr ?_)
    have : (10:ℝ) ≤ w := by exact_mod_cast (by omega : 10 ≤ w)
    nlinarith
  have side (u : ℤ → ℂ) (hu : ∀ r, u r ≠ 0 → 3*(w:ℤ)-1 ≤ r) (t : Finset ℤ) : (∀ y ∈ t, ∀ x ∈ X, u (σ*(y-x)-t₀) ≠ 0 → x+14*r ≤ y) ∨ ∀ y ∈ t, ∀ x ∈ X, u (σ*(y-x)-t₀) ≠ 0 → y+14*r ≤ x := by
    have hr₃ : 14*(r:ℤ) ≤ 3*w-1 := by omega
    rcases hσ with rfl | rfl
    · exact .inl fun y _ x _ h => by have := hu _ h; omega
    · exact .inr fun y _ x _ h => by have := hu _ h; omega
  have hg (r : ℤ) (h : g r ≠ 0) : 3*(w:ℤ)-1 ≤ r := by
    have := (a₁ r fun h₀ => h (by simp only [g]; rw [h₀,Complex.ofReal_zero])).1
    omega
  have hg₁ (r : ℤ) (h : g₁ r ≠ 0) : 3*(w:ℤ)-1 ≤ r := (c₁ r fun h₀ => h (by simp only [g₁]; rw [h₀,Complex.ofReal_zero])).1
  let E := Real.exp (-(κ/10*w))
  have hE : 0 < E := Real.exp_pos _
  have hE₁ : Real.exp (-(κ*r)) ≤ E := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    calc κ/10*w = κ*(w/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr₂ hκ.le
  let Y := Ico b₀ (b₀+M)
  have hY : (Y.card:ℝ) ≤ P := by
    have : Y.card = M := by simp only [Y]; rw [Int.card_Ico]; omega
    rwa [this]
  have hkt {s : ℝ} (hs : s ≤ τ) : k*s ≤ r := (mul_le_mul_of_nonneg_left hs hk.le).trans hkτ
  have hF : F = ∑ y ∈ Y, (∑ x ∈ X, g (σ*(y-x)-t₀)•j x)*D y := exchangeSum_rows n g X Y σ t₀
  constructor
  · intro hs
    let J (y : ℤ) := ∑ x ∈ X, g (σ*(y-x)-t₀)•j x
    let v := √(w:ℝ)
    have hv : 0 < v := Real.sqrt_pos.mpr hw₀
    let Q := (μ+√(X.card:ℝ))/v
    have hQ : 0 ≤ Q := by positivity
    have hsmall {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ τ) : P^2*s*Real.exp (-(κ*r)) ≤ P^2*τ*E := by gcongr
    have hJ (y : ℤ) : deviation H 1 (J y) ≤ C₃/v := by
      refine ((hr n).locals fj.near hb₀ fj.norm X fun x => g (σ*(y-x)-t₀)).trans ?_
      have h₁ : √(∑ x ∈ X, ‖g (σ*(y-x)-t₀)‖^2) ≤ 2/v := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        have h₂ := square_window (φ:=fun x => σ*(y-x)-t₀) (by rcases hσ with rfl | rfl <;> intro x x' hx <;> simp only at hx <;> omega) a₁ a₂ X
        have h₃ (x : ℤ) : ‖g (σ*(y-x)-t₀)‖^2 = fall (profile w) (σ*(y-x)-t₀)^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
        simp only [h₃]
        refine h₂.trans_eq ?_
        rw [div_pow,Real.sq_sqrt hw₀.le]
        push_cast
        field_simp
        norm_num
      calc _ ≤ 4*C₀*(l+1)*b*(2/v) := by gcongr
        _ = _ := by simp only [C₃]; ring
    have t₁ : deviation H 1 (∑ y ∈ Y, drift H₀ (J y) τ*evo H₀ τ (D y)) ≤ B*(C₁*Q)+B*(P^2*τ*E) := by
      refine ((hev n r j D τ fj fD in₂ inD (by simp only [r]; omega) hr₀ hτ hkτ).1 X Y (fun y x => g (σ*(y-x)-t₀)) P hP₁ hXP hY (fun y _ x _ => gn _) (side g hg Y)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (hfam n w X σ t₀ b₀ M τ μ (by omega) hσ hX hτ hτ₁ hμ hs).1 hB.le) (mul_le_mul_of_nonneg_left (hsmall hτ le_rfl) hB.le)
    have t₂ (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ τ) : deviation H 1 (∑ y ∈ Y, drift H₀ (J (y+1)-J y) s*evo H₀ s (j' y)) ≤ B*(C₁*Q/w)+B*(P^2*τ*E) := by
      have e₁ (y : ℤ) : J (y+1)-J y = ∑ x ∈ X, g₁ (σ*(y-x)-t₀)•j x := by
        simp only [J]
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sub_smul]
        congr 1
        simp only [g,g₁,step₁]
        rw [← Complex.ofReal_sub,show σ*(y+1-x)-t₀ = σ*(y-x)-t₀+σ by ring]
      simp only [e₁]
      refine ((hev n r j j' s fj fj' in₂ in₂ (by simp only [r]; omega) hr₀ h₀ (hkt h₁)).1 X Y (fun y x => g₁ (σ*(y-x)-t₀)) P hP₁ hXP hY (fun y _ x _ => gn₁ _) (side g₁ hg₁ Y)).trans ?_
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hB.le) (mul_le_mul_of_nonneg_left (hsmall h₀ h₁) hB.le)
      rw [le_div_iff₀ hw₀]
      exact (hfam n w X σ t₀ b₀ M s μ (by omega) hσ hX h₀ (h₁.trans hτ₁) hμ fun u hu hu' => hs u hu (hu'.trans h₁)).2
    have t₃ (y : ℤ) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ τ) : deviation H 1 (drift H₀ (J y) s*evo H₀ s (j' (y-1))) ≤ B*(τ*(C₃/v))+B*(P^2*τ*E) := by
      have h₂ := (hev n r j (fun x => j' (x-1)) s fj fs in₂ inS (by simp only [r]; omega) hr₀ h₀ (hkt h₁)).1 X {y} (fun y x => g (σ*(y-x)-t₀)) P hP₁ hXP (by rw [card_singleton,Nat.cast_one]; exact hP₁) (fun y _ x _ => gn _) (side g hg {y})
      rw [sum_singleton,sum_singleton,Real.sqrt_sq (dev_nonneg _ _ _)] at h₂
      refine h₂.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hB.le) (mul_le_mul_of_nonneg_left (hsmall h₀ h₁) hB.le))
      refine (deviation_drift H _ 1 (hψ.stationary β n) h₀).trans ?_
      calc _ ≤ C₃/v*τ := mul_le_mul (hJ y) h₁ h₀ (by positivity)
        _ = _ := mul_comm _ _
    have hcont (y : ℤ) (V : Obs d (n+1)) (V' : Obs d (n+1)) : Continuous fun s => drift H₀ V s*evo H₀ s V' := (drift_continuous H₀ V).mul (evo_continuous H₀ V')
    have t₄ : deviation H 1 (∫ s in (0:ℝ)..τ, (drift H₀ (J b₀) s*evo H₀ s (j' (b₀-1))-drift H₀ (J (b₀+M)) s*evo H₀ s (j' (b₀+M-1))+∑ y ∈ Y, drift H₀ (J (y+1)-J y) s*evo H₀ s (j' y))) ≤
        (2*(B*(τ*(C₃/v))+B*(P^2*τ*E))+(B*(C₁*Q/w)+B*(P^2*τ*E)))*τ := by
      refine deviation_integral H 1 hH ((((hcont 0 _ _).sub (hcont 0 _ _))).add (continuous_finsetSum _ fun y _ => hcont y _ _)) hτ fun s h₀ h₁ => ?_
      refine (deviation_sum _ _ _ _ hH).trans (add_le_add ((dev_sub hH _ _).trans ?_) (t₂ s h₀ h₁))
      linarith [t₃ b₀ s h₀ h₁,t₃ (b₀+M) s h₀ h₁]
    have hparts := drift_parts (J:=J) hp b₀ M τ
    rw [hF]
    change deviation H 1 (drift H₀ (∑ y ∈ Y, J y*D y) τ) ≤ _
    rw [hparts]
    refine (dev_sub hH _ _).trans ?_
    exact average_arithmetic hB.le hC₁.le hC₃.le hQ hv hE.le hτ hw₀ hw₁ hτ₁ hP t₁ t₄
  · intro x Z hZ hZ' s h₀ h₁
    have hcorr := (hev n r j D s fj fD in₂ inD (by simp only [r]; omega) hr₀ h₀ (hkt h₁)).2
    have e₁ : Z*evo H₀ s F = ∑ u ∈ X, ∑ y ∈ Y, g (σ*(y-u)-t₀)•(Z*evo H₀ s (j u*D y)) := by
      have e₂ : evo H₀ s F = ∑ u ∈ X, ∑ y ∈ Y, g (σ*(y-u)-t₀)•evo H₀ s (j u*D y) := by
        change evo H₀ s (∑ u ∈ X, ∑ y ∈ Y, g (σ*(y-u)-t₀)•(j u*D y)) = _
        simp only [evo,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      rw [e₂]
      simp only [Matrix.mul_sum,Matrix.mul_smul]
    rw [e₁,gibbs_sum]
    simp only [gibbs_sum,gibbs_smul]
    have hterm (u : ℤ) (hu : u ∈ X) (y : ℤ) (hy : y ∈ Y) : ‖g (σ*(y-u)-t₀)*gibbs H 1 (Z*evo H₀ s (j u*D y))‖ ≤ B*E := by
      by_cases hg₀ : g (σ*(y-u)-t₀) = 0
      · rw [hg₀,zero_mul,norm_zero]; positivity
      · have hfar : 14*(r:ℤ) ≤ |u-y| := by
          rcases side g hg Y with h | h
          · have := h y hy u hu hg₀
            rw [abs_sub_comm]
            exact le_trans (by omega) (le_abs_self _)
          · have := h y hy u hu hg₀
            exact le_trans (by omega) (le_abs_self _)
        rw [norm_mul]
        refine (mul_le_mul (gn _) (hcorr x u y Z hfar hZ hZ') (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hE₁ hB.le
    refine (norm_sum_le_of_le (n:=fun _ => P*(B*E)) _ fun u hu => (norm_sum_le_of_le _ fun y hy => hterm u hu y hy).trans ?_).trans ?_
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hY (by positivity)
    · rw [sum_const,nsmul_eq_mul]
      calc _ ≤ P*(P*(B*E)) := mul_le_mul_of_nonneg_right hXP (by positivity)
        _ = B*(P^2*E) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2*B*C₁+2*B*C₃+3*B by positivity]) (by positivity)

end Kpz.ThermalOrder
