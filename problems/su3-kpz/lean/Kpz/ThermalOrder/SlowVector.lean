import Kpz.ThermalOrder.PowerMass
import Kpz.ThermalOrder.TestVector

/-!
# A test vector with a power saving

The power saving in blocks of `h` sites improves the truncated ordered pairs with the cutoff `h^4`. The derivative of the corrected vector is smaller than the inverse cutoff by a power.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology

variable {d : ℕ} [NeZero d] {η : Bond d} {β δ : ℝ} {ι : Type} [Fintype ι] {D : ι → One d}

theorem Fill.primitive {q : One d} {n h : ℕ} {x : ℤ} {S e N : ℝ} {W E : Obs d (n+1)} (hF : Fill (η.HZ 0 (n+1)) (fieldEnergy η β ψ n) 1 (placeAt (η.jcur2 q) n) x h S e N W E) : Primitive η β ψ q n h x S e N W E := by
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg h
  exact ⟨hF.flow,hF.mean.1,hF.mean.2,hF.size.1,hF.size.2,hF.right.1,hF.left.1,hF.right.2.mono fun i hi => by linarith,hF.left.2.mono fun i hi => by linarith,hF.norm.1,hF.norm.2⟩

/-- The errors of the exchange estimate for the cutoff `h^3*h`. -/
theorem exchange_errors {A₁ A₂ C₀ C₁ Λ b K h y z e : ℝ} (hh : 1 ≤ h) (hK : 0 ≤ K) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hC₁ : 0 ≤ C₁) (hΛ : 0 ≤ Λ) (hb : 0 ≤ b) (he : 0 ≤ e) (hy : 0 < y) (hy' : (h⁻¹)^3 ≤ y^2) (hy₁ : h⁻¹ ≤ y^2) (hy₂ : (h⁻¹)^2 ≤ y^2) (hle : e ≤ C₁*y)
    (hz : z*h^4 ≤ 1) (hC₀ : 2*A₁+(4*C₁*A₂+1)+(7*Λ*b+1)+(4*Λ*A₂+1) ≤ C₀) :
    A₁*√(K*h*(4*h/(h^3*h)^2))+√(K*(12*((e*√h)^2*(A₂^2/(h^3*h)))+z))+√(K*(12*((Λ*h*√h)^2*(2*b/(h^3*h))^2)+z)) ≤ C₀*y*√(K/h^3) ∧ √(K*(12*((Λ*h*√h)^2*(A₂^2/(h^3*h)))+z)) ≤ C₀*√(K*h*(h^3*h)) := by
  have hh₀ : 0 < h := by linarith
  let T := √(K/h^3)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hsq : √h^2 = h := Real.sq_sqrt hh₀.le
  have hz' : z ≤ y^2/h^3 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hy₁
    rw [← one_div,le_div_iff₀ hh₀]
    linarith [show z*h^3*h = z*h^4 by ring]
  have root {a w : ℝ} (ha : 0 ≤ a) (hw : w ≤ (a*y)^2/h^3) : √(K*w) ≤ a*y*T := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow _ T,Real.sq_sqrt (by positivity)]
    calc _ ≤ K*((a*y)^2/h^3) := mul_le_mul_of_nonneg_left hw hK
      _ = _ := by ring
  have r₁ : √(K*h*(4*h/(h^3*h)^2)) ≤ 2*y*T := by
    rw [mul_assoc]
    refine root (by norm_num) ?_
    calc _ = 4*(h⁻¹)^3/h^3 := by field_simp
      _ ≤ (2*y)^2/h^3 := by rw [mul_pow]; gcongr; norm_num
  have r₂ : √(K*(12*((e*√h)^2*(A₂^2/(h^3*h)))+z)) ≤ (4*C₁*A₂+1)*y*T := by
    refine root (by positivity) ?_
    have e₁ : 12*((e*√h)^2*(A₂^2/(h^3*h))) = 12*(e*A₂)^2/h^3 := by rw [mul_pow e,hsq]; field_simp
    rw [e₁]
    have e₂ : (e*A₂)^2 ≤ (C₁*y*A₂)^2 := pow_le_pow_left₀ (by positivity) (by gcongr) 2
    calc _ ≤ 12*(C₁*y*A₂)^2/h^3+y^2/h^3 := by gcongr
      _ = (12*(C₁*A₂)^2+1)*y^2/h^3 := by ring
      _ ≤ (4*C₁*A₂+1)^2*y^2/h^3 := by
        have : 12*(C₁*A₂)^2+1 ≤ (4*C₁*A₂+1)^2 := by nlinarith [mul_nonneg hC₁ hA₂,sq_nonneg (C₁*A₂)]
        gcongr
      _ = _ := by ring
  have r₃ : √(K*(12*((Λ*h*√h)^2*(2*b/(h^3*h))^2)+z)) ≤ (7*Λ*b+1)*y*T := by
    refine root (by positivity) ?_
    have e₁ : 12*((Λ*h*√h)^2*(2*b/(h^3*h))^2) = 48*(Λ*b)^2*(h⁻¹)^2/h^3 := by rw [mul_pow _ (√h),hsq]; field_simp; ring
    rw [e₁]
    calc _ ≤ 48*(Λ*b)^2*y^2/h^3+y^2/h^3 := by gcongr
      _ = (48*(Λ*b)^2+1)*y^2/h^3 := by ring
      _ ≤ (7*Λ*b+1)^2*y^2/h^3 := by
        have : 48*(Λ*b)^2+1 ≤ (7*Λ*b+1)^2 := by nlinarith [mul_nonneg hΛ hb,sq_nonneg (Λ*b)]
        gcongr
      _ = _ := by ring
  constructor
  · have hyT : 0 ≤ y*T := by positivity
    calc _ ≤ A₁*(2*y*T)+(4*C₁*A₂+1)*y*T+(7*Λ*b+1)*y*T := by gcongr
      _ = (2*A₁+(4*C₁*A₂+1)+(7*Λ*b+1))*(y*T) := by ring
      _ ≤ C₀*(y*T) := mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 4*Λ*A₂ by positivity]) hyT
      _ = _ := by ring
  · have hC₀' : 4*Λ*A₂+1 ≤ C₀ := by linarith [show 0 ≤ 4*C₁*A₂ by positivity,show 0 ≤ 7*Λ*b by positivity]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith [show 0 ≤ 4*Λ*A₂ by positivity]) (Real.sqrt_nonneg _),?_⟩
    rw [mul_pow C₀,Real.sq_sqrt (show 0 ≤ K*h*(h^3*h) by positivity)]
    have e₁ : 12*((Λ*h*√h)^2*(A₂^2/(h^3*h))) = 12*(Λ*A₂)^2*h⁻¹ := by rw [mul_pow _ (√h),hsq]; field_simp
    have e₂ : h⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
    have e₃ : 1 ≤ h*(h^3*h) := one_le_mul_of_one_le_of_one_le hh (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh) hh)
    have e₄ : z ≤ 1 := by
      rcases le_or_gt z 0 with h₀ | h₀
      · linarith
      · exact (le_mul_of_one_le_right h₀.le (one_le_pow₀ hh)).trans hz
    rw [e₁]
    calc _ ≤ K*(12*(Λ*A₂)^2*1+1) := by gcongr
      _ ≤ K*(4*Λ*A₂+1)^2 := by
        have : 12*(Λ*A₂)^2*1+1 ≤ (4*Λ*A₂+1)^2 := by nlinarith [mul_nonneg hΛ hA₂,sq_nonneg (Λ*A₂)]
        gcongr
      _ ≤ K*(4*Λ*A₂+1)^2*(h*(h^3*h)) := le_mul_of_one_le_right (by positivity) e₃
      _ ≤ K*C₀^2*(h*(h^3*h)) := by gcongr
      _ = _ := by ring

/-- The products of a current with the charge at the distance `h^4` are nearly a time derivative, with a power saving. -/
theorem Saved.exchange (hs : Saved η β ψ D δ) (h : Charges η β ψ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) {l : ℕ} (hl : 3 ≤ l) (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℕ in atTop, ∀ (i i' : ι) (n K : ℕ) (x₀ b₀ b₁ σ t : ℤ), n ≤ h^k → Sign σ → 0 ≤ t → t ≤ 1 → h+1 ≤ x₀ → x₀+K*h+2*h ≤ n → -1 ≤ b₀ →
    b₁ ≤ n+2 → ∃ V : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) V-∑ x ∈ Ico x₀ (x₀+K*h), ∑ y ∈ Ico b₀ b₁, weight (h^3*h) (σ*(y-x)-t)•(placeAt (η.jcur2 (D i)) n x*spinAt (D i') n y)) ≤ B*(h:ℝ)^(-(δ/2))*√((K:ℝ)/h^3) ∧
      deviation (fieldEnergy η β ψ n) 1 V ≤ B*√(K*h*(h^3*h)) ∧ ∀ (x : ℤ) (X : Obs d (n+1)), Near l x X → ‖X‖ ≤ 1 → ‖gibbs (fieldEnergy η β ψ n) 1 (X*V)‖ ≤ (h:ℝ)⁻¹ := by
  obtain ⟨Λ,K₀,H₁,hΛ,hK₀,hH₁,hS⟩ := hs
  obtain ⟨C,κ,hC,hκ,hr⟩ := rates_exist η β h.field
  let b := 1+∑ i, (‖D i‖+‖η.jcur2 (D i)‖)
  have hb₀ (i : ι) : ‖D i‖+‖η.jcur2 (D i)‖ ≤ ∑ i, (‖D i‖+‖η.jcur2 (D i)‖) := single_le_sum (f:=fun i => ‖D i‖+‖η.jcur2 (D i)‖) (fun _ _ => by positivity) (mem_univ i)
  have hb : 1 ≤ b := le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  have hbp (i : ι) : ‖D i‖ ≤ b := by linarith [hb₀ i,norm_nonneg (η.jcur2 (D i)),show b = 1+∑ i, (‖D i‖+‖η.jcur2 (D i)‖) from rfl]
  have hbj (i : ι) : ‖η.jcur2 (D i)‖ ≤ b := by linarith [hb₀ i,norm_nonneg (D i),show b = 1+∑ i, (‖D i‖+‖η.jcur2 (D i)‖) from rfl]
  let C₁ := K₀*(H₁*(128*((k:ℝ)+2)+1)^32)
  have hC₁ : 0 ≤ C₁ := by positivity
  let A₁ := 2*C*(l+1)^2*(b*b)
  let A₂ := 4*C*(l+1)*b
  refine ⟨2*A₁+(4*C₁*A₂+1)+(7*Λ*b+1)+(4*Λ*A₂+1),by positivity,?_⟩
  have l₃ : Tendsto (fun h : ℕ => ((h:ℝ)^k+3)^2*Real.exp (-(κ*((h:ℝ)/4-2*l)))) atTop (𝓝 0) := by
    have hκ' : 0 < κ/4 := by positivity
    have := ((((power_exp (2*k) hκ').add ((power_exp k hκ').const_mul 6)).add ((power_exp 0 hκ').const_mul 9))).const_mul (Real.exp (κ*(2*l)))
    simp only [mul_zero,add_zero] at this
    refine this.congr fun h => ?_
    rw [show -(κ*((h:ℝ)/4-2*l)) = κ*(2*l)+-(κ/4*h) by ring,Real.exp_add]
    ring
  filter_upwards [norms_small η (b:=b) (C:=C) (by linarith) (by linarith) hκ (k+5),l₃.eventually_le_const one_pos,eventually_ge_atTop (8*l+8),tendsto_natCast_atTop_atTop.eventually_ge_atTop (max C₁ (13*b^2))] with h₀ h₁ h₂ h₃ h₄ i i' n K x₀ b₀ b₁ σ t hn hσ ht ht' hx hx' hb₀ hb₁
  have hh : (1:ℝ) ≤ h₀ := by exact_mod_cast (by omega : 1 ≤ h₀)
  have hh' : (0:ℝ) < h₀ := by linarith
  have hH := h.field.exponent β n
  have hz₁ : (0:ℤ) ≤ K*h₀ := by positivity
  have hK : (K:ℝ) ≤ (h₀:ℝ)^k := by
    have : K ≤ K*h₀ := Nat.le_mul_of_pos_right K (by omega)
    have : (K:ℤ)*h₀ ≤ n := by linarith
    have : K*h₀ ≤ n := by exact_mod_cast this
    exact_mod_cast (by omega : K ≤ h₀^k)
  have hK₀' : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hon := onset_ge hH₁ n
  let e := loss K₀ (onset H₁ n) δ h₀
  have he₀ : 0 ≤ e := loss_nonneg (by linarith) (by linarith) h₀
  let y := (h₀:ℝ)^(-(δ/2))
  have hy : 0 < y := Real.rpow_pos_of_pos hh' _
  have hy₀ : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)
  have he₁ : e ≤ C₁*y := loss_power (by linarith) hδ hδ' hH₁ (by omega) hn
  have hy₁ : (h₀:ℝ)⁻¹ ≤ y^2 := by
    simp only [y]
    rw [← Real.rpow_natCast,← Real.rpow_mul hh'.le,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hh (by push_cast; linarith)
  have hinv : (h₀:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh
  have hinv₀ : 0 < (h₀:ℝ)⁻¹ := by positivity
  let N := fillNorm η b n (growth h₀) h₀
  have hN : 1 ≤ N := by
    have a₁ : 1 ≤ growth h₀ := Real.one_le_exp (Real.rpow_nonneg hh'.le _)
    have a₂ : 1 ≤ 1+n*‖η.h‖ := le_add_of_nonneg_right (by positivity)
    have a₃ := one_le_mul_of_one_le_of_one_le a₂ a₁
    simp only [N]
    unfold fillNorm
    linarith [show 0 ≤ h₀*b by positivity]
  have hsmall := h₁ n (hn.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hleak : (12+K)*leak C κ b N h₀*(h₀:ℝ)^4 ≤ 1 := by
    refine le_trans ?_ hsmall
    have a₁ : (12+(K:ℝ))*b^2*(h₀:ℝ)^4 ≤ (h₀:ℝ)^(k+5) := by
      have a₂ : (1:ℝ) ≤ (h₀:ℝ)^k := one_le_pow₀ hh
      calc _ ≤ (13*(h₀:ℝ)^k)*b^2*(h₀:ℝ)^4 := by gcongr; linarith
        _ = 13*b^2*((h₀:ℝ)^k*(h₀:ℝ)^4) := by ring
        _ ≤ h₀*((h₀:ℝ)^k*(h₀:ℝ)^4) := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₄) (by positivity)
        _ = _ := by ring
    unfold leak
    calc _ = (12+(K:ℝ))*b^2*(h₀:ℝ)^4*(C*Real.exp (-(κ*h₀))*N^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a₁ (by positivity)
  have hcorr : K*(C*Real.exp (-(κ*h₀))*(N*b^2)) ≤ (h₀:ℝ)⁻¹ := by
    have a₁ : K*(C*Real.exp (-(κ*h₀))*(N*b^2)) ≤ (12+K)*leak C κ b N h₀ := by
      unfold leak
      have : N ≤ N^2 := le_self_pow₀ hN (by norm_num)
      gcongr
      linarith
    have a₂ : 0 ≤ (12+K)*leak C κ b N h₀ := by unfold leak; positivity
    rw [← one_div,le_div_iff₀ hh']
    calc _ ≤ (12+K)*leak C κ b N h₀*(h₀:ℝ)^4 := by
          refine mul_le_mul a₁ (le_self_pow₀ hh (by norm_num)) hh'.le a₂
      _ ≤ 1 := hleak
  have hF := (hS n (h₀+1)).filled h.field h.conserved hbj i (Nat.lt_succ_self h₀) (by omega) 0 le_rfl zero_le_one (lo:=x₀) (hi:=x₀+K*h₀) (by omega) (by linarith)
  simp only [sub_zero] at hF
  have hblock (a : ℕ) : ∃ W E : Obs d (n+1), a < K → Primitive η β ψ (D i) n h₀ (x₀+a*h₀) (Λ*h₀*√h₀) (e*√h₀) N W E := by
    by_cases ha : a < K
    · have h₅ : (0:ℤ) ≤ a*h₀ := by positivity
      have h₆ : ((a:ℤ)+1)*h₀ ≤ K*h₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
      obtain ⟨W,E,hW⟩ := hF (x₀+a*h₀) (by linarith) (by linarith)
      exact ⟨W,E,fun _ => hW.primitive⟩
    · exact ⟨0,0,fun h => absurd h ha⟩
  choose W E hW using hblock
  have hj' : Field (fieldEnergy η β ψ n) 1 l b (placeAt (η.jcur2 (D i)) n) := by simpa using current_field h hl n i (hbj i) 0 (by norm_num)
  have hs : (n+3)^2*Real.exp (-(κ*((h₀:ℝ)/4-2*l))) ≤ 1 := by
    refine le_trans ?_ h₂
    have : (n:ℝ) ≤ (h₀:ℝ)^k := by exact_mod_cast hn
    gcongr
  have hR : 6*h₀ ≤ h₀^3*h₀ := Nat.mul_le_mul_right h₀ ((by omega : 6 ≤ h₀).trans (Nat.le_self_pow (by norm_num) h₀))
  obtain ⟨V,k₁,k₂,k₃⟩ := exchange_core (R:=h₀^3*h₀) (b₀:=b₀) (b₁:=b₁) h.field (hr n) (by linarith) hj' (spin_field h l n i' (hbp i')) (h.conserved i') (hbp i') (hbj i') hl (by omega) hR hσ ht ht' ⟨by omega,by linarith⟩ ⟨hb₀,hb₁⟩ hs fun a ha => hW a ha
  have hRc : ((h₀^3*h₀:ℕ):ℝ) = (h₀:ℝ)^3*h₀ := by push_cast; rfl
  rw [hRc] at k₁ k₂
  obtain ⟨q₁,q₂⟩ := exchange_errors (A₁:=A₁) (A₂:=A₂) (C₁:=C₁) (Λ:=Λ) (b:=b) (K:=K) (h:=h₀) (y:=y) (z:=(12+K)*leak C κ b N h₀) (e:=e) hh hK₀' (by positivity) (by positivity) hC₁ (by linarith) (by linarith) he₀ hy
    ((pow_le_of_le_one hinv₀.le hinv (by norm_num)).trans hy₁) hy₁ ((pow_le_of_le_one hinv₀.le hinv (by norm_num)).trans hy₁) he₁ hleak le_rfl
  exact ⟨V,k₁.trans q₁,k₂.trans q₂,fun x X hX hX₁ => (k₃ x X hX (hX₁.trans hb)).trans hcorr⟩

variable {w w' m₁ : ℕ} {c : ι × ι → ℝ} {Z : Obs d w} {U : Obs d w'}

/-- The vector that moves slowly by a power. The cutoff is `h^3*h` for blocks of `h` sites. -/
theorem Conserved.test_power (hZ : Conserved η D c Z U m₁) (h : Charges η β ψ D) (hs : Saved η β ψ D δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (k : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℕ in atTop,
    ∀ (n K : ℕ) (a : ℤ), n ≤ h^k → 2*h^3 ≤ K → h+m₁+1 ≤ a → a+(K+2*h^3)*h+2*h+m₁ ≤ n → ∃ Y : Obs d (n+1),
      deviation (fieldEnergy η β ψ n) 1 (dot (η.HZ 0 (n+1)) Y) ≤ B*√((h:ℝ)^3*h)+B*(h:ℝ)^(-(δ/2))*√((K:ℝ)/h^3) ∧ deviation (fieldEnergy η β ψ n) 1 Y ≤ B*√(K*h*((h:ℝ)^3*h)) ∧
      ∀ (x : ℤ) (X : Obs d (n+1)), Near (w+w'+3:ℕ) x X → ‖gibbs (fieldEnergy η β ψ n) 1 (X*(Y-truncated D c Z n (cutoff (h^3*h) (h^3*h)) (Ico a (a+(K*h:ℕ)))))‖ ≤ B*(h:ℝ)⁻¹*‖X‖ := by
  obtain ⟨B,hB,hY⟩ := hZ.assemble h
  obtain ⟨B₁,hB₁,he⟩ := hs.exchange h hδ hδ' (by omega : 3 ≤ w+w'+3) k
  refine ⟨B+2*B*B₁,by positivity,?_⟩
  filter_upwards [he,hY k,eventually_ge_atTop 1] with h₀ he hY hh₀ n K a hn hK ha hn'
  have hh : (0:ℝ) < h₀ := by exact_mod_cast hh₀
  have hm₀ : 0 < h₀^3 := by positivity
  have hR₀ : 0 < h₀^3*h₀ := Nat.mul_pos hm₀ hh₀
  have hK' : 2*(h₀:ℝ)^3 ≤ K := by exact_mod_cast hK
  have hmh : 0 ≤ (h₀:ℤ)^3*h₀ := by positivity
  have hz₂ : (0:ℤ) ≤ m₁ := Int.natCast_nonneg m₁
  have hz₁ : (0:ℤ) ≤ h₀ := Int.natCast_nonneg h₀
  let y := (h₀:ℝ)^(-(δ/2))
  have hy : 0 < y := Real.rpow_pos_of_pos hh _
  let e₁ := √((K:ℝ)/h₀^3)
  let e₂ := √(K*h₀*((h₀:ℝ)^3*h₀))
  have he₁₀ : 0 ≤ e₁ := Real.sqrt_nonneg _
  have he₂₀ : 0 ≤ e₂ := Real.sqrt_nonneg _
  have he₁ : √(((K+2*h₀^3:ℕ):ℝ)/h₀^3) ≤ 2*e₁ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    linarith
  have he₂ : √(((K+2*h₀^3:ℕ):ℝ)*h₀*((h₀:ℝ)^3*h₀)) ≤ 2*e₂ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    have : (0:ℝ) ≤ h₀*((h₀:ℝ)^3*h₀) := by positivity
    nlinarith
  obtain ⟨Y,y₁,y₂,y₃⟩ := hY n (h₀^3) K _ a (taper_cutoff (by positivity)) hn hm₀ (by linarith) (by push_cast; linarith) (B₁*y*(2*e₁)) (B₁*(2*e₂)) (h₀:ℝ)⁻¹ (by positivity) (by positivity) (by positivity)
    (fun p => by
      obtain ⟨V,i₁,i₂,i₃⟩ := he p.1 p.2 n K a (-1) (n+2) 1 1 hn (.inl rfl) (by norm_num) (by norm_num) (by linarith) (by linarith) le_rfl le_rfl
      rw [right_exchange _ _ _ _ hR₀] at i₁
      exact ⟨V,i₁.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)),i₂.trans (mul_le_mul_of_nonneg_left (by linarith) hB₁.le),i₃⟩)
    (fun p => by
      obtain ⟨V,j₁,j₂,j₃⟩ := he p.2 p.1 n (K+2*h₀^3) a a (a+(K*h₀:ℕ)) (-1) 0 hn (.inr rfl) (by norm_num) (by norm_num) (by linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      rw [left_exchange _ _ _ _ hR₀] at j₁
      exact ⟨V,j₁.trans (mul_le_mul_of_nonneg_left he₁ (by positivity)),j₂.trans (mul_le_mul_of_nonneg_left he₂ hB₁.le),j₃⟩)
  push_cast at y₁ y₂
  have hroot : 0 ≤ √((h₀:ℝ)^3*h₀) := Real.sqrt_nonneg _
  have hBB : 0 < B*B₁ := by positivity
  refine ⟨Y,y₁.trans ?_,y₂.trans ?_,fun x X hX => (y₃ x X hX).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (norm_nonneg _))⟩
  · calc _ = B*√((h₀:ℝ)^3*h₀)+2*B*B₁*(y*e₁) := by ring
      _ ≤ (B+2*B*B₁)*√((h₀:ℝ)^3*h₀)+(B+2*B*B₁)*(y*e₁) := by gcongr <;> linarith
      _ = _ := by ring
  · calc _ = (B+2*B*B₁)*e₂ := by ring
      _ ≤ _ := le_rfl

end Kpz.ThermalOrder
