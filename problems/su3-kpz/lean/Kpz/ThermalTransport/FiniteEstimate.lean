import Kpz.ThermalTransport.LagSum

/-!
# A finite sum sufficient for the thermal packet bound

The previous list of auxiliary spins disappears from the required
estimate. The test may be any local observable in the chosen symmetry
class with the original operator norm bound. Dependence on the test
in the main term is through the norm of its modulated sum, so the
gain from previous averaging steps is retained.
-/

noncomputable section
open Filter Real Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit.PhysicalCut

variable {d P U N a s t n e L : ℕ} [NeZero d] {η : Bond d} {β M D K A E : ℝ}
    {G : GibbsLimit η β} {q : One d} {S : Set (Loc d)}
    {C : ℕ → G.PhysicalCut q}

/-- A finite interval of bonds and a local test, with no old product
or previous momentum estimate. -/
def FiniteEstimate (C : ℕ → G.PhysicalCut q) (S : Set (Loc d)) (A K : ℝ) (P : ℕ)
    (D : ℝ) (e U : ℕ) : Prop :=
  ∀ (s t n : ℕ), 1 ≤ t → t ≤ s → s ≤ U → 1 ≤ n → n ≤ U →
    D ≤ n → D * t ≤ s → D * (n:ℝ)^e ≤ s →
    ∀ v ∈ S, Test (t^2) A v → ∀ k,
      let y := ((C s).T^n) (G.normalizedCurrent q)
      let H := G.cutoff K P U (2*t^2) (n*s^2)
      ‖G.restrictedWindow v y k (t^2) H‖ ≤
        D * (n:ℝ)^e * ‖G.equilibrium.wave (G.form.embed v) k (t^2)‖ / (t:ℝ)^2 +
          ((U:ℝ)^2)⁻¹

private theorem inverse_error (hU : 1 ≤ U) {B : ℕ} (hb : B ≤ U^8) :
    (B:ℝ) * ((((U^8:ℕ):ℝ)^4)⁻¹) ≤ ((U:ℝ)^8)⁻¹ := by
  have h : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have h₁ : (B:ℝ) ≤ (U:ℝ)^8 := by exact_mod_cast hb
  rw [Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [← pow_mul]
  field_simp
  exact pow_le_pow_right₀ h (by decide)

theorem previous_test (hU : 2 ≤ U) (hS : AverageClosed S)
    (hv : Test 1 A (G.testCurrent q)) (hvS : G.testCurrent q ∈ S)
    (h : StepBounds C S A ((((U^8:ℕ):ℝ)^4)⁻¹) L (U^8))
    (hD : 1 + 2 * (L:ℝ) ≤ D^2)
    (J : List (ℕ × ℕ)) (hj : Valid J) (hb : 1 + cost J ≤ U)
    (hd : (1+(cost J:ℝ))*D^2 ≤ (t:ℝ)^2) :
    ∃ v ∈ S, Test (t^2) A v ∧ ∀ k W,
      ‖G.equilibrium.packet k W (twoSided C J - G.form.embed v)‖ ≤ ((U:ℝ)^8)⁻¹ := by
  have hu : 2*cost J ≤ U^8 := by
    calc
      _ ≤ U*U := by gcongr; omega
      _ ≤ _ := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨v,hv',ht,he⟩ := h.two_sided hS (by positivity) J hj hu hv hvS (G.testCurrent_embed q)
  refine ⟨v,hv',ht.grow ?_,fun k W => (he k W).trans (inverse_error (by omega) hu)⟩
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (cost J)])
    ((mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 1+(cost J:ℝ))).trans hd)

private theorem control_test {z : ℝ} (hM : 0 ≤ M) (ha : 1 ≤ a)
    (ht : 1 ≤ t) (hu : a ≤ U)
    (hz : z ≤ (t:ℝ) * (sqrt (M/(a:ℝ)^2) + ((U:ℝ)^8)⁻¹)) :
    z / (t:ℝ)^2 ≤ (sqrt M+1) / ((a:ℝ)*t) := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hu' : (a:ℝ) ≤ (U:ℝ) := by exact_mod_cast hu
  have hU := ha'.trans hu'
  have h₁ := inv_anti₀ (by positivity : 0 < (a:ℝ))
    (hu'.trans (le_self_pow₀ hU (by decide : 8 ≠ 0)))
  rw [sqrt_div hM,sqrt_sq (by positivity)] at hz
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (t:ℝ)*(sqrt M / a + (a:ℝ)⁻¹) := by refine hz.trans ?_; gcongr
    _ = _ := by field_simp

private theorem combine {z b c : ℝ} (hU : 1 ≤ U)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (ha : 1 ≤ a) (ht : 1 ≤ t) (hu : a ≤ U)
    (hn : n ≤ N) (hc : 0 ≤ c) (he : D * (sqrt M+1) ≤ E)
    (hbig : 1+(sqrt M+1)*c + sqrt M ≤ U)
    (hz : z ≤ (t:ℝ) * (sqrt (M/(a:ℝ)^2) + ((U:ℝ)^8)⁻¹))
    (hb : b ≤ D*(n:ℝ)^e * z / (t:ℝ)^2 + ((U:ℝ)^2)⁻¹) :
    b + ((t^2:ℕ):ℝ)⁻¹ * (z * ((U:ℝ)^8)⁻¹ * c) + ((U:ℝ)^8)⁻¹ * sqrt M ≤
      E * (N:ℝ)^e / ((a:ℝ)*t) + (U:ℝ)⁻¹ := by
  have h₁ := control_test hM ha ht hu hz
  have h₂ : z/(t:ℝ)^2 ≤ sqrt M+1 := h₁.trans (div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast ha) (by exact_mod_cast ht)))
  have h₃ : D * (n:ℝ)^e * z / (t:ℝ)^2 ≤ E * (N:ℝ)^e / ((a:ℝ)*t) := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_right_comm]
    have hE : 0 ≤ E := le_trans (by positivity) he
    gcongr
  have h₄ : 1 ≤ (U:ℝ) := by exact_mod_cast hU
  have h₅ := inv_anti₀ (by positivity : 0 < (U:ℝ)^2)
    (pow_le_pow_right₀ h₄ (by decide : 2 ≤ 8))
  have h₆ : ((U:ℝ)^2)⁻¹ + ((t^2:ℕ):ℝ)⁻¹ * (z * ((U:ℝ)^8)⁻¹ * c) +
      ((U:ℝ)^8)⁻¹ * sqrt M ≤ (U:ℝ)⁻¹ := by
    rw [Nat.cast_pow,show ((t:ℝ)^2)⁻¹ * (z * ((U:ℝ)^8)⁻¹ * c) =
      z / (t:ℝ)^2 * ((U:ℝ)^8)⁻¹ * c by ring]
    calc
      _ ≤ ((U:ℝ)^2)⁻¹ + (sqrt M+1)*((U:ℝ)^2)⁻¹*c + ((U:ℝ)^2)⁻¹*sqrt M := by
        gcongr
      _ = (1+(sqrt M+1)*c + sqrt M) * ((U:ℝ)^2)⁻¹ := by ring
      _ ≤ (U:ℝ)*((U:ℝ)^2)⁻¹ := by gcongr
      _ = (U:ℝ)⁻¹ := by field_simp
  linarith

theorem FiniteEstimate.localEstimate {e' : ℕ} (h : FiniteEstimate C S A K P D e U)
    (hs : ∀ V : ℕ, U ≤ V → StepBounds C S A (((V:ℝ)^4)⁻¹) (bufferLength K P 11 V) V)
    (hS : AverageClosed S) (hv : Test 1 A (G.testCurrent q)) (hvS : G.testCurrent q ∈ S)
    (hU : 2 ≤ U) (hg : G.margin ≤ U) (hl : ∀ V ≥ U, (3+bufferLength K P 11 V)^2 ≤ V)
    (hM : 0 ≤ M) (hD : 1 ≤ D) (he : D * (sqrt M+1) ≤ E) (he' : e ≤ e')
    (hbig : 1+(sqrt M+1)*G.lagConstant A + sqrt M ≤ U)
    (hL : 1 + 2 * (bufferLength K P 11 (U^8):ℝ) ≤ E^2) :
    LocalEstimate C M E e' U := by
  have hDE : D ≤ E := (le_mul_of_one_le_right (by linarith : 0 ≤ D)
    (by have := sqrt_nonneg M; linarith : 1 ≤ sqrt M+1)).trans he
  have hD' : 0 ≤ D := by linarith
  have hE := hD'.trans hDE
  intro J a N s t hj ha hN hs₁ ht hb hu hsu hts hd hcost hsize
  obtain ⟨v,hv',ht',hδ⟩ := previous_test hU hS hv hvS
    (hs (U^8) (Nat.le_self_pow (by decide) _)) hL J hj hb hd
  refine ⟨v,_,hδ,fun n hn hn' k hz => ?_⟩
  have hn₁ : 1 ≤ n := by exact_mod_cast hD.trans (hDE.trans hn)
  have hNu : N ≤ U := (Nat.le_mul_of_pos_left _ (by positivity)).trans hu
  have hnu := hn'.le.trans hNu
  have haU : a ≤ U :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) a).trans ((Nat.le_mul_of_pos_right _ hN).trans hu)
  have hbn : n*s^2 ≤ U^3 := by
    calc
      _ ≤ U*U^2 := by gcongr
      _ = _ := by ring
  have hy := localize_power (show 1 ≤ U by omega) hs₁ hn₁ hbn hs hv hvS
  obtain ⟨hw,hw'⟩ := hy.window hv.nonneg (by omega) hg hl ht'.support
    (Nat.pow_le_pow_left (hts.trans hsu) 2) hbn k
  have hn₂ : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have hnn : (n:ℝ)^e ≤ (N:ℝ)^e' :=
    (pow_le_pow_right₀ hn₂ he').trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'.le) _)
  have hf := h s t n ht hts hsu hn₁ hnu (hDE.trans hn)
    ((mul_le_mul_of_nonneg_right hDE (Nat.cast_nonneg _)).trans hcost)
    (le_trans (by gcongr) hsize) v hv' ht' k
  have h₁ := combine (by omega : 1 ≤ U) hM hD' ha ht haU hn'.le
    (G.lagConstant_nonneg hv.nonneg) he hbig hz hf
  refine ⟨hw,(add_le_add_left hw' _).trans (h₁.trans ?_)⟩
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  gcongr

end Kpz.ThermalTransport.GibbsLimit.PhysicalCut
