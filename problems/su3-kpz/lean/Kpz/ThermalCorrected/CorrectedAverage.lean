import Kpz.ThermalCorrected.StaticRows
import Kpz.ThermalCorrected.WindowSensor
import Kpz.ThermalCorrected.ScaleInputs

/-!
# The average of rows for a local correction to the spin Yangian

For every number of blocks there is a family of registers whose words form an average of rows. The transported spins have almost the size of the length to the power two thirds,
and the averaged current has almost the size of the length to the power minus one third.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.ThermalCurrent.Laurent.Powers (copies spacing)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing
open StringAtlas

theorem SingleFrames.mono {d : ℕ} [NeZero d] {k l : ℕ} {S₁ J₁ : Triple (Mat (Cfg d k))} {S₂ J₂ : Triple (Mat (Cfg d l))} {J₀ : Triple (Mat (Cfg d k × Cfg d l))}
    {W₁ : StringAtlas S₁ J₁} {W₂ : StringAtlas S₂ J₂} {W : StringAtlas (Spin.pairSpin S₁ S₂) J₀} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {c : ℝ}
    {P : RegisterRows R d e c} {z : ℝ} {L : List ι} {h : ℕ} {C C' : ℝ} (H : SingleFrames W₁ W₂ W P z L h C) (hC : C ≤ C') (hC' : 0 ≤ C') : SingleFrames W₁ W₂ W P z L h C' := by
  have hr (i : ι) : 0 ≤ R.rate z i := (R.rate_pos z i).le
  exact ⟨fun i hi => (H.first i hi).mono hC (mul_le_mul_of_nonneg_right hC (pow_nonneg (hr i) _)) (hr i) (mul_nonneg hC' (pow_nonneg (hr i) _)),
    fun i hi => (H.second i hi).mono hC (mul_le_mul_of_nonneg_right hC (pow_nonneg (hr i) _)) (hr i) (mul_nonneg hC' (pow_nonneg (hr i) _)),
    fun i hi => (H.whole i hi).mono hC (mul_le_mul_of_nonneg_right hC (pow_nonneg (hr i) _)) (hr i) (mul_nonneg hC' (pow_nonneg (hr i) _)),
    fun i hi => (H.load i hi).trans (mul_le_mul_of_nonneg_right hC (hr i))⟩

theorem ListBounds.mono {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} {z : ℝ} {h : ℕ} {χ χ' ϖ ϖ' t : ℝ}
    {D : List ι} (H : ListBounds P n τ z h χ ϖ t D) (hχ : χ' ≤ χ) (hϖ : ϖ ≤ ϖ') : ListBounds P n τ z h χ' ϖ' t D := by
  refine ⟨fun L hL hD => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := H.bound L hL hD
  have := P.load_nonneg L
  have := R.weight_nonneg z L
  refine ⟨h₁,h₂.trans hϖ,le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hχ (by positivity))) h₃⟩

/-- The norm of the total charge of a list of registers. -/
theorem totalCharge_norm {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) {B : ℕ} {L : List ι} (h : ∀ i ∈ L, 1 ≤ R.size i ∧ R.size i ≤ B) : ‖totalCharge R L‖ ≤ (L.length*B : ℕ) := by
  induction L with
  | nil =>
    change ‖(0 : Mat Ω)‖ ≤ _
    rw [norm_zero]
    positivity
  | cons i L ih =>
    have h₁ := ih fun j hj => h j (List.mem_cons_of_mem i hj)
    obtain ⟨h₂,h₃⟩ := h i List.mem_cons_self
    have h₄ : ‖R.put i (registerSpin R i)‖ ≤ B := by
      refine (NonUnitalStarAlgHom.norm_apply_le (R.put i) _).trans ((Kpz.Yangian.Corrected.Symmetric.Pair.norm_spin _ 2).trans ?_)
      have h₅ : (1:ℝ) ≤ R.size i := by exact_mod_cast h₂
      have h₆ : (R.size i:ℝ) ≤ B := by exact_mod_cast h₃
      linarith
    change ‖R.put i (registerSpin R i)+totalCharge R L‖ ≤ _
    refine (norm_add_le _ _).trans ((add_le_add h₄ h₁).trans_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

variable {d m₀ r₀ : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {κ : ℝ} {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {f : Completion S}

set_option maxHeartbeats 6400000 in
/-- The words of registers on separated scales form averages of rows with small spins and currents. -/
theorem exists_averages (hη : Isotropic η S) (hB : P₀.Boundary η f κ m₀) (h : (P₀.tagged κ).Passes r₀) (hw : ∀ c, (P₀.tagged κ).width c ≤ r₀) (β : ℝ)
    {ξ : Bond d} {f' : Completion S} {field : Option (One d)}
    (hEq : EquilibriumRows P₀ η f ξ f' β field)
    (hχ : 0 < Kpz.ThermalState.susceptibility ξ (S 2) β) (hn : S 2 ≠ 0) {A : ℕ} (hA : 10 ≤ A) :
    ∃ (B K : ℝ) (v : ℕ), 0 ≤ B ∧ 0 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∃ b, Scales A b r ∧ ∃ Q : RowAverage η (S 2) B v r (r^4),
      (∀ k, StateView η (S 2) B r (r^4) k Q.incoming (equilibrium η field Q.X) (Q.wave k) field) ∧
      (∀ j k, thermalNorm (equilibrium η field Q.X) β (Q.spin j k) ≤ K*(b:ℝ)^(2*A^2+8*A+5)*Real.sqrt (r^4 : ℕ)) ∧
      ∀ k, thermalNorm (equilibrium η field Q.X) β (Q.retained (physicalBeta field β) k) ≤ K*((b:ℝ)^(2*A+4)*((b:ℝ)^A/(b:ℝ)^(A^2)))*Real.sqrt (r^4 : ℕ) := by
  have hflow := hEq.flows hη
  obtain ⟨D,hD,hcmp⟩ := hEq.choice.compare
  have hd₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  obtain ⟨o,ho⟩ : ∃ o, 180*A^2 ≤ o := ⟨_,le_rfl⟩
  have ho₁ : 1 ≤ o := le_trans (by nlinarith) ho
  obtain ⟨e,he₀⟩ : ∃ e, e = 2*(2*o+2)*r₀+m₀+1 := ⟨_,rfl⟩
  have he : 1 ≤ e := by omega
  have hl : 2*(2*o+2)*r₀+1 ≤ e := by omega
  have hl' : 2*(2*o+2)*r₀ ≤ e := by omega
  have hm : m₀+1 ≤ e := by omega
  obtain ⟨w,hw₀⟩ : ∃ w, w = (2*o+1+2)*e := ⟨_,rfl⟩
  have hw₁ : 1 ≤ w := by rw [hw₀]; exact Nat.mul_pos (by omega) he
  obtain ⟨L₀,hL₀'⟩ : ∃ L₀, L₀ = 2*e+1+(2*w+1+1)+(w+(w+1)) := ⟨_,rfl⟩
  have hL₀ : 2*e+1 ≤ L₀ := by omega
  have hK₀ : 0 ≤ (P₀.tagged κ).size L₀ := (P₀.tagged κ).size_nonneg L₀
  obtain ⟨β₀,hβ₀,hready⟩ := eventually_ready L₀ (2*(P₀.tagged κ).size L₀)
  obtain ⟨s₁,hs₁⟩ := eventually_atTop.mp (hready (2*o+2) (by omega))
  obtain ⟨δ₀,hδ₀,hword⟩ := word_wave hflow.thermal f'.size_nonneg h hw β hχ (p:=2*o+2) (e:=e) (L₀:=L₀) (by omega) (by omega) he hl hl' hL₀ (2*o+1)
  obtain ⟨z₀,hz₀,hz₀₁,hz₀₂,hz₀₃⟩ : ∃ z₀ : ℝ, 0 < z₀ ∧ z₀ ≤ 1/8 ∧ z₀ ≤ β₀/2 ∧ z₀ ≤ δ₀ := ⟨min (1/8) (min (β₀/2) δ₀),by positivity,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨V,hV,Ca,hCa,hamp⟩ := exists_network A A 2 (1/z₀)
  obtain ⟨z,hzV⟩ : ∃ z, z = (V.u)⁻¹ := ⟨_,rfl⟩
  have hVz : V.u = z⁻¹ := by rw [hzV,inv_inv]
  have hu : 0 < V.u := lt_of_lt_of_le (by positivity) hV
  have hz : 0 < z := by rw [hzV]; positivity
  have hzz : z ≤ z₀ := by rw [hzV]; exact inv_le_of_inv_le₀ hz₀ (by rwa [← one_div])
  have hza : |z| = z := abs_of_pos hz
  have a₁ : |z| ≤ 1/2 := by rw [hza]; linarith
  have a₂ : |z| ≤ β₀/2 := by rw [hza]; linarith
  have a₃ : |z| ≤ 1/8 := by rw [hza]; linarith
  obtain ⟨Cw,hCw,hword⟩ := hword z hz (hzz.trans hz₀₃)
  obtain ⟨s₂,hword⟩ := hword (b:=β₀)
  obtain ⟨X₁⟩ := window_atlas (P₀.tagged κ) h hw (2*w+1)
  obtain ⟨X₂⟩ := window_atlas (P₀.tagged κ) h hw 1
  obtain ⟨X₀⟩ := window_atlas (P₀.tagged κ) h hw (2*w+1+1)
  obtain ⟨W₁⟩ := window_atlas (P₀.tagged κ) h hw w
  obtain ⟨W₂⟩ := window_atlas (P₀.tagged κ) h hw (w+1)
  obtain ⟨W₀⟩ := window_atlas (P₀.tagged κ) h hw (w+(w+1))
  obtain ⟨c₁,hc₁,s₃,hf₁⟩ := single_frames (L:=L₀) (e:=e) (a:=2*o+1) (b:=β₀) (z:=z) h hw X₁ X₂ X₀ (by omega) (by omega) (by omega) he hl' hL₀ hz a₂ a₁
  obtain ⟨c₂,hc₂,s₄,hf₂⟩ := single_frames (L:=L₀) (e:=e) (a:=2*o+1) (b:=β₀) (z:=z) h hw W₁ W₂ W₀ hw₁ (by omega) (by omega) he hl' hL₀ hz a₂ a₁
  obtain ⟨pt,hpt⟩ := window_sensor (P₀.tagged κ) hn hw₁ X₂.atlas W₁.atlas
  obtain ⟨A₀,hA₀,Λ,hΛ,A₁,hA₁,Bf,hBf,hstage⟩ := stage_current X₁ X₂ (pairAtlas X₀) W₁ W₂ (pairAtlas W₀) (2*o+1) pt hflow (window_spins (P₀.tagged κ) (2*w+1)) β f'.size_nonneg (C₀:=c₁+c₂) (by positivity) (by omega) (e:=e)
    (by omega) (by omega) (by omega) (by rw [← hw₀,Nat.add_sub_cancel_left]; exact hpt) he (by omega) hw₁
  obtain ⟨T,hT⟩ : ∃ T, T = 32*(3*A^2)+1 := ⟨_,rfl⟩
  obtain ⟨q,hq,q₁,q₂,q₃⟩ : ∃ q : ℝ, 2 ≤ q ∧ Λ^T ≤ q ∧ A₀^T ≤ q ∧ A₁^T ≤ q :=
    ⟨max 2 (max (Λ^T) (max (A₀^T) (A₁^T))),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  obtain ⟨χ,hχ₃₀,hstage⟩ := hstage hq
  obtain ⟨Bm,hBm,c,hc,Cq,hCq,hstage⟩ := hstage A (2*RegisterEnds.endSize f'.size) ((2*o+1+1)*e)
  obtain ⟨χ',hχ₁,hχ₂,hχ₃,hχ₄⟩ : ∃ χ' : ℝ, χ ≤ χ' ∧ A₁ ≤ χ' ∧
      5*(‖η.h‖+2*f.size)+5 ≤ χ' ∧ 5*(‖ξ.h‖+2*f'.size)+5 ≤ χ' :=
    ⟨max (max χ A₁) (max (5*(‖η.h‖+2*f.size)+5) (5*(‖ξ.h‖+2*f'.size)+5)),
      (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C,hC₀,hC₁,hC₂⟩ : ∃ C : ℝ, 0 ≤ C ∧ z ≤ C ∧ 2*registerCost (P₀.tagged κ) L₀ (2*o+2) e ≤ C := ⟨max 1 (2*registerCost (P₀.tagged κ) L₀ (2*o+2) e),by positivity,(by linarith : z ≤ 1).trans (le_max_left _ _),le_max_right _ _⟩
  obtain ⟨D₀,hD₀,hD₀',hD₀''⟩ : ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      2*trainPrice P₀ κ ξ f' L₀ (2*o+2) e ≤ D₀ ∧ 2*trainPrice P₀ κ η f L₀ (2*o+2) e ≤ D₀ :=
    ⟨max 0 (max _ _),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨E₁,hE₁,hE₁'⟩ : ∃ E₁ : ℝ, 0 ≤ E₁ ∧ endPrice P₀ κ η f L₀ (2*o) e ≤ E₁ := ⟨max 0 _,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨E₂,hE₂,hE₂'⟩ : ∃ E₂ : ℝ, 0 ≤ E₂ ∧ exchangeCost L₀ (2*o) e ((P₀.tagged κ).size L₀) ≤ E₂ := ⟨max 0 _,le_max_left _ _,le_max_right _ _⟩
  obtain ⟨g,hg⟩ : ∃ g, g = 2*w+3 := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F, F = 4*w+4+g+3*w*A := ⟨_,rfl⟩
  obtain ⟨K₁,hK₁,hcb⟩ := current_bound hΛ hA₀ hA₁ hc hBm hCa.le (Cν:=C*Ca*A) (by positivity) hCq.le (by omega : 1 ≤ A) w g F Bf hBf.le
  obtain ⟨Kl,hKl⟩ : ∃ Kl, Kl = 64+24*w+3*w*A+e := ⟨_,rfl⟩
  have hsm := power_small (K₁*c) (x:=3*A+3) (y:=A^2) (z:=0) (by nlinarith)
  refine ⟨2*RegisterEnds.endSize f.size+↑(2*((2*o+1+1)*e))*‖η.h‖,D*(A*(Cw+1)+K₁),(2*o+1+1)*e,by
    have := f.size_nonneg
    unfold RegisterEnds.endSize
    positivity,by positivity,?_⟩
  filter_upwards [exists_scales (A:=A) (by omega) ((scale_errors hA ho hC₀ hD₀ hE₁ hE₂ (χ:=χ') (s₂:=‖S 2‖) (β':=|β|) (by linarith) (norm_nonneg _) (abs_nonneg β)).and
    ((scale_lengths hA Kl).and ((exists_radius hq T).and (hamp.and (hsm.and (eventually_ge_atTop (4+s₁+s₂+s₃+s₄+2*A*(2+F))))))))] with r hr
  obtain ⟨b,hscale,herr,hlen,⟨u,hub,huq,huΛ⟩,hampb,hsmb,hbig⟩ := hr
  refine ⟨b,hscale,?_⟩
  obtain ⟨x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,x₉⟩ := herr hscale.upper
  obtain ⟨y₁,y₂,y₃,y₄⟩ := hlen hscale
  have hb₂ : 2 ≤ b := hscale.two
  have hb₁ : 1 ≤ b := by omega
  have hb₁' : (1:ℝ) ≤ b := hscale.one_le
  obtain ⟨Ω,_,_,_,R,hR⟩ := exists_registers (blockSize A b (M:=A) (K:=copies A b))
  have hsz (i) : b ≤ R.size i := by rw [hR]; exact base_le_size hb₁ i
  have hszt (i) : R.size i ≤ b^((A+2)*(A+1)) := by rw [hR]; exact size_le_top hb₁ i
  have hs (i) : 4 ≤ R.size i := le_trans (by omega) (hsz i)
  have hR' (i) : Ready L₀ (2*(P₀.tagged κ).size L₀) β₀ (2*o+2) (R.size i) := hs₁ _ (le_trans (by omega) (hsz i))
  have hR₁ (i) : Ready L₀ ((P₀.tagged κ).size L₀) β₀ (2*o+2) (R.size i) := ready_mono hK₀ (by linarith) (hR' i)
  have hcb := hcb (b:=b) (u:=u) (r:=r) (ξ:=(1/q)^u) hb₁ hub hscale.upper (huΛ Λ hΛ q₁) (huΛ A₀ hA₀ q₂) (huΛ A₁ hA₁ q₃)
    (huq.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb₁' (by omega))))
  dsimp only at hcb
  have hr₄ : 4 ≤ r := le_trans (by nlinarith) y₃
  have hrN : 64*r ≤ r^4 := by
    have : 64 ≤ r^3 := le_trans (by norm_num) (Nat.pow_le_pow_left hr₄ 3)
    calc _ ≤ r^3*r := Nat.mul_le_mul_right r this
      _ = r^4 := by ring
  obtain ⟨N,hN⟩ : ∃ N, N = r^4 := ⟨_,rfl⟩
  rw [← hN] at x₁ x₄ x₅ x₆ x₇ hcb hrN y₄ ⊢
  obtain ⟨hcb₁,hcb₂⟩ := hcb
  obtain ⟨t,ht⟩ : ∃ t, t = 1/(b:ℝ)^(52*(3*A^2)) := ⟨_,rfl⟩
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = 1/(b:ℝ)^(16*(3*A^2)) := ⟨_,rfl⟩
  obtain ⟨θ,hθ⟩ : ∃ θ, θ = 1/(b:ℝ)^(4*(3*A^2)) := ⟨_,rfl⟩
  have ht₀ : 0 < t := by rw [ht]; positivity
  have hσ₀ : 0 < σ := by rw [hσ]; positivity
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hθ₈ : θ^8 = 1/(b:ℝ)^(32*(3*A^2)) := by rw [hθ,div_pow,one_pow,← pow_mul]; congr 2; ring
  rw [← ht] at x₁ x₅ x₆ x₇ x₈ x₉
  rw [← hθ₈] at x₃ x₄
  rw [← hσ] at x₈ hcb₂
  rw [← hθ] at x₉ hcb₁ hcb₂
  have hen : edges N = 2*(N+1) := rfl
  obtain ⟨s,hs₀⟩ : ∃ s, s = N/2+1-w := ⟨_,rfl⟩
  obtain ⟨Dn,hDn⟩ : ∃ Dn, Dn = A*b^(2*A+1) := ⟨_,rfl⟩
  obtain ⟨top,htop⟩ : ∃ top, top = b^((A+2)*(A+1)) := ⟨_,rfl⟩
  rw [← hDn] at y₂
  rw [← htop] at y₁ hszt
  have htop₁ : 1 ≤ top := by rw [htop]; exact Nat.one_le_pow _ _ hb₁
  -- lengths
  obtain ⟨gA,hgA⟩ : ∃ gA, gA = 3*w*A := ⟨_,rfl⟩
  have z₁ : 64*b+24*(w*b)+gA*b+e*b ≤ r := le_trans (le_of_eq (by rw [hKl,hgA]; ring)) y₃
  have z₂ : w ≤ w*b := Nat.le_mul_of_pos_right w (by omega)
  have z₃ : gA ≤ gA*b := Nat.le_mul_of_pos_right gA (by omega)
  have z₄ : Dn*e ≤ r := le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)) y₂
  have z₅ : 64*top ≤ r := le_trans (Nat.mul_le_mul_right _ (by omega)) y₁
  have z₆ : (2*o+1+1)*e+e = w := by rw [hw₀]; ring
  have z₇ : Dn ≤ r := le_trans (Nat.le_mul_of_pos_right Dn he) z₄
  have hpos : 0 < 2*o+2 := by omega
  let P := patternRows R h hw hR₁ a₁ a₂ hs hpos he hl' hL₀
  let E := patternEnds (R:=R) hη hB h hw hR₁ a₁ a₂ hs hpos he hl hm hL₀ (edges N)
  obtain ⟨hfield,E',hspin,hinc⟩ := hEq.ends (R:=R) hη hB h hw hR₁ a₁ a₂ hs hpos he hl hm hL₀ (n:=edges N) (by omega)
  let τd := fun i => (2*(edges N+1 : ℕ)+1)*trainPrice P₀ κ η f L₀ (2*o+2) e/(R.size i:ℝ)^(2*o+2)
  let τ := fun i => (2*(edges N+1 : ℕ)+1)*trainPrice P₀ κ ξ f' L₀ (2*o+2) e/(R.size i:ℝ)^(2*o+2)
  have hτ₀ (i) : 0 ≤ τd i := (norm_nonneg _).trans (E.train i (edges N+1) (by omega) le_rfl)
  have hτ₁ (i) : 0 ≤ τ i := (norm_nonneg _).trans (E'.train i (edges N+1) (by omega) le_rfl)
  have hbs (i) (y : ℕ) : (b:ℝ)^y ≤ (R.size i:ℝ)^y := pow_le_pow_left₀ (by linarith) (by exact_mod_cast hsz i) y
  have hsz₀ (i) : (0:ℝ) < R.size i := by have := hs i; exact_mod_cast (by omega : 0 < R.size i)
  have hτ (i) : 2*τ i ≤ (2*(edges N+1 : ℕ)+1)*D₀/(R.size i:ℝ)^(2*o+2) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD₀' (by positivity : (0:ℝ) ≤ 2*(edges N+1 : ℕ)+1)) (by positivity))
    simp only [τ]
    ring
  have hτd (i) : 2*τd i ≤ (2*(edges N+1 : ℕ)+1)*D₀/(R.size i:ℝ)^(2*o+2) := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD₀'' (by positivity : (0:ℝ) ≤ 2*(edges N+1 : ℕ)+1)) (by positivity))
    simp only [τd]
    ring
  have hcard : (blocks A (copies A b)).flatten.length = Dn := by
    rw [List.length_flatten,List.map_congr_left (g:=fun _ => copies A b) fun T hT => blocks_width hT,List.map_const',List.sum_replicate,blocks_length,smul_eq_mul,hDn,copies]
  have hDn' : (Dn:ℝ) = A*(b:ℝ)^(2*A+1) := by rw [hDn]; push_cast; ring
  have hone' : C*A/(b:ℝ)^3 ≤ 1 := le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith : 1 ≤ χ'))) x₂
  -- exchange of the rows
  have hex (i j : Fin A × Fin (copies A b)) (hij : i.1 < j.1) (x : ℕ) (hx : x ≤ edges N+1) : Exchanged (V.link (R.slot i) (R.slot j)) (liftRow (R.put j) (P.steps j (edges N+1)) 0 x : Joint Ω d (edges N+1))
      (liftRow (R.put i) (P.steps i (edges N+1)) 0 x : Joint Ω d (edges N+1)) ((2*(edges N+1 : ℕ)+1)*(E₂/(b:ℝ)^(2*o))) := by
    refine le_trans (pattern_exchange h hw hz.ne' a₁ a₂ a₃ he hl' hL₀ R hR₁ hs hVz (fun hh => hij.ne (by rw [hh])) (by rw [hR]; exact blocks_double hb₂ hij) (edges N+1) x) ?_
    have h₁ : (x:ℝ) ≤ (edges N+1 : ℕ) := by exact_mod_cast hx
    have h₂ : exchangeCost L₀ (2*o) e ((P₀.tagged κ).size L₀)/(R.size i:ℝ)^(2*o) ≤ E₂/(b:ℝ)^(2*o) :=
      (div_le_div_of_nonneg_right hE₂' (by positivity)).trans (div_le_div_of_nonneg_left hE₂ (by positivity) (hbs i (2*o)))
    exact mul_le_mul (by linarith) h₂ (div_nonneg (exchangeCost_nonneg _ _ _ _) (by positivity)) (by positivity)
  have hx₁ : A*(b:ℝ)^(2*A+1)*((2*(edges N+1 : ℕ)+1)*D₀/(b:ℝ)^(2*o+2))+χ*((edges N+1 : ℕ)^2*(2*(C*A/(b:ℝ)^3)^(2*o+1+1))) ≤ t :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hχ₁ (by positivity))) x₁
  have hin : LevelInputs P (edges N) τ z V (component 2) (2*o+1) (u+g) w s N χ 1 (C*Ca*A*((b:ℝ)^A/(b:ℝ)^(A^2))) t (θ^8) (blockWeight A b A C) (fun i => Ca/(b:ℝ)^(A*i)) (blocks A (copies A b)) :=
    blocks_inputs hb₂ hR P (by linarith) hC₀ hz hC₁ hC₂ (by positivity) hτ
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hχ₁ 2) (by positivity)).trans x₂) hx₁ hCa.le (hampb R hR)
      (le_of_eq (by rw [sq A]; ring)) (by omega) (by positivity) hex x₄
  -- lists of registers
  obtain ⟨T₀,L',hTL⟩ : ∃ T₀ L', blocks A (copies A b) = T₀::L' := List.exists_cons_of_ne_nil fun hh => by
    have := blocks_length (M:=A) (K:=copies A b)
    rw [hh,List.length_nil] at this
    omega
  have hL'A : L'.length < A := by
    have := blocks_length (M:=A) (K:=copies A b)
    rw [hTL,List.length_cons] at this
    omega
  have hlist₀ (τ : Fin A × Fin (copies A b) → ℝ)
      (hτ : ∀ i, 2*τ i ≤ (2*(edges N+1 : ℕ)+1)*D₀/(R.size i:ℝ)^(2*o+2)) : ListBounds P (edges N) τ z (2*o+1) χ' 1 t (blocks A (copies A b)).flatten := by
    have k := blocks_bounds (h:=2*o+1) (n:=edges N) (p:=2*o+2) hb₁ hR P (by linarith : 0 ≤ χ') hC₀ hz hC₁ hC₂ (by positivity) hτ hone' x₁ (T:=T₀) (L:=L') (by rw [hTL])
    rw [hTL]
    exact k.mono le_rfl ((blockWeight_le hb₁ hL'A hC₀).2.trans hone')
  have hlist := hlist₀ τ hτ
  have end_bounds {η : Bond d} {f : Completion S} {τ : Fin A × Fin (copies A b) → ℝ}
      (hlist : ListBounds P (edges N) τ z (2*o+1) χ' 1 t (blocks A (copies A b)).flatten)
      (hχ₃ : 5*(‖η.h‖+2*f.size)+5 ≤ χ') (hτ₀ : ∀ i, 0 ≤ τ i)
      (T : List (Fin A × Fin (copies A b))) (hTn : T.Nodup) (hTs : ∀ i ∈ T, i ∈ (blocks A (copies A b)).flatten) : P.load T ≤ 1 ∧
      RegisterEnds.stateError (η:=η) (P:=P) (n:=edges N) (τ:=τ) (μ:=f.size) (2*o+1) T ≤ t ∧ 0 ≤ (T.map τ).sum ∧ (T.map τ).sum ≤ t := by
    obtain ⟨k₁,-,k₃⟩ := hlist.bound T hTn hTs
    have k₄ : 0 ≤ (T.map τ).sum := List.sum_nonneg fun y hy => by
      obtain ⟨i,-,rfl⟩ := List.mem_map.mp hy
      exact hτ₀ i
    have k₅ : 0 ≤ P.load T^(2*o+1+1) := pow_nonneg (P.load_nonneg T) _
    have k₆ : 0 ≤ R.weight z T^(2*o+1+1) := pow_nonneg (R.weight_nonneg z T) _
    have k₇ : (1:ℝ) ≤ (edges N+1 : ℕ)^2 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos _)
    have k₈ : (5*(‖η.h‖+2*f.size)+5)*(edges N+1 : ℕ)^2*P.load T^(2*o+1+1) ≤ χ'*((edges N+1 : ℕ)^2*(P.load T^(2*o+1+1)+R.weight z T^(2*o+1+1))) := by
      calc _ ≤ χ'*(edges N+1 : ℕ)^2*(P.load T^(2*o+1+1)+R.weight z T^(2*o+1+1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hχ₃ (by positivity)) (by linarith) k₅ (mul_nonneg (by linarith) (by positivity))
        _ = _ := by ring
    have k₁₀ : 0 ≤ χ'*((edges N+1 : ℕ)^2*(P.load T^(2*o+1+1)+R.weight z T^(2*o+1+1))) := mul_nonneg (by linarith) (mul_nonneg (by positivity) (add_nonneg k₅ k₆))
    exact ⟨k₁,le_trans (add_le_add le_rfl k₈) k₃,k₄,by linarith⟩
  have hbl := end_bounds (η:=η) (f:=f) (hlist₀ τd hτd) hχ₃ hτ₀
  have hbl' := end_bounds (η:=ξ) (f:=f') hlist hχ₄ hτ₁
  have hsort (w' : Word (blocks A (copies A b))) : ‖auxHom Ω (Cfg d (edges N+1)) (R.arrange V (blocks A (copies A b)) w')*E.incoming (blocks A (copies A b)).flatten-
      E.incoming (Word.rest (blocks A (copies A b)) w'++Word.moved (blocks A (copies A b)) w')*auxHom Ω (Cfg d (edges N+1)) (R.arrange V (blocks A (copies A b)) w')‖ ≤ t := by
    have k := word_ends hη hB h hw (q:=o) (z:=z) (b:=β₀) hR₁ hR' a₁ a₂ hz.ne' a₃ hs he hl hm hL₀ (n:=edges N) (by omega) hVz (L:=blocks A (copies A b)) blocks_nodup
      (blocks_order.imp fun {T T'} hh i hi j hj => by rw [hR]; exact blocks_double hb₂ (hh i hi j hj)) hb₁ (fun i _ => hsz i) w'
    refine k.trans (le_trans ?_ x₅)
    rw [hcard,hDn']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE₁' (by positivity)) (by positivity)
  have hNe (a : ℕ) : min (N/2+a) (edges N-1) < edges N := by omega
  let i (a : ℕ) : Fin (edges N) := ⟨min (N/2+a) (edges N-1),hNe a⟩
  have hi (a : ℕ) (ha : a < N) : (i a).val = N/2+a := by change min _ _ = _; omega
  have hcen : CentralBlock i N (r+(2*o+1+1)*e) := by
    refine ⟨fun a ha => ?_,fun a ha => ?_⟩
    · have := hi a ha
      unfold Inside
      omega
    · rw [hi a ha,hi 0 (by omega),add_zero]
  have hmem (w' : Word (blocks A (copies A b))) : (Word.rest (blocks A (copies A b)) w').length ≤ Dn ∧ (Word.moved (blocks A (copies A b)) w').length ≤ Dn := by
    have := (Word.perm (L:=blocks A (copies A b)) w').length_eq
    rw [List.length_append,hcard] at this
    omega
  have hcharge (w' : Word (blocks A (copies A b))) : ‖totalCharge R (Word.rest (blocks A (copies A b)) w')‖ ≤ 6*N := by
    refine (totalCharge_norm R (B:=top) fun i _ => ⟨by have := hs i; omega,hszt i⟩).trans ?_
    have k : (Word.rest (blocks A (copies A b)) w').length*top ≤ 6*N := by
      calc _ ≤ r*r := Nat.mul_le_mul ((hmem w').1.trans z₇) (by omega)
        _ ≤ r^4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ _ := by omega
    exact_mod_cast k
  have hNr : (1:ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hH := pattern_conserves (R:=R) hη hB h hw hR₁ a₁ a₂ hs hpos he hl hm hL₀ (n:=edges N) (by omega)
  have hne (T) (hT : T ∈ blocks A (copies A b)) : T ≠ [] := hin.nonempty T hT
  have hroot : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  simp only [mul_assoc D]
  refine word_ends_exist (β:=β) (n:=N) (E:=E) hEq.choice hD hcmp hfield hH (hη.herm 2) V (L:=blocks A (copies A b)) blocks_nodup hne (h:=2*o+1) (r:=r) (N:=N) (δ:=t) hbl hsort he (by omega) (by rw [hcard]; omega)
    (by omega) hcen hcharge x₇ (a₁:=(A*(Cw+1)+K₁)*(b:ℝ)^(2*A^2+8*A+5)*Real.sqrt N) (a₂:=(A*(Cw+1)+K₁)*((b:ℝ)^(2*A+4)*((b:ℝ)^A/(b:ℝ)^(A^2)))*Real.sqrt N) (fun X₀ hX hX' w' k => ?_) (fun X₀ hX hX' Y hY hY' k => ?_)
  · have k₁ := hword hR₁ a₁ a₂ hs (fun i => le_trans (by omega) (hsz i)) (edges N) V (L:=blocks A (copies A b)) blocks_nodup w' (c:=N/2+1) (N:=N)
      (fun i _ => ⟨by have := hszt i; omega,by have := hszt i; omega,y₄.trans (Nat.pow_le_pow_right (by omega) (hsz i))⟩) (by omega) (by omega) (by omega) (by rw [hcard]; omega)
      E' hspin hbl' (by rw [hinc,hinc]; exact initial_sort field (hsort w')) hX (by rw [hinc]; exact hX')
      (B:=N*((b:ℝ)^((A+2)*(A+1))+2*((edges N+1 : ℕ)*‖S 2‖))) (fun i _ => by
        have : (R.size i:ℝ) ≤ (b:ℝ)^((A+2)*(A+1)) := by rw [← Nat.cast_pow,← htop]; exact_mod_cast hszt i
        gcongr) x₆ (q:=fun a => leftWave (S 2) (i a)) (fun a ha => by
          rw [SpinMoment.leftWave_spin,hi a ha]
          congr 1
          omega) k
    refine k₁.trans ?_
    have k₂ : ((Word.moved (blocks A (copies A b)) w').map fun i => Cw*((R.size i:ℝ)^2*Real.sqrt N)+1).sum ≤ (Word.moved (blocks A (copies A b)) w').length*((Cw+1)*((top:ℝ)^2*Real.sqrt N)) := by
      rw [← nsmul_eq_mul,← List.length_map (as:=Word.moved (blocks A (copies A b)) w') (fun i => Cw*((R.size i:ℝ)^2*Real.sqrt N)+1)]
      refine List.sum_le_card_nsmul _ _ fun y hy => ?_
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp hy
      have k₃ : (R.size j:ℝ)^2 ≤ (top:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hszt j) 2
      have k₄ : (1:ℝ) ≤ (top:ℝ)^2*Real.sqrt N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast htop₁)) hNr
      have k₅ : (R.size j:ℝ)^2*Real.sqrt N ≤ (top:ℝ)^2*Real.sqrt N := mul_le_mul_of_nonneg_right k₃ hroot
      have k₆ := mul_le_mul_of_nonneg_left k₅ hCw
      linarith
    refine k₂.trans ?_
    have k₇ : ((Word.moved (blocks A (copies A b)) w').length:ℝ) ≤ A*(b:ℝ)^(2*A+1) := by rw [← hDn']; exact_mod_cast (hmem w').2
    calc _ ≤ (A*(b:ℝ)^(2*A+1))*((Cw+1)*((top:ℝ)^2*Real.sqrt N)) := mul_le_mul_of_nonneg_right k₇ (by positivity)
      _ = A*(Cw+1)*(b:ℝ)^(2*A^2+8*A+5)*Real.sqrt N := by
        rw [htop,Nat.cast_pow,← pow_mul,show 2*A^2+8*A+5 = (2*A+1)+(A+2)*(A+1)*2 by ring,pow_add]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hroot
  · have hFL : flipLength w (w+1) ((2*o+1+2)*e) (u+g) (3*((2*o+1+2)*e)*A) u = 2*u+F := by rw [← hw₀,hF]; unfold flipLength; ring
    have hcut : plane k N (fun x => siteHom Ω (Cfg d (edges N+1)) (flow η S (edges N+1) (i x).val 2)) = plane k N fun x => siteHom Ω (Cfg d (edges N+1)) (flow η S (edges N+1) (s+x+w-1) 2) := by
      refine sum_congr rfl fun x hx => ?_
      dsimp only
      rw [hi x (mem_range.mp hx),show s+x+w-1 = N/2+x by omega]
    simp only [hcut]
    have hfr₁ (T : List (Fin A × Fin (copies A b))) := (hf₁ R hR₁ hs (fun i => le_trans (by omega) (hsz i)) T).mono (le_add_of_nonneg_right hc₂) (add_nonneg hc₁ hc₂)
    have hfr₂ (T : List (Fin A × Fin (copies A b))) := (hf₂ R hR₁ hs (fun i => le_trans (by omega) (hsz i)) T).mono (le_add_of_nonneg_left hc₁) (add_nonneg hc₁ hc₂)
    have k₁ := hstage E' hVz 2 hfr₁ hfr₂ (s:=s) (N:=N) (r:=u) (ρ:=u+g) (j:=u) (t:=t) (ζ:=θ^8) (θ:=θ) (y:=b) (s₁:=(1+(b:ℝ))*(1+Real.sqrt N)) (σ:=σ) (δ:=t) (by positivity) ht₀.le (by positivity) hθ₀
      ?_ le_rfl hb₁' le_rfl ?_ ?_ hσ₀.le x₈ x₈ (by positivity) blocks_nodup blocks_length ?_ (fun j hj => ?_) hin (hlist.mono hχ₂ le_rfl) ?_ ?_ ?_ hX (by rw [hinc]; exact hX') hY hY' k
    · rw [hFL,← hw₀] at k₁
      refine k₁.trans (hcb₂.trans ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) hroot
    · have : (1/q)^u ≤ 1/(b:ℝ)^(32*(3*A^2)+1) := by rw [← hT]; exact huq
      linarith
    · rw [hFL]
      refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
      have k₂ : 2*A*(2*u+F) ≤ b^2 := by
        calc _ ≤ 2*A*(2*b+F*b) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hub) (Nat.le_mul_of_pos_right F hb₁))
          _ = 2*A*(2+F)*b := by ring
          _ ≤ b*b := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      exact_mod_cast k₂
    · rw [← hw₀]
      refine (mul_le_mul_of_nonneg_right hcb₁ (by linarith)).trans ?_
      rw [pow_zero,div_one] at hsmb
      refine le_trans (le_of_eq ?_) hsmb
      rw [show 3*A+3 = (2*A+3)+A by ring,pow_add _ (2*A+3)]
      ring
    · intro hh
      rw [hh,List.length_nil,hDn] at hcard
      exact (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))).ne hcard
    · obtain ⟨k₂,k₃⟩ := blockWeight_le (A:=A) hb₁ hj hC₀
      exact (pow_le_pow_left₀ k₂ k₃ _).trans x₃
    · rw [← hw₀,hcard,← hgA] at *
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · omega
    · omega

end Kpz.ThermalCorrected
