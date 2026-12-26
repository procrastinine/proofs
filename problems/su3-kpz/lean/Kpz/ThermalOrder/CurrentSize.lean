import Kpz.ThermalOrder.Superdiffusion
import Kpz.ThermalOrder.Drift

/-!
# The time integral of the current on a block

The mean square of the time integral of the total current on a long block of an open chain is bounded by the length of the block, the time and the current response.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.ThermalTransport.timeSum Kpz.ThermalTransport.Weighted Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

section Finite
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H₀ H J : Matrix ι ι ℂ} {β L : ℝ}

/-- The time integral of a wave is the wave of the time integral. -/
theorem wave_drift (hS : Stationary H₀ H) (β L : ℝ) (t : ℝ) : timeSum (waveMotion H₀) t (wave H β L J) = wave H β L (drift H₀ J t) := by
  unfold timeSum
  simp_rw [wave_evo hS.energy hS.commute.symm]
  exact (wave H β L).toContinuousLinearMap.intervalIntegral_comp_comm ((evo_continuous H₀ J).intervalIntegrable 0 t (μ:=volume))

/-- The size of the time integral of an operator whose correlations are close to those of a spectral measure. -/
theorem drift_variance {μ : Measure ℝ} [IsFiniteMeasure μ] (F : Realization μ) {T D : ℝ} (hD : 0 ≤ D) (hT : 0 < T) (hS : Stationary H₀ H) (hL : 0 < L) (hs : Signal μ T D L β H₀ H J) (hJ : gibbs H β J = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T) :
    deviation H β (drift H₀ J t)^2 ≤ 4*L*((∫ ω, Kpz.ThermalTransport.fejer t ω ∂μ)+D^2) := by
  have hH := hS.state
  let R := hs.probe F hS.energy hH hS.commute.symm hL
  have h₁ := R.close.bound R.group F.group hD ht ht'
  have h₂ : timeSum R.V t R.x = wave H β L (drift H₀ J t) := wave_drift hS β L t
  have h₃ : t*(D/T) ≤ D := by
    rw [mul_div_assoc',div_le_iff₀ hT,mul_comm D]
    exact mul_le_mul_of_nonneg_right ht' hD
  rw [h₂] at h₁
  have h₄ : ‖wave H β L (drift H₀ J t)‖^2 ≤ 2*(∫ ω, Kpz.ThermalTransport.fejer t ω ∂μ)+2*D^2 := by
    rw [← realized_square F t]
    calc _ ≤ (‖timeSum F.V t F.x‖+D)^2 := pow_le_pow_left₀ (norm_nonneg _) (h₁.trans (by linarith)) 2
      _ ≤ _ := by linarith [sq_nonneg (‖timeSum F.V t F.x‖-D)]
  rw [wave_norm_sq hH β hL,div_le_iff₀ hL] at h₄
  have h₅ : deviation H β (drift H₀ J t)^2 ≤ 2*(symPair H β (drift H₀ J t) (drift H₀ J t)).re := by
    have e₁ : gibbs H β ((drift H₀ J t)ᴴ*drift H₀ J t) = covariance H (drift H₀ J t) (drift H₀ J t) β := by rw [covariance,connected,drift_mean H J β hS.commute hJ,mul_zero,sub_zero]
    have e₂ : 2*(symPair H β (drift H₀ J t) (drift H₀ J t)).re = (gibbs H β ((drift H₀ J t)ᴴ*drift H₀ J t)).re+(gibbs H β (drift H₀ J t*(drift H₀ J t)ᴴ)).re := by
      rw [symPair,Complex.div_ofNat_re,Complex.add_re]
      ring
    have h₆ : 0 ≤ (gibbs H β (drift H₀ J t*(drift H₀ J t)ᴴ)).re := by
      have := gibbs_nonneg H (drift H₀ J t)ᴴ β hH
      rwa [conjTranspose_conjTranspose] at this
    rw [e₂,e₁,deviation,Real.sq_sqrt (covariance_nonneg _ _ _ hH)]
    linarith
  calc _ ≤ 2*((2*(∫ ω, Kpz.ThermalTransport.fejer t ω ∂μ)+2*D^2)*L) := h₅.trans (mul_le_mul_of_nonneg_left h₄ (by norm_num))
    _ = _ := by ring

end Finite

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {q : One d}

/-- The plane wave of wave number zero on the central block is the sum of the currents there. -/
theorem plane_block (η : Bond d) (q : One d) {n₁ N : ℕ} (hNn : N ≤ n₁) : plane 0 N (fun a => Kpz.Yangian.place (centralIndex n₁ N hNn a) (density η q)) =
    ∑ x ∈ Ico ((n₁+1:ℕ):ℤ) ((n₁+1+N:ℕ):ℤ), placeAt (η.jcur2 q) (edges n₁) x := by
  rw [block_current η q hNn]
  symm
  refine sum_bij' (fun x _ => (x-(n₁+1:ℕ)).toNat) (fun a _ => ((n₁+1+a:ℕ):ℤ)) (fun x hx => ?_) (fun a ha => ?_) (fun x hx => ?_) (fun a _ => ?_) fun x hx => ?_
  · have := mem_Ico.mp hx
    exact mem_range.mpr (by omega)
  · have := mem_range.mp ha
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · have := mem_Ico.mp hx
    omega
  · omega
  · have := mem_Ico.mp hx
    congr 1
    omega

/-- The time integral of the current on the central block. -/
theorem central_size (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) {n₁ N : ℕ} (hNn : N ≤ n₁) (hN : 0 < N) {τ D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hτ₀ : 0 < τ)
    (hs : Signal ((G.charge q hc hp).spectrum.symm.I 0) τ D₀ (N*G.susceptibility q) 1 (η.HZ 0 (edges n₁+1)) (fieldEnergy η β ψ (edges n₁)) (plane 0 N fun a => Kpz.Yangian.place (centralIndex n₁ N hNn a) (density η q)))
    {s : ℝ} (hs₀ : 0 ≤ s) (hs' : s ≤ τ) :
    deviation (fieldEnergy η β ψ (edges n₁)) 1 (drift (η.HZ 0 (edges n₁+1)) (∑ x ∈ Ico ((n₁+1:ℕ):ℤ) ((n₁+1+N:ℕ):ℤ), placeAt (η.jcur2 q) (edges n₁) x) s)^2 ≤
      4*(N*G.susceptibility q)*((G.charge q hc hp).spectrum.symm.variance 0 s+D₀^2) := by
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  have hL : 0 < (N:ℝ)*G.susceptibility q := mul_pos (by exact_mod_cast hN) hp
  have hJ := plane_block η q hNn
  rw [hJ] at hs
  refine drift_variance (realized G hc hp 0) hD₀ hτ₀ (hψ.stationary β (edges n₁)) hL hs ?_ hs₀ hs'
  rw [gibbs_sum]
  exact sum_eq_zero fun x _ => current_mean hψ hc _ x

/-- The time integral of a sum of a few currents. -/
theorem few_size (hψ : Admissible η ψ) {n : ℕ} {C₀ κ b e τ : ℝ} (hr : Rates (fieldEnergy η β ψ n) 1 C₀ κ) (hb : 0 < b) (hqb : ‖η.jcur2 q‖ ≤ b) (Y : Finset ℤ) (hY : (Y.card:ℝ) ≤ e) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ τ) :
    deviation (fieldEnergy η β ψ n) 1 (drift (η.HZ 0 (n+1)) (∑ x ∈ Y, placeAt (η.jcur2 q) n x) s) ≤ 4*C₀*((2:ℕ)+1)*b*√e*τ := by
  have hC₀ := hr.one_le
  refine (deviation_drift _ _ 1 (hψ.stationary β n) hs).trans ?_
  have k₁ := hr.locals (l:=2) (A:=placeAt (η.jcur2 q) n) (fun x => placeAt_near _ n x) hb (fun x => (placeAt_norm _ _ _).trans hqb) Y fun _ => 1
  simp only [one_smul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at k₁
  exact mul_le_mul (k₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY) (by positivity))) hs' hs (by positivity)

/-- **The time integral of the current on a block.** The block contains the central block of `r^4` bonds and at most `e` more bonds. -/
theorem current_size (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hp : 0 < G.susceptibility q) (hq : qᴴ = q) : ∃ S C : ℝ, 1 ≤ S ∧ 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ (τ e : ℝ) (X : Finset ℤ), 1 ≤ τ → S*τ ≤ r → 0 ≤ e →
    Ico ((r^4+4*r+4+1:ℕ):ℤ) ((r^4+4*r+4+1+r^4:ℕ):ℤ) ⊆ X → (X.card:ℝ) ≤ (r^4:ℕ)+e → ∀ s, 0 ≤ s → s ≤ τ →
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 (drift (η.HZ 0 (edges (r^4+4*r+4)+1)) (∑ x ∈ X, placeAt (η.jcur2 q) (edges (r^4+4*r+4)) x) s)^2 ≤
        C*((r^4:ℕ)*τ*((G.charge q hc hp).spectrum.symm.diffusivity τ+1)+τ^2*e) := by
  have hψ : Admissible η ψ := ⟨G.real,G.conserved⟩
  obtain ⟨S,D₀,hS,hD₀,hsig⟩ := chain_signal G hc hp hq
  obtain ⟨C₀,κ,hC₀,-,hr⟩ := rates_exist η β hψ
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  let b := 1+‖η.jcur2 q‖
  have hb : 0 < b := by positivity
  let c := 4*C₀*((2:ℕ)+1)*b
  have hc₀ : 0 < c := by positivity
  let X₀ := (G.charge q hc hp).spectrum.symm
  refine ⟨S,64*χ+8*χ*D₀^2+2*c^2,hS,by positivity,?_⟩
  refine ((hsig 4 le_rfl).and (eventually_ge_atTop 1)).mono ?_
  rintro r ⟨hr₁,hr₂⟩ τ e X hτ hSτ he hsub hcard s hs hs'
  have hτ₀ : 0 < τ := by linarith
  let N := r^4
  let n₁ := N+4*r+4
  let n := edges n₁
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hS₀ := hψ.stationary β n
  have hH : Hᴴ = H := hS₀.state
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by positivity : 0 < N)
  have hNn : N ≤ n₁ := by omega
  have hsignal := hr₁ n₁ le_rfl 0 τ hτ₀ hSτ
  let W := Ico ((n₁+1:ℕ):ℤ) ((n₁+1+N:ℕ):ℤ)
  let j := placeAt (η.jcur2 q) n
  have h₁ : deviation H 1 (drift H₀ (∑ x ∈ W, j x) s)^2 ≤ 4*(N*χ)*(X₀.variance 0 s+D₀^2) := central_size G hc hp hNn (by positivity) hD₀.le hτ₀ hsignal hs hs'
  have h₂ : X₀.variance 0 s ≤ 8*τ*X₀.diffusivity τ := X₀.variance_response hs hτ₀ hs'
  have hdiff : 0 ≤ X₀.diffusivity τ := X₀.diffusivity_nonneg hτ₀
  have h₃ : deviation H 1 (drift H₀ (∑ x ∈ X\W, j x) s) ≤ c*√e*τ := by
    refine few_size hψ (hr n) hb (by simp only [b]; linarith) (X\W) ?_ hs hs'
    have k₃ : W.card = N := by simp only [W]; rw [Int.card_Ico]; omega
    have k₄ : (X\W).card+W.card = X.card := card_sdiff_add_card_eq_card hsub
    have k₅ : ((X\W).card:ℝ)+N = X.card := by rw [← k₃]; exact_mod_cast k₄
    change (X.card:ℝ) ≤ N+e at hcard
    linarith
  have e₁ : drift H₀ (∑ x ∈ X, j x) s = drift H₀ (∑ x ∈ W, j x) s+drift H₀ (∑ x ∈ X\W, j x) s := by
    rw [← sum_sdiff hsub]
    have := drift_sum H₀ (univ : Finset Bool) (fun _ => 1) (fun i => if i then ∑ x ∈ X\W, j x else ∑ x ∈ W, j x) s
    simp only [one_smul,Fintype.sum_bool,ite_true] at this
    rw [add_comm (drift H₀ _ s)]
    exact this
  change deviation H 1 (drift H₀ (∑ x ∈ X, j x) s)^2 ≤ _*((N:ℝ)*τ*(X₀.diffusivity τ+1)+τ^2*e)
  rw [e₁]
  have h₄ := pow_le_pow_left₀ (dev_nonneg H 1 _) (deviation_sum H 1 (drift H₀ (∑ x ∈ W, j x) s) (drift H₀ (∑ x ∈ X\W, j x) s) hH) 2
  have h₅ : deviation H 1 (drift H₀ (∑ x ∈ X\W, j x) s)^2 ≤ c^2*(τ^2*e) := by
    refine (pow_le_pow_left₀ (dev_nonneg _ _ _) h₃ 2).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt he]
    ring
  have h₆ : 4*(N*χ)*(X₀.variance 0 s+D₀^2) ≤ (32*χ+4*χ*D₀^2)*(N*τ*(X₀.diffusivity τ+1)) := by
    have k₁ : D₀^2 ≤ D₀^2*τ := le_mul_of_one_le_right (sq_nonneg _) hτ
    have k₂ : 0 ≤ D₀^2*τ*X₀.diffusivity τ := by positivity
    calc _ ≤ 4*(N*χ)*(8*τ*X₀.diffusivity τ+D₀^2*τ) := by gcongr
      _ ≤ 4*(N*χ)*((8+D₀^2)*(τ*(X₀.diffusivity τ+1))) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have h₇ : 0 ≤ (N:ℝ)*τ*(X₀.diffusivity τ+1) := by positivity
  have h₈ : 0 ≤ τ^2*e := by positivity
  have h₉ : 0 ≤ (64*χ+8*χ*D₀^2)*(τ^2*e) := by positivity
  have h₁₀ : 0 ≤ 2*c^2*(N*τ*(X₀.diffusivity τ+1)) := by positivity
  linarith [sq_nonneg (deviation H 1 (drift H₀ (∑ x ∈ W, j x) s)-deviation H 1 (drift H₀ (∑ x ∈ X\W, j x) s))]

end Kpz.ThermalOrder
