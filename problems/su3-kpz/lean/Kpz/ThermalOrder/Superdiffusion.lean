import Kpz.ThermalOrder.Overlap
import Kpz.ThermalOrder.Response
import Kpz.ThermalOrder.NoBallistic
import Kpz.ThermalCorrected.EdgeResponse

/-!
# Superdiffusion from an end response

An ordered sum of two charges is conserved up to operators at the ends of the open chains. If the operator at the left end has a nonzero correlation with the total charge, the current couples to the
ordered sum. The truncated ordered pairs then move too slowly for a diffusive current.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow Kpz.CurrentBound Kpz.ThermalCurrent
open Kpz.ThermalTransport.timeSum Kpz.ThermalTransport.Weighted Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian (One Two)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

section Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H₀ H J : M ι} {β L : ℝ}

theorem dual_inner (hH : Hᴴ = H) (hL : 0 < L) (X₁ X₂ Y₁ Y₂ : M ι) : ⟪dualWave H β L (X₁,X₂),dualWave H β L (Y₁,Y₂)⟫_ℂ = (gibbs H β (X₁ᴴ*Y₁)+gibbs H β (X₂ᴴ*Y₂))/((2*L:ℝ):ℂ) := by
  have h : 0 < 2*L := by positivity
  rw [WithLp.prod_inner_apply]
  change ⟪perSite H β (2*L) X₁,perSite H β (2*L) Y₁⟫_ℂ+⟪perSite H β (2*L) X₂,perSite H β (2*L) Y₂⟫_ℂ = _
  rw [inner_perSite H β _ hH h,inner_perSite H β _ hH h,← add_div]

/-- The variance is large if an operator with mean zero has a large correlation with the current, a moderate size and a small derivative. -/
theorem vector_bound {μ : Measure ℝ} [IsFiniteMeasure μ] (F : Realization μ) {T D a u v : ℝ} (hD : 0 ≤ D) (hT : 0 < T) (hS : Stationary H₀ H) (hL : 0 < L) (hs : Signal μ (2*T) D L β H₀ H J) (hJ : Jᴴ = J) (Y : M ι)
    (ha : 0 ≤ a) (hY : a*L ≤ ‖gibbs H β (J*Y)‖) (hu : (gibbs H β (Yᴴ*Y)).re ≤ u*L) (hv : (gibbs H β ((spinDeriv H₀ Y)ᴴ*spinDeriv H₀ Y)).re ≤ v*L) :
    T^3*a^2 ≤ 12*(u+T^2*v)*((∫ s in (0:ℝ)..2*T, ∫ ω, Kpz.ThermalTransport.fejer s ω ∂μ)+2*T*D^2) := by
  have hH := hS.state
  let P := dualWave H β L
  let R := hs.probe F hS.energy hH hS.commute.symm hL
  have h := R.lower hD hT (b:=P (Y,Y)) (y:=P (spinDeriv H₀ Y,spinDeriv H₀ Y)) (dual_derivative hS.commute.symm β L _ _)
  have hx : ⟪R.x,P (Y,Y)⟫_ℂ = gibbs H β (J*Y)/(L:ℂ) := by
    change ⟪P (J,Jᴴ),P (Y,Y)⟫_ℂ = _
    have hL' : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    rw [dual_inner hH hL,conjTranspose_conjTranspose,hJ]
    push_cast
    field_simp
    ring
  have h₁ : a ≤ ‖⟪R.x,P (Y,Y)⟫_ℂ‖ := by
    rw [hx,norm_div,Complex.norm_real,Real.norm_of_nonneg hL.le,le_div_iff₀ hL]
    exact hY
  have h₂ : ‖P (Y,Y)‖^2 ≤ u := by
    rw [dual_norm_sq hH β hL,div_le_iff₀ hL]
    linarith
  have h₃ : ‖P (spinDeriv H₀ Y,spinDeriv H₀ Y)‖^2 ≤ v := by
    rw [dual_norm_sq hH β hL,div_le_iff₀ hL]
    linarith
  have h₄ : 0 ≤ (∫ s in (0:ℝ)..2*T, ∫ ω, Kpz.ThermalTransport.fejer s ω ∂μ)+2*T*D^2 := by
    have : 0 ≤ ∫ s in (0:ℝ)..2*T, ∫ ω, Kpz.ThermalTransport.fejer s ω ∂μ := intervalIntegral.integral_nonneg (by linarith) fun s _ => integral_nonneg fun ω => Kpz.ThermalTransport.fejer_nonneg s ω
    positivity
  calc _ ≤ T^3*‖⟪R.x,P (Y,Y)⟫_ℂ‖^2 := by gcongr
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₂ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg T))) (by norm_num)) h₄

end Probe

variable {d w m₁ : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ : One d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d w} {q : One d}

/-- The current on a central block as a plane wave without momentum. -/
theorem block_current (η : Bond d) (q : One d) {n₁ N : ℕ} (hN : N ≤ n₁) :
    plane 0 N (fun a => Kpz.Yangian.place (centralIndex n₁ N hN a) (density η q)) = ∑ a ∈ range N, placeAt (η.jcur2 q) (edges n₁) (n₁+1+a:ℕ) := by
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  have h₀ : ph 0 a = 1 := by simp [ph]
  have h₁ : ((centralIndex n₁ N hN a).val:ℤ) = (n₁+1+a:ℕ) := by
    simp only [centralIndex]
    omega
  rw [h₀,one_smul]
  exact (place_current η q _).trans (by rw [h₁])

/-- The correlation of a test vector with the current on a block. -/
theorem block_overlap (hψ : Admissible η ψ) (hc : η.Conserves q) {n₁ N : ℕ} (hN : N ≤ n₁) (Y : Obs d (edges n₁+1)) {e : ℂ} {ℓ : ℝ} (he : ℓ ≤ ‖e‖)
    (h : ∀ x : ℕ, n₁+1 ≤ x → x < n₁+1+N → ‖gibbs (fieldEnergy η β ψ (edges n₁)) 1 (placeAt (η.jcur2 q) (edges n₁) x*Y)-e‖ ≤ ℓ/2) :
    N*(ℓ/2) ≤ ‖gibbs (fieldEnergy η β ψ (edges n₁)) 1 (plane 0 N (fun a => Kpz.Yangian.place (centralIndex n₁ N hN a) (density η q))*centered (fieldEnergy η β ψ (edges n₁)) 1 Y)‖ := by
  let H₀ := η.HZ 0 (edges n₁+1)
  let H := fieldEnergy η β ψ (edges n₁)
  let J := plane 0 N fun a => Kpz.Yangian.place (centralIndex n₁ N hN a) (density η q)
  have hJ : J = ∑ a ∈ range N, placeAt (η.jcur2 q) (edges n₁) (n₁+1+a:ℕ) := block_current η q hN
  have hJ₀ : gibbs H 1 J = 0 := by
    rw [hJ,gibbs_sum]
    exact sum_eq_zero fun a _ => current_mean hψ hc _ _
  have h₁ : gibbs H 1 (J*centered H 1 Y) = ∑ a ∈ range N, gibbs H 1 (placeAt (η.jcur2 q) (edges n₁) (n₁+1+a:ℕ)*Y) := by
    rw [centered,mul_sub,mul_smul_comm,mul_one,gibbs_sub,gibbs_smul,hJ₀,mul_zero,sub_zero,hJ,sum_mul,gibbs_sum]
  change _ ≤ ‖gibbs H 1 (J*centered H 1 Y)‖
  have h₂ : ‖∑ a ∈ range N, (gibbs H 1 (placeAt (η.jcur2 q) (edges n₁) (n₁+1+a:ℕ)*Y)-e)‖ ≤ N*(ℓ/2) := by
    refine (norm_sum_le_of_le _ fun a ha => h (n₁+1+a) (by omega) (by have := mem_range.mp ha; omega)).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [sum_sub_distrib,← h₁,sum_const,card_range,nsmul_eq_mul] at h₂
  have h₃ : ‖(N:ℂ)*e‖ = N*‖e‖ := by rw [norm_mul,Complex.norm_natCast]
  have h₄ := norm_le_norm_sub_add ((N:ℂ)*e) (gibbs H 1 (J*centered H 1 Y))
  rw [norm_sub_rev,h₃] at h₄
  have h₅ : (N:ℝ)*ℓ ≤ N*‖e‖ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)
  linarith

/-- The conditions on the cutoff `R`, the block length `h`, the size `r` of the central block and the number `K` of blocks at the time `τ`. -/
structure Fits (S τ : ℝ) (m₁ R h r K : ℕ) : Prop where
  time : 2*S*τ ≤ r
  time' : (2:ℝ)*τ ≤ r
  far : 2*h ≤ R
  room : 5*h+2*R+2*h+m₁ ≤ 4*r
  start : 3*h+m₁ ≤ r^4
  lower : r^4+4*h ≤ K*h
  upper : K*h ≤ r^4+5*h

/-- The choice of the lengths for a cutoff of `m` blocks that is a small part of the time. -/
structure Scales (S ε τ : ℝ) (m m₁ h r K : ℕ) : Prop where
  fits : Fits S τ m₁ (m*h) h r K
  cut : (m:ℝ)*h ≤ ε*τ
  cut_lower : ε*τ ≤ 2*(m*h)
  double : K*h ≤ 2*r^4
  many : 2*m ≤ K
  chain : edges (r^4+4*r+4) ≤ h^5

theorem scales_exist {S ε : ℝ} (hS : 1 ≤ S) (hε : 0 < ε) (hε' : ε ≤ 1) {m : ℕ} (hm : 2 ≤ m) (m₁ : ℕ) {P Q : ℕ → Prop} (hP : ∀ᶠ h in atTop, P h) (hQ : ∀ᶠ r in atTop, Q r) :
    ∀ᶠ τ : ℝ in atTop, ∃ h r K : ℕ, Scales S ε τ m m₁ h r K ∧ 0 < h ∧ P h ∧ Q r := by
  have hm₀ : (2:ℝ) ≤ m := by exact_mod_cast hm
  let ρ := 8*S*m/ε
  have hρ : 0 < ρ := by positivity
  have lh : Tendsto (fun τ : ℝ => ⌊ε*τ/m⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ((tendsto_id.const_mul_atTop hε).atTop_div_const (by positivity))
  have lr : Tendsto (fun τ : ℝ => ⌈2*S*τ⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [lh.eventually hP,lr.eventually hQ,lh.eventually_ge_atTop (⌈20*ρ^4⌉₊+1),lr.eventually_ge_atTop (m₁+10),eventually_ge_atTop 1] with τ h₁ h₂ h₃ h₄ hτ
  generalize hh : ⌊ε*τ/m⌋₊ = h at h₁ h₃
  generalize hr : ⌈2*S*τ⌉₊ = r at h₂ h₄
  have hh₀ : 0 < h := by omega
  have hh₁ : (1:ℝ) ≤ h := by exact_mod_cast hh₀
  have e₁ : (m:ℝ)*h ≤ ε*τ := by
    have := Nat.floor_le (show 0 ≤ ε*τ/m by positivity)
    rw [hh,le_div_iff₀ (by positivity)] at this
    linarith
  have e₂ : ε*τ ≤ 2*(m*h) := by
    have := Nat.lt_floor_add_one (ε*τ/m)
    rw [hh,div_lt_iff₀ (by positivity)] at this
    nlinarith
  have e₃ : 2*S*τ ≤ r := by
    rw [← hr]
    exact Nat.le_ceil _
  have hSτ : τ ≤ S*τ := le_mul_of_one_le_left (by linarith) hS
  have e₄ : 2*τ ≤ r := by linarith
  have e₅ : (r:ℝ) ≤ 4*(S*τ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*S*τ by positivity)
    rw [hr] at this
    linarith
  have hετ : ε*τ ≤ τ := mul_le_of_le_one_left (by linarith) hε'
  have e₆ : 2*(m*h) ≤ r := by
    have : 2*((m:ℝ)*h) ≤ r := by linarith
    exact_mod_cast this
  have e₇ : 4*h ≤ r := by
    have : 2*h ≤ m*h := Nat.mul_le_mul_right h hm
    omega
  have hr₀ : 10 ≤ r := by omega
  have hr₂ : 10*r ≤ r^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right r hr₀
  have hr₄ : r^2 ≤ r^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdiv := Nat.div_add_mod (r^4) h
  have hmod := Nat.mod_lt (r^4) hh₀
  have hK : (r^4/h+5)*h = h*(r^4/h)+5*h := by ring
  refine ⟨h,r,r^4/h+5,⟨⟨e₃,e₄,Nat.mul_le_mul_right h hm,by omega,by omega,by omega,by omega⟩,e₁,e₂,by omega,?_,?_⟩,hh₀,h₁,h₂⟩
  · have k₁ : r ≤ r^4/h := by
      rw [Nat.le_div_iff_mul_le hh₀]
      calc _ ≤ r*r := Nat.mul_le_mul_left r (by omega)
        _ = r^2 := by ring
        _ ≤ _ := hr₄
    have k₂ : m ≤ m*h := Nat.le_mul_of_pos_right m hh₀
    omega
  · have k₁ : (r:ℝ) ≤ ρ*h := by
      have : τ ≤ 2*(m*h)/ε := by
        rw [le_div_iff₀ hε]
        linarith
      calc _ ≤ 4*(S*τ) := e₅
        _ ≤ 4*(S*(2*(m*h)/ε)) := by gcongr
        _ = _ := by simp only [ρ]; field_simp; norm_num
    have k₂ : 20*ρ^4 ≤ h := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈20*ρ^4⌉₊ ≤ h))
    have k₃ : 20*r^4 ≤ h^5 := by
      have : (20:ℝ)*r^4 ≤ h^5 := by
        calc _ ≤ 20*(ρ*h)^4 := by gcongr
          _ = 20*ρ^4*h^4 := by ring
          _ ≤ h*(h:ℝ)^4 := by gcongr
          _ = _ := by ring
      exact_mod_cast this
    change 2*(r^4+4*r+4+1) ≤ _
    omega

/-- The arithmetic of the scales. -/
theorem scales_bound {τ ℓ χ ε B D₀ V Λ N K m h : ℝ} (hτ : 2*D₀^2+1 ≤ τ) (hℓ : 0 < ℓ) (hχ : 0 < χ) (hε : 0 < ε) (hN : 0 < N) (hm : 0 < m) (hh : 0 < h) (hK : 0 ≤ K) (hΛ : 1 ≤ Λ) (hV : 0 ≤ V)
    (hε₃ : 48*χ*(4*B^2+8)*(4*Λ+1)*ε ≤ ℓ^2) (hKN : K*h ≤ 2*N) (hτN : τ^2 ≤ N) (hMτ : m*h ≤ ε*τ) (c₂ : ε*τ ≤ 2*(m*h))
    (hbound : τ^3*(ℓ/(2*χ))^2 ≤ 12*(2*B^2*(m*h)/χ+τ^2*((2*B^2*(m*h)+2*ε^2*(K/m))/(N*χ)))*(V+2*τ*D₀^2)) : 4*Λ*τ^2 ≤ V := by
  have hτ₀ : 0 < τ := by linarith [sq_nonneg D₀]
  let M := m*h
  have hM : 0 < M := by positivity
  have hcost : 2*B^2*(m*h)/χ+τ^2*((2*B^2*(m*h)+2*ε^2*(K/m))/(N*χ)) ≤ ε*τ*(4*B^2+8)/χ := by
    have e₁ : 2*B^2*(m*h)/χ ≤ 2*B^2*(ε*τ)/χ := by gcongr
    have e₂ : τ^2*(2*B^2*(m*h)/(N*χ)) ≤ 2*B^2*(ε*τ)/χ := by
      calc _ ≤ N*(2*B^2*(ε*τ)/(N*χ)) := by gcongr
        _ = _ := by field_simp
    have e₃ : τ^2*(2*ε^2*(K/m)/(N*χ)) ≤ 8*(ε*τ)/χ := by
      have e₄ : K/m ≤ 2*N/M := by
        rw [div_le_div_iff₀ (by positivity) hM]
        calc K*M = K*h*m := by simp only [M]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hKN hm.le
      have e₅ : (ε*τ)/M ≤ 2 := by
        rw [div_le_iff₀ hM]
        exact c₂
      calc _ ≤ τ^2*(2*ε^2*(2*N/M)/(N*χ)) := by gcongr
        _ = 4*(ε*τ)*((ε*τ)/M)/χ := by field_simp; ring
        _ ≤ 4*(ε*τ)*2/χ := by gcongr
        _ = _ := by ring
    calc _ = 2*B^2*(m*h)/χ+τ^2*(2*B^2*(m*h)/(N*χ))+τ^2*(2*ε^2*(K/m)/(N*χ)) := by ring
      _ ≤ 2*B^2*(ε*τ)/χ+2*B^2*(ε*τ)/χ+8*(ε*τ)/χ := add_le_add (add_le_add e₁ e₂) e₃
      _ = _ := by ring
  have hU : 0 ≤ V+2*τ*D₀^2 := by positivity
  have h₁ : τ^3*(ℓ/(2*χ))^2 ≤ 12*(ε*τ*(4*B^2+8)/χ)*(V+2*τ*D₀^2) := hbound.trans (by gcongr)
  have h₂ : τ^2*ℓ^2 ≤ 48*χ*(4*B^2+8)*ε*(V+2*τ*D₀^2) := by
    have e₁ : τ^3*(ℓ/(2*χ))^2 = (τ^2*ℓ^2)*(τ/(4*χ^2)) := by field_simp; ring
    have e₂ : 12*(ε*τ*(4*B^2+8)/χ)*(V+2*τ*D₀^2) = 48*χ*(4*B^2+8)*ε*(V+2*τ*D₀^2)*(τ/(4*χ^2)) := by field_simp; ring
    rw [e₁,e₂] at h₁
    exact le_of_mul_le_mul_right h₁ (by positivity)
  have h₃ : (4*Λ+1)*τ^2 ≤ V+2*τ*D₀^2 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < ℓ^2 by positivity)
    calc _ = (4*Λ+1)*(τ^2*ℓ^2) := by ring
      _ ≤ (4*Λ+1)*(48*χ*(4*B^2+8)*ε*(V+2*τ*D₀^2)) := by gcongr
      _ = 48*χ*(4*B^2+8)*(4*Λ+1)*ε*(V+2*τ*D₀^2) := by ring
      _ ≤ ℓ^2*(V+2*τ*D₀^2) := mul_le_mul_of_nonneg_right hε₃ hU
      _ = _ := by ring
  nlinarith

/-- A vector with the correlations of the truncated pairs bounds the variance of the current from below. The bound uses the size of the vector and the size of its derivative. -/
theorem EndConserved.response_bound (he : EndConserved η D c Z L R m₁) (hC : Charges η β ψ D) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hp : 0 < G.susceptibility q)
    (hq : qᴴ = q) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hend : ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖) :
    ∃ S D₀ ε₀ : ℝ, 1 ≤ S ∧ 0 < D₀ ∧ 0 < ε₀ ∧ ∀ k : ℕ, ∃ h₀ r₀ : ℕ, ∀ (τ u v : ℝ) (R h r K : ℕ) (f : ℤ → ℂ), Taper R f → h₀ ≤ h → r₀ ≤ r → 0 < τ → Fits S τ (m₁+w+3) R h r K → edges (r^4+4*r+4) ≤ h^k → ∀ Y : Obs d (edges (r^4+4*r+4)+1),
      deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 Y^2 ≤ u → deviation (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1 (dot (η.HZ 0 (edges (r^4+4*r+4)+1)) Y)^2 ≤ v →
      (∀ (x : ℤ) (X : Obs d (edges (r^4+4*r+4)+1)), Near (3:ℕ) x X → ‖gibbs (fieldEnergy η β ψ (edges (r^4+4*r+4))) 1
        (X*(Y-truncated D c Z (edges (r^4+4*r+4)) f (Ico ((r^4+4*r+4+1:ℕ)-2*h) (((r^4+4*r+4+1:ℕ):ℤ)-2*h+(K*h:ℕ)))))‖ ≤ ε₀*‖X‖) →
      τ^3*(ℓ/(2*G.susceptibility q))^2 ≤ 12*(u/((r^4:ℕ)*G.susceptibility q)+τ^2*(v/((r^4:ℕ)*G.susceptibility q)))*((∫ s in (0:ℝ)..2*τ, (G.charge q hc hp).spectrum.symm.variance 0 s)+2*τ*D₀^2) := by
  obtain ⟨S,D₀,hS,hD₀,hsig⟩ := chain_signal G hc hp hq
  obtain ⟨l,A,κ,hκ,hA,hover⟩ := he.overlap hC hc hqψ hz
  let X := (G.charge q hc hp).spectrum.symm
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  let ε := ℓ/(4*(‖η.jcur2 q‖+1))
  have hε : 0 < ε := by positivity
  have hε₂ : ε*‖η.jcur2 q‖ ≤ ℓ/4 := by
    have h₁ : ε ≤ ℓ/(4*(‖η.jcur2 q‖+1)) := le_rfl
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  refine ⟨S,D₀,ε,hS,hD₀,hε,fun k => ?_⟩
  have l₁ : Tendsto (fun h : ℕ => A*(((h:ℝ)^k+3)^2*Real.exp (-(κ*h)))) atTop (𝓝 0) := by
    have := (((power_exp (2*k) hκ).add ((power_exp k hκ).const_mul 6)).add ((power_exp 0 hκ).const_mul 9)).const_mul A
    simp only [mul_zero,add_zero] at this
    refine this.congr fun h => ?_
    ring
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hend
  obtain ⟨h₀,hh₀⟩ := eventually_atTop.mp ((l₁.eventually_le_const (show 0 < ℓ/4 by positivity)).and (eventually_gt_atTop (2*l)))
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp ((hsig 4 le_rfl).and (eventually_ge_atTop (n₀+m₁+1)))
  refine ⟨h₀,r₀,fun τ u v R h r K f hf hh hr hτ₀ s c₁₁ Y k₂ k₁ k₃ => ?_⟩
  obtain ⟨t₂,t₃⟩ := hh₀ h hh
  obtain ⟨t₄,t₅⟩ := hr₀ r hr
  let N := r^4
  let n₁ := N+4*r+4
  let n := edges n₁
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hH₀ : H₀ᴴ = H₀ := η.HZ_conjTranspose 0 (n+1)
  have hS₀ := hC.field.stationary β n
  have hH : Hᴴ = H := hS₀.state
  have hn : n = 2*(n₁+1) := rfl
  have hrr : r ≤ N := Nat.le_self_pow (by norm_num) r
  have hNn : N ≤ n₁ := by omega
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨c₃,c₄,c₁,c₅,c₆,c₇,c₈⟩ := s
  let a : ℤ := (n₁+1:ℕ)-2*h
  let e := gibbs H 1 (placeAt L n 0*sumSpin q (n+1))
  have hfirst (x : ℕ) (hx : n₁+1 ≤ x) (hx' : x < n₁+1+N) : ‖gibbs H 1 (placeAt (η.jcur2 q) n x*Y)-e‖ ≤ ℓ/2 := by
    have h₁ := hover n R h (K*h) f a x hf (by omega) t₃ c₁ (by simp only [a]; omega) (by simp only [a]; omega) (by simp only [a]; omega) (by simp only [a]; omega)
    have h₂ := k₃ x (placeAt (η.jcur2 q) n x) ((placeAt_near _ n x).mono (by push_cast; norm_num))
    have h₃ : ε*‖placeAt (η.jcur2 q) n (x:ℤ)‖ ≤ ℓ/4 := (mul_le_mul_of_nonneg_left (placeAt_norm _ _ _) hε.le).trans hε₂
    have h₄ : A*((n+3)^2*Real.exp (-(κ*h))) ≤ ℓ/4 := by
      refine le_trans ?_ t₂
      have : (n:ℝ) ≤ (h:ℝ)^k := by exact_mod_cast c₁₁
      gcongr
    rw [mul_sub,gibbs_sub] at h₂
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (gibbs H 1 (placeAt (η.jcur2 q) n x*Y)) (gibbs H 1 (placeAt (η.jcur2 q) n x*truncated D c Z n f (Ico a (a+(K*h:ℕ))))) e
    linarith
  have hover' := block_overlap (β:=β) hC.field hc hNn Y (hn₀ n (by omega)) hfirst
  have hsignal := t₄ n₁ le_rfl 0 (2*τ) (by positivity) (by linarith)
  let J := plane 0 N fun a => Kpz.Yangian.place (centralIndex n₁ N hNn a) (density η q)
  have hJ : Jᴴ = J := by
    have := plane_adjoint (fun a => Kpz.Yangian.place (centralIndex n₁ N hNn a) (density η q)) (fun a => by rw [Kpz.Yangian.place_star,density_star η hq]) 0 N
    rwa [neg_zero] at this
  have hL : 0 < (N:ℝ)*χ := by positivity
  have hsize : (gibbs H 1 ((centered H 1 Y)ᴴ*centered H 1 Y)).re ≤ u/(N*χ)*(N*χ) := by
    rw [dev_sq hH (centered_mean hH _),dev_centered hH,div_mul_cancel₀ _ hL.ne']
    exact k₂
  have hmove : (gibbs H 1 ((spinDeriv H₀ (centered H 1 Y))ᴴ*spinDeriv H₀ (centered H 1 Y))).re ≤ v/(N*χ)*(N*χ) := by
    have e₁ : spinDeriv H₀ (centered H 1 Y) = dot H₀ Y := dot_centered _ _ _ _
    rw [e₁,dev_sq hH (dot_mean hS₀.commute _ _),div_mul_cancel₀ _ hL.ne']
    exact k₁
  exact vector_bound (realized G hc hp 0) hD₀.le hτ₀ hS₀ hL hsignal hJ (centered H 1 Y) (a:=ℓ/(2*χ)) (by positivity) ((show ℓ/(2*χ)*(N*χ) = N*(ℓ/2) by field_simp).trans_le hover') hsize hmove

/-- The variance of the current at long times if the operator at the left end is correlated with the total charge. -/
theorem EndConserved.superdiffusive (he : EndConserved η D c Z L R m₁) (hC : Charges η β ψ D) (hs : ∀ i, Smooth η β ψ (D i)) (G : GibbsLimit η β ψ) (hc : η.Conserves q) (hqψ : Commute q ψ) (hp : 0 < G.susceptibility q)
    (hq : qᴴ = q) (hz : ∀ n, ∀ x : ℤ, gibbs (fieldEnergy η β ψ n) 1 (spinAt q n x) = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (hend : ∀ᶠ n in atTop, ℓ ≤ ‖gibbs (fieldEnergy η β ψ n) 1 (placeAt L n 0*sumSpin q (n+1))‖) :
    (G.charge q hc hp).spectrum.symm.Superdiffusive := by
  obtain ⟨S,D₀,ε₀,hS,hD₀,hε₀,hbound⟩ := he.response_bound hC G hc hqψ hp hq hz hℓ hend
  obtain ⟨B,hB,htest⟩ := (he.local_form hC.conserved).test hC hs
  obtain ⟨h₀,r₀,hbound⟩ := hbound 5
  let X := (G.charge q hc hp).spectrum.symm
  let χ := G.susceptibility q
  have hχ : 0 < χ := hp
  suffices key : ∀ Λ : ℝ, 1 ≤ Λ → ∀ᶠ τ : ℝ in atTop, 4*Λ*τ^2 ≤ ∫ s in (0:ℝ)..2*τ, X.variance 0 s by
    refine tendsto_atTop.mpr fun Λ => ?_
    filter_upwards [(tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num)).eventually (key (max Λ 1) (le_max_right _ _)),eventually_gt_atTop 0] with T hT hT₀
    simp only [id_eq] at hT
    rw [show 2*(T/2) = T by ring] at hT
    rw [inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    have : Λ*T^2 ≤ max Λ 1*T^2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg T)
    linarith
  intro Λ hΛ
  let ε := min (min 1 ε₀) (ℓ^2/(48*χ*(4*B^2+8)*(4*Λ+1)))
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : 48*χ*(4*B^2+8)*(4*Λ+1)*ε ≤ ℓ^2 := by
    have h₁ : ε ≤ ℓ^2/(48*χ*(4*B^2+8)*(4*Λ+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  obtain ⟨m₀,hm₀⟩ := htest 5 ε hε
  let m := m₀+2
  have hsc := scales_exist hS hε hε₁ (show 2 ≤ m by omega) (m₁+w+3) ((hm₀ m (by omega)).and (eventually_ge_atTop h₀)) (eventually_ge_atTop r₀)
  filter_upwards [hsc,eventually_ge_atTop (2*D₀^2+1)] with τ ⟨h,r,K,s,hh,⟨t₁,t₂⟩,t₄⟩ hτ
  have hτ₀ : 0 < τ := by linarith [sq_nonneg D₀]
  have hh₀ : (0:ℝ) < h := by exact_mod_cast hh
  let N := r^4
  let n₁ := N+4*r+4
  let n := edges n₁
  let H₀ := η.HZ 0 (n+1)
  let H := fieldEnergy η β ψ n
  have hn : n = 2*(n₁+1) := rfl
  obtain ⟨c₁,c₂,c₃,c₉,c₁₀,c₁₁⟩ := s
  obtain ⟨-,c₄,-,c₅,c₆,c₇,c₈⟩ := id c₁
  have hN₀ : (0:ℝ) < N := by
    have : (0:ℝ) < r := by linarith
    simp only [N]
    push_cast
    positivity
  let a : ℤ := (n₁+1:ℕ)-2*h
  have hKh : ((K:ℤ)+2*m)*h = (K*h:ℕ)+2*(m*h:ℕ) := by push_cast; ring
  obtain ⟨Y,k₁,k₂,k₃⟩ := t₁ n K a c₁₁ c₁₀ (by simp only [a]; push_cast; omega) (by rw [hKh]; simp only [a]; push_cast at *; omega)
  let M := (m:ℝ)*h
  have hM : 0 < M := by positivity
  have hKN : (K:ℝ)*h ≤ 2*N := by exact_mod_cast c₉
  have hsize : deviation H 1 Y^2 ≤ 2*B^2*M*N := by
    calc _ ≤ (B*√(K*h*(m*h)))^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) k₂ 2
      _ = B^2*(K*h*M) := by rw [mul_pow,Real.sq_sqrt (by positivity)]
      _ ≤ B^2*(2*N*M) := by gcongr
      _ = _ := by ring
  have hmove : deviation H 1 (dot H₀ Y)^2 ≤ 2*B^2*M+2*ε^2*(K/m) := by
    calc _ ≤ (B*√(m*h)+ε*√((K:ℝ)/m))^2 := pow_le_pow_left₀ (dev_nonneg _ _ _) k₁ 2
      _ ≤ 2*(B*√(m*h))^2+2*(ε*√((K:ℝ)/m))^2 := by linarith [sq_nonneg (B*√(m*h)-ε*√((K:ℝ)/m))]
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; ring
  have hb := hbound τ _ _ (m*h) h r K _ (taper_cutoff (Nat.mul_pos (by omega) hh)) t₂ t₄ hτ₀ c₁ c₁₁ Y hsize hmove fun x X' hX => (k₃ x X' (hX.mono (by push_cast; linarith [show (0:ℝ) ≤ w from Nat.cast_nonneg w]))).trans (mul_le_mul_of_nonneg_right hε₂ (norm_nonneg _))
  rw [show 2*B^2*M*N/(((r^4:ℕ):ℝ)*G.susceptibility q) = 2*B^2*M/χ by change 2*B^2*M*N/((N:ℝ)*χ) = _; field_simp] at hb
  have hτN : τ^2 ≤ N := by
    have h₁ : τ ≤ r := by linarith
    have h₂ : (r:ℝ)^2 ≤ N := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 4)
    exact (pow_le_pow_left₀ hτ₀.le h₁ 2).trans h₂
  exact scales_bound hτ hℓ hχ hε hN₀ (by exact_mod_cast (by omega : 0 < m)) hh₀ (Nat.cast_nonneg K) hΛ (intervalIntegral.integral_nonneg (by linarith) fun s _ => X.variance_nonneg 0 s) hε₃ hKN hτN c₂ c₃ hb

end Kpz.ThermalOrder
