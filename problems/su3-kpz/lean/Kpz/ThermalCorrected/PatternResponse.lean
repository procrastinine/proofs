import Kpz.ThermalCorrected.PatternFlux
import Kpz.ThermalCorrected.PatternSeries

/-!
# Linear response of a corrected spin

A finite-range correction to the generators of the spin Yangian that passes
the finite test, together with an energy whose commutator with the corrected
charge is a boundary term, gives the lower bound for the linear response of
the spin current at every temperature.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block FiniteRow.Renewal
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m r w : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β κ B : ℝ}
  {Θ : Scale (Block.Z η β)} {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S}

section Limits

lemma error_eventually (Θ : Scale (Block.Z η β)) (w : ℕ) (B : ℝ) :
    ∀ᶠ s : ℕ in atTop, (s:ℝ)^20*EndTerm.stateError Θ w B s ≤ 1 := by
  obtain ⟨A,hA⟩ : ∃ A, A = ((law η β Θ).c+(law η β Θ).K)*endPrice η (-β) w B*
    EndTerm.weightCost Θ w B := ⟨_,rfl⟩
  have hA₀ : 0 ≤ A := by
    have h₁ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
    have h₂ := endPrice_pos (η:=η) (t:=-β) (w:=w) B
    have h₃ := (law η β Θ).cpos
    rw [hA,EndTerm.weightCost]
    positivity
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 20 (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul A
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (ge_mem_nhds one_pos),eventually_ge_atTop (w+1)] with s hs hw
  refine le_trans ?_ hs
  have h₂ : ((1:ℝ)/2)^(2*s-1-w) ≤ (1/2)^s :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ = A*((s:ℝ)^20*(1/2)^(2*s-1-w)) := by rw [hA,EndTerm.stateError]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) hA₀

lemma total_eventually (Θ : Scale (Block.Z η β)) :
    ∀ᶠ s : ℕ in atTop, (law η β Θ).c/2 ≤ (law η β Θ).u (edges (sampleRadius s)+1) := by
  have hc := (law η β Θ).cpos
  have hz : Tendsto (fun j : ℕ => (law η β Θ).K*(law η β Θ).ρ^j) atTop
      (𝓝 ((law η β Θ).K*0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (law η β Θ).rate.le (law η β Θ).small).const_mul _
  rw [mul_zero] at hz
  have hn : Tendsto (fun s : ℕ => edges (sampleRadius s)+1) atTop atTop := by
    refine tendsto_atTop_mono (f:=id) (fun s => ?_) tendsto_id
    have h₁ : s ≤ (s^4)^4 := (Nat.le_self_pow (by norm_num) s).trans
      (Nat.le_self_pow (by norm_num) _)
    unfold edges sampleRadius
    dsimp only [id]
    omega
  filter_upwards [(hz.comp hn).eventually (ge_mem_nhds (half_pos hc))] with s hs
  have h := (law η β Θ).error (edges (sampleRadius s)+1)
  have h' := (abs_le.mp (h.trans hs)).1
  linarith

lemma scales_cut {R : Cluster.Rates (law η β Θ) m} {s e : ℕ}
    (h : R.Scales w e s) : (R.cutRate^2)^s ≤ 1/(s:ℝ) := by
  have h₁ := h.one_le
  have h₀ := h.pos
  have hq := cutRate_pos R
  rw [← pow_mul,le_div_iff₀ h₀,mul_comm]
  have h₂ : R.cutRate^(2*s) ≤ R.cutRate^(s-e) :=
    pow_le_pow_of_le_one hq.le (cutRate_lt R).le (by omega)
  calc
    _ ≤ (s:ℝ)^40*R.cutRate^(s-e) :=
      mul_le_mul (le_self_pow₀ h₁ (by norm_num)) h₂ (by positivity) (by positivity)
    _ ≤ 1 := h.cut

end Limits

/-- The overlap of the corrected charge with the spins on the left half. -/
lemma overlap_limit (hη : Isotropic η S) (hB : P.Boundary η f κ m) (hw : ∀ c, (P.tagged κ).width c ≤ r) (β : ℝ) :
    Tendsto (fun i => Kpz.ThermalState.overlap (η.HZ 0 (2*i+1))
      (Kpz.Yangian.left (centralCut i) (S 2)) ((P.tagged κ).charge (2*i+1)) β) atTop
      (𝓝 (P.coupling f κ η β : ℂ)) ∧
    slopeAt (fun n => (P.tagged κ).charge (n+1)) η (S 2) β =
      P.coupling f κ η β/(6*Kpz.ThermalState.susceptibility η (S 2) β) := by
  have h := hB.flux hη hw
  exact ⟨hη.measured_limit _ h β,by rw [slopeAt,hη.measured_formula _ h]; rfl⟩

lemma groupCost_nonneg (P : Pattern S γ) (M : Obs d 2) (L p w : ℕ) (a : ℝ) {q : ℝ} (hq : 0 < q) :
    0 ≤ groupCost P M L p w a q := by
  have h₁ : 0 ≤ P.chargeCost := by
    have h := (norm_nonneg _).trans (charge_size P 1 le_rfl)
    simpa using h
  have h₂ := Family.joinCost_nonneg L p w (P.size L)
  unfold groupCost Margin.markCost Margin.leadCost Margin.fewCost Margin.manyCost
  positivity

/-- The response series of the rows of a pattern. The constants do not depend on the size of the register, and the size of the marked groups does not depend on the row. -/
theorem series_of_limits (hη : Isotropic η S) {M : Obs d 2} {l : ℝ}
    (hl : MarkLimits (P.tagged κ) η β M l) (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β) (Θ : Scale (Block.Z η β)) {e L p : ℕ} (hp : 2 ≤ p) (hr : 2*p*r+1 ≤ e) (hm : m ≤ e) (hL : 2*e+1 ≤ L)
    (R : Cluster.Rates (law η β Θ) e) :
    0 < Cluster.pressure (law η β Θ) η (S 2) β e ∧ ∃ C G δ : ℝ, 0 < C ∧ 0 ≤ G ∧ 0 < δ ∧ ∀ u : ℝ, 0 < u → u ≤ δ → ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∀ {b : ℝ}, ∀ᶠ s : ℕ in atTop,
      ∀ (hR : Ready L ((P.tagged κ).size L) b p s) (hx' : |u| ≤ 1/2), |u| ≤ b/2 →
        ∃ X : Components (Cluster.pressure (law η β Θ) η (S 2) β e) (Cluster.squareMoment (law η β Θ) η (S 2) β e) C D u s
          (l/(6*Kpz.ThermalState.susceptibility η (S 2) β)),
          (∀ k N, X.pairing k N = wavePair Θ (h.steps hw hR hx' e) S e e s M k N) ∧
          (Summable fun c => ‖flow Θ (h.steps hw hR hx' e) e e c‖) ∧
          (∑' c, ‖flow Θ (h.steps hw hR hx' e) e e c‖ ≤ 1-(1/(Cluster.pressure (law η β Θ) η (S 2) β e*u^2)*(s:ℝ)^2)⁻¹) ∧
          (Summable fun z => ‖amplitudes (amplitudes (markAmplitude (m:=e) Θ (h.steps hw hR hx' e) e M) (driveLag Θ (h.steps hw hR hx' e) S e e s))
            (Renewal.weight (flow Θ (h.steps hw hR hx' e) e e)) z‖) ∧
          ∀ x : Margin e, ‖meanMark η β (h.steps hw hR hx' e) e M x‖ ≤ Margin.envelope R x*G := by
  obtain ⟨b',hb'⟩ := disc_exists (budget L ((P.tagged κ).size L))
  have hg := growthRate_pos (budget L ((P.tagged κ).size L))
  obtain ⟨a₀,ha₀⟩ : ∃ a₀, a₀ = min (b'/2) (R.c/(32*growthRate (budget L ((P.tagged κ).size L)))) :=
    ⟨_,rfl⟩
  have hap : 0 < a₀ := ha₀ ▸ lt_min (half_pos hb'.positive) (div_pos R.tilt (by positivity))
  have hab : a₀ ≤ b'/2 := ha₀ ▸ min_le_left _ _
  have hag : 16*growthRate (budget L ((P.tagged κ).size L))*a₀ ≤ R.c/2 := by
    have h₁ : a₀ ≤ R.c/(32*growthRate (budget L ((P.tagged κ).size L))) := ha₀ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith
  have hθ : 0 < Cluster.pressure (law η β Θ) η (S 2) β e := Cell.theta_pos _ e hχ
  refine ⟨hθ,?_⟩
  obtain ⟨θ,hθe⟩ : ∃ θ, θ = Cluster.pressure (law η β Θ) η (S 2) β e := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ : ∃ C, C = max (max (Cluster.transferCost R
      (Cluster.traceCost L ((P.tagged κ).size L) a₀)) (fewTotal R (P.tagged κ) M L a₀)) 1 := ⟨_,rfl⟩
  have hC₀ : 0 < C := hC ▸ lt_max_of_lt_right one_pos
  rw [← hθe] at hθ
  obtain ⟨G,hG⟩ : ∃ G, G = groupCost (P.tagged κ) M L p e a₀ R.q := ⟨_,rfl⟩
  have hG₀ : 0 ≤ G := hG ▸ groupCost_nonneg _ _ _ _ _ _ R.pos
  refine ⟨C,G,min (a₀/2) (θ/(2*C)),hC₀,hG₀,lt_min (half_pos hap) (by positivity),fun u hu hud => ?_⟩
  obtain ⟨hu₃,hu₄⟩ : u ≤ a₀/2 ∧ u ≤ θ/(2*C) := by
    simpa only [le_min_iff] using hud
  have hCu : C*u < θ := by
    rw [le_div_iff₀ (by positivity)] at hu₄
    linarith
  obtain ⟨D₁,hD₁⟩ : ∃ D₁, D₁ = Cluster.transferTail R
    (2*Family.joinCost L p e ((P.tagged κ).size L)) := ⟨_,rfl⟩
  obtain ⟨D₂,hD₂⟩ : ∃ D₂, D₂ = Cluster.bound R 1 := ⟨_,rfl⟩
  obtain ⟨D₃,hD₃⟩ : ∃ D₃, D₃ = Margin.bound R 0*groupCost (P.tagged κ) M L p e a₀ R.q*
    sourceCost R (P.tagged κ) L p e := ⟨_,rfl⟩
  obtain ⟨D₄,hD₄⟩ : ∃ D₄, D₄ = delayCost R (P.tagged κ) M L p e a₀ := ⟨_,rfl⟩
  obtain ⟨D₅,hD₅⟩ : ∃ D₅, D₅ = restCost R (P.tagged κ) M L p e a₀ l := ⟨_,rfl⟩
  refine ⟨|D₁|+|D₂|+|D₃|+|D₄|+|D₅|/u,fun D hD {b} => ?_⟩
  have h₅' : 0 ≤ |D₅|/u := by positivity
  have hle : D₁ ≤ D ∧ D₂ ≤ D ∧ D₃ ≤ D ∧ D₄ ≤ D ∧ |D₅|/u ≤ D := by
    have a₁ := le_abs_self D₁
    have a₂ := le_abs_self D₂
    have a₃ := le_abs_self D₃
    have a₄ := le_abs_self D₄
    have b₁ := abs_nonneg D₁
    have b₂ := abs_nonneg D₂
    have b₃ := abs_nonneg D₃
    have b₄ := abs_nonneg D₄
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨e₁,e₂,e₃,e₄,e₅⟩ := hle
  have hcost : SeriesCost R (P.tagged κ) M L p e a₀ u l C D := by
    refine ⟨hC ▸ (le_max_left _ _).trans (le_max_left _ _),
      hC ▸ (le_max_right _ _).trans (le_max_left _ _),hD₁ ▸ e₁,hD₂ ▸ e₂,hD₃ ▸ e₃,hD₄ ▸ e₄,?_⟩
    rw [← hD₅]
    refine (le_abs_self _).trans ?_
    rwa [div_le_iff₀ hu,mul_comm] at e₅
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [scales_eventually R e e,ht.eventually (eventually_ge_atTop
      (2*Family.joinCost L p e ((P.tagged κ).size L)/R.q)),
    Renewal.eventually_small (Cluster.squareMoment (law η β Θ) η (S 2) β e) D hu hCu]
    with s hSc hj hsm hR hx' hx
  have hw' := hSc.wide
  have hs₄ := hSc.low
  obtain ⟨X,hXp,hXs⟩ := pattern_series (P:=P.tagged κ) h hw hη hx' hR (by omega) hp
    (by omega) (by omega) (by omega) hx (by omega) hb' hap hab hu (by linarith) R hag hj
    (fun c => (hw c).trans (by nlinarith)) hl hχ (by omega) (scales_cut hSc) hcost
  subst hθe
  obtain ⟨hf,hf',hs⟩ := hXs hsm
  have hv' : 1-Cluster.pressure (law η β Θ) η (S 2) β e*u^2/(s:ℝ)^2 =
      1-(1/(Cluster.pressure (law η β Θ) η (S 2) β e*u^2)*(s:ℝ)^2)⁻¹ := by
    congr 1
    field_simp
  refine ⟨X,hXp,hf,hv' ▸ hf',hs,fun x => ?_⟩
  rw [hG]
  exact mean_bounded h hw hη hx' hR (by omega) hp (by omega) (by omega) (by omega)
    hx (by omega) hb' hap hab hu.le (by linarith) R hag hj x

theorem series_exists (hη : Isotropic η S) (hB : P.Boundary η f κ m) (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r) (β : ℝ)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β) (Θ : Scale (Block.Z η β)) {e L p : ℕ} (hp : 2 ≤ p) (hr : 2*p*r+1 ≤ e) (hm : m ≤ e) (hL : 2*e+1 ≤ L)
    (R : Cluster.Rates (law η β Θ) e) :
    0 < Cluster.pressure (law η β Θ) η (S 2) β e ∧ ∃ C G δ : ℝ, 0 < C ∧ 0 ≤ G ∧ 0 < δ ∧ ∀ u : ℝ, 0 < u → u ≤ δ → ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∀ {b : ℝ}, ∀ᶠ s : ℕ in atTop,
      ∀ (hR : Ready L ((P.tagged κ).size L) b p s) (hx' : |u| ≤ 1/2), |u| ≤ b/2 →
        ∃ X : Components (Cluster.pressure (law η β Θ) η (S 2) β e) (Cluster.squareMoment (law η β Θ) η (S 2) β e) C D u s
          (P.coupling f κ η β/(6*Kpz.ThermalState.susceptibility η (S 2) β)),
          (∀ k N, X.pairing k N = wavePair Θ (h.steps hw hR hx' e) S e e s (η.jcur2 (S 2)) k N) ∧
          (Summable fun c => ‖flow Θ (h.steps hw hR hx' e) e e c‖) ∧
          (∑' c, ‖flow Θ (h.steps hw hR hx' e) e e c‖ ≤ 1-(1/(Cluster.pressure (law η β Θ) η (S 2) β e*u^2)*(s:ℝ)^2)⁻¹) ∧
          (Summable fun z => ‖amplitudes (amplitudes (markAmplitude (m:=e) Θ (h.steps hw hR hx' e) e (η.jcur2 (S 2))) (driveLag Θ (h.steps hw hR hx' e) S e e s))
            (Renewal.weight (flow Θ (h.steps hw hR hx' e) e e)) z‖) ∧
          ∀ x : Margin e, ‖meanMark η β (h.steps hw hR hx' e) e (η.jcur2 (S 2)) x‖ ≤ Margin.envelope R x*G := by
  exact series_of_limits hη (current_mark _ (hη.conserves 2)
    (overlap_limit (P:=P) (κ:=κ) hη hB hw β).1) h hw hχ Θ hp hr hm hL R

/-- The static row estimates need only a stationary state with a local
end correction, the two overlap limits, and a centered current. -/
theorem response_of_limits (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r)
    {ξ : Bond d} {field : Option (One d)} {l : ℝ} (hξ : Isotropic ξ S)
    (prep : Prepared h hw hB hη field ξ B)
    (hl : MarkLimits (P.tagged κ) ξ β (η.jcur2 (S 2)) l)
    (hz : Silent ξ β (η.jcur2 (S 2))) (hχ : 0 < Kpz.ThermalState.susceptibility ξ (S 2) β) :
    LinearResponse η (S 2) β (l/(6*Kpz.ThermalState.susceptibility ξ (S 2) β)) field := by
  have hr₀ : 0 < r := Nat.one_pos.trans_le (hw none)
  obtain ⟨Θ⟩ := scale_exists ξ β
  obtain ⟨e,he⟩ : ∃ e, e = 2*58*r+1+m := ⟨_,rfl⟩
  obtain ⟨L,hL⟩ : ∃ L, L = 2*e+1 := ⟨_,rfl⟩
  obtain ⟨b,hb,hrow⟩ := FiniteRow.row_size η f e L ((P.tagged κ).size L)
  obtain ⟨R⟩ := Cluster.rates (law ξ β Θ) e
  obtain ⟨hθ,C,G,δ,hC₀,hG₀,hδ,hseries⟩ := series_of_limits hξ hl h hw hχ Θ (m:=m) (p:=58) (e:=e) (L:=L) (by norm_num) (by omega) (by omega) (by omega) R
  refine LinearResponse.of_components (θ:=Cluster.pressure (law ξ β Θ) ξ (S 2) β e) (C:=C)
    (δ:=min (min (b/2) (1/2)) δ) hθ hC₀
    (lt_min (lt_min (half_pos hb) (by norm_num)) hδ)
    fun u hu hud => ?_
  obtain ⟨⟨hu₁,hu₂⟩,hu₃⟩ : (u ≤ b/2 ∧ u ≤ 1/2) ∧ u ≤ δ := by
    simpa only [le_min_iff] using hud
  obtain ⟨D₀,hseries⟩ := hseries u hu hu₃
  obtain ⟨J,hJ⟩ : ∃ J, J = Family.joinCost L 58 e ((P.tagged κ).size L) := ⟨_,rfl⟩
  have hJ₀ : 0 ≤ J := hJ ▸ Family.joinCost_nonneg ..
  obtain ⟨D₆,hD₆⟩ : ∃ D₆, D₆ = sizeCost R e (probeCost J ‖S 2‖ e) ‖S 2‖ (1/(Cluster.pressure (law ξ β Θ) ξ (S 2) β e*u^2))
    (EndTerm.weightCost Θ (2*e) B) (2*endPrice ξ (-β) (2*e) B) := ⟨_,rfl⟩
  obtain ⟨D₇,hD₇⟩ : ∃ D₇, D₇ = EndTerm.weightCost Θ (2*e) B*(2*endPrice ξ (-β) (2*e) B*
      R.rowCost e ‖η.jcur2 (S 2)‖ (probeCost J ‖S 2‖ e) ‖S 2‖ G) +
    (‖η.jcur2 (S 2)‖*(1+probeCost J ‖S 2‖ e) + R.bulkSize (probeCost J ‖S 2‖ e) G) := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, D = |D₀|+|D₆|+|D₇| := ⟨_,rfl⟩
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hle : D₀ ≤ D ∧ D₆ ≤ D ∧ D₇ ≤ D := by
    have a₁ := le_abs_self D₀
    have a₆ := le_abs_self D₆
    have a₇ := le_abs_self D₇
    have b₁ := abs_nonneg D₀
    have b₆ := abs_nonneg D₆
    have b₇ := abs_nonneg D₇
    rw [hD]
    refine ⟨?_,?_,?_⟩ <;> linarith
  obtain ⟨e₀,e₆,e₇⟩ := hle
  refine ⟨f.bound+↑(2*e)*‖η.h‖,Cluster.squareMoment (law ξ β Θ) ξ (S 2) β e,D,1,hD₀,one_pos,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hrow 58 le_rfl,scales_eventually R e e,error_eventually Θ (2*e) B,
    total_eventually Θ,ht.eventually (eventually_ge_atTop
      (2*Family.joinCost L 58 e ((P.tagged κ).size L)/R.q)),hseries D e₀ (b:=b)]
    with s hR hSc hκ hut hj hX
  intro k _
  have hw' := hSc.wide
  have hx : |u| ≤ b/2 := (abs_of_pos hu).trans_le hu₁
  have hx' : |u| ≤ 1/2 := (abs_of_pos hu).trans_le hu₂
  have hs₀ := hSc.pos
  have H := h.sweeps hw hR.disc e hx' hx hR.low (by norm_num) (by omega) (by omega) (by omega)
  have hq : 2*(J/s) ≤ R.q := by
    rw [div_le_iff₀ R.pos,← hJ] at hj
    rw [← mul_div_assoc,div_le_iff₀ hs₀]
    linarith
  rw [← hJ] at H
  obtain ⟨hvld,Y,hstate,hY,hspin⟩ := prep hR (by norm_num) (by omega) (by omega) (by omega)
    (by omega) hx hx' k
  have E := row_state (β:=β) (Θ:=Θ) hR hξ hY hspin (by omega) hut hκ
  obtain ⟨X,hXp,hf,hf',hs,hmean⟩ := hX hR.disc hx' hx
  have hv : 0 < 1/(Cluster.pressure (law ξ β Θ) ξ (S 2) β e*u^2) := by positivity
  refine ⟨patternRow h hw hB hη hR (by norm_num) (by omega) (by omega) (by omega) (by omega) hx hx' k,X,hvld,?_,?_⟩
  · rw [patternRow_size h hw hB hη hR _ _ _ _ _ hx hx' k field (H.strip _),hstate]
    have h₁ := rowSpin_size h hw hR hx' hξ R H hJ₀ hSc hq (by omega) E k hv hf hf'
    rw [← hD₆] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right e₆ (by positivity))
  · rw [patternRow_pair h hw hB hη hR _ _ _ _ _ hx hx' k field (H.strip _),hstate,hXp]
    have h₁ := rowPair_close h hw hR hx' hξ R H hJ₀ hSc hq (by omega) E hl.herm hz (by omega) hG₀ hmean hs k
    rw [← hD₇] at h₁
    exact h₁.trans e₇

/-- The lower bound for the response of the spin current. -/
theorem Pattern.linear_response (hη : Isotropic η S) (hB : P.Boundary η f κ m)
    (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r) (β : ℝ)
    (hχ : 0 < Kpz.ThermalState.susceptibility η (S 2) β) :
    LinearResponse η (S 2) β (slopeAt (fun n => (P.tagged κ).charge (n+1)) η (S 2) β) := by
  rw [(overlap_limit (P:=P) (κ:=κ) hη hB hw β).2]
  exact response_of_limits hη hB h hw hη (thermal_prepared h hw hB hη)
    (current_mark _ (hη.conserves 2) (overlap_limit (P:=P) (κ:=κ) hη hB hw β).1)
    (current_free (hη.conserves 2) β) hχ

end Kpz.ThermalTransport.FiniteRow.SpinMoment
