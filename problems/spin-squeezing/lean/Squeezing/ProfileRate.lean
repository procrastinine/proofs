module

public import Squeezing.ThermalClock
public import Squeezing.EnergyScale

@[expose] public section

/-!
# A power law for the fully polarized input

For regular charge energies the one-axis-twisting powers of N survive
an extensive nonquadratic correction. All spin expectations below refer
to the original collective readout with no auxiliary observation.
-/

noncomputable section
namespace Squeezing
open ChainOperators Conjecture GuardHilbert Filter Axial
open scoped Topology

/-- A single sequence of times, with a bound on the entire prior loss
of polarization as well as the readout cost. -/
def cubicReadout (f : Family) : Prop :=
  ∃ (t : ℕ → ℝ) (A C : ℝ), 0 < A ∧ 0 < C ∧ ∀ᶠ k in atTop,
    let n := (f.sites k:ℝ)
    let ψ s := Protection.schrodinger (f.H k) s (plusX (f.sites k))
    0 ≤ t k ∧ t k ≤ A*n^(1/3:ℝ) ∧
      squeezeWitness (ψ (t k)) (C/n^(2/3:ℝ)) ∧
      ∀ s ∈ Set.Icc 0 (t k), n/2 - 27*n^(2/3:ℝ)/2 ≤ expval (jx (f.sites k)) (ψ s)

variable {N : ℕ} {f : Family} {K : Op N} {F : ℝ → ℝ} {b D c : ℝ}

theorem RegularProfile.cubic (h : RegularProfile N F b D) (hN : 0<N)
    (hK : Rotational K) (hb : 0 < b) (hlarge : 54 ≤ (N:ℝ)^(1/3:ℝ))
    (hD : D ≤ b*(N:ℝ)^(2/3:ℝ)) :
    let t := (N:ℝ)^(1/3:ℝ)/b
    let ψ s := Protection.schrodinger (K + profile N F) s (plusX N)
    squeezeWitness (ψ t) (1536/(N:ℝ)^(2/3:ℝ)) ∧
    ∀ s ∈ Set.Icc 0 t, (N:ℝ)/2 - 27*(N:ℝ)^(2/3:ℝ)/2 ≤ expval (jx N) (ψ s) := by
  let G := (N:ℝ)^(1/3:ℝ)
  have hg : 0 < G := by unfold G; positivity
  have he : G^2 = (N:ℝ)^(2/3:ℝ) := by
    unfold G
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hc : G^3 = N := by
    unfold G
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [←he] at hD
  have ht : D*(G/b) ≤ 1*N := by
    apply (mul_le_mul_of_nonneg_right hD (show 0 ≤ G/b by positivity)).trans
    rw [←hc]; field_simp; exact le_rfl
  have hs : (1+2*G)^2 ≤ (3*G)^2 :=
    pow_le_pow_left₀ (by positivity) (by change 54 ≤ G at hlarge; linarith only [hlarge]) 2
  have hn : 6*(1+2*G)^2 ≤ N := by
    rw [←hc]
    change 54 ≤ G at hlarge
    linarith only [hs,mul_le_mul_of_nonneg_right hlarge (sq_nonneg G)]
  have hq : 96*(3+1:ℝ)^2 ≤ (1536/G^2)*(1+G^2) := by
    field_simp
    linarith
  have hw := h.readout hN hK (show 0≤G/b by positivity) zero_le_one ht
    (mul_div_cancel₀ _ hb.ne') hc.le hn hq
  dsimp only
  rw [←he]
  refine ⟨hw.1,fun s hs' => le_trans ?_ (hw.2 s hs')⟩
  linarith only [hs]

theorem ProfileFamily.cubic (d : ProfileFamily f) (hc : 0 < c)
    (hb : ∀ᶠ k in atTop, c ≤ d.b k)
    (he : ∀ᶠ k in atTop, d.D k ≤ d.b k*(f.sites k:ℝ)^(2/3:ℝ)) :
    cubicReadout f := by
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have ht : Tendsto (fun k => (f.sites k:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp hn
  refine ⟨fun k => (f.sites k:ℝ)^(1/3:ℝ)/d.b k, 1/c,1536, by positivity, by norm_num, ?_⟩
  filter_upwards [f.growing.eventually (eventually_gt_atTop 0),d.regular,hb,he,
    ht.eventually (eventually_ge_atTop 54)] with k hN hr hk hD hl
  have hp := hc.trans_le hk
  dsimp only
  rw [d.hamiltonian]
  refine ⟨by positivity,?_,hr.cubic hN (d.invariant k) hp hl hD⟩
  rw [one_div c,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) hc hk

theorem BandFamily.cubic (d : BandFamily f) (hc : 0 < c)
    (hb : ∀ᶠ k in atTop, c ≤ d.b k) : cubicReadout f := by
  have hn : Tendsto (fun k => (f.sites k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp f.growing
  have ht : Tendsto (fun k => (f.sites k:ℝ)^(2/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp hn
  apply d.smooth.cubic hc hb
  filter_upwards [hb,ht.eventually (eventually_ge_atTop (15*d.M/c))] with k hk hL
  apply ((div_le_iff₀ hc).mp hL).trans
  rw [mul_comm _ c]
  exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem cubicReadout.rescale (h : cubicReadout f)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 1)) :
    cubicReadout (EnergyScale.rescale f φ hφ s) := by
  obtain ⟨t,A,C,ha,hc,hw⟩ := h
  refine ⟨fun k => t (φ k)/s k, 2*A,C,by positivity,hc,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hw,
    hs.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))] with k hk hsk
  obtain ⟨ht,hT,hwk,hx⟩ := hk
  have hp : 0 < s k := by linarith
  dsimp only [EnergyScale.rescale]
  erw [EnergyScale.evolution (f.H (φ k)) _ (s k),div_mul_cancel₀ _ hp.ne']
  refine ⟨div_nonneg ht hp.le,?_,hwk,?_⟩
  · apply (div_le_iff₀ hp).mpr
    apply hT.trans
    linarith only [mul_le_mul_of_nonneg_right hsk.le
      (show 0 ≤ A*(f.sites (φ k):ℝ)^(1/3:ℝ) by positivity)]
  · intro u hu
    erw [EnergyScale.evolution (f.H (φ k)) _ (s k)]
    exact hx _ ⟨mul_nonneg hu.1 hp.le,(le_div_iff₀ hp).mp hu.2⟩

theorem cubicReadout.scalable {β : ℝ} (h : cubicReadout f) (he : exactMatch f β) :
    scalableQuench f β := by
  obtain ⟨t,A,C,ha,hc,hw⟩ := h
  refine ⟨fun k => plusX (f.sites k),t,C,A,2/3,1/3,hc,ha,by norm_num,by norm_num,
    fun k => ⟨ChainPhase.plusX_product _,plusX_norm _⟩,?_,
    hw.mono fun k hk => ⟨hk.1,hk.2.1,hk.2.2.1⟩⟩
  simp only [he _,sub_self,zero_div]
  exact tendsto_const_nhds

end Squeezing
