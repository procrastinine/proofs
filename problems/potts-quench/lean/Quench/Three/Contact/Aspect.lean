module

public import Quench.Three.Contact.Extract
public import Quench.Three.Spin.Primary
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A large fixed aspect suppresses the excited exterior

The loss from comparing normalizations is at most a fixed power.
The gain for excited states is exponential in the aspect, so one
choice of aspect works at all block fractions.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular
open Contact (Ratio)

local notation "η₀" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)

variable {f : Colour → ℝ} {γ ζ z a p c C : ℝ}
variable {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N L M J : ι → ℕ}

variable {R G E B V : ℝ}

theorem vacuum_uniform (h : Reference f γ₀ ζ₀) :
    ∃ V : ℝ, 0 < V ∧ ∀ {ι : Type} {v : Ultrafilter ι} {N J : ι → ℕ}
      [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {z : ℝ},
      Tendsto N v atTop → (∀ i, (S i).Orthonormal) →
      Ratio v J N z → z ∈ Set.Ioo (0:ℝ) (1/2) →
      ∀ᶠ i in v, vacuumBlock (S i) f (J i) ≤ V*z^(-η₀) * ceiling f γ₀ (N i) := by
  obtain ⟨A,hA,ha⟩ := h.profile_bound
  have hp := vacuumCap_pos
  refine ⟨vacuumCap*A+1,by positivity,?_⟩
  intro ι v N J _ S z hn ho hj hz
  obtain ⟨w,a,ht,_,ha₀,he⟩ := reference_table h (by norm_num) hn ho
  refine h.block_upper (by norm_num) hn ho ht he ha₀ hj hz ?_
  have hz₀ := hz.1
  exact mul_lt_mul_of_pos_right
    (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (ha hn ho ht he) hp.le) one_pos)
    (by positivity)

/-- A crude bound suffices if the block has a fixed minimum fraction of the ring. -/
theorem block_coarse (h : Reference f γ₀ ζ₀) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ {ι : Type} {l : Filter ι} {N J : ι → ℕ} {z : ℝ},
      p ≤ z → Tendsto N l atTop → Ratio l J N z → (∀ᶠ i in l, J i ≤ N i) →
      ∀ᶠ i in l, moment normalization f (N i) (N i) (J i) ≤ B * ceiling f γ₀ (N i) := by
  obtain ⟨W,hW,hw⟩ := power h.decay_exp
  refine ⟨W*(2/p)^ζ₀*(2/p)^γ₀,by positivity,?_⟩
  intro ι l N J z hz hn hj hJ
  have h₁ := ratio_large hn hj (hp.trans_le hz)
  unfold Ratio at hj
  filter_upwards [hJ,h₁.eventually (eventually_gt_atTop 0),
    hj.eventually (lt_mem_nhds (show p/2 < z by linarith))] with i hi h₀ ht
  have h₂ := h₀.trans_le hi
  have hc : (N i:ℝ)/J i ≤ 2/p := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [(lt_div_iff₀ (by positivity : 0 < (N i:ℝ))).mp ht]
  have hm := (mean_le_ceiling f γ₀ h₀).trans (Contact.ceiling_compare f γ₀ h₀ hi)
  have hu := ceiling_pos h.centred h.unit γ₀ h₂
  refine (hw f _ _ h₀ hi).trans ?_
  rw [mul_assoc _ ((2/p)^γ₀)]
  refine mul_le_mul ?_ (hm.trans ?_) (meanSpin_nonneg calibrated _ _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hc (by norm_num)) hW.le
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hc (by norm_num)) hu.le

theorem choose_aspect (hE : 0 < E) :
    ∃ R G : ℝ, 1 < R ∧ 0 < G ∧
      vacuumLoss R * R^γ₀ < G ∧ excitedLoss R * R^γ₀ < E := by
  have h : Tendsto (fun r : ℝ => excitedLoss r * r^γ₀) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ₀ (1/4) (by norm_num)).const_mul
      (exp (5/4))
    rw [mul_zero] at ht
    refine ht.congr fun r => ?_
    rw [excitedLoss,show 1-(r-1)/4 = 5/4 + -(1/4)*r by ring,exp_add]
    ring
  obtain ⟨R,hR,hh⟩ := ((eventually_gt_atTop 1).and (h.eventually (gt_mem_nhds hE))).exists
  have hp := zero_lt_one.trans hR
  exact ⟨R,vacuumLoss R*R^γ₀+1,hR,by unfold vacuumLoss; positivity,lt_add_one _,hh⟩

theorem aspect_loss (hn : Ratio l N L R)
    (hG : vacuumLoss R * R^γ₀ < G) (hE : excitedLoss R * R^γ₀ < E) :
    ∀ᶠ i in l, vacuumLoss ((N i:ℝ)/L i)*((N i:ℝ)/L i)^γ₀ ≤ G ∧
      excitedLoss ((N i:ℝ)/L i)*((N i:ℝ)/L i)^γ₀ ≤ E := by
  unfold Ratio at hn
  have h₁ : Continuous (fun x : ℝ => vacuumLoss x*x^γ₀) := by unfold vacuumLoss;fun_prop
  have h₂ : Continuous (fun x : ℝ => excitedLoss x*x^γ₀) := by unfold excitedLoss;fun_prop
  have hv := (h₁.continuousAt.tendsto.comp hn).eventually (gt_mem_nhds hG)
  have he := (h₂.continuousAt.tendsto.comp hn).eventually (gt_mem_nhds hE)
  exact (hv.and he).mono fun _ hi => ⟨hi.1.le,hi.2.le⟩

theorem charge_loss {x y U W : ℝ} (hy : 0 ≤ y) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (h₁ : x ≤ V*U) (h₂ : U ≤ R*W) (h₃ : y*R ≤ G) :
    y*x ≤ G*V*W := by
  calc
    _ ≤ y*(V*(R*W)) := mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ hV)) hy
    _ = y*R*V*W := by ring
    _ ≤ _ := by gcongr

/-- The normalization comparison is absorbed into the two aspect
constants before the block size is varied. -/
theorem weighted_thin (h : Reference f γ₀ ζ₀)
    [∀ i, NeZero (L i)] {S : ∀ i, RowSpectrum Colour (L i)}
    (ho : ∀ i, (S i).Orthonormal) (hl : Tendsto L l atTop) (hn : Ratio l N L R)
    (hR : 1 < R) (hG : vacuumLoss R * R^γ₀ < G) (hE : excitedLoss R * R^γ₀ < E)
    (hj : ∀ᶠ i in l, 0 < J i) (hJ : ∀ᶠ i in l, J i ≤ L i) :
    ∀ᶠ i in l, ∀ V B : ℝ, 0 ≤ V → 0 ≤ B →
      vacuumBlock (S i) f (J i) ≤ V * ceiling f γ₀ (L i) →
      moment normalization f (L i) (L i) (J i) ≤ B * ceiling f γ₀ (L i) →
      moment normalization f (N i) (N i) (J i) ≤ (G*V+E*B) * ceiling f γ₀ (N i) := by
  filter_upwards [hl.eventually (thin_square f),(ratio_self hl).compare hn hR,
    hj,hJ,aspect_loss hn hG hE] with i hi hh hj hJ hx
  intro V B hV hB hv hb
  have hy := Contact.ceiling_compare f γ₀ (hj.trans_le hJ) hh.le
  have hu := ceiling_pos h.centred h.unit γ₀ (hj.trans_le (hJ.trans hh.le))
  rw [add_mul]
  exact (hi (S i) (ho i) _ _ hj hJ hh.le).trans (add_le_add
    (charge_loss (exp_pos _).le hu.le hV hv hy hx.1)
    (charge_loss (exp_pos _).le hu.le hB hb hy hx.2))

end Quench.Potts.Three.Magnetic
end
