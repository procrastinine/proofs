module

public import Quench.Three.Contact.Aspect

/-!
# A positive magnetic amplitude from a large square

If the square spin average is comparable to its running upper bound,
the exterior vacuum on a thinner torus must account for a fixed fraction
of that average. Otherwise both terms in the shortening estimate would
be small, contradicting Jensen's inequality.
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

variable {R d a₀ : ℝ}

/-- A square whose spin average is at least a fraction c of the
running bound forces a positive vacuum profile at relative size 1/R. -/
def Anchored (f : Colour → ℝ) (c R a₀ : ℝ) :=
  ∀ {ι : Type} {v : Ultrafilter ι} {N L : ι → ℕ} [∀ i, NeZero (L i)]
    {S : ∀ i, RowSpectrum Colour (L i)} {w : Weights} {a : ℝ},
    Tendsto L v atTop → Ratio v N L R →
    (∀ᶠ i in v, c * ceiling f γ₀ (N i) ≤ meanSpin normalization f (N i)) →
    (∀ i, (S i).Orthonormal) →
    HasTable v S f (fun i => ceiling f γ₀ (L i)) w → HasProfile w a → 0 ≤ a → a₀ ≤ a

theorem choose_start (h : Reference f γ₀ ζ₀) (hc : 0 < c) :
    ∃ R a₀ : ℝ, 1 < R ∧ 0 < a₀ ∧ Anchored f c R a₀ := by
  have h₀ : 0 < (1/4:ℝ) := by norm_num
  obtain ⟨B,hB,hb⟩ := block_coarse h h₀
  obtain ⟨R,G,hR,hG,hg,he⟩ := choose_aspect (show 0 < c/(4*B) by positivity)
  let d := c/(4*G)
  have hd : 0 < d := by unfold d; positivity
  have hv := vacuumCap_pos
  refine ⟨R,d/(vacuumCap*(1/4:ℝ)^(-η₀)),hR,by positivity,?_⟩
  intro ι v N L _ S w a hl hn hx ho ht hp ha
  by_contra! hh
  have h₁ : vacuumCap * a * (1/4:ℝ)^(-η₀) < d := by
    rw [lt_div_iff₀ (by positivity)] at hh
    convert hh using 1
    ring
  have hj := Contact.width_ratio hl h₀
  have hj₀ := (Contact.width_large hl h₀).eventually (eventually_gt_atTop 0)
  have hJ := (hj.compare (ratio_self hl) (by norm_num)).mono fun _ hi => hi.le
  have hu := h.block_upper (by norm_num) hl ho ht hp ha hj ⟨h₀,by norm_num⟩ h₁
  have hw := weighted_thin h ho hl hn hR hg he hj₀ hJ
  have hm := hb le_rfl hl hj hJ
  have hl' := (ratio_self hl).compare hn hR
  obtain ⟨i,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    (hu.and (hw.and (hm.and (hx.and (hj₀.and (hJ.and hl')))))).exists
  have h₉ := (h₆.trans_le h₇).trans h₈
  have hne := ceiling_pos h.centred h.unit γ₀ h₉
  have hs := (h₅.trans (moment_jensen calibrated f h₆ (h₇.trans h₈.le))).trans
    (h₃ d B hd.le hB.le h₂ h₄)
  have heq : G*d+c/(4*B)*B = c/2 := by unfold d; field_simp; ring
  rw [heq] at hs
  exact (not_lt_of_ge (le_of_mul_le_mul_right hs hne)) (half_lt_self hc)

end Quench.Potts.Three.Magnetic
end
