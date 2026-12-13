module

public import Quench.Three.Contact.Anchor

/-!
# A uniform lower bound on the first magnetic matrix element

A larger square can be chosen for each circumference. Once the running
bound is comparable with the spin average at every large size, the same
aspect forces a positive magnetic amplitude at every circumference.
The argument allows any orthonormal joint eigenbasis.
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

variable {R a₀ K : ℝ}

theorem Anchored.primary (h : Anchored f c R a₀) (hr : Reference f γ₀ ζ₀)
    (ha : 0 < a₀) [∀ i, NeZero (L i)]
    (hl : Tendsto L l atTop) (hn : Ratio l N L R)
    (hm : ∀ᶠ i in l, c * ceiling f γ₀ (N i) ≤ meanSpin normalization f (N i)) :
    ∀ᶠ i in l, ∀ S : RowSpectrum Colour (L i), S.Orthonormal →
      a₀/2 ≤ table S f (ceiling f γ₀ (L i)) (origin,⟨2,0,0⟩) := by
  classical
  let P (i : ι) (S : RowSpectrum Colour (L i)) :=
    a₀/2 ≤ table S f (ceiling f γ₀ (L i)) (origin,⟨2,0,0⟩)
  have hx (i : ι) : ∃ S : RowSpectrum Colour (L i), S.Orthonormal ∧
      (P i S → ∀ T : RowSpectrum Colour (L i), T.Orthonormal → P i T) := by
    by_cases hb : ∃ S : RowSpectrum Colour (L i), S.Orthonormal ∧ ¬ P i S
    · obtain ⟨S,hS,hs⟩ := hb
      exact ⟨S,hS,fun hh => (hs hh).elim⟩
    obtain ⟨S,hS,_⟩ := exists_orthonormal Colour (L i) (finRotate 3)
    exact ⟨S,hS,fun _ T hT => by_contra fun hh => hb ⟨T,hT,hh⟩⟩
  obtain ⟨S,hS⟩ := Classical.axiomOfChoice hx
  have ho := fun i => (hS i).1
  apply contact_eventually
  intro v hv
  obtain ⟨w,a,ht,hw,ha',hp⟩ := reference_table hr (by norm_num) (hl.mono_left hv) ho
  have h₁ := h (hl.mono_left hv) (Tendsto.mono_left hn hv) (hm.filter_mono hv) ho ht hp ha'
  have h₂ : a₀/2 < w 0 (origin,⟨2,0,0⟩) := by
    rw [hw.primary hp]
    exact (half_lt_self ha).trans_le h₁
  filter_upwards [(ht _).eventually (lt_mem_nhds h₂)] with i hi
  exact (hS i).2 hi.le

theorem primary_lower (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hK : 0 < K) (hu : ∀ᶠ n : ℕ in atTop, ceiling f γ₀ n ≤ K * meanSpin normalization f n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      S.Orthonormal → c ≤ table S f (ceiling f γ₀ n) (origin,⟨2,0,0⟩) := by
  have h := spin_reference hf hv
  obtain ⟨R,a₀,hR,ha,hs⟩ := choose_start h (show 0 < 1/K by positivity)
  obtain ⟨L,hL,he⟩ := always_positive (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
  let := hL
  have hl := tendsto_id.congr' he.symm
  have hr := zero_lt_one.trans hR
  have hn := Contact.width_large hl hr
  have hm : ∀ᶠ i in atTop, 1/K * ceiling f γ₀ (Contact.width R (L i)) ≤
      meanSpin normalization f (Contact.width R (L i)) := by
    filter_upwards [hn.eventually hu] with i hi
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hK,mul_comm _ K]
    exact hi
  refine ⟨a₀/2,half_pos ha,?_⟩
  filter_upwards [hs.primary h ha hl (Contact.width_ratio hl hr) hm,he] with i hi he'
  change L i = i at he'
  rw [← he']
  intro _
  exact hi

theorem HasTable.primary_pos {ι : Type*} {l : Filter ι} [l.NeBot]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {w : Weights}
    (ht : HasTable l S f (fun i => ceiling f γ₀ (N i)) w)
    (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hK : 0 < K) (hu : ∀ᶠ n : ℕ in atTop, ceiling f γ₀ n ≤ K * meanSpin normalization f n)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal) :
    0 < w (origin,⟨2,0,0⟩) := by
  obtain ⟨c,hc,hh⟩ := primary_lower hf hv hK hu
  exact hc.trans_le (ge_of_tendsto (ht _) ((hn.eventually hh).mono fun i hi => hi (S i) (ho i)))

end Quench.Potts.Three.Magnetic
end
