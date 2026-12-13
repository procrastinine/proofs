module

public import Quench.Three.Spin.DampedTables

/-!
# Limiting trace data from the microscopic three-state spin

A table on any unbounded sequence of rings normalized by a comparable
reference square extends to all integer multiples of the circumference.
The extension has a common normalization, the exact exchange identity,
and a uniform exponential bound on the damped sums.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {N n : ι → ℕ} [∀ i, NeZero (n i)]
  {f : Colour → ℝ} {S : ∀ i, RowSpectrum Colour (n i)}
  {γ ζ r B : ℝ} {w : Weights}

omit [∀ i, NeZero (n i)] in
theorem stretch_low (j : ℕ) (hr' : ∀ᶠ i in l, r*N i ≤ n i) :
    ∀ᶠ i in l, r*N i ≤ stretch j (n i) :=
  hr'.mono fun _ hi => hi.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))

omit [∀ i, NeZero (n i)] in
theorem stretch_high (j : ℕ) (hB' : ∀ᶠ i in l, (n i:ℝ) ≤ B*N i) :
    ∀ᶠ i in l, (stretch j (n i):ℝ) ≤ ((j+1)*B)*N i := by
  filter_upwards [hB'] with i hi
  rw [stretch_cast,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

variable (h : Reference f γ ζ) (hN : Tendsto N l atTop)
  (hr : 0 < r) (hB : 0 < B)
  (hr' : ∀ᶠ i in l, r*N i ≤ n i) (hB' : ∀ᶠ i in l, (n i:ℝ) ≤ B*N i)

include h hN hr hB hr' hB'

theorem Reference.damped [l.NeBot] (hn : Tendsto n l atTop)
    (T : ∀ j i, RowSpectrum Colour (stretch j (n i))) (ho : ∀ j i, (T j i).Orthonormal)
    (W : ℕ → Weights) (hw : ∀ j, HasTable l (T j) f (fun i => ceiling f γ (N i)) (W j))
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Summable (damping (W j) (a/(j+1))) ∧
      (∑' p, damping (W j) (a/(j+1)) p) ≤ C * exp (C*j) := by
  obtain ⟨C,hC,hc⟩ := h.stretched_axis hN hr hB hr' hB'
    (show 0 < a/(2*π) by positivity)
  have hA := (hN.eventually (eventually_gt_atTop 0)).mono fun _ hi =>
    ceiling_pos h.centred h.unit γ hi
  refine ⟨C,hC,fun j => ?_⟩
  have ha' := h.axisBound hN hr (show 0 < ((j:ℝ)+1)*B by positivity)
    (stretch_low j hr') (stretch_high j hB')
  obtain ⟨t,ht,ht'⟩ := time_vertical j hn ha
  obtain ⟨hs,hl⟩ := (hw j).damping_limit (stretch_large j hn) (ho j) hA ha' ht'
    (by positivity)
  have hp : 0 ≤ ∑' p, damping (W j) (a/(j+1)) p :=
    tsum_nonneg fun p => mul_nonneg ((hw j).nonneg hA p) (exp_pos _).le
  refine ⟨hs,(le_mul_of_one_le_left hp (one_le_exp_iff.mpr (by positivity))).trans
    (le_of_tendsto hl ?_)⟩
  filter_upwards [hA,hc j t ht] with i hi hu
  exact (div_le_iff₀ hi).mpr hu

variable {v : Ultrafilter ι}

omit hN hr' hB' in
theorem Reference.compact
    (hN : Tendsto N v atTop) (hr' : ∀ᶠ i in v, r*N i ≤ n i)
    (hB' : ∀ᶠ i in v, (n i:ℝ) ≤ B*N i) (ho : ∀ i, (S i).Orthonormal) :
    ∃ w, HasTable v S f (fun i => ceiling f γ (N i)) w := by
  obtain ⟨_,hb⟩ := h.blocks hN hr hB hr' hB' ho
  exact hb.compact

omit hN hr' hB' in
theorem Reference.control
    (hN : Tendsto N v atTop) (hn : Tendsto n v atTop)
    (hr' : ∀ᶠ i in v, r*N i ≤ n i) (hB' : ∀ᶠ i in v, (n i:ℝ) ≤ B*N i)
    (ho : ∀ i, (S i).Orthonormal) (hw : HasTable v S f (fun i => ceiling f γ (N i)) w) :
    ∃ W : ℕ → Weights, W 0 = w ∧ Control W (ζ+γ) := by
  let A := fun i => ceiling f γ (N i)
  have ht (j : ℕ) : ∃ W : Weights, ∃ T : ∀ i, RowSpectrum Colour (stretch j (n i)),
      (j = 0 → W = w) ∧ (∀ i, (T i).Orthonormal) ∧ HasTable v T f A W := by
    by_cases hj : j = 0
    · subst j
      exact ⟨w,S,fun _ => rfl,ho,hw⟩
    have ht' (i : ι) : ∃ T : RowSpectrum Colour (stretch j (n i)), T.Orthonormal := by
      obtain ⟨T,hT,_⟩ := exists_orthonormal Colour (stretch j (n i)) (Equiv.refl _)
      exact ⟨T,hT⟩
    choose T hT using ht'
    obtain ⟨W,hW⟩ := h.compact hr (show 0 < ((j:ℝ)+1)*B by positivity) hN
      (stretch_low j hr') (stretch_high j hB') hT
    exact ⟨W,T,fun he => (hj he).elim,hT,hW⟩
  choose W T he hT hW using ht
  have h₀ := he 0 rfl
  obtain ⟨_,hb⟩ := h.blocks hN hr hB hr' hB' ho
  refine ⟨W,h₀,fun j => (hW j).nonneg hb.amplitude,fun j => (hW j).symmetric,?_,?_,
    h.damped hN hr hB hr' hB' hn T hT W hW,?_⟩
  · rw [h₀]
    exact fun a ha => hw.neutral hn h.centred origin a (.inl rfl) ha
  · rw [h₀]
    exact hw.vacuum hb
  intro j r' θ σ hr₁ hr₂ hθ hθ' hσ
  rw [h₀]
  exact hw.exchange j (hW j) hn ho (hT j) hb.amplitude (h.axisBound hN hr hB hr' hB')
    (h.axisBound hN hr (show 0 < ((j:ℝ)+1)*B by positivity)
      (stretch_low j hr') (stretch_high j hB')) hr₁ hr₂ hθ hθ' hσ

end Quench.Potts.Three.Magnetic
