module

public import Quench.Three.Spin.Tables
public import Quench.Three.Characters.SpinSelection

/-!
# Compactness of squared spin matrix elements

Uniform estimates on low-energy blocks give simultaneous weak limits
of all the spin weights. In particular their total mass on the
vacuum row grows more slowly than the square of the energy cutoff.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ u T r B : ℝ} {ι : Type*}
  {l : Filter ι} {N n : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {w : Weights}

structure Reference (f : Colour → ℝ) (γ ζ : ℝ) : Prop where
  centred : (∑ i, f i) = 0
  unit : spinVariance f = 1
  record_exp : 1 < γ
  decay_exp : 4*π/15 < ζ
  subcritical : ζ+γ ≤ 2

theorem Reference.positive (h : Reference f γ ζ) : 0 ≤ ζ+γ := by
  linarith [h.record_exp,h.decay_exp,pi_pos]

def HasTable (l : Filter ι) (S : ∀ i, RowSpectrum Colour (n i)) (f : Colour → ℝ)
    (A : ι → ℝ) (w : Weights) : Prop :=
  ∀ p, Tendsto (fun i => table (S i) f (A i) p) l (𝓝 (w p))

structure Blocks (l : Filter ι) (S : ∀ i, RowSpectrum Colour (n i)) (f : Colour → ℝ)
    (A : ι → ℝ) (T u : ℝ) : Prop where
  pos : 0 < T
  growth : 0 ≤ u
  amplitude : ∀ᶠ i in l, 0 < A i
  bound : ∀ᶠ i in l, ∀ K H : ℝ, 1 ≤ K → 1 ≤ H →
    (S i).MatrixBound f ell K H u (T * exp (T/1 + 1*K) * A i)

theorem Reference.blocks (h : Reference f γ ζ)
    (hN : Tendsto N l atTop) (hr : 0 < r) (hB : 0 < B)
    (hr' : ∀ᶠ i in l, r*N i ≤ n i) (hB' : ∀ᶠ i in l, (n i:ℝ) ≤ B*N i)
    (ho : ∀ i, (S i).Orthonormal) :
    ∃ T, Blocks l S f (fun i => ceiling f γ (N i)) T (ζ+γ) := by
  obtain ⟨T,hT,ht⟩ := ceiling_matrix h.record_exp h.decay_exp h.subcritical hr hB
  have hp := hN.eventually (eventually_gt_atTop 0)
  refine ⟨T,hT,h.positive,hp.mono fun i hi => ceiling_pos h.centred h.unit γ hi,?_⟩
  filter_upwards [hp,hr',hB'] with i hi hl hu
  exact fun K H hK hH => ht f h.centred h.unit _ hi _ hl hu (S i) (ho i) K H 1 hK hH one_pos le_rfl

theorem Blocks.bounded (h : Blocks l S f A T u) (p : Label × Label) :
    ∀ᶠ i in l, table (S i) f (A i) p ∈ Set.Icc 0 (blockBound T u (energy p.1) (energy p.2)) := by
  filter_upwards [h.amplitude,h.bound] with i hi h'
  refine ⟨table_nonneg _ f hi p,?_⟩
  have hm := h' _ _ (le_add_of_nonneg_left (energy_nonneg p.1))
    (le_add_of_nonneg_left (energy_nonneg p.2))
  simpa using table_bound (S i) hi h.pos h.growth (energy_nonneg p.2)
    hm {p.1} {p.2} (by simp) (by simp)

theorem Blocks.compact {v : Ultrafilter ι} (h : Blocks v S f A T u) :
    ∃ w, HasTable v S f A w := by
  unfold HasTable
  apply Classical.axiomOfChoice (r := fun p x => Tendsto (fun i => table (S i) f (A i) p) v (𝓝 x))
  intro p
  let g := fun i => table (S i) f (A i) p
  have hg : (↑(v.map g) : Filter ℝ) ≤ 𝓟 (Set.Icc 0
      (blockBound T u (energy p.1) (energy p.2))) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact h.bounded p
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ hg
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

variable [l.NeBot] (h : HasTable l S f A w)
include h

theorem HasTable.nonneg (hA : ∀ᶠ i in l, 0 < A i) (p : Label × Label) :
    0 ≤ w p := ge_of_tendsto (h p) (hA.mono fun _ hi => table_nonneg _ _ hi p)

theorem HasTable.symmetric (a b : Label) : w (a,b) = w (b,a) := by
  refine tendsto_nhds_unique ((h (a,b)).congr' ?_) (h (b,a))
  exact Eventually.of_forall fun i => table_symmetric _ _ _ _ _

theorem HasTable.vacuum (b : Blocks l S f A T u) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      ∀ s : Finset Label, (∀ a ∈ s, energy a ≤ H) →
        ∑ a ∈ s, w (origin,a) ≤ C * (1+H)^u := by
  have hp := b.pos
  refine ⟨T * exp (T+1) * 2^u,by positivity,fun H hH s hs => ?_⟩
  have h₀ := zero_le_one.trans hH
  have hc : (∑ a ∈ s, w (origin,a)) ≤ blockBound T u 0 H := by
    refine le_of_tendsto (tendsto_finsetSum s fun a _ => h (origin,a)) ?_
    filter_upwards [b.amplitude,b.bound] with i hi h'
    have hm := h' (0+1) (H+1) (by simp) (by linarith)
    simpa only [sum_singleton] using
      table_bound (S i) hi hp b.growth h₀ hm {origin} s (by simp [energy_origin]) hs
  refine hc.trans ?_
  rw [blockBound,zero_add,mul_assoc _ ((2:ℝ)^u),← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
    (by linarith) b.growth) (by positivity)

theorem HasTable.neutral (hn : Tendsto n l atTop) (hf : ∑ i, f i = 0)
    (a b : Label) (ha : a.Neutral) (hb : b.Neutral) : w (a,b) = 0 := by
  refine tendsto_nhds_unique (h (a,b)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hn.eventually (neutral_pair a b ha hb f hf)] with i hi
  unfold table
  dsimp only
  rw [sum_eq_zero (fun x hx => sum_eq_zero fun y hy => by
    rw [hi (S i) x hx y hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]),zero_div]

end Quench.Potts.Three.Magnetic
