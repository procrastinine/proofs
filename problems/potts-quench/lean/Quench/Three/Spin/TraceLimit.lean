module

public import Quench.Three.Spin.PairCells
public import Quench.Three.Spin.AxisBound
public import Quench.Three.Characters.ThermalLimit

/-!
# Passing the microscopic two-spin trace to the infinite table

The joint spectral windows cover every fixed interval of scaled
energies. Bounds at positive arc lengths control the complement.
This argument applies to phases and to any restriction of the spin
matrix elements dominated by the same axial trace.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {n s t k : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {x y θ ε : ℝ} {w : Weights}

theorem charge_sum {m : ℕ} [NeZero m] {T : RowSpectrum Colour m}
    (h : T.Orthonormal) (f : Colour → ℝ) (a : ℝ) (s t : ℕ) :
    ∑ q, charge T f a s t q = SpinTorus.axis normalization f m t s / a := by
  simp only [charge,← Finset.sum_div,h.strength_sum calibrated]

variable (hn : Tendsto n l atTop) (ho : ∀ i, (S i).Orthonormal)
  (hA : ∀ᶠ i in l, 0 < A i) (ha : AxisBound l normalization f n A)
  (hs : Tendsto (fun i => (s i:ℝ)/n i) l (𝓝 x)) (hx : 0 < x)
  (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 y)) (hy : 0 < y)

include ho hA ha hs hx ht hy

theorem charge_uniform :
    ∃ M : ℝ, ∀ᶠ i in l, ∑ q, charge (S i) f (A i) (s i) (t i) q ≤ M := by
  have hr : 0 < min x y / 2 := by positivity
  have h₁ : min x y / 2 < x := by linarith [min_le_left x y]
  have h₂ : min x y / 2 < y := by linarith [min_le_right x y]
  obtain ⟨M,_,hM⟩ := ha _ (x+y+1) hr (by positivity)
  refine ⟨M,?_⟩
  filter_upwards [hA,hM,hs.eventually (lt_mem_nhds h₁),ht.eventually (lt_mem_nhds h₂),
    (hs.add ht).eventually (gt_mem_nhds (show x+y < x+y+1 by linarith))]
    with i hi hm h₃ h₄ h₅
  have hn' : 0 < (n i:ℝ) := by exact_mod_cast NeZero.pos _
  rw [charge_sum (ho i),div_le_iff₀ hi]
  rw [← add_div,div_lt_iff₀ hn'] at h₅
  exact hm _ _ ((le_div_iff₀ hn').mp h₄.le) ((le_div_iff₀ hn').mp h₃.le) (by linarith)

include hn

theorem charge_residual (hε : 0 < ε) :
    ∃ F : Finset (Label × Label), ∀ᶠ i in l,
      ∑ q ∈ (F.biUnion (cell (S i)))ᶜ, charge (S i) f (A i) (s i) (t i) q ≤ ε := by
  obtain ⟨R,hR⟩ := ha.tails calibrated hn ht hy hs hx hε
  obtain ⟨G,hG⟩ := low_covered R
  refine ⟨G ×ˢ G,?_⟩
  filter_upwards [hA,hR,hn.eventually hG] with i hi hr hg
  simp only [charge,← Finset.sum_div,div_le_iff₀ hi]
  refine hr (S i) (ho i) _ ?_
  intro q hq
  by_contra! h
  obtain ⟨a,ha,h₁⟩ := mem_biUnion.mp (hg (S i) q.1 h.1.le)
  obtain ⟨b,hb,h₂⟩ := mem_biUnion.mp (hg (S i) q.2 h.2.le)
  exact mem_compl.mp hq (mem_biUnion.mpr
    ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_product.mpr ⟨h₁,h₂⟩⟩)

variable [l.NeBot]

theorem packed_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (g : ∀ i, PairIndex (n i) → E) (u : Label × Label → E)
    (hg : ∀ᶠ i in l, ∀ p, ‖g i p‖ ≤ charge (S i) f (A i) (s i) (t i) p)
    (hu : ∀ p, Tendsto (fun i => ∑ q ∈ cell (S i) p, g i q) l (𝓝 (u p))) :
    Summable u ∧ Tendsto (fun i => ∑ q, g i q) l (𝓝 (∑' p, u p)) := by
  obtain ⟨M,hM⟩ := charge_uniform ho hA ha hs hx ht hy
  refine sum_of_phased_windows (s := fun i => cell (S i)) (fun i => cell_disjoint _) hu
    ⟨M,?_⟩ (fun ε hε => ?_)
  · filter_upwards [hg,hM] with i hi hm
    exact (sum_le_sum fun p _ => hi p).trans hm
  obtain ⟨F,hF⟩ := charge_residual hn ho hA ha hs hx ht hy hε
  refine ⟨F,?_⟩
  filter_upwards [hg,hF] with i hi hf
  exact (sum_le_sum fun p _ => hi p).trans hf

variable (h : HasTable l S f A w)
include h

theorem HasTable.trace_limit :
    Summable (fun p => w p * (exp (-(x*p.1.rate)) * exp (-(y*p.2.rate)))) ∧
      Tendsto (fun i => SpinTorus.axis normalization f (n i) (t i) (s i) / A i) l
        (𝓝 (∑' p, w p * (exp (-(x*p.1.rate)) * exp (-(y*p.2.rate))))) := by
  have hv := packed_limit hn ho hA ha hs hx ht hy
    (fun i => charge (S i) f (A i) (s i) (t i)) _
    (hA.mono fun i hi p => (Real.norm_of_nonneg (charge_nonneg (S i) f hi _ _ p)).le)
    (h.charge_limit hA hn hs hx ht hy)
  exact ⟨hv.1,hv.2.congr fun i => charge_sum (ho i) _ _ _ _⟩

theorem HasTable.angular_limit
    (hk : Tendsto (fun i => (k i:ℝ)/n i) l (𝓝 (θ/(2*π)))) :
    Summable (fun p => (w p:ℂ) * bareWave x y θ p) ∧
      Tendsto (fun i => ∑ q, signal (S i) f (A i) (s i) (t i) (k i) q) l
        (𝓝 (∑' p, (w p:ℂ) * bareWave x y θ p)) :=
  packed_limit hn ho hA ha hs hx ht hy
    (fun i => signal (S i) f (A i) (s i) (t i) (k i)) _
    (hA.mono fun i hi p => (signal_norm (S i) f hi _ _ _ p).le)
    (h.signal_limit hA hn hs hx ht hy hk)

end Quench.Potts.Three.Magnetic
