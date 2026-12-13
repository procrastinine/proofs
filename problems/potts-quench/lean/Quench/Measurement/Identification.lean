module

public import Quench.Measurement.VaryingSource
public import Mathlib.Analysis.Convex.Continuous

/-!
# Identifying preparations from their local means

A convex pressure can be infinite in the thermodynamic limit. Only
differences caused by a local insertion are assumed to converge. A
zero-cost direction of its centred limit remains a zero-cost direction
after any common local change of the two backgrounds.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Identification


variable {ι : Type*}

private theorem constant_le {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ Set.univ F)
    (hz : ∀ a, F (a, 0) = 0) (a b c : ℝ) : F (a,b) ≤ F (c,b) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] (1:ℝ)) (𝓝 1) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => t * F (c, b / t)) (𝓝[<] (1:ℝ)) (𝓝 (F (c,b))) := by
    have hf : Continuous F := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
    have hb : Tendsto (fun t : ℝ => (c, b / t)) (𝓝[<] (1:ℝ)) (𝓝 (c,b)) := by
      simpa using (tendsto_const_nhds (x := c)).prodMk_nhds
        ((tendsto_const_nhds (x := b)).div ht one_ne_zero)
    simpa using ht.mul (hf.continuousAt.tendsto.comp hb)
  apply ge_of_tendsto hlim
  filter_upwards [ht.eventually (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht0 ht1
  change t < 1 at ht1
  have h := hc.2 (Set.mem_univ (c,b/t)) (Set.mem_univ ((a - t * c) / (1-t), (0:ℝ)))
    ht0.le (sub_nonneg.mpr ht1.le) (by ring)
  have e : t • (c,b/t) + (1-t) • ((a-t*c)/(1-t),(0:ℝ)) = (a,b) := by
    ext <;> simp [mul_div_cancel₀ _ (sub_pos.mpr ht1).ne', mul_div_cancel₀ _ ht0.ne']
  rw [e, hz] at h
  simpa using h

theorem convex_rigidity {F : ℝ × ℝ → ℝ} (hc : ConvexOn ℝ Set.univ F)
    (hz : ∀ a, F (a, 0) = 0) (a b c : ℝ) : F (a,b) = F (c,b) :=
  le_antisymm (constant_le hc hz a b c) (constant_le hc hz c b a)

/-- Both terms are local changes, with b the strength of a fixed extra
source. The much larger spatial cutoff of the original difference has
strength a. Only the difference between b and zero has a prescribed limit. -/
structure LocalChange {s : Segment ι} {K : ι → ι → ℝ} {u : Exhaustion ι K}
    (p : Preparation s u) (F : ℝ × ℝ → ℝ) where
  joint : ℕ → ℝ × ℝ → ℝ
  convex : ∀ n, ConvexOn ℝ Set.univ (joint n)
  base : ∀ n a, joint n (a,0) = p.pressure n a
  limit : ∀ a b, Tendsto (fun n => joint n (a,b) - joint n (a,0)) atTop (𝓝 (F (a,b)))

variable {s : Segment ι} {K : ι → ι → ℝ} {u : Exhaustion ι K}
  {p : Preparation s u}

theorem LocalChange.invariant {F : ℝ × ℝ → ℝ} (g : LocalChange p F)
    (hk : ∀ i j, |s.H 1 i j| ≤ K i j) (he : ∀ i, s.read i 1 = s.read i 0)
    (a b c : ℝ) : F (a,b) = F (c,b) := by
  have hlim (x : ℝ × ℝ) : Tendsto (fun n => g.joint n x) atTop (𝓝 (F x)) := by
    rcases x with ⟨x,y⟩
    simpa only [g.base, sub_add_cancel, add_zero] using
      (g.limit x y).add (p.flat hk he x)
  have hc : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    exact le_of_tendsto_of_tendsto (hlim _)
      (((hlim x).const_mul a).add ((hlim y).const_mul b))
      (Eventually.of_forall fun n => (g.convex n).2 hx hy ha hb hab)
  have hz (x : ℝ) : F (x, 0) = 0 := by
    have h := g.limit x 0
    simp only [sub_self] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  exact convex_rigidity hc hz a b c


/-- For a fixed detector, Vₖ is a common local perturbation cancelling
more and more of the background. At b we insert Vₖ plus b times the
detector. The limiting detector reading is in the reference background
with the original difference at strength a. -/
structure ReferenceTest (p : Preparation s u) (susceptibility : ℝ) where
  pressure : ℕ → ℝ → ℝ → ℝ
  change : ∀ (k : ℕ) (b : ℝ), ∃ F, Nonempty (LocalChange p F) ∧
    ∀ a, pressure k a b = F (a,1)
  reading : ℕ → ℝ → ℝ
  measured : ∀ k a, HasDerivAt (pressure k a) (reading k a) 0
  reference : ℝ → ℝ
  locality : ∀ a, Tendsto (fun k => reading k a) atTop (𝓝 (reference a))
  response : HasDerivAt reference susceptibility 0

theorem ReferenceTest.vanishes {χ : ℝ} (t : ReferenceTest p χ)
    (hk : ∀ i j, |s.H 1 i j| ≤ K i j) (he : ∀ i, s.read i 1 = s.read i 0) :
    χ = 0 := by
  have hsame (k : ℕ) (a : ℝ) : t.pressure k a = t.pressure k 0 := by
    funext b
    obtain ⟨F,⟨g⟩,h⟩ := t.change k b
    rw [h, h, g.invariant hk he a 1 0]
  have hreading (k : ℕ) (a : ℝ) : t.reading k a = t.reading k 0 := by
    have hh := t.measured k a
    rw [hsame] at hh
    exact hh.unique (t.measured k 0)
  have href : t.reference = fun _ => t.reference 0 := by
    funext a
    have hh := t.locality a
    simp_rw [hreading _ a] at hh
    exact tendsto_nhds_unique hh (t.locality 0)
  have hh := t.response
  rw [href] at hh
  exact hh.unique (hasDerivAt_const _ _)

/-- Two fixed preparations are identical if their endpoint readings agree
and the susceptibility in a single reference state separates the sources.
The cells, the sources, and the class of reference detectors are arbitrary. -/
theorem identify {α σ : Type*} {x y : α} (p : Preparation s u)
    (hk : ∀ i j, |s.H 1 i j| ≤ K i j) (χ : σ → ℝ)
    (test : ∀ v, Nonempty (ReferenceTest p (χ v)))
    (separate : (∀ v, χ v = 0) → x = y)
    (agree : ∀ i, s.read i 1 = s.read i 0) : x = y := by
  refine separate fun v => ?_
  obtain ⟨t⟩ := test v
  exact t.vanishes hk agree

end Quench.Identification
