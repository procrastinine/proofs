import Kpz.Ballistic.ScaledMean

/-!
# A nonzero limit of the polarization per unit width

It suffices to take a convergent subsequence. The trace lower bound
ensures that its limit has a strictly positive component along the
field, even if the field is on a wall of a Weyl chamber.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {n : ℕ → ℕ} [∀ s, NeZero (n s)] (A : ∀ s, Rep 𝔤 (Fin (n s)))

theorem gain (hp : p ≠ 0)
    (hg : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
      lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, n s ≤ (s+1)^k) :
    ∃ c B : ℝ, 0 < c ∧ ∀ᶠ s in atTop, ‖perWidth (singles A) p s‖ ≤ B ∧
      c ≤ p ⬝ᵥ perWidth (singles A) p s := by
  obtain ⟨lo,hi,hl,hg⟩ := hg
  have hpos : 0 < p ⬝ᵥ p := by simpa using dotProduct_self_star_pos_iff.mpr hp
  let C := (∑ b, |p b|) * Real.sqrt ((N:ℝ)*hi)
  have hc : 0 < C := by
    have hC : 0 ≤ C := by unfold C; positivity
    obtain ⟨s,hs,hs'⟩ := (hg.and (eventually_gt_atTop 0)).exists
    have ht := (mul_pos hpos hl).trans_le (scaled_lower A p hs' hs.1 hs.2)
    exact lt_of_le_of_ne hC (Ne.symm (right_ne_zero_of_mul ht.ne'))
  let c := (p ⬝ᵥ p) * lo / C / 2
  have hcp : 0 < c := by unfold c; positivity
  refine ⟨c,Real.sqrt ((N:ℝ)*hi),hcp,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0,(sublinear hn).eventually (gt_mem_nhds hcp)]
    with s hs hs' ht
  refine ⟨scaled_norm A p hs' hs.2,?_⟩
  have h := (div_le_iff₀ hc).mpr (scaled_lower A p hs' hs.1 hs.2)
  unfold c at ht ⊢
  linarith

theorem cluster (hp : p ≠ 0)
    (hg : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᶠ s : ℕ in atTop,
      lo*(s:ℝ)^2 ≤ (A s).cT ∧ (A s).cT ≤ hi*(s:ℝ)^2)
    (hn : ∃ k : ℕ, ∀ᶠ s in atTop, n s ≤ (s+1)^k) :
    ∃ w ∈ Drude.center 𝔤 p, 0 < p ⬝ᵥ w ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (perWidth (singles A) p ∘ φ) atTop (𝓝 w) := by
  obtain ⟨c,B,hc,hb⟩ := gain A hp hg hn
  obtain ⟨w,hw,hw',φ,hφ,_,ht⟩ := select (singles A) (P:=fun _ => True) (B:=B) (p:=p) hc
    ((hb.mono fun _ h => ⟨trivial,h⟩).frequently)
  exact ⟨w,hw,hw',φ,hφ,ht⟩

lemma singles_concentrated [NeZero d] (hv : V.cT ≠ 0) (φ : ℕ → ℕ) (p : Fin N → ℝ) :
    Concentrated (singles A) p φ := by
  intro q hq
  obtain ⟨C,hC,h⟩ := central_dev hv hq
  refine ⟨C,hC,.of_forall fun i => ?_⟩
  rw [Fintype.card_fin]
  exact h (A (φ i))

end Gaps
end Kpz.Ballistic
