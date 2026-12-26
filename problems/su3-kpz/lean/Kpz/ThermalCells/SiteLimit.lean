import Kpz.ThermalCells.SitePair

/-!
# Correlations in physical units

For each fixed time and physical displacement the periodic pair has
the same limit for every choice of the origin slot and every
sufficiently large cell size. No rescaling of distance or time is needed.
-/

noncomputable section
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator Kronecker Fin.CommRing

namespace Kpz.Yangian.RationalSquare

open Cells Periodic Equilibrium.Offset

variable {N d m n L : ℕ} [NeZero d] [NeZero m] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)


def slotKernel (X W : One d) (t : ℝ) (x : ℤ) (i : Fin m) :=
  ⟪(Q.cellLimit hc β).form.embed (spinDensity (inside i X)),
    (Q.cellLimit hc β).form.T (carry i x) ((Q.cellLimit hc β).form.U t
      ((Q.cellLimit hc β).form.embed (spinDensity (inside (slot i x) W))))⟫_ℂ

theorem site_field_limit (q : One d) (μ : ℝ) {f : One (d^m)}
    (g : GibbsLimit (Q.cellEnergy hc) β f) (hf : f = μ • cellSpin q m)
    {X W : One d} (hx : Xᴴ = X) (hw : Wᴴ = W) (t : ℝ) (x : ℤ) (i : Fin m) :
    Tendsto (fun L => Q.siteFieldRing c q X W β μ t x (m*L)) atTop
      (𝓝 ⟪g.form.embed (spinDensity (inside i X)),
        g.form.T (carry i x) (g.form.U t
          (g.form.embed (spinDensity (inside (slot i x) W))))⟫_ℂ) := by
  subst f
  have he := tendsto_fieldRingAt (hh := (Q.localTerm (Nat.le_of_succ_le hc)).bond_herm)
    g (slotProbe i X) (slotProbe (slot i x) W)
    (slotProbe_star _ hx) (slotProbe_star _ hw) t (carry i x)
  simp only [GibbsLimit.bondPair, slotProbe_density] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 4, eventually_gt_atTop (2*(carry i x).natAbs)]
    with L hL h
  let _ : NeZero L := ⟨by omega⟩
  exact (Q.siteFieldRing_cells (Nat.le_of_succ_le hc) hL q X W β μ t x i h).symm

theorem site_limit {X W : One d} (hx : Xᴴ = X) (hw : Wᴴ = W) (t : ℝ) (x : ℤ) (i : Fin m) :
    Tendsto (fun L => Q.siteRing c X W β t x (m*L)) atTop
      (𝓝 (Q.slotKernel hc β X W t x i)) := by
  have he := Q.site_field_limit hc β 0 0 (Q.cellLimit hc β) (by rw [zero_smul]) hx hw t x i
  simpa only [siteFieldRing_zero,slotKernel] using he

theorem origin_independent {X W : One d} (hx : Xᴴ = X) (hw : Wᴴ = W)
    (t : ℝ) (x : ℤ) (i j : Fin m) :
    Q.slotKernel hc β X W t x i = Q.slotKernel hc β X W t x j :=
  tendsto_nhds_unique (Q.site_limit hc β hx hw t x i) (Q.site_limit hc β hx hw t x j)

variable (hv : V.act v ≠ 0)

theorem spin_kernel (t : ℝ) (x : ℤ) (i : Fin m) :
    (Q.physicalCharge hc v β hv).correlation.C t x =
      (Q.slotKernel hc β (V.act v) (V.act v) t x i).re := by
  rw [Q.physical_pair]
  change (∑ j, (Q.slotKernel hc β (V.act v) (V.act v) t x j).re) / m = _
  have he (j) := Q.origin_independent hc β (V.act_herm v) (V.act_herm v) t x j i
  rw [Finset.sum_congr rfl (fun j _ => congrArg Complex.re (he j)),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem spin_limit (t : ℝ) (x : ℤ) :
    Tendsto (fun L => (Q.siteRing c (V.act v) (V.act v) β t x (m*L)).re) atTop
      (𝓝 ((Q.physicalCharge hc v β hv).correlation.C t x)) := by
  rw [Q.spin_kernel hc v β hv t x 0]
  exact (Complex.continuous_re.tendsto _).comp
    (Q.site_limit hc β (V.act_herm v) (V.act_herm v) t x 0)

theorem spin_factorial (t : ℝ) (x : ℤ) :
    Tendsto (fun L : ℕ => (Q.siteRing c (V.act v) (V.act v) β t x L.factorial).re) atTop
      (𝓝 ((Q.physicalCharge hc v β hv).correlation.C t x)) :=
  factorial_subsequence (f := fun L => (Q.siteRing c (V.act v) (V.act v) β t x L).re)
    (Q.spin_limit hc v β hv t x)

theorem cell_independent [NeZero n] (hc' : width c + 1 ≤ n) :
    (Q.physicalCharge hc v β hv).correlation =
      (Q.physicalCharge hc' v β hv).correlation := by
  have he : (Q.physicalCharge hc v β hv).correlation.C =
      (Q.physicalCharge hc' v β hv).correlation.C := by
    funext t x
    exact tendsto_nhds_unique (Q.spin_factorial hc v β hv t x) (Q.spin_factorial hc' v β hv t x)
  generalize (Q.physicalCharge hc v β hv).correlation = A at *
  generalize (Q.physicalCharge hc' v β hv).correlation = B at *
  cases A
  cases B
  simpa using he

end Kpz.Yangian.RationalSquare
