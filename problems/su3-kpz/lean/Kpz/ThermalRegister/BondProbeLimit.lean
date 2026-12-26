import Kpz.ThermalCells.SiteLimit
import Kpz.ThermalTransport.Canonical
import Kpz.ThermalRegister.ChargeSpectra

/-!
# Equality of spectra from periodic measurements

For a nearest-neighbor Hamiltonian one can read the spin kernel
directly from large rings. For a finite-range flow one uses the
average over origin sites in a cell. Agreement of the measurements
at large lengths then identifies the entire spectrum, including
the zero-momentum current, in the original lattice coordinates.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Kronecker Fin.CommRing

namespace Kpz.Yangian

open Cells Periodic

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {h : Two d} {β t : ℝ} {c : Flows} {v y : Fin N → ℝ}

namespace Periodic

lemma tendsto_ring_spin (he : η.h = toCfg h) (hh : hᴴ = h)
    (g : GibbsLimit η β) {q : One d} (hq : qᴴ = q) (t : ℝ) (x : ℤ) :
    Tendsto (ringAt h (q ⊗ₖ 1) (q ⊗ₖ 1) β t x) atTop
      (𝓝 ⟪g.form.embed (spinDensity q),g.form.T x (g.form.U t (g.form.embed (spinDensity q)))⟫_ℂ) := by
  let f := GibbsLimit.canonical (openBond hh) β
  let X : Two d := q ⊗ₖ 1
  have hx : Xᴴ = X := by rw [show X = q ⊗ₖ (1:One d) from rfl,
    conjTranspose_kronecker,conjTranspose_one,hq]
  have hb : bondDensity X = spinDensity q := bondMap_left q
  have hfg : f.bondPair X X t x = g.bondPair X X t x := by
    apply tendsto_nhds_unique (f.tendsto_bondPair X X t x)
    refine (g.tendsto_bondPair X X t x).congr' (Eventually.of_forall fun n => ?_)
    have hH : chainH η n = chainH (openBond hh) n := by
      simp only [chainH,Bond.HZ,Bond.bondF,he,openBond,Bond.ofHerm]
    simp only [openPair,hH]
  have hr := tendsto_ringAt f X X hx hx t x
  rw [hfg,GibbsLimit.bondPair,hb] at hr
  exact hr

end Periodic

namespace RationalSquare

variable [NeZero m] (Q : RationalSquare V) (hc : width c + 1 ≤ m)

lemma physical_kernel (β : ℝ) (hv : V.act v ≠ 0) (t : ℝ) (x : ℤ) (i : Fin m) :
    let A := Q.physicalCharge hc v β hv
    let E := (Q.cellLimit hc β).equilibrium.induced m
    ⟪A.q,E.T x (E.U t A.q)⟫_ℂ = Q.slotKernel hc β (V.act v) (V.act v) t x i := by
  let u := fun j : Fin m => (Q.cellLimit hc β).form.embed (spinDensity (inside j (V.act v)))
  let E := (Q.cellLimit hc β).equilibrium
  change ⟪Equilibrium.averaged u,(E.induced m).T x
    ((E.induced m).U t (Equilibrium.averaged u))⟫_ℂ = _
  rw [E.averaged_pair]
  change (∑ j : Fin m, Q.slotKernel hc β (V.act v) (V.act v) t x j) / (m:ℂ) = _
  have he (j) := Q.origin_independent hc β (V.act_herm v) (V.act_herm v) t x j i
  rw [sum_congr rfl (fun j _ => he j),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem pair_eq_of_ring (he : η.h = toCfg h) (hh : hᴴ = h)
    (g : GibbsLimit η β) (hv : V.act v ≠ 0) (hs : η.Conserves (V.act v))
    (hp : 0 < g.susceptibility (V.act v))
    (hr : ∀ (t : ℝ) (x : ℤ), ∀ᶠ L in atTop,
      ringAt h (V.act v ⊗ₖ 1) (V.act v ⊗ₖ 1) β t x L =
        Q.siteRing c (V.act v) (V.act v) β t x L) :
    ∀ (t : ℝ) (x : ℤ),
      let A := g.charge (V.act v) hs hp
      let B := Q.physicalCharge hc v β hv
      let E := (Q.cellLimit hc β).equilibrium.induced m
      ⟪A.q,g.equilibrium.T x (g.equilibrium.U t A.q)⟫_ℂ = ⟪B.q,E.T x (E.U t B.q)⟫_ℂ := by
  intro t x
  have hm : Tendsto (fun L : ℕ => m*L) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_left L (NeZero.pos m)) tendsto_id
  have hl := ((tendsto_ring_spin he hh g (V.act_herm v) t x).congr' (hr t x)).comp hm
  exact (tendsto_nhds_unique hl (Q.site_limit hc β (V.act_herm v) (V.act_herm v) t x 0)).trans
    (Q.physical_kernel hc β hv t x 0).symm

theorem spectrum_eq_of_ring (he : η.h = toCfg h) (hh : hᴴ = h)
    (g : GibbsLimit η β) (hv : V.act v ≠ 0) (hs : η.Conserves (V.act v))
    (hp : 0 < g.susceptibility (V.act v))
    (hr : ∀ (t : ℝ) (x : ℤ), ∀ᶠ L in atTop,
      ringAt h (V.act v ⊗ₖ 1) (V.act v ⊗ₖ 1) β t x L =
        Q.siteRing c (V.act v) (V.act v) β t x L) :
    (g.charge (V.act v) hs hp).spectrum = (Q.physicalCharge hc v β hv).spectrum := by
  exact Charge.spectrum_eq_of_pair (Q.pair_eq_of_ring hc he hh g hv hs hp hr)

end RationalSquare
end Kpz.Yangian
