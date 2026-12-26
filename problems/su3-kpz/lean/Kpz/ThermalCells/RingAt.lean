import Kpz.ThermalCells.SiteOffset
import Kpz.ThermalCells.ZeroWave

/-!
# Local correlations in periodic Gibbs states

For two arbitrary self-adjoint bond observables the comparison on
positive times yields a limit at every real time. For negative times
stationarity exchanges the two observables and reverses the displacement.
-/

noncomputable section
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport
open scoped ComplexConjugate Topology InnerProductSpace Matrix.Norms.L2Operator Kronecker Fin.CommRing

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} [NeZero d]
    {h : Two d} {hh : hᴴ = h} {β t : ℝ}


def ringAt (h X W : Two d) (β t : ℝ) (x : ℤ) (L : ℕ) : ℂ :=
  if hL : 4 ≤ L then
    let _ : NeZero L := ⟨by omega⟩
    ringPair hL h X W β t 0 (x:Fin L)
  else 0

omit [NeZero d] in
lemma ringAt_eq [NeZero L] (hL : 4 ≤ L) (X W : Two d) (x : ℤ) :
    ringAt h X W β t x L = ringPair hL h X W β t 0 (x:Fin L) := by
  rw [ringAt, dite_eq_left hL]

variable {f : One d}

def fieldRingAt (h X W : Two d) (β t : ℝ) (f : One d) (x : ℤ) (L : ℕ) : ℂ :=
  if hL : 4 ≤ L then
    let _ : NeZero L := ⟨by omega⟩
    fieldRingPair hL h X W β t f 0 (x:Fin L)
  else 0

omit [NeZero d] in
lemma fieldRingAt_eq [NeZero L] (hL : 4 ≤ L) (X W : Two d) (x : ℤ) :
    fieldRingAt h X W β t f x L = fieldRingPair hL h X W β t f 0 (x:Fin L) := by
  rw [fieldRingAt, dite_eq_left hL]

theorem tendsto_fieldRingAt_nonneg (G : GibbsLimit (openBond hh) β f)
    (X W : Two d) (hx : Xᴴ = X) (ht : 0 ≤ t) (x : ℤ) :
    Tendsto (fieldRingAt h X W β t f x) atTop (𝓝 (G.bondPair X W t x)) := by
  obtain ⟨D⟩ := Comparison.exists_comparison hh β
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one D.rate_positive.le D.rate_lt).const_mul
    (D.insideCost X W * D.ρ⁻¹)
  rw [mul_zero] at h₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h₀
  filter_upwards [eventually_ge_atTop 64, eventually_gt_atTop (2*x.natAbs),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (128 * speedFor D.K * t))] with n hn hxn hv
  obtain _ | n := n
  · omega
  have hl : 4 ≤ n+1 := by omega
  have hb := D.field_centered_error G X W hx hn (x:Fin (n+1)) ht (D.length hn hv)
  rw [separation_int hxn] at hb
  rw [fieldRingAt_eq hl, mul_assoc (D.insideCost X W)]
  exact hb.trans (mul_le_mul_of_nonneg_left (D.floor_rate _) (D.inside_nonneg X W))

lemma fieldRingAt_reverse (hh : hᴴ = h) (hf : (openBond hh).Conserves f) (hf' : fᴴ = f) {X W : Two d} (hx : Xᴴ = X) (hw : Wᴴ = W)
    (β t : ℝ) (x : ℤ) (L : ℕ) :
    conj (fieldRingAt h X W β t f x L) = fieldRingAt h W X β (-t) f (-x) L := by
  by_cases hl : 4 ≤ L
  · let _ : NeZero L := ⟨by omega⟩
    rw [fieldRingAt_eq hl, fieldRingAt_eq hl, fieldRingPair_add _ _ _ _ _ _ _ 0 (x:Fin L) (-(x:Fin L)),
      zero_add, add_neg_cancel, Int.cast_neg]
    let H := hamiltonian hl h
    have hH := hamiltonian_star hl hh
    have hT := ringEnergy_herm hl hh β hf'
    have hc : Commute (ringEnergy hl h β f) H :=
      ((Commute.refl H).smul_left β).sub_left (hamiltonian_charge hl ((open_conserves hh).mp hf)).symm
    have e := covariance_conj (ringEnergy hl h β f) (link hl X (-(x:Fin L))) (evo H t (link hl W 0)) 1 hT
    rw [← covariance_evo H (evo H t (link hl W 0)) _ 1 hH hc (-t), evo_evo,
      neg_add_cancel, evo_zero_time] at e
    simpa only [fieldRingPair,covariance,H,link_star hl hx,link_star hl hw] using e
  simp [fieldRingAt,hl]

theorem tendsto_fieldRingAt (G : GibbsLimit (openBond hh) β f)
    (X W : Two d) (hx : Xᴴ = X) (hw : Wᴴ = W) (t : ℝ) (x : ℤ) :
    Tendsto (fieldRingAt h X W β t f x) atTop (𝓝 (G.bondPair X W t x)) := by
  rcases le_total 0 t with ht|ht
  · exact tendsto_fieldRingAt_nonneg G X W hx ht x
  have e : conj (G.bondPair W X (-t) (-x)) = G.bondPair X W t x := by
    unfold GibbsLimit.bondPair
    rw [inner_conj_symm]
    change ⟪G.equilibrium.T (-x) (G.equilibrium.U (-t) (G.form.embed (bondDensity X))),
        G.form.embed (bondDensity W)⟫_ℂ =
      ⟪G.form.embed (bondDensity X),G.equilibrium.T x
        (G.equilibrium.U t (G.form.embed (bondDensity W)))⟫_ℂ
    rw [G.equilibrium.inner_T,G.equilibrium.inner_U,neg_neg,neg_neg,
      ← G.equilibrium.commute]
  rw [← e]
  have h₁ := (Complex.continuous_conj.tendsto _).comp
    (tendsto_fieldRingAt_nonneg G W X hw (neg_nonneg.mpr ht) (-x))
  simpa only [Function.comp_def,fieldRingAt_reverse hh G.conserved G.real hw hx,neg_neg] using h₁

theorem tendsto_ringAt (G : GibbsLimit (openBond hh) β)
    (X W : Two d) (hx : Xᴴ = X) (hw : Wᴴ = W) (t : ℝ) (x : ℤ) :
    Tendsto (ringAt h X W β t x) atTop (𝓝 (G.bondPair X W t x)) := by
  have he : fieldRingAt h X W β t 0 x = ringAt h X W β t x := by
    funext L
    by_cases hl : 4 ≤ L
    · let _ : NeZero L := ⟨by omega⟩
      rw [fieldRingAt_eq hl,ringAt_eq hl,fieldRingPair_zero]
    simp [fieldRingAt,ringAt,hl]
  rw [← he]
  exact tendsto_fieldRingAt G X W hx hw t x

end Kpz.Yangian.Periodic
