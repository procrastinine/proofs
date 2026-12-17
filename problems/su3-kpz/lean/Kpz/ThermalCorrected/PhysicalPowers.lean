import Kpz.ThermalCorrected.LowerBoxes
import Kpz.ThermalCorrected.Exceptions
import Kpz.ThermalCurrent.Applications

/-!
# Current, spin and transfer laws for finite thermal tests

A Hermitian conserved spin of zero thermal mean can be measured
directly in the open chain. The proof identifies the normalization
and the current even at a reducible site.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}

lemma leftWave_eq (q : One d) (i : Fin n) :
    leftWave q i = Kpz.Yangian.left i.succ q := by
  rw [leftWave,Kpz.ThermalState.Block.sumSpin,map_sum,Kpz.Yangian.left]
  refine Finset.sum_bij (fun a _ => (⟨a.val,by omega⟩ : Fin (n+1))) ?_ ?_ ?_ ?_
  · intro a _
    rw [mem_Iio]
    simp only [Fin.lt_def,Fin.val_succ]
    omega
  · intro a _ b _ h
    exact Fin.ext (congrArg (@Fin.val (n+1)) h)
  · intro j hj
    rw [mem_Iio,Fin.lt_def,Fin.val_succ] at hj
    exact ⟨⟨j.val,hj⟩,mem_univ _,rfl⟩
  · intro a _
    rw [padL_loc (by omega) 0 a (⟨a.val,by omega⟩ : Fin (n+1)) (by simp)]

theorem open_current (hc : η.Conserves q) (n : ℕ) :
    Kpz.ThermalState.current (chainH η n) (chainQ q n) = chainJ η q n := by
  have hj : spinCurrent η q = bondDensity (density η q) := by
    apply Subtype.ext
    change emb 0 2 (η.jcur2 q) = emb 0 2 (toCfg (density η q))
    rw [density_eq]
  rw [Kpz.ThermalState.current,chainQ,cut,← leftWave_eq,chainH,
    left_derivative hc (density_eq η q),neg_neg,← inBox_current hc,hj,inBox_origin]

theorem static_eq (G : GibbsLimit η β) (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    G.susceptibility q = Kpz.ThermalState.susceptibility η q β := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η β)
  unfold GibbsLimit.susceptibility Kpz.ThermalState.susceptibility spatialSum
  refine tsum_congr fun x => ?_
  suffices he : G.Q (spinDensity q) (translate x (spinDensity q)) =
      (spinCorrelation η q β x:ℂ) from by rw [he,Complex.ofReal_re]
  apply tendsto_nhds_unique (G.converges _ _ 0)
  have ht : Tendsto (fun n : ℕ => L.q * L.pairConstant q * L.rho^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one L.rho_pos.le L.rho_lt).const_mul
        (L.q*L.pairConstant q)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,hj,hx⟩ := inBox_spin_at q x n hn
  have hl : innerLeft n ≤ (middle n).castSucc := by
    simp only [Fin.le_def,innerLeft,margin,Fin.val_castSucc,middle]; omega
  have hr : (middle n).castSucc ≤ innerRight n := by
    simp only [Fin.le_def,innerRight,margin,edges,Fin.val_castSucc,middle]; omega
  have hm : gibbs (chainH η n) β (loc (middle n).castSucc q) = 0 := hz _ _
  rw [hx,inBox_spin,covariance,connected,conjTranspose_loc,hq,hm,zero_mul,sub_zero,← hj]
  exact pair_error L le_rfl hz hq _ j hl hr

theorem SmallWaves.upper (h : SmallWaves η q β) (hc : η.Conserves q)
    (ht : trace q = 0) (hv : q ≠ 0) (hq : qᴴ = q) :
    UpperArc (thermalCharge η β q hc ht hv).spectrum.symm.currentMass :=
  (h.erasure (GibbsLimit.canonical η β) hc
    ((GibbsLimit.canonical η β).susceptibility_positive q ht hv) hq).upper

theorem threeHalves_of_arcs
    (hc : η.Conserves q) (ht : trace q = 0) (hv : q ≠ 0) (hq : qᴴ = q)
    (hz : ZeroSpin η β q)
    (ha : Arcs (thermalCharge η β q hc ht hv).spectrum.symm.currentMass) :
    ThreeHalves η q β := by
  let G := GibbsLimit.canonical η β
  have hp := G.susceptibility_positive q ht hv
  let A := G.charge q hc hp
  have h₁ := G.finiteSpin_limit q hc hp hq (fun n => hz _ _)
  have h₂ := G.finiteTransfer_limit q hc hp (open_current hc)
  have h₃ := Kpz.ThermalTransport.laws A.transform ha
  refine ⟨by rw [← static_eq G hq hz]; exact hp,⟨hc,ht,hv,h₁,h₂,h₃⟩,?_,?_⟩
  · intro p hp hp'
    simp_rw [physicalMoment,fun t x => (h₁ t x).limUnder_eq]
    simpa only [Correlation.moment_eq,Correlation.χ] using h₃.spatial p hp hp'
  simp_rw [fun t => (h₂ t).limUnder_eq]
  exact h₃.transfer A.dynamics

theorem threeHalves (hs : SmallWaves η q β) (hl : LargeWaves η q β)
    (hc : η.Conserves q) (ht : trace q = 0) (hv : q ≠ 0) (hq : qᴴ = q)
    (hz : ZeroSpin η β q) : ThreeHalves η q β := by
  let G := GibbsLimit.canonical η β
  have hp := G.susceptibility_positive q ht hv
  exact threeHalves_of_arcs hc ht hv hq hz
    ((hl.response G hc hp hq).arcs (hs.erasure G hc hp hq))

end Kpz.ThermalTransport.FiniteRow
