import Kpz.ThermalCorrected.RowWaves
import Kpz.ThermalCorrected.ComponentRow
import Kpz.ThermalCorrected.PatternEnds

/-!
# The rows of a corrected spin

The rows built from a finite-range correction to the spin currents have
the size and the overlap required for the linear response of the spin
current.
-/

noncomputable section

open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalTransport.Weighted (symPair)
open FiniteRow.Renewal
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d m r s w p L : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {β u b κ ε : ℝ}
  {γ : Type} [Fintype γ] [DecidableEq γ] {P : Pattern S γ} {f : Completion S}

section Unfolding
variable {ω : Type} [DecidableEq ω] {F : Family ω (Obs d (edges (sampleRadius s)+1))}
  {A : Finset ω} {ν : ℕ → ω} {K x : ℝ}

/-- The spin transported by a row on the sites before the cuts. -/
def chargeSpin (V : Steps (Joint (SymIdx 2 s) d (edges (sampleRadius s)+1))) (q : One d)
    (i : ℕ → Fin (edges (sampleRadius s))) (N : ℕ) (k : ℝ) :
    Joint (SymIdx 2 s) d (edges (sampleRadius s)+1) :=
  carried (Window.row V 0 (edges (sampleRadius s)+1)) (chargeWave q (Symmetric.spin s 2) i N k)
    (chargeWave q 0 i N k)

variable (h : OpenCharge η S f F A ν κ m) (ht : F.Tested A r)
    (hw : F.Windows A L K) (U : F.Intervals A L K p s)
    (hR : RowSize η f w L p K b s) (hp : 0 < p) (hr₀ : 0 < r) (hr : 2*p*r+1 ≤ w) (hm : m ≤ w) (hL : 2*w+1 ≤ L)
    (hx : |x| ≤ b/2) (hx' : |x| ≤ 1/2) (k : ℝ)

lemma row_spin : (h.row ht hw U hR hp hr₀ hr hm hL hx hx' k).spin =
    chargeSpin (Window.truncate (U.realRows hx') w) (S 2)
      (centralIndex (sampleRadius s) ((s^4)^4) (by have := hR.room; omega)) ((s^4)^4) k := rfl

end Unfolding

section Definition
variable (h : (P.tagged κ).Passes r) (hw : ∀ c, (P.tagged κ).width c ≤ r)
  (hB : P.Boundary η f κ m) (hη : Isotropic η S)
  (hR : RowSize η f w L p ((P.tagged κ).size L) b s) (hp : 0 < p) (hr₀ : 0 < r) (hr : 2*p*r+1 ≤ w) (hm : m+1 ≤ w)
  (hL : 2*w+1 ≤ L) (hx : |u| ≤ b/2) (hu : |u| ≤ 1/2) (k : ℝ)

/-- The row of a pattern on the window used for the current. -/
def patternRow : SingleRow η (S 2) (f.bound+↑(2*w)*‖η.h‖) k s (s^4) ((s^4)^4) :=
  (hB.open hη (edges (sampleRadius s))).row (h.tested hw _) ((P.tagged κ).windows _ L)
    (h.units hw hR.disc _) hR hp hr₀ hr hm hL hx hu k

/-- The wave of transported spins. -/
def rowSpin : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1) :=
  plane k ((s^4)^4) fun y => spinCut (h.steps hw hR.disc hu w (edges (sampleRadius s)+1)) S w
    (sampleRadius s+2+y)

/-- The wave of spin currents. -/
def rowCurrent (η : Bond d) (S : Cartesian (One d)) (s : ℕ) (k : ℝ) :
    Joint (SymIdx 2 s) d (edges (sampleRadius s)+1) :=
  plane k ((s^4)^4) fun x => siteHom (SymIdx 2 s) (Cfg d (edges (sampleRadius s)+1))
    (padL d 0 (edges (sampleRadius s)+1) (sampleRadius s+1+x) 2 (η.jcur2 (S 2)))

lemma current_wave (η : Bond d) (S : Cartesian (One d)) (k : ℝ)
    (hn : (s^4)^4 ≤ sampleRadius s) :
    currentWave (SymIdx 2 s) η (S 2) (centralIndex (sampleRadius s) ((s^4)^4) hn) ((s^4)^4) k =
      rowCurrent η S s k := by
  rw [currentWave,rowCurrent,plane,plane]
  refine sum_congr rfl fun a ha => congrArg
    (fun Z : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1) => ph k a • Z) ?_
  have ha' := mem_range.mp ha
  rw [indexOp,Kpz.Yangian.place_apply,density_eq]
  have hv : (centralIndex (sampleRadius s) ((s^4)^4) hn a).val = sampleRadius s+1+a :=
    congrArg (sampleRadius s+1+·) (min_eq_left ha'.le)
  rw [hv]

lemma Strip.charge_wave {V : Steps (Joint (SymIdx 2 s) d (edges (sampleRadius s)+1))} {ε : ℝ}
    (H : Strip V S w ε) (k : ℝ) (hn : (s^4)^4 ≤ sampleRadius s)
    (hw : (s^4)^4+w ≤ sampleRadius s) :
    chargeSpin V (S 2) (centralIndex (sampleRadius s) ((s^4)^4) hn) ((s^4)^4) k =
      plane k ((s^4)^4) fun y => spinCut V S w (sampleRadius s+2+y) := by
  obtain ⟨N,hN⟩ : ∃ N, N = (s^4)^4 := ⟨_,rfl⟩
  revert hn hw
  rw [← hN]
  intro hn hw
  rw [chargeSpin,chargeWave,chargeWave]
  have h₀ : plane k N (fun a => partialSpin (S 2) (0 : M (SymIdx 2 s))
      (centralIndex (sampleRadius s) N hn a)) = plane k N fun a =>
        siteHom (SymIdx 2 s) (Cfg d (edges (sampleRadius s)+1))
          (leftWave (S 2) (centralIndex (sampleRadius s) N hn a)) := by
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [partialSpin,map_zero,zero_add]
  rw [h₀]
  refine H.carried_wave (by omega) (by unfold edges; omega) fun a ha => ?_
  have hv : (centralIndex (sampleRadius s) N hn a).val+1 = sampleRadius s+2+a := by
    have : (centralIndex (sampleRadius s) N hn a).val = sampleRadius s+1+a :=
      congrArg (sampleRadius s+1+·) (min_eq_left ha.le)
    omega
  rw [leftWave_spin,hv]

lemma patternRow_spin (H : Strip (h.steps hw hR.disc hu w (edges (sampleRadius s)+1)) S w ε) :
    (patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k).spin = rowSpin h hw hR hu k := by
  have hn := hR.room
  refine (row_spin (hB.open hη _) _ _ _ hR hp hr₀ hr hm hL hx hu k).trans ?_
  exact H.charge_wave k (by omega) (by omega)

lemma patternRow_size (field : Option (One d)) (H : Strip (h.steps hw hR.disc hu w (edges (sampleRadius s)+1)) S w ε) :
    (patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k).sizeSq β field =
      (symPair ((patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k).state field) β
        (rowSpin h hw hR hu k) (rowSpin h hw hR hu k)).re / ((s^4)^4 : ℕ) := by
  rw [← patternRow_spin h hw hB hη hR hp hr₀ hr hm hL hx hu k H]
  rfl

lemma patternRow_pair (field : Option (One d)) (H : Strip (h.steps hw hR.disc hu w (edges (sampleRadius s)+1)) S w ε) :
    (patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k).pair β field =
      symPair ((patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k).state field) β
        (rowCurrent η S s k) (rowSpin h hw hR hu k) / ((s^4)^4 : ℕ) := by
  rw [← patternRow_spin h hw hB hη hR hp hr₀ hr hm hL hx hu k H,
    ← current_wave η S k (by have := hR.room; omega)]
  rfl

include hL hx in
lemma row_end (he : 0 < w) : EndTerm (2*w+1) (h.enter hw hR.disc hu f w (edges (sampleRadius s))) f.bound where
  past x hx' := by
    simp only [endSite,Bool.false_eq_true,ite_false] at hx'
    exact h.enter_sites hw hR.disc hu f he (by omega)
  herm := h.enter_herm hw hR.disc hu f w _
  bound := (le_add_of_nonneg_right (norm_nonneg _)).trans (h.ends_norm hw hR.disc hu f hR.low (by omega) hx hR.cost _ 0)

/-- The end correction used to measure the row can be chosen separately
from the boundary interaction that drives it. -/
def Prepared (field : Option (One d)) (ξ : Bond d) (B : ℝ) : Prop :=
  ∀ {s w L p : ℕ} {b u : ℝ} (hR : RowSize η f w L p ((P.tagged κ).size L) b s)
    (hp : 0 < p) (hr₀ : 0 < r) (hr : 2*p*r+1 ≤ w) (hm : m+1 ≤ w)
    (hL : 2*w+1 ≤ L) (hx : |u| ≤ b/2) (hu : |u| ≤ 1/2) (k : ℝ),
    let R := patternRow h hw hB hη hR hp hr₀ hr hm hL hx hu k
    R.Preserves field ∧ ∃ Y : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1),
      R.state field = Auxiliary.free ξ (SymIdx 2 s) (edges (sampleRadius s))+Y ∧
      EndTerm (2*w+1) Y B ∧
      ∀ i, Commute Y (auxHom _ _ (Symmetric.spin s i) + siteHom (SymIdx 2 s) _
        (∑ j : Fin (edges (sampleRadius s)+1), loc j (S i)))

lemma thermal_prepared : Prepared h hw hB hη none η f.bound := by
  intro s w L p b u hR hp hr₀ hr hm hL hx hu k
  exact ⟨True.intro,_,rfl,row_end h hw hR hL hx hu (by omega),
    h.enter_spin hw hR.disc hu f (by have := hR.fits; omega)⟩

include hR in
lemma row_state {ξ : Bond d} {Θ : Scale (Block.Z ξ β)} {B : ℝ}
    (hξ : Isotropic ξ S) {Y : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1)}
    (hY : EndTerm (2*w+1) Y B)
    (hSpin : ∀ i, Commute Y (auxHom _ _ (Symmetric.spin s i) + siteHom (SymIdx 2 s) _
        (∑ j : Fin (edges (sampleRadius s)+1), loc j (S i))))
    (hs : 2*w+1 ≤ 2*s)
    (hu' : (law ξ β Θ).c/2 ≤ (law ξ β Θ).u (edges (sampleRadius s)+1))
    (hκ : (s:ℝ)^20*EndTerm.stateError Θ (2*w) B s ≤ 1) :
    EndState S Θ (Auxiliary.free ξ (SymIdx 2 s) (edges (sampleRadius s)) + Y)
      (endFactor ξ β Y (2*s-1)) (totalWeight Θ Y)
      (EndTerm.stateError Θ (2*w) B s) (EndTerm.weightCost Θ (2*w) B)
      (2*endPrice ξ (-β) (2*w) B) := by
  have hn : 2*s ≤ edges (sampleRadius s) := by
    have h₁ := hR.room
    have h₂ : s ≤ s^4 := Nat.le_self_pow (by norm_num) s
    unfold edges
    omega
  have hs₀ := hR.low
  refine hY.state (fun i => ?_) hSpin hs hn hu' hκ
  · have he := (P.tagged κ).near_spin (n:=edges (sampleRadius s)) hξ.conserves
      (show 2*s-1 ≤ edges (sampleRadius s) by omega) i
    rwa [show 2*s-1+1 = 2*s by omega] at he

variable {ξ : Bond d} {Ψ : Scale (Block.Z ξ β)} (hξ : Isotropic ξ S)
  {K : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1)}
  (R : Cluster.Rates (law ξ β Ψ) m) {J : ℝ}
  (H : Sweeps (h.steps hw hR.disc hu w) S w (J/s)) (hJ : 0 ≤ J) (hSc : R.Scales w w s)
  (hq : 2*(J/s) ≤ R.q) (hwm : w ≤ m+1) {G : Joint (SymIdx 2 s) d (edges (sampleRadius s)+1)}
  {t : ℂ} {ε' T g : ℝ}
  (E : EndState S Ψ K
    G t ε' T g)
include hξ H hJ hSc hq hwm E

omit hL hx in
/-- The norm of the transported spin has the order of the square of the register spin. -/
theorem rowSpin_size (k : ℝ) {v : ℝ} (hv : 0 < v)
    (hf : Summable fun c => ‖flow Ψ (h.steps hw hR.disc hu w) w m c‖)
    (hf' : ∑' c, ‖flow Ψ (h.steps hw hR.disc hu w) w m c‖ ≤ 1-(v*(s:ℝ)^2)⁻¹) :
    (symPair K β
        (rowSpin h hw hR hu k) (rowSpin h hw hR hu k)).re / ((s^4)^4 : ℕ) ≤
      sizeCost R w (probeCost J ‖S 2‖ w) ‖S 2‖ v T g*(s:ℝ)^4 := by
  have hs₀ := hSc.low
  have hn := hR.room
  have h₂ : s ≤ s^4 := Nat.le_self_pow (by norm_num) s
  have he : (s^4)^4 = s^16 := by ring
  have hc := hR.ceiling
  have h₁ := H.wave_size (Θ:=Ψ) (a:=sampleRadius s+2) (N:=(s^4)^4) hJ hξ R hSc hq hwm E
    (by omega) (by unfold edges; omega) (by
      have h₃ : (((s^4)^4 : ℕ):ℝ)*ε'*(s:ℝ)^2 = (s:ℝ)^18*ε' := by push_cast; ring
      rw [h₃]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ s)) (by norm_num)) E.positive).trans E.small) hv hf hf' k
  have hN : (0:ℝ) < ((s^4)^4 : ℕ) := by
    have : 0 < (s^4)^4 := by positivity
    exact_mod_cast this
  rw [div_le_iff₀ hN]
  exact h₁.trans_eq (mul_comm _ _)

omit hL hx in
/-- The pair of the current with the transported spin is the stationary response. -/
theorem rowPair_close (hM : (η.jcur2 (S 2))ᴴ = η.jcur2 (S 2))
    (hzero : Silent ξ β (η.jcur2 (S 2))) (hw₀ : 0 < w) {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x : Margin m, ‖meanMark ξ β (h.steps hw hR.disc hu w) w (η.jcur2 (S 2)) x‖ ≤
      Margin.envelope R x * C)
    (hs : Summable fun z => ‖amplitudes (amplitudes
      (markAmplitude (m:=m) Ψ (h.steps hw hR.disc hu w) w (η.jcur2 (S 2)))
      (driveLag Ψ (h.steps hw hR.disc hu w) S w m s))
      (Renewal.weight (flow Ψ (h.steps hw hR.disc hu w) w m)) z‖) (k : ℝ) :
    ‖symPair K β
        (rowCurrent η S s k) (rowSpin h hw hR hu k) / ((s^4)^4 : ℕ) -
      wavePair Ψ (h.steps hw hR.disc hu w) S w m s (η.jcur2 (S 2)) k ((s^4)^4)‖ ≤
      T*(g*R.rowCost w ‖η.jcur2 (S 2)‖ (probeCost J ‖S 2‖ w) ‖S 2‖ C) +
        (‖η.jcur2 (S 2)‖*(1+probeCost J ‖S 2‖ w) + R.bulkSize (probeCost J ‖S 2‖ w) C) := by
  have hs₀ := hSc.low
  have hn := hR.room
  have h₂ : s ≤ s^4 := Nat.le_self_pow (by norm_num) s
  have he : (s^4)^4 = s^16 := by ring
  have hc := hR.ceiling
  exact H.wave_pair (Θ:=Ψ) (c:=sampleRadius s+1) (N:=(s^4)^4) hJ hξ.conserves R hSc hq hw₀ hwm E
    (hc.trans_eq (by rw [he])) hM (by omega)
    (by unfold edges; omega) he.le (by positivity) hC₀ hC
    (fun i z hz hi => Silent.trace hzero hz hi) hs k

end Definition

end Kpz.ThermalTransport.FiniteRow.SpinMoment
