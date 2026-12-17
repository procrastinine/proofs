import Kpz.ThermalCorrected.ClusterSegment
import Kpz.ThermalCorrected.ClusterTransfer
import Kpz.ThermalCorrected.ConnectedScalar

/-!
# Physical transfer through a list of renewal cells

Joining the window estimate with the product state gives the scalar
for each prescribed list. Only the single-cell term requires a
variance, which we express directly in terms of the renewal state.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalState.Block Kpz.Experiment Kpz.Yangian.Corrected
open scoped MatrixOrder ComplexOrder
variable {q : One d} {S : Cartesian (One d)}

namespace Renewal.Cluster

open Kpz.ThermalTransport.FiniteRow.SpinMoment Cartesian Kpz.ThermalCurrent
open Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded
variable {m w p s L : ℕ} {Law₀ : Law} {τ u K b : ℝ}
    {ι : Type} {A : Finset ι} {F : Family ι (Obs d (n+1))} {c : Cluster m}

def signal (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2) (w : ℕ) (c : Cluster m) :=
  connected U hu w 0 (Cell.size c.1) (c.2.map Cell.size)

def value (η : Bond d) (β : ℝ) (U : F.Intervals A L K p s)
    (hu : |u| ≤ 1/2) (w : ℕ) (c : Cluster m) :=
  SpinMoment.scalar (density η β c (n+1)) s (signal U hu w c)

lemma cuts (hw : w ≤ m+1) (c : Cluster m) : ∀ j ∈ c.2.map Cell.size, w ≤ j := by
  intro j hj
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
  exact hw.trans (Cell.lower x)

lemma first_cell (hw : w ≤ m+1) (c : Cluster m) : 0+w ≤ Cell.size c.1 := by
  rw [zero_add]
  exact hw.trans (Cell.lower c.1)

lemma state_spin (h : Isotropic η S) (hx : RealSpins S F A)
    (hn : size c = n+1) (β : ℝ) (i : Fin 3) :
    Commute (density η β c (n+1))
      (Q F.S 0 (Cell.size c.1 + (c.2.map Cell.size).sum) i) := by
  rw [← width,hn,hx.sum]
  exact density_symmetry hn (h.conserves i) β

theorem contraction (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2)
    (h : Isotropic η S) (hx : RealSpins S F A) (hn : size c = n+1)
    (ht : F.Tested A r) (hs : 0 < s) (hw : w ≤ m+1)
    (hb : Disc (budget L K) b) (hz : ‖(u:ℂ)‖ < b) (β : ℝ) :
    contract (density η β c (n+1)) (signal U hu w c) = value η β U hu w c • spin s 2 :=
  connected_scalar U hb ht hs hu hz (first_cell hw c) (cuts hw c) (state_spin h hx hn β)

theorem value_bound [DecidableEq ι] (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2)
    (h : Isotropic η S) (hx : RealSpins S F A) (hn : size c = n+1)
    (ht : F.Tested A r) (hc : F.Windows A L K) (hR : Ready L K τ p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hw₀ : 0 < w) (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L)
    (ha : |u| ≤ τ/2) (hw : w ≤ m+1)
    (hb : Disc (budget L K) b) (hz : ‖(u:ℂ)‖ < b) (β : ℝ) :
    ‖value η β U hu w c‖ ≤ (2*Family.joinCost L p w K / s)^links c := by
  obtain ⟨hP,hN⟩ := density_valid hn η β
  have he := connected_scalar_bound U ht hc hR hs hp hw₀ hr hL hu ha hb hz
    (first_cell hw c) (cuts hw c) hP hN (state_spin h hx hn β)
  rw [List.length_map,← mul_div_assoc] at he
  exact he

lemma prototype_eq (h : Isotropic η S) (hx : RealSpins S F A) (hn : size c = n+1)
    (β u : ℝ) (s : ℕ) :
    let Y := Q F.S 0 (Cell.size c.1 + (c.2.map Cell.size).sum)
    let v := variance (SpinMoment.state (density η β c (n+1))) Y
    (if (c.2.map Cell.size).length = 0 then 1 - 4*v*(u:ℂ)^2/(s:ℂ)^2 else 0) =
      prototype u s (Cell.spread η β (S 2)) c := by
  dsimp only
  rw [List.length_map,← width,hn,prototype,show c.2.length = links c from rfl]
  by_cases hl : links c = 0
  · rw [ite_eq_left hl,ite_eq_left hl,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.ofReal_one,density_variance hn (h.herm 2) hl,variance,hx.sum]
    change 1 - 4*ntr (density η β c (n+1) * (sumSpin (S 2) (n+1) * sumSpin (S 2) (n+1))) *
      (u:ℂ)^2/(s:ℂ)^2 = _
    ring
  · rw [ite_eq_right hl,ite_eq_right hl]

def traceCost (L : ℕ) (K a : ℝ) :=
  8*52480*Family.fieldCost L K ^ 2/a^3

lemma traceCost_nonneg (L : ℕ) (K : ℝ) {a : ℝ} (ha : 0 < a) :
    0 ≤ traceCost L K a := by unfold traceCost; positivity

theorem expansion (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2)
    (h : Isotropic η S) (hx : RealSpins S F A) (hn : size c = n+1)
    (ht : F.Tested A r) (hc : F.Windows A L K)
    (hs : 0 < s) (hp : 2 ≤ p) (hL : w+1 ≤ L)
    (hw : w ≤ m+1) (hb : Disc (budget L K) b)
    {a : ℝ} (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a)
    (R : Rates Law₀ m) (he : 16 * growthRate (budget L K) * a ≤ R.c) (β : ℝ) :
    ‖value η β U hu w c - prototype u s (Cell.spread η β (S 2)) c‖ ≤
      2^links c * (Real.exp (R.c*size c) * (size c:ℝ)^2) *
        (traceCost L K a*u^3/(s:ℝ)^2) := by
  obtain ⟨hP,hN⟩ := density_valid hn η β
  have ht' := connected_estimate U hb ht hc hs hp hL hu (first_cell hw c) (cuts hw c)
    hP hN (state_spin h hx hn β) ha hab (by rwa [abs_of_nonneg hz])
  dsimp only at ht'
  rw [← prototype_eq h hx hn]
  refine ht'.trans ?_
  rw [List.length_map,show c.2.length = links c from rfl,← width,Nat.sub_zero,abs_of_nonneg hz,
    traceBudget]
  have hr := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (size c)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity))
      (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  unfold traceCost
  ring

end Renewal.Cluster

end Kpz.ThermalTransport.FiniteRow
