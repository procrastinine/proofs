import Kpz.ThermalCorrected.ClusterAxis
import Kpz.ThermalCorrected.Components

/-!
# Summing the physical transfer over all renewal cells

The constants here do not depend on the auxiliary spin. In particular
the bound on the cubic Taylor error can be fixed before choosing the
physical rapidity.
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
    {ι : ℕ → Type} {A : ∀ n, Finset (ι n)} {F : ∀ n, Family (ι n) (Obs d (n+1))}
    {c : Cluster m} {a B₀ D : ℝ}

def response (η : Bond d) (β : ℝ) (U : ∀ n, (F n).Intervals (A n) L K p s)
    (hu : |u| ≤ 1/2) (w : ℕ) (c : Cluster m) :=
  value η β (U (size c - 1)) hu w c

def squareMoment (L : Law) (η : Bond d) (q : One d) (β : ℝ) (m : ℕ) :=
  ∑' i : Cell m, Cell.prob L i * (Cell.spread η β q i)^2

def pressure (L : Law) (η : Bond d) (q : One d) (β : ℝ) (m : ℕ) :=
  Cell.theta L m (susceptibility η q β)

variable [∀ n, DecidableEq (ι n)]
variable (h : Isotropic η S) (hx : ∀ n, RealSpins S (F n) (A n))
    (ht : ∀ n, (F n).Tested (A n) r) (hc : ∀ n, (F n).Windows (A n) L K)
    (U : ∀ n, (F n).Intervals (A n) L K p s) (hu : |u| ≤ 1/2)
    (hR : Ready L K τ p s) (hs : 4 ≤ s) (hp : 2 ≤ p) (hw₀ : 0 < w)
    (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L) (hτ : |u| ≤ τ/2) (hw : w ≤ m+1)
    (hb : Disc (budget L K) b) (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a)
    (T : Scale (Z η β)) (R : Rates (law η β T) m)
    (he : 16 * growthRate (budget L K) * a ≤ R.c)
    (hj : 2*Family.joinCost L p w K / R.q ≤ s)

include h hx ht hc hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua
lemma response_bound (c : Cluster m) :
    ‖response η β U hu w c‖ ≤ (2*Family.joinCost L p w K / s)^links c := by
  have hn : size c = size c-1+1 := (Nat.sub_add_cancel (lower c)).symm
  exact value_bound _ hu h (hx _) hn (ht _) (hc _) hR hs (by omega) hw₀ hr hL
    hτ hw hb (by simp;rw [abs_of_nonneg hz];linarith) β

include he hj
theorem response_estimate :
    let W := law η β T
    let H := transfer W (response η β U hu w (m:=m))
    let E := fun c => ‖H c - ((base W c * (1-u^2/s^2*Cell.spread η β (S 2) c.1):ℝ):ℂ)‖
    (Summable E ∧ (∑' c, E c) ≤
      (transferCost R (traceCost L K a)*u^3 + transferTail R (2*Family.joinCost L p w K)/s)/s^2) ∧
    (Summable (fun c => ‖H c‖ * (size c:ℝ)) ∧
      (∑' c, ‖H c‖ * (size c:ℝ)) ≤ bound R 1) := by
  have hj' : 0 ≤ 2*Family.joinCost L p w K :=
    mul_nonneg (by norm_num) (Family.joinCost_nonneg ..)
  have hs₀ : 0 < s := by omega
  have hg := response_bound (β:=β) h hx ht hc U hu hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua
  constructor
  · apply transfer_sum R (traceCost_nonneg L K ha) hz hj' (by positivity) hj _ hg
    intro c _
    exact expansion _ hu h (hx _) (Nat.sub_add_cancel (lower c)).symm (ht _) (hc _)
      hs₀ hp (by omega : w+1 ≤ L) hw hb ha hab hz hua R he β
  · simpa using transfer_moment R hj' (by positivity) hj hg 1

def components {I J : Type} {μ : ℝ} {g : I → ℂ} {f : J → ℂ} {j : I → ℤ} {k : J → ℤ}
    (hC : transferCost R (traceCost L K a) ≤ C)
    (hD : transferTail R (2*Family.joinCost L p w K) ≤ D) (hB : bound R 1 ≤ D)
    (hp' : Delayed g j D D) (hf : Delayed f k (D*(s:ℝ)^2) (D*(s:ℝ)^2))
    (hm : ‖(∑' i, g i) - ((2*(pressure (law η β T) η (S 2) β m*u^2/s^2):ℝ):ℂ) *
      principal s u μ‖ ≤ u*(C*u^3+D/s)/s) :
    Components (pressure (law η β T) η (S 2) β m)
      (squareMoment (law η β T) η (S 2) β m) C D u s μ := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ :=
    response_estimate h hx ht hc U hu hR hs hp hw₀ hr hL hτ hw hb ha hab hz hua T R he hj
  refine {
    Cell := Cluster m
    Current := I
    Spin := J
    m := size
    l := j
    r := k
    w := base (law η β T)
    V := fun c => Cell.spread η β (S 2) c.1
    q := transfer (law η β T) (response η β U hu w)
    p := g
    f := f
    positive := base_nonneg _
    law := base_sum _ _
    variance := base_moment (Cell.mean_loss h 2 β T m)
    second := base_moment (g:=fun i => (Cell.spread η β (S 2) i)^2)
      (Cell.spread_second (law η β T) η β (S 2) m).hasSum
    transfer_sum := h₁
    transfer := h₂.trans ?_
    lengths := h₃
    moment := h₄.trans hB
    current := hp'
    spin := hf
    mark := hm }
  gcongr

end Renewal.Cluster

end Kpz.ThermalTransport.FiniteRow
