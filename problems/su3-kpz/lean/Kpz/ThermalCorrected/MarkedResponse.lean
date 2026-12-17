import Kpz.ThermalCorrected.GuardCurrent
import Kpz.ThermalCorrected.ClusterAxis
import Kpz.Experiment.CountingComplex

/-!
# Transfer through a marked component

The mark is an arbitrary two-site operator. Its first two nonzero
Taylor terms occur only in the core. Every added cell has a joining
difference, including at the boundaries adjoining the core.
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

open Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} {A : Finset ι} {F : Family ι (Obs d (n+1))} {i j l k m : ℕ}

namespace Renewal.Margin

open SpinMoment

variable {x : Margin m} {J : Obs d (n+1)}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Symmetric
open Kpz.Yangian.Corrected.Symmetric.Rotation hiding Bounded

variable {w p s L : ℕ} {K τ u b a : ℝ} {Law₀ : Law}

def test (η : Bond d) (β : ℝ) (M : Obs d 2) (x : Margin m) (n : ℕ) :=
  symTest (density η β x n) (padL d 0 n (site x) 2 M)

def mark (η : Bond d) (β : ℝ) (M : Obs d 2) (U : F.Intervals A L K p s)
    (hu : |u| ≤ 1/2) (w : ℕ) (x : Margin m) :=
  test η β M x (n+1) (trLL (Cluster.signal U hu w (shape x)))

def spinTerm (η : Bond d) (β : ℝ) (M : Obs d 2) (F : Family ι (Obs d (n+1)))
    (x : Margin m) := test η β M x (n+1) (Q F.S 0 (n+1) 2)

def chargeTerm (η : Bond d) (β : ℝ) (M : Obs d 2) (F : Family ι (Obs d (n+1)))
    (A : Finset ι) (x : Margin m) :=
  test η β M x (n+1) (F.corrected A 0 (n+1) 2)

def leading (η : Bond d) (β : ℝ) (M : Obs d 2) (F : Family ι (Obs d (n+1)))
    (A : Finset ι) (x : Margin m) (s : ℕ) (u : ℝ) :=
  if links x = 0 then
    prefactor s u * spinTerm η β M F x +
      (u:ℂ)^3*(8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3)*chargeTerm η β M F A x
  else 0

lemma site_fit (hn : size x = n) : site x + 2 ≤ n := by
  have := right x
  omega

lemma test_bound (η : Bond d) (β : ℝ) (M : Obs d 2) (hn : size x = n) (Z : Obs d n) :
    ‖test η β M x n Z‖ ≤ ‖M‖ * ‖Z‖ := by
  obtain ⟨hp,hz⟩ := density_valid η β hn
  exact (symTest_bound hp hz _ Z).trans
    (mul_le_mul_of_nonneg_right (norm_padL_le (site_fit hn) 0 M) (norm_nonneg _))

theorem mark_bound [DecidableEq ι] (η : Bond d) (β : ℝ) (M : Obs d 2)
    (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2) (hn : size x = n+1)
    (ht : F.Tested A r) (hc : F.Windows A L K) (hR : Ready L K τ p s)
    (hs : 4 ≤ s) (hp : 0 < p) (hw₀ : 0 < w) (hr : 2*p*r ≤ w) (hL : 2*w+1 ≤ L)
    (ha : |u| ≤ τ/2) (hw : w ≤ m+1) :
    ‖mark η β M U hu w x‖ ≤ (2*Family.joinCost L p w K / s)^links x * (‖M‖*(s:ℝ)) := by
  have ho := connected_bound U ht hc hR hs hp hw₀ hr hL hu ha
    (hw.trans (Cell.lower (shape x).1)) (Cluster.cuts hw (shape x)) 0
  rw [List.length_map,← mul_div_assoc,show (shape x).2.length = links x from shape_links x] at ho
  have hq : ‖spin s 2‖ ≤ (s:ℝ) := by
    have hm : (4:ℝ) ≤ s := by exact_mod_cast hs
    exact (Pair.norm_spin s 2).trans (by linarith)
  have hj := Family.joinCost_nonneg L p w K
  refine (test_bound η β M hn _).trans ?_
  rw [← mul_assoc,mul_comm _ ‖M‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((trace_norm _).trans
    (ho.trans (mul_le_mul_of_nonneg_left hq (by positivity)))) (norm_nonneg _)

theorem mark_error (M : Obs d 2) (U : F.Intervals A L K p s) (hu : |u| ≤ 1/2)
    (h : Isotropic η S) (hx : RealSpins S F A) (hn : size x = n+1)
    (ht : F.Tested A r) (hc : F.Windows A L K) (hs : 0 < s) (hp : 2 ≤ p)
    (hr : r ≤ w) (hL : w+1 ≤ L) (hw : w ≤ m+1) (hb : Disc (budget L K) b)
    (ha : 0 < a) (hab : a ≤ b/2) (hz : 0 ≤ u) (hua : u < a) (β : ℝ) :
    ‖mark η β M U hu w x - leading η β M F A x s u‖ ≤
      2^links x * (‖M‖ * (2*(traceBudget L K a (size x)/s)*(u/a)^4)) := by
  obtain ⟨hP,hN⟩ := density_valid η β hn
  have hn' : Cell.size (shape x).1 + ((shape x).2.map Cell.size).sum = n+1 :=
    (shape_prefix x).trans hn
  have hQ : ∀ i, Commute (density η β x (n+1)) (Q F.S 0
      (Cell.size (shape x).1 + ((shape x).2.map Cell.size).sum) i) := by
    rw [hn']
    exact density_spin h hx hn β
  have he := connected_mark U hb ht hc hs hp (by omega : r ≤ w+1) hL hu (Cluster.first_cell hw (shape x))
    (Cluster.cuts hw (shape x)) hP hN hQ ha hab (by rwa [abs_of_nonneg hz])
    (padL d 0 (n+1) (site x) 2 M)
  have hm := charge_test h hx ht (by omega : r ≤ m+1) hn β
    (pad_after (n:=n+1) (o:=site x) M) (pad_before _)
  dsimp only at he
  rw [hm,hn',List.length_map,show (shape x).2.length = links x from shape_links x,
    Nat.sub_zero,abs_of_nonneg hz] at he
  rw [show traceBudget L K a (n+1) = traceBudget L K a (size x) by rw [hn]] at he
  have ht' : 0 ≤ traceBudget L K a (size x) := by unfold traceBudget; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_padL_le (site_fit hn) 0 M) (by positivity))
    (by positivity))
  unfold mark leading spinTerm chargeTerm test Cluster.signal
  by_cases hl : links x = 0
  · simpa only [ite_eq_left hl,sub_add_eq_sub_sub] using he
  · simpa only [ite_eq_right hl,mul_zero,sub_zero] using he

end Renewal.Margin

end Kpz.ThermalTransport.FiniteRow

