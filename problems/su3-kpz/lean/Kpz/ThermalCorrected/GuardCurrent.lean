import Kpz.ThermalCorrected.GuardSpin
import Kpz.ThermalCorrected.MarkedShape

/-!
# Vanishing of the single-link correction beyond a guard cell

A marked pairing with a strictly local observable cannot see a
correction crossing the outer boundary of a guard cell. An entire
renewal separates it from the marked observable, so one may rotate
its side alone.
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

def blocks (x : Margin m) := (cells x).flatMap Cell.blocks

def density (η : Bond d) (β : ℝ) (x : Margin m) (n : ℕ) :=
  (chain η β (blocks x)).atLength n

lemma span_blocks (x : Margin m) : span (blocks x) 0 = size x := by
  rw [blocks,size]
  generalize cells x = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,span_append,span_eq,ih]
    simp [duration,Cell.size]

lemma density_valid (η : Bond d) (β : ℝ) (hn : size x = n) :
    0 ≤ density η β x n ∧ ntr (density η β x n) = 1 := by
  have hh := segment_data (n:=n) (chain η β (blocks x)) (by rw [chain_length,span_blocks]; exact hn)
  exact ⟨hh.1,hh.2.1⟩

lemma density_spin (h : Isotropic η S) (hx : RealSpins S F A)
    (hn : size x = n+1) (β : ℝ) (a : Fin 3) :
    Commute (density η β x (n+1)) (Q F.S 0 (n+1) a) := by
  rw [hx.sum]
  have he : (chain η β (blocks x)).len = n+1 := by rw [chain_length,span_blocks];exact hn
  exact (segment_data _ he).2.2.1 (S a) (segment_symmetry η β (h.conserves a) _)

lemma across_left (h : Isotropic η S) (hx : RealSpins S F A) (ht : F.Tested A r)
    (hr : r ≤ m+1) (hn : size x = n+1) (β : ℝ)
    (hj : After (site x) J) (i : Cell m) (hi : x.2.1 = [i]) :
    symTest (density η β x (n+1)) J (F.across A (Cell.size i) 2) = 0 := by
  let js := Cell.blocks i ++ Cell.blocks x.1.1
  let ks := ((Core.cells x.1).tail ++ x.2.2).flatMap Cell.blocks
  have he : blocks x = js ++ ks := by
    simp [blocks,cells,hi,js,ks,Core.cells]
  have hl : span js 0 + span ks 0 = n+1 := by
    rw [← hn,← span_blocks,he,span_append js ks 0,span_eq js (span ks 0)]
  have hk : span js 0 = Cell.size i + Cell.size x.1.1 := by
    unfold js
    rw [span_append,span_eq]
    rfl
  have hq : span js 0 ≤ site x := by
    rw [hk,site,hi,Core.site]
    simp [duration]
  have hp := hx.split_left 0 (h.conserves 0) β js ks hl
  rw [density,he]
  refine across_zero hp (hx.exterior _ (fun a _ ha => hj a (ha.trans_le hq))) ht ?_ ?_
  · have := Cell.lower i
    omega
  · have := Cell.lower x.1.1
    omega

lemma across_right (h : Isotropic η S) (hx : RealSpins S F A) (ht : F.Tested A r)
    (hr : r ≤ m+1) (hn : size x = n+1) (β : ℝ)
    (hj : Before (site x+2) J) (i : Cell m) (hi : x.2.2 = [i]) :
    symTest (density η β x (n+1)) J (F.across A (size x-Cell.size i) 2) = 0 := by
  let u := x.1.2.2.2
  let ks := Cell.blocks u ++ Cell.blocks i
  let js := (x.2.1 ++ [x.1.1,x.1.2.1.1,x.1.2.2.1]).flatMap Cell.blocks
  have he : blocks x = js ++ ks := by
    simp [blocks,cells,hi,js,ks,Core.cells,u]
  have hl : span js 0 + span ks 0 = n+1 := by
    rw [← hn,← span_blocks,he,span_append js ks 0,span_eq js (span ks 0)]
  have hk : span ks 0 = Cell.size u + Cell.size i := by
    unfold ks
    rw [span_append,span_eq]
    rfl
  have hq : site x + 2 ≤ span js 0 := by
    have hh : size x = duration Cell.size x.2.1 +
        (Cell.size x.1.1 + (Cell.size x.1.2.1.1 + (Cell.size x.1.2.2.1 + Cell.size u))) +
        Cell.size i := by simp [size_eq,hi,Core.size,duration,Core.cells,u]
    have := Cell.lower x.1.2.2.1
    have ho := x.1.2.1.2.isLt
    rw [site,Core.site]
    omega
  have hp := hx.split_right 0 (h.conserves 0) β js ks hl
  rw [density,he]
  refine across_zero hp (hx.exterior _ (fun a ha _ => hj a (hq.trans ha))) ht ?_ ?_
  · have := Cell.lower u
    omega
  · have := Cell.lower i
    omega

theorem charge_test (h : Isotropic η S) (hx : RealSpins S F A) (ht : F.Tested A r)
    (hr : r ≤ m+1) (hn : size x = n+1) (β : ℝ)
    (h₁ : After (site x) J) (h₂ : Before (site x+2) J) :
    let g := symTest (density η β x (n+1)) J
    g (F.charge A 0 (Cell.size (shape x).1) ((shape x).2.map Cell.size) 2) =
      if links x = 0 then g (F.corrected A 0 (n+1) 2) else 0 := by
  dsimp only
  have hl := shape_links x
  have hw := shape_prefix x
  rw [Cluster.links] at hl
  cases he : (shape x).2 with
  | nil =>
    rw [he,List.length_nil] at hl
    rw [he] at hw
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hw
    rw [List.map_nil,Family.charge,hw,hn,ite_eq_left hl.symm]
  | cons i t =>
    rw [he,List.length_cons] at hl
    rw [ite_eq_right (by omega : links x ≠ 0),List.map_cons]
    cases t with
    | cons => simp [Family.charge]
    | nil =>
      rw [List.length_nil] at hl
      rw [List.map_nil,Family.charge]
      have hv := shape_widths x
      rw [Cluster.chain,he,List.map_cons,List.map_cons,List.map_nil,widths] at hv
      rw [links] at hl
      cases hL : x.2.1 with
      | nil =>
        rw [hL,List.length_nil,zero_add,zero_add] at hl
        obtain ⟨j,hR⟩ := List.length_eq_one_iff.mp hl.symm
        simp [hL,hR] at hv
        have hk : Cell.size (shape x).1 = size x - Cell.size j := by
          rw [size_eq,hL,hR]
          simp [duration,hv.1]
        rw [hk]
        exact across_right h hx ht hr hn β h₂ j hR
      | cons j ys =>
        rw [hL,List.length_cons] at hl
        have h₀ : ys = [] := List.length_eq_zero_iff.mp (by omega)
        have hR : x.2.2 = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hL,h₀,hR] at hv
        rw [hv.1]
        exact across_left h hx ht hr hn β h₁ j (h₀ ▸ hL)

end Renewal.Margin

end Kpz.ThermalTransport.FiniteRow

