import Kpz.YangianCorrected.WindowApart
import Kpz.YangianCorrected.PhysicalSymbol

/-!
# Exchange on intervals of arbitrary length

Commutation is exact on separated supports. Only pairs on a common
short interval contribute to the interchange error, which grows at
most linearly in the total length.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental Window
variable [Nonempty α] {w d : ℕ} {u : ℝ}

omit [Nonempty α] in
theorem Tested.selfadjoint (h : F.Tested t r) (m n : ℕ) (i : Fin 3) :
    (Q F.S m n i)ᴴ = Q F.S m n i := by
  simp only [Q,Finset.sum_apply,conjTranspose_sum,h.hermitian.spin]

omit [Nonempty α] in
lemma Bounded.spinSum (h : F.Bounded m n t L K) :
    ∑ i, ‖Q F.S m n i‖ ≤ 3 * (L*K) := by
  have he (i : Fin 3) : ‖Q F.S m n i‖ ≤ L * K := by
    rw [Q,Finset.sum_apply]
    refine (norm_sum_le ..).trans ((sum_le_sum fun x hx => h.spins x hx i).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.length) h.size
  exact (sum_le_sum fun i _ => he i).trans_eq (by simp)

def shortCost (L : ℕ) (K : ℝ) := Pair.interchangeCost (budget L K) (3 * (L*K))

lemma shortCost_nonneg (L : ℕ) (K : ℝ) : 0 ≤ shortCost L K := by
  unfold shortCost Pair.interchangeCost
  positivity

theorem Intervals.short_exchange (U : F.Intervals t L K k s) (V : F.Intervals t L K k w)
    (h : F.Tested t r) (hw : F.Windows t L K)
    (hs : 2*w ≤ s) (ht : 2 ≤ w) (hk : p+2 ≤ k) (hx : |u| ≤ 1/8)
    (hm : m ≤ n) (hl : n-m ≤ L) :
    let X := Mixed.left (SymIdx 2 s) (SymIdx 2 w) α (U.value m n u)
    let Y := Mixed.right (SymIdx 2 s) (SymIdx 2 w) α (V.value m n u)
    let C := Pair.crossing α hs (by omega) (x:=u) (by linarith)
    ‖X * Y * C - C * (Y * X)‖ ≤ shortCost L K / (w:ℝ)^p := by
  rcases hm.eq_or_lt with he|hm
  · have hn := shortCost_nonneg L K
    simp only [U.elsewhere m n (by omega),V.elsewhere m n (by omega),map_one,
      one_mul,mul_one,sub_self,norm_zero]
    positivity
  have hc := h.compact m n
  have hq := h.solution hm.le (fun _ => 1)
  rw [← F.basis_Q] at hc hq
  exact (Pair.crossing_defect hs (by omega) (x:=u) (by linarith)
    (U.value m n) (V.value m n)).trans_le
    (Pair.approximate_interchange hq hc (h.selfadjoint m n) (hw m n hm.le hl).spinSum
      (U.valid _ _ hm hl) (V.valid _ _ hm hl) hs ht hk (by simpa using hx))

def Intervals.whole (U : F.Intervals t L K k s) (hu : |u| ≤ 1/2) (d m n : ℕ) :=
  Window.row (truncate (U.realRows hu) d) m n

open Mixed
set_option maxHeartbeats 650000 in
theorem Intervals.long_exchange (U : F.Intervals t L K k s) (V : F.Intervals t L K k w)
    (h : F.Tested t r) (hw : F.Windows t L K) (hL : 2*d+1 ≤ L)
    (hs : 2*w ≤ s) (ht : 2 ≤ w) (hk : p+2 ≤ k) (hx : |u| ≤ 1/8)
    {hu : |u| ≤ 1/2} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : Consistent (U.realRows hu) d δ) (hV : Consistent (V.realRows hu) d δ)
    (hm : m ≤ n) :
    let X := Mixed.left (SymIdx 2 s) (SymIdx 2 w) α (U.whole hu d m n)
    let Y := Mixed.right (SymIdx 2 s) (SymIdx 2 w) α (V.whole hu d m n)
    let C := Pair.crossing α hs (by omega) (x:=u) (by linarith)
    ‖X * Y * C - C * (Y * X)‖ ≤
      (2 * ((n-m:ℕ):ℝ) + 1) * (8*(d:ℝ)+5) * (δ + shortCost L K / (w:ℝ)^p) := by
  let β := SymIdx 2 s
  let γ := SymIdx 2 w
  let f : PairM β α →⋆ₐ[ℂ] PairM (β × γ) α :=
    { Mixed.left β γ α with map_star' := fun X => (Mixed.left_adj X).symm }
  let g : PairM γ α →⋆ₐ[ℂ] PairM (β × γ) α :=
    { Mixed.right β γ α with map_star' := fun X => (Mixed.right_adj X).symm }
  let C := Pair.crossing α hs (by omega) (x:=u) (by linarith)
  have hnn := shortCost_nonneg L K
  have h' : δ ≤ δ + shortCost L K / (w:ℝ)^p := le_add_of_nonneg_right (by positivity)
  have hz : ‖(u:ℂ)‖ ≤ 1/2 := by simpa [Real.norm_eq_abs] using hu
  refine Window.paired f g C (hU.enlarge h') (hV.enlarge h') (hδ.trans h') ?_ ?_ hm
  · intro i j a b hl
    exact U.disjoint V h hl hz
  · intro i j hj hl
    exact (U.short_exchange V h hw hs ht hk hx hj (by omega)).trans
      (le_add_of_nonneg_left hδ)

end Cartesian.Family
end Kpz.Yangian.Corrected

