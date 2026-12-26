import Kpz.Ballistic.ColourFrame

/-!
# The maximal field value of a rectangle

A diagonal field acts on the rectangular highest vector by the
width times the sum over the first rows. If the entries of the
field decrease, lowering a weight can only decrease this value.
Cyclicity then gives the bound on the full representation.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalOrder
open Kpz.ThermalDefect.Slots.Rectangular

namespace Colours

variable {d n : ℕ} {S : Kpz.LaxFamily.Setting n d} {p q : Fin n → ℝ}

open Kpz.Profile.Scatter.Sectors

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a s : ℕ} (R : RectangleModule ι d a s)
    {l : Fin d → ℝ}

def initial (a : ℕ) (l : Fin d → ℝ) := ∑ i, if i.val < a then l i else 0

lemma extremal_diag {x : ι → ℂ}
    (hx : Extremal R.X x (fun i => (Scatter.level a s i : ℂ))) (l : Fin d → ℝ) :
    R.action (diagR l) *ᵥ x = ((s * initial a l : ℝ) : ℂ) • x := by
  rw [diagR,← sum_single_eq_diagonal,map_sum,sum_mulVec,initial,mul_sum,
    Complex.ofReal_sum,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [R.action_single,smul_mulVec,hx.diag,smul_smul]
  by_cases hi : i.val < a <;> simp [Scatter.level,hi,mul_comm]

lemma lower_diag {x : ι → ℂ} {t : ℝ}
    (hx : R.action (diagR l) *ᵥ x = (t:ℂ) • x) (i j : Fin d) :
    R.action (diagR l) *ᵥ (R.X i j *ᵥ x) =
      ((l j - l i + t : ℝ) : ℂ) • (R.X i j *ᵥ x) := by
  have he : diagR l * Matrix.single j i 1 - Matrix.single j i 1 * diagR l =
      ((l j - l i : ℝ) : ℂ) • Matrix.single j i 1 := by
    ext u v
    rw [Matrix.sub_apply,diagR,diagonal_mul,mul_diagonal,Matrix.smul_apply,
      Matrix.single_apply]
    split
    · next h => obtain ⟨rfl,rfl⟩ := h; simp
    · simp
  have hb := R.action_bracket (diagR l) (Matrix.single j i 1)
  rw [he,map_smul,R.action_single,one_smul,eq_sub_iff_add_eq] at hb
  rw [mulVec_mulVec,← hb,add_mulVec,smul_mulVec,← mulVec_mulVec,hx,mulVec_smul,
    Complex.ofReal_add,add_smul]

def below (l : Fin d → ℝ) : Set (ι → ℂ) :=
  {x | ∃ t : ℝ, t ≤ s * initial a l ∧ R.action (diagR l) *ᵥ x = (t:ℂ) • x}

lemma lower_below (hl : Antitone l) : Lower (Submodule.span ℂ (below R l)) R.X := by
  intro i j hij x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,he⟩ := hx
    exact Submodule.subset_span ⟨_,by linarith [hl hij.le],lower_diag R he i j⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mulVec_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [mulVec_smul]
    exact Submodule.smul_mem _ c hx

theorem span_below (hl : Antitone l) (x : ι → ℂ) :
    x ∈ Submodule.span ℂ (below R l) := by
  have hs := R.cyclic _ (Sectors.highest R.toPrimitive.highest)
    (Sectors.stable R.bracket _) x
  exact hs _ (lower_below R hl) fun y hy =>
    Submodule.subset_span ⟨_,le_rfl,extremal_diag R hy _⟩

end Colours

end Kpz.Ballistic
