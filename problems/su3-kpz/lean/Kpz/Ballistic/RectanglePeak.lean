import Kpz.Ballistic.RectangleTop

/-!
# Joint eigenvalues at the maximum of the field

The unitary that orders the field lifts to the auxiliary space.
After this rotation the highest vector gives a joint eigenvalue for
the field and every central direction. No block of a joint spectral
decomposition can have a larger field eigenvalue.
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

open Kpz.ThermalCurrent.Reduction Gaps

variable {J : Type} [Fintype J] {H K : Mat ι} (Q : Resolution (two H K) J)

lemma read_value {x : ι → ℂ} {t : ℝ} (i : J) (k : Bool)
    (hx : two H K k *ᵥ x = (t:ℂ) • x) (hne : Q.P i *ᵥ x ≠ 0) :
    Q.value i k = t := by
  have he := congrArg (fun y => Q.P i *ᵥ y) hx
  rw [mulVec_mulVec,((Q.block i).inv k).eq,Q.eigen,smul_mulVec,mulVec_smul] at he
  exact_mod_cast smul_left_injective ℂ hne he

lemma meets_block {x : ι → ℂ} (hx : x ≠ 0) : ∃ i, Q.P i *ᵥ x ≠ 0 := by
  by_contra! hz
  apply hx
  rw [← Matrix.one_mulVec x,← Q.total,sum_mulVec]
  exact sum_eq_zero fun i _ => hz i

lemma undo (U : Matrix.unitaryGroup ι ℂ) (x : ι → ℂ) :
    U.val *ᵥ (U.valᴴ *ᵥ x) = x := by
  rw [mulVec_mulVec,← star_eq_conjTranspose,mem_unitaryGroup_iff.mp U.property,one_mulVec]

lemma rotate_eigen (U : Matrix.unitaryGroup ι ℂ) {x : ι → ℂ} {t : ℝ}
    (hx : H *ᵥ x = (t:ℂ) • x) :
    rotate U.val H *ᵥ (U.val *ᵥ x) = (t:ℂ) • (U.val *ᵥ x) := by
  rw [rotate,mulVec_mulVec,Matrix.mul_assoc,← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.mp U.property,mul_one,← mulVec_mulVec,hx,mulVec_smul]

lemma upper_eigen (hl : Antitone l) (U : Matrix.unitaryGroup ι ℂ)
    (h : H = rotate U.val (R.action (diagR l))) (j : J) :
    Q.value j false ≤ s * initial a l := by
  by_contra! ht
  have hz (x : ι → ℂ) : Q.P j *ᵥ (U.val *ᵥ x) = 0 := by
    have hx := span_below R hl x
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,hb,he⟩ := hx
      by_contra hn
      have hy : H *ᵥ (U.val *ᵥ x) = (t:ℂ) • (U.val *ᵥ x) := by rw [h]; exact rotate_eigen U he
      exact (lt_of_le_of_lt hb ht).ne' (read_value Q j false hy hn)
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add,mulVec_add,hx,hy,add_zero]
    | smul c x _ hx => rw [mulVec_smul,mulVec_smul,hx,smul_zero]
  refine (Q.block j).nonzero (Matrix.ext_iff_mulVec.mpr fun x => ?_)
  simpa only [undo,zero_mulVec] using hz (U.valᴴ *ᵥ x)

theorem peak (F : Frame d) (l : Fin d → ℝ) (U : Matrix.unitaryGroup ι ℂ)
    (h : H = rotate U.val (R.action (diagR F.spec)))
    (h' : K = rotate U.val (R.action (diagR l))) :
    ∃ i, (∀ j, Q.value j false ≤ Q.value i false) ∧ Q.value i true = s * initial a l := by
  have hn : U.val *ᵥ R.ξ ≠ 0 := by
    intro hz
    have he := congrArg (fun y => U.valᴴ *ᵥ y) hz
    rw [mulVec_mulVec,← star_eq_conjTranspose,mem_unitaryGroup_iff'.mp U.property,
      one_mulVec,mulVec_zero] at he
    have hu := R.unit
    rw [he,dotProduct_zero] at hu
    exact zero_ne_one hu
  obtain ⟨i,hi⟩ := meets_block Q hn
  have hp : Q.value i false = s * initial a F.spec := by
    refine read_value Q i false ?_ hi
    change H *ᵥ _ = _
    rw [h]
    exact rotate_eigen U (extremal_diag R R.toPrimitive.highest _)
  refine ⟨i,fun j => (upper_eigen R Q F.sorted U h j).trans_eq hp.symm,
    read_value Q i true ?_ hi⟩
  change K *ᵥ _ = _
  rw [h']
  exact rotate_eigen U (extremal_diag R R.toPrimitive.highest _)

end Colours

end Kpz.Ballistic
