import Kpz.Ballistic.BallisticRank
import Kpz.Profile.WaveUniformSpectral
import Kpz.Profile.ScatterLift
import Kpz.ThermalDefect.RectangularRoots

/-!
# An eigenbasis for a type A field

We take coordinates of Lie directions in the defining representation.
In a basis ordered by decreasing field, the blocks of equal eigenvalues
are contiguous. Trace pairing in this representation agrees with the
Euclidean pairing of Lie coordinates.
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

abbrev algebra (S : Kpz.LaxFamily.Setting n d) :=
  S.𝔤.scale (Real.sqrt 2) (by positivity)

structure Frame (d : ℕ) where
  u : Matrix.unitaryGroup (Fin d) ℂ
  spec : Fin d → ℝ
  sorted : Antitone spec

variable (F : Frame d)

def Frame.view : One d ≃⋆ₐ[ℂ] One d :=
  Unitary.conjStarAlgAut ℂ (One d) (star F.u)

def Frame.read (S : Kpz.LaxFamily.Setting n d) (p : Fin n → ℝ) : One d :=
  F.view ((unitScale S.V).act p)

def diagR (l : Fin d → ℝ) : One d := diagonal fun i => (l i : ℂ)

def Frame.Adapted (S : Kpz.LaxFamily.Setting n d) (p : Fin n → ℝ) : Prop :=
  F.read S p = diagR F.spec

theorem exists_frame (S : Kpz.LaxFamily.Setting n d) (p : Fin n → ℝ) :
    ∃ F : Frame d, F.Adapted S p := by
  obtain ⟨U,l,hU,hl,he,_⟩ :=
    UniformColour.Certificate.Angular.sorted_basis ((unitScale S.V).act_herm p)
  refine ⟨⟨⟨U,Matrix.mem_unitaryGroup_iff'.mpr hU⟩,l,hl⟩,?_⟩
  rw [Frame.Adapted,Frame.read,Frame.view,Unitary.conjStarAlgAut_star_apply]
  exact he

theorem Frame.trace_view (M : One d) : trace (F.view M) = trace M := by
  rw [view,Unitary.conjStarAlgAut_star_apply,trace_mul_cycle,
    Matrix.mem_unitaryGroup_iff.mp F.u.property,one_mul]

theorem Frame.rotate_read (S : Kpz.LaxFamily.Setting n d) (q : Fin n → ℝ) :
    rotate F.u.val (F.read S q) = (unitScale S.V).act q := by
  rw [read,view,Unitary.conjStarAlgAut_star_apply,rotate,← mul_assoc,← mul_assoc,
    Matrix.mem_unitaryGroup_iff.mp F.u.property,one_mul,mul_assoc,← star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp F.u.property,mul_one]

theorem Frame.herm (S : Kpz.LaxFamily.Setting n d) (q : Fin n → ℝ) :
    (F.read S q).IsHermitian := by
  rw [IsHermitian,read,← Matrix.star_eq_conjTranspose,← map_star,
    Matrix.star_eq_conjTranspose,Rep.act_herm]

theorem Frame.traceless (S : Kpz.LaxFamily.Setting n d) (q : Fin n → ℝ) :
    trace (F.read S q) = 0 := by
  rw [read,F.trace_view,Rep.trace_act]

theorem Frame.realize (hS : IsDefiningSU S) {M : One d}
    (hh : M.IsHermitian) (ht : trace M = 0) : ∃ q, F.read S q = M := by
  have htr : trace (F.view.symm M) = 0 := by
    rw [← F.trace_view (F.view.symm M),StarAlgEquiv.apply_symm_apply,ht]
  obtain ⟨z,hz⟩ := Yangian.Unitary.traceless_mem hS htr
  have h : ((unitScale S.V).lc z)ᴴ = (unitScale S.V).lc z := by
    rw [hz,← Matrix.star_eq_conjTranspose,← map_star,Matrix.star_eq_conjTranspose,hh.eq]
  refine ⟨fun b => (z b).re,?_⟩
  rw [read,← Rep.lc_eq_act_of_herm _ (defining_positive (S:=S)).ne' h,
    hz,StarAlgEquiv.apply_symm_apply]

theorem Frame.injective (S : Kpz.LaxFamily.Setting n d) : Function.Injective (F.read S) :=
  F.view.injective.comp ((unitScale S.V).act_injective (defining_positive (S:=S)).ne')

theorem Frame.bracket_iff [NeZero d] {S : Kpz.LaxFamily.Setting n d} :
    lieBracket (algebra S) p q = 0 ↔ F.read S p * F.read S q = F.read S q * F.read S p := by
  have hj : Function.Injective F.view := F.view.injective
  rw [read,read,← map_mul,← map_mul,hj.eq_iff,← sub_eq_zero (a := _ * _),
    act_bracket,smul_eq_zero,or_iff_right Complex.I_ne_zero]
  exact ⟨fun h => by rw [h,Rep.act_zero],act_injective (defining_positive (S:=S)).ne'⟩

def entries (M : One d) (i : Fin d) : ℝ := (M i i).re

lemma real_diagonal {M : One d} (hh : M.IsHermitian) (i : Fin d) :
    (entries M i : ℂ) = M i i := Complex.conj_eq_iff_re.mp (hh.apply i i)

lemma sum_entries (M : One d) : ∑ i, entries M i = (trace M).re := by
  simp [entries,trace]

lemma Frame.pairing [NeZero d] (hS : IsDefiningSU S) (p q : Fin n → ℝ) :
    trace (F.read S p * F.read S q) = ((p ⬝ᵥ q : ℝ) : ℂ) := by
  have h := ntr_act_mul (V:=unitScale S.V) p q
  rw [ntr,Fintype.card_fin,basis_norm hS] at h
  rw [read,read,← map_mul,F.trace_view]
  push_cast at h
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp [hd] at h
  exact h

end Colours

end Kpz.Ballistic
