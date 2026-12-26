import Kpz.Ballistic.ColourFrame

/-!
# Central directions in an ordered eigenbasis

For the defining representation, a direction is central precisely when
it acts by a scalar on each eigenspace of the field. To test centrality
we can subtract the trace of any Hermitian matrix, so diagonal matrix
units and symmetric off-diagonal pairs suffice.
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

variable {F : Frame d} [NeZero d]

omit [NeZero d] in
lemma herm_diagR (l : Fin d → ℝ) : (diagR l).IsHermitian := by
  ext i j
  by_cases he : i = j <;> simp [diagR,he,eq_comm]

omit [NeZero d] in
lemma commute_diag {l : Fin d → ℝ} {M : One d} :
    diagR l * M = M * diagR l ↔ ∀ i j, l i ≠ l j → M i j = 0 := by
  constructor
  · intro h i j hij
    have he := congrArg (fun A : One d => A i j) h
    change (diagR l * M) i j = (M * diagR l) i j at he
    rw [diagR,diagonal_mul,mul_diagonal,mul_comm (M i j)] at he
    exact by_contra fun hn => hij (Complex.ofReal_injective (mul_right_cancel₀ hn he))
  · intro h
    ext i j
    rw [diagR,diagonal_mul,mul_diagonal]
    by_cases he : l i = l j
    · rw [he,mul_comm]
    rw [h i j he,mul_zero,zero_mul]

lemma Frame.realize_shift (F : Frame d) (hS : IsDefiningSU S)
    {M : One d} (hh : M.IsHermitian) :
    ∃ (q : Fin n → ℝ) (r : ℝ), M = F.read S q + (r : ℂ) • (1 : One d) := by
  let r := (trace M).re / (d:ℝ)
  have hr : (r:ℂ) = trace M / (d:ℂ) := by
    have he : ((trace M).re : ℂ) = trace M := by
      refine Complex.conj_eq_iff_re.mp ?_
      change star (trace M) = _
      rw [← trace_conjTranspose,hh.eq]
    simp [r,he]
  have hm : (M - (r : ℂ) • (1 : One d)).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,hh.eq]
    simp
  have ht : trace (M - (r : ℂ) • (1 : One d)) = 0 := by
    rw [trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin,hr,
      div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne d),sub_self]
  obtain ⟨q,hq⟩ := F.realize hS hm ht
  exact ⟨q,r,by rw [hq,sub_add_cancel]⟩

omit [NeZero d] in
lemma shift_iff (A B : One d) (z : ℂ) :
    A * (B + z • (1 : One d)) = (B + z • (1 : One d)) * A ↔ A * B = B * A := by
  rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,add_left_inj]

lemma central_commutes (hS : IsDefiningSU S) (hp : F.Adapted S p)
    (hq : q ∈ Drude.center (algebra S) p)
    {M : One d} (hh : M.IsHermitian) (hm : diagR F.spec * M = M * diagR F.spec) :
    F.read S q * M = M * F.read S q := by
  obtain ⟨a,z,rfl⟩ := F.realize_shift hS hh
  rw [shift_iff,← show F.read S p = _ from hp,← F.bracket_iff] at hm
  rw [shift_iff,eq_comm,← F.bracket_iff]
  exact Drude.mem_center.mp hq a (mem_centralizer.mpr hm)

/-- The diagonal entries of a central direction are constant on each block. -/
theorem central_form (hS : IsDefiningSU S) (hp : F.Adapted S p)
    (hq : q ∈ Drude.center (algebra S) p) :
    F.read S q = diagR (entries (F.read S q)) ∧
      ∀ i j, F.spec i = F.spec j → entries (F.read S q) i = entries (F.read S q) j := by
  have hc := @central_commutes _ _ _ _ _ _ _ hS hp hq
  constructor
  · ext i j
    by_cases hij : i = j
    · subst j
      rw [diagR,diagonal_apply_eq,real_diagonal (F.herm S q)]
    rw [diagR,diagonal_apply_ne _ hij]
    have he := hc (M:=Matrix.single j j 1) (by simp [IsHermitian,conjTranspose_single])
      (commute_diag.mpr (fun a b h => by
        rw [Matrix.single_apply,ite_eq_right]
        rintro ⟨rfl,rfl⟩
        exact h rfl))
    have ht := Matrix.ext_iff.mpr he i j
    rwa [mul_single_apply_same,mul_one,single_mul_apply_of_ne _ _ _ _ _ hij] at ht
  · intro i j hij
    by_cases he : i = j
    · rw [he]
    have hm := hc (M:=Matrix.single i j 1 + Matrix.single j i 1)
      (by simp [IsHermitian,conjTranspose_single,add_comm])
      (commute_diag.mpr (fun a b h => by
        rw [Matrix.add_apply,Matrix.single_apply,Matrix.single_apply,ite_eq_right,ite_eq_right,add_zero]
        · rintro ⟨rfl,rfl⟩; exact h hij.symm
        · rintro ⟨rfl,rfl⟩; exact h hij))
    have ht := Matrix.ext_iff.mpr hm i j
    rw [mul_add,add_mul,Matrix.add_apply,Matrix.add_apply,mul_single_apply_same,
      single_mul_apply_same,mul_single_apply_of_ne _ _ _ _ _ (Ne.symm he),
      single_mul_apply_of_ne _ _ _ _ _ he,add_zero,add_zero,mul_one,one_mul] at ht
    exact congrArg Complex.re ht

theorem central_of_form (hp : F.Adapted S p) {l : Fin d → ℝ}
    (hq : F.read S q = diagR l) (hl : ∀ i j, F.spec i = F.spec j → l i = l j) :
    q ∈ Drude.center (algebra S) p := by
  refine Drude.mem_center.mpr fun a ha => ?_
  rw [mem_centralizer,F.bracket_iff,show F.read S p = _ from hp,commute_diag] at ha
  rw [F.bracket_iff,hq,eq_comm,commute_diag]
  exact fun i j h => ha i j (mt (hl i j) h)

end Colours

end Kpz.Ballistic
