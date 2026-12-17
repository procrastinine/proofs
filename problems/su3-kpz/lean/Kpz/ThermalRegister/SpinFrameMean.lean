import Kpz.ThermalRegister.SpinFrame

/-!
# First moments of the sector frame

The channel on the identity records the dimension of the sector.
Its action on the spin is fixed by the sector Casimir, by applying
the double commutator identity before summing the frame.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {β : Type} [Fintype β] [DecidableEq β]

def intensity (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :=
  dim (A:=A) Sec i / Fintype.card α

lemma intensity_pos (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    0 < intensity (A:=A) Sec i :=
  div_pos (dim_pos (A:=A) Sec i) (by exact_mod_cast Fintype.card_pos)

lemma dimension_eq (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    dim (A:=A) Sec i = Fintype.card α * intensity (A:=A) Sec i := by
  rw [intensity,mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

lemma frame_mass (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    ∑ p : α × α, hn (Sec.P i (unit p))^2 = dim (A:=A) Sec i := by
  have he := congrArg Complex.re (projected_sum (A:=A) Sec i)
  rw [Complex.re_sum,Complex.ofReal_re] at he
  simpa only [hn_sq,pairing] using he

theorem frame_one (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    frame (Sec.P i) 1 = (intensity (A:=A) Sec i:ℂ) • 1 := by
  have h (b : Fin N) :
      frame (Sec.P i) 1 * A.T b = A.T b * frame (Sec.P i) 1 := by
    have hh : frame (Sec.P i) (adM (A.T b) 1) = adM (A.T b) (frame (Sec.P i) 1) :=
      LinearMap.congr_fun (sector_covariant (A:=A) Sec i b) 1
    rw [ad_apply,Matrix.one_mul,Matrix.mul_one,sub_self,map_zero,ad_apply] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  obtain ⟨z,hz⟩ := A.irred _ h
  have ht := congrArg Matrix.trace hz
  rw [frame_apply,trace_sum,trace_smul,trace_one,smul_eq_mul] at ht
  simp only [Matrix.mul_one] at ht
  have hp := projected_sum (A:=A) Sec i
  simp only [pairing] at hp
  rw [hp] at ht
  have h₀ : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hz,intensity,Complex.ofReal_div,Complex.ofReal_natCast,ht,mul_div_cancel_right₀ _ h₀]

lemma quadratic_sum (A : Rep S.𝔤 α) (Y : Matrix α α ℂ) (hy : A.cas Y = (c:ℂ) • Y) :
    ∑ b, A.T b * Y * A.T b = ((N*A.cT-c/2:ℝ):ℂ) • Y := by
  have ht : A.cas Y = (∑ b, A.T b * A.T b)*Y + Y*(∑ b, A.T b * A.T b) -
      (2:ℂ) • (∑ b, A.T b * Y * A.T b) := by
    rw [Rep.cas,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [two_smul]
    noncomm_ring
  rw [generator_casimir,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,hy] at ht
  apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
  have hh := eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp ht.symm).symm
  dsimp only
  rw [hh,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
  module

lemma frame_quadratic (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (i : Fin (Sec.k+1)) :
    ∑ b, frame (Sec.P i) (A.T b) * A.T b =
      ((N*A.cT-e i/2:ℝ):ℂ) • frame (Sec.P i) 1 := by
  simp only [frame_apply,Matrix.mul_one,Finset.sum_mul,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [Matrix.mul_assoc,← Finset.mul_sum]
  rw [← mul_smul_comm]
  congr 1
  simpa only [Matrix.mul_assoc] using quadratic_sum A _ (he i (unit p))

theorem frame_spin (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (i : Fin (Sec.k+1)) (x : Fin N → ℝ) :
    frame (Sec.P i) (A.act x) =
      ((intensity (A:=A) Sec i*(1 - e i/(2*(N*A.cT))):ℝ):ℂ) • A.act x := by
  have ha' : A.cT ≠ 0 := fun h => by rw [h,mul_zero] at ha; exact lt_irrefl _ ha
  obtain ⟨z,hz⟩ := (sector_covariant (A:=A) Sec i).act Sec ha'
  have hh (b : Fin N) : frame (Sec.P i) (A.T b) = z • A.T b := by
    simpa only [Rep.act_single_smul,Complex.ofReal_one,one_smul] using hz (Pi.single b 1)
  have ht := frame_quadratic he i
  simp only [hh,smul_mul_assoc,← Finset.smul_sum,generator_casimir,frame_one,smul_smul] at ht
  have hk := smul_left_injective ℂ (one_ne_zero : (1:Matrix α α ℂ) ≠ 0) ht
  rw [hz]
  congr 1
  have h₀ : ((N*A.cT:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  apply mul_right_cancel₀ h₀
  rw [hk]
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  have hn := S.N_pos
  have ht' := pos_of_mul_pos_right ha (Nat.cast_nonneg _)
  field_simp

end Casimir

end Kpz.ThermalRegister
