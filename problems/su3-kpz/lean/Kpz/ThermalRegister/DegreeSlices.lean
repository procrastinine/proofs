import Kpz.ThermalRegister.GradeOperators

/-!
# Degree decomposition of the register

The Levi weights give nonnegative integral degrees. We collect
all summands with the same degree, so estimates on an entire
eigenspace extend to any vector by orthogonality.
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

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

variable (D : LeviBranch A B x s Γ δ ω ρ₀ R)
  (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) (hg : ∀ i, Γ.γ i ⬝ᵥ ω = 1)
  (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)

lemma degree_herm (A : Rep S.𝔤 α) (s : ℝ) (x : Fin N → ℝ) :
    (degree A s x)ᴴ=degree A s x := by simp [degree,A.act_herm]

lemma hermitian_orth {M U V : Matrix α α ℂ} {a b : ℝ}
    (hm : Mᴴ=M) (hu : M*U=(a:ℂ) • U) (hv : M*V=(b:ℂ) • V) (hne : a≠b) :
    ip U V = 0 := by
  have he := ip_left M U V
  rw [hm,hu,hv,ip_scale,ip_scale'] at he
  exact (mul_eq_zero.mp (by rw [sub_mul,he,sub_self] : (a-b)*ip U V=0)).resolve_left
    (sub_ne_zero.mpr hne)

lemma projection_orth {M U : Matrix α α ℂ} {a b : ℝ}
    (hm : Mᴴ=M) (hu : Uᴴ=U) (he : M*U=(a:ℂ) • U)
    (hw : M*W=(b:ℂ) • W) (hne : a≠b) : U*W=0 := by
  have h := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hm,hu,conjTranspose_smul,hu,Complex.star_def,Complex.conj_ofReal] at h
  by_contra hn
  apply hne
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ hn
  dsimp only
  rw [← smul_mul_assoc,← h,Matrix.mul_assoc,hw,mul_smul_comm]

lemma ip_partial {γ : Type} (T : Finset γ) (f : γ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ip (∑ i ∈ T, f i) X = ∑ i ∈ T, ip (f i) X := by
  simp only [ip,pairing,conjTranspose_sum,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]

lemma ip_partial' {γ : Type} (T : Finset γ) (f : γ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    ip X (∑ i ∈ T, f i) = ∑ i ∈ T, ip X (f i) := by
  simp only [ip,pairing,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

namespace LeviBranch

def level (j : R) := ∑ i, D.m j i

def levels := Finset.univ.image D.level
def piece (t : ℕ) := ∑ j, if D.level j = t then D.P j else 0

lemma pieces : ∑ t ∈ D.levels, D.piece t = 1 := by
  unfold piece
  rw [sum_comm]
  simp only [sum_ite_eq,levels,mem_image,mem_univ,true_and,exists_apply_eq_apply,
    ite_true,D.total]

lemma piece_herm (t : ℕ) : (D.piece t)ᴴ=D.piece t := by
  simp [piece,conjTranspose_sum,apply_ite Matrix.conjTranspose,D.herm]

include D hω hg

lemma degree_P (j : R) : degree A s x * D.P j = (D.level j:ℂ) • D.P j := by
  rw [degree,sub_mul,smul_mul_assoc,Matrix.one_mul,D.grade,branchWeight,
      weight_pair hg,hω,← sub_smul,← Complex.ofReal_sub,sub_sub_cancel]
  simp only [level,Nat.cast_sum,Complex.ofReal_sum,Complex.ofReal_natCast]

lemma degree_piece (t : ℕ) : degree A s x * D.piece t = (t:ℂ) • D.piece t := by
  rw [piece,Finset.mul_sum,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [← h,D.degree_P hω hg]
  rw [Matrix.mul_zero,smul_zero]

lemma degree_null (h : degree A s x * W = (k:ℂ) • W) (hk : k < 0) : W = 0 := by
  rw [← Matrix.one_mul W,← D.total,Finset.sum_mul]
  exact sum_eq_zero fun j _ => projection_orth (a:=(D.level j:ℝ)) (degree_herm A s x) (D.herm j)
    (by rw [Complex.ofReal_natCast,D.degree_P hω hg]) h
    (ne_of_gt (hk.trans_le (Nat.cast_nonneg _)))

include hb hw in
lemma raise_null (h : degree A s x * W = 0) (a : Fin N) :
    up A B x a * W = 0 := by
  apply D.degree_null hω hg (up_degree hb hw (k:=0)
    (by rw [h,Complex.ofReal_zero,zero_smul]) a)
  norm_num

lemma piece_energy {M : Matrix α α ℂ} (hm : Commute (degree A s x) M)
    (U : Matrix α α ℂ) : ∑ t ∈ D.levels, ip (D.piece t * U) (M * (D.piece t * U)) =
      ip U (M*U) := by
  have he (t : ℕ) : ip (D.piece t * U) (M * (D.piece t * U)) =
      ip (D.piece t * U) (M*U) := by
    have hs : U = ∑ q ∈ D.levels, D.piece q * U := by
      rw [← Finset.sum_mul,D.pieces,Matrix.one_mul]
    have h₁ : M*U = ∑ q ∈ D.levels, M * (D.piece q * U) := by
      rw [← Finset.mul_sum,← hs]
    conv_rhs => rw [h₁,ip_partial']
    symm
    refine sum_eq_single t (fun q _ hq => ?_) (fun hq => ?_)
    · apply hermitian_orth (a:=(t:ℝ)) (b:=(q:ℝ)) (degree_herm A s x)
      · rw [← Matrix.mul_assoc,D.degree_piece hω hg,smul_mul_assoc,Complex.ofReal_natCast]
      · rw [← Matrix.mul_assoc,hm.eq,Matrix.mul_assoc,← Matrix.mul_assoc _ (D.piece q),
          D.degree_piece hω hg,smul_mul_assoc,mul_smul_comm,Complex.ofReal_natCast]
      exact_mod_cast hq.symm
    have ht : D.piece t=0 := by
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      intro hj
      exact hq (Finset.mem_image.mpr ⟨j,mem_univ _,hj⟩)
    simp [ht,ip,pairing]
  simp_rw [he]
  rw [← ip_partial,← Finset.sum_mul,D.pieces,Matrix.one_mul]

end LeviBranch

end Casimir

end Kpz.ThermalRegister
