import Kpz.ThermalRegister.HighestSlice
import Kpz.ThermalCurrent.VertexRootBlocks

/-!
# Bounds from simultaneous degree eigenvectors

A Hermitian operator commuting with degree can first be estimated
on common eigenvectors and then summed over the degree projections.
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
  (hr : ρ₀ ⬝ᵥ ω = 0) (hl : WeightLine A s x H)

open Kpz.ThermalCurrent.Reduction

theorem on_eigenvectors {T M : Matrix α α ℂ} {a : ℝ}
    (ht : Tᴴ=T) (hm : Mᴴ=M) (hc : Commute T M)
    (h : ∀ (Y : Matrix α α ℂ) (r : ℝ), Y ≠ 0 → T * Y = (k:ℂ) • Y →
      M * Y = (r:ℂ) • Y → r ≤ a)
    (hw : T * W = (k:ℂ) • W) :
    ip W (M*W) ≤ a*hn W^2 := by
  let F : Bool → Matrix α α ℂ := fun b => if b then T else M
  obtain ⟨L,_,P,hP,_,hS⟩ := decompose F (by intro b; cases b <;> simp [F,ht,hm])
  have h₁ (j : L) := (hP j).inv false
  have h₂ (j : L) := (hP j).inv true
  simp only [F,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  have hz (j : L) : ∃ r : ℝ, M * P j = (r:ℂ) • P j := by
    obtain ⟨z,hz⟩ := (hP j).scalar (M*P j)
      (by rw [← Matrix.mul_assoc,(h₁ j).eq,Matrix.mul_assoc,(hP j).idem])
      (by rw [Matrix.mul_assoc,(hP j).idem])
      (fun b => (show Commute M (F b) from by
        cases b
        · exact Commute.refl M
        exact hc.symm).mul_left ((hP j).inv b))
    have he := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul,(hP j).herm,hm,(h₁ j).eq,hz,conjTranspose_smul,(hP j).herm] at he
    have hh := smul_left_injective ℂ (hP j).nonzero he
    refine ⟨z.re,hz.trans ?_⟩
    rw [Complex.re_eq_add_conj,← Complex.star_def,← hh]
    congr 1
    ring
  have hs (X : Matrix α α ℂ) :
      ip W X = ∑ j, ip (P j * W) (P j * X) := by
    have he (j : L) : ip (P j * W) (P j * X) = ip W (P j * X) := by
      rw [ip_left,(hP j).herm,← Matrix.mul_assoc,(hP j).idem]
    simp_rw [he]
    rw [← ip_sum',← Finset.sum_mul,hS,Matrix.one_mul]
  rw [hs,← ip_self,hs,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨r,hr⟩ := hz j
  have he : M*(P j*W) = (r:ℂ) • (P j*W) := by
    rw [← Matrix.mul_assoc,hr,smul_mul_assoc]
  rw [← Matrix.mul_assoc,(h₁ j).eq,Matrix.mul_assoc,he,ip_scale',ip_self]
  by_cases hn' : P j * W = 0
  · simp [hn',hn]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact h _ _ hn' (by rw [← Matrix.mul_assoc,← (h₂ j).eq,Matrix.mul_assoc,hw,mul_smul_comm]) he

namespace LeviBranch

include D hω hg

lemma grade_gap (h : ∀ X, degree A s x * X = 0 → H * X = X) (hh : Hᴴ=H)
    (hd : degree A s x * H=0) (U : Matrix α α ℂ) :
    hn (U-H*U)^2 ≤ ip U (degree A s x * U) := by
  have he (j : R) : degree A s x * D.P j = ((D.level j:ℝ):ℂ) • D.P j := by
    rw [Complex.ofReal_natCast,D.degree_P hω hg]
  rw [← D.mass,D.diagonal he]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sub,← Matrix.mul_assoc]
  by_cases hj : D.level j=0
  · have hh' := h (D.P j) (by rw [he,hj,Nat.cast_zero,Complex.ofReal_zero,zero_smul])
    have ht := congrArg Matrix.conjTranspose hh'
    rw [conjTranspose_mul,(D.herm j),hh] at ht
    simp [ht,hj,hn]
  rw [projection_orth (W:=H) (a:=(D.level j:ℝ)) (b:=0) (degree_herm A s x) (D.herm j)
      (he j) (by rw [hd,Complex.ofReal_zero,zero_smul]) (by exact_mod_cast hj),
    Matrix.zero_mul,sub_zero]
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj)

lemma grade_sum {M : Matrix α α ℂ} (hm : Commute (degree A s x) M)
    {a : ℝ} (he : ∀ (t : ℕ) (U : Matrix α α ℂ), degree A s x * U = (t:ℂ) • U →
      ip U (M*U) ≤ a*((t:ℝ)+1)*hn U^2) (U : Matrix α α ℂ) :
    ip U (M * U) ≤ a * (ip U (degree A s x * U) + hn U^2) := by
  have hh := sum_le_sum (s:=D.levels) fun t _ =>
    he t (D.piece t * U) (by rw [← Matrix.mul_assoc,D.degree_piece hω hg,smul_mul_assoc])
  rw [D.piece_energy hω hg hm] at hh
  refine hh.trans_eq ?_
  have h₁ : hn U^2 = ∑ t ∈ D.levels, hn (D.piece t * U)^2 := by
    simpa only [Matrix.one_mul,ip_self] using
      (D.piece_energy hω hg (Commute.one_right _) U).symm
  rw [← D.piece_energy hω hg (Commute.refl _) U,h₁,← Finset.sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl fun t _ => by
    rw [← Matrix.mul_assoc,D.degree_piece hω hg,smul_mul_assoc,
      ← Complex.ofReal_natCast,ip_scale',ip_self]; ring

end LeviBranch

end Casimir

end Kpz.ThermalRegister
