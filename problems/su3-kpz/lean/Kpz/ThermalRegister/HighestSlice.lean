import Kpz.ThermalRegister.RaiseEnergy
import Kpz.ThermalRegister.PowerIsometry
import Kpz.ThermalCurrent.VertexRootOverlap

/-!
# The degree zero space

Neutral generators act by their means on the highest line and
positive generators annihilate every vector of degree zero.
The spin-word overlap argument therefore gives uniqueness of
the degree zero line.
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

include hl in
lemma WeightLine.compress (Y : Matrix α α ℂ) :
    H*Y*H=Matrix.trace (H*Y) • H := by
  have hn : H≠0 := by
    intro h
    have ht := hl.trace
    rw [h,Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨m,_,V,hV,he⟩ := projection_isometry hl.herm hl.idem hn
  have hm : m=1 := by
    have ht := hl.trace
    rw [← he,Matrix.trace_mul_comm,hV,Matrix.trace_one,Fintype.card_fin] at ht
    exact_mod_cast ht
  subst m
  have ht (Z : One 1) : Z = Matrix.trace Z • (1:One 1) := by
    ext i j
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    simp [hi,hj,Matrix.trace]
  rw [← he,Matrix.mul_assoc V Vᴴ Y,Matrix.trace_mul_comm V (Vᴴ*Y),
    ← Matrix.mul_assoc _ V Vᴴ,Matrix.mul_assoc V (Vᴴ*Y)]
  conv_lhs => rw [ht (Vᴴ*Y*V),Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

include hb in
lemma neutral_herm (A : Rep S.𝔤 α) (x : Fin N → ℝ) (a : Fin N) :
    (neutral A B x a)ᴴ=neutral A B x a := by
  have hh := congrArg Matrix.conjTranspose (sum_parts hb A x a)
  rw [conjTranspose_add,conjTranspose_add,conjTranspose_conjTranspose,A.herm,
    ← sum_parts hb A x a] at hh
  exact add_left_cancel (a:=up A B x a + (up A B x a)ᴴ)
    (by exact (show up A B x a + (up A B x a)ᴴ + (neutral A B x a)ᴴ =
      (up A B x a)ᴴ + (neutral A B x a)ᴴ + up A B x a by abel).trans (hh.trans (by abel)))

section
variable {m : ℕ} [NeZero m] {A : Rep S.𝔤 (Fin m)} {H W : One m}
  (D' : LeviBranch A B x s Γ δ ω ρ₀ R) (hl' : WeightLine A s x H)
open Extreme

include D' hω hg hb hw hr hl'

theorem LeviBranch.degree_zero (h : degree A s x * W = 0) : H*W=W := by
  let U := W-H*W
  have hz : H*U=0 := by rw [show U=W-H*W from rfl,mul_sub,← Matrix.mul_assoc,hl'.idem,sub_self]
  by_contra hn
  have hu : U ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hz'
    have ht := hl'.trace
    rw [show H=0 from Matrix.ext hz',Matrix.trace_zero] at ht
    exact zero_ne_one ht
  obtain ⟨a,b,hab⟩ : ∃ a b, U a b ≠ 0 := by
    by_contra! hm
    exact hu (Matrix.ext hm)
  let F : Matrix Unit (Fin m) ℂ := Matrix.single () i 1
  let G : Matrix (Fin m) Unit ℂ := Matrix.single b () 1
  have hf : F*H ≠ 0 := by
    intro he
    apply hij
    simpa [F,Matrix.mul_apply,Matrix.single_apply] using congrArg (fun M => M () j) he
  have hg' : U*G ≠ 0 := by
    intro he
    apply hab
    simpa [G,Matrix.mul_apply,Matrix.single_apply] using congrArg (fun M => M a ()) he
  apply overlap (V:=A) hf hg' _ (by rw [Matrix.mul_assoc,← Matrix.mul_assoc H U,hz,
    Matrix.zero_mul,Matrix.mul_zero])
  have hl'₁ := D'.top hω hg hl'
  have hs (r : Fin N) : F*H*((up A B x r)ᴴ + neutral A B x r) =
      ((s*x r:ℝ):ℂ) • (F*H) := by
    have h₁ := congrArg Matrix.conjTranspose (D'.raise_null hω hg hb hw hl'₁ r)
    rw [conjTranspose_mul,hl'.herm,conjTranspose_zero] at h₁
    have h₂ := congrArg Matrix.conjTranspose (D'.neutral_line hω hg hb hw hr hl' r)
    rw [conjTranspose_mul,hl'.herm,neutral_herm hb,conjTranspose_smul,hl'.herm,
      Complex.star_def,Complex.conj_ofReal] at h₂
    rw [Matrix.mul_assoc,mul_add,h₁,h₂,zero_add,Matrix.mul_smul]
  have hs' (r : Fin N) : up A B x r * (U*G)=0 := by
    unfold U
    rw [← Matrix.mul_assoc,mul_sub,← Matrix.mul_assoc,D'.raise_null hω hg hb hw hl'₁,
      D'.raise_null hω hg hb hw h,Matrix.zero_mul,sub_self,Matrix.zero_mul]
  rintro _ ⟨v,rfl⟩
  rw [A.lc_apply]
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  exact Submodule.mem_sup.mpr ⟨_,⟨_,hs r⟩,_,⟨⟨_,rfl⟩,hs' r⟩,by
    rw [← sum_parts hb A x r]; abel⟩

end

end Casimir

end Kpz.ThermalRegister

