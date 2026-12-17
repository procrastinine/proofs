import Kpz.ThermalCurrent.VertexQuadraticModes

/-!
# Singular values of the contracted raising maps

A nonzero covariant contraction connects one pair of Casimir blocks.
Schur's lemma on both sides makes the two squares scalar there. The
normalized trace identity bounds this common scalar below without a
dimension formula.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

variable {m l : ℕ} {A₀ : Rep G (Fin n)} {A₁ : Rep G (Fin m)} {A₂ : Rep G (Fin l)}
open scoped ComplexOrder

namespace Modes

variable (M : Modes A₀ V s h) (M' : Modes A₁ V (s+1) h)
    (D : Transition A₀ A₁)

structure Factors where
  i : M.F
  j : M'.F
  start : M.f i = 0
  finish : M'.f j = 2
  src : D.contracted V * M.P.P i = D.contracted V
  dst : M'.P.P j * D.contracted V = D.contracted V
  weight : ℝ
  lower : V.cT ≤ weight
  from_eq : (D.contracted V)ᴴ * D.contracted V = (weight:ℂ) • M.P.P i
  to_eq : D.contracted V * (D.contracted V)ᴴ = (weight:ℂ) • M'.P.P j

private lemma target_weight [NeZero m] [NeZero d] {j : M'.F} {z : ℂ}
    (hp : 0 < V.cT)
    (he : D.contracted V * (D.contracted V)ᴴ = z • M'.P.P j) :
    (z.re:ℂ) = z ∧ V.cT ≤ z.re := by
  have h := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,he,conjTranspose_smul,
    M'.P.herm,Complex.star_def] at h
  have hr := Complex.conj_eq_iff_re.mp (smul_left_injective ℂ (M'.P.nonzero j) h.symm)
  have ht := D.norm_contracted (V:=V)
  rw [he,← hr,ntr_smul] at ht
  have hv := congrArg Complex.re ht
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re] at hv
  have hP := re_ntr_conjTranspose_mul_self_nonneg (1 - M'.P.P j)
  rw [conjTranspose_sub,conjTranspose_one,M'.P.herm,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_mul,M'.P.idem,Matrix.one_mul,sub_self,sub_zero,
    ntr_sub,ntr_one,Complex.sub_re,Complex.one_re] at hP
  have hn := re_ntr_conjTranspose_mul_self_pos _ (M'.P.nonzero j)
  rw [M'.P.herm,M'.P.idem] at hn
  have hz : 0 ≤ z.re := nonneg_of_mul_nonneg_left (hv.symm ▸ hp.le) hn
  exact ⟨hr,by nlinarith⟩

private lemma factors_of_support [NeZero m] [NeZero d] (hp : 0 < V.cT)
    (i : M.F) (j : M'.F) (hi : M.f i = 0) (hj : M'.f j = 2)
    (h₀ : D.contracted V * M.P.P i = D.contracted V)
    (h₁ : M'.P.P j * D.contracted V = D.contracted V) :
    Nonempty (Factors M M' D) := by
  have e₀ : M.P.P i * (D.contracted V)ᴴ = (D.contracted V)ᴴ := by
    simpa only [conjTranspose_mul,M.P.herm] using congrArg Matrix.conjTranspose h₀
  have e₁ : (D.contracted V)ᴴ * M'.P.P j = (D.contracted V)ᴴ := by
    simpa only [conjTranspose_mul,M'.P.herm] using congrArg Matrix.conjTranspose h₁
  obtain ⟨v,hv⟩ := M.irred i ((D.contracted V)ᴴ * D.contracted V)
    (by rw [← Matrix.mul_assoc,e₀]) (by rw [Matrix.mul_assoc,h₀]) (fun a => by
      change (D.contracted V)ᴴ * D.contracted V * generators A₀ V a =
        generators A₀ V a * ((D.contracted V)ᴴ * D.contracted V)
      rw [Matrix.mul_assoc,← D.contraction,← Matrix.mul_assoc,← D.contraction_star,
        Matrix.mul_assoc])
  obtain ⟨w,hw⟩ := M'.irred j (D.contracted V * (D.contracted V)ᴴ)
    (by rw [← Matrix.mul_assoc,h₁]) (by rw [Matrix.mul_assoc,e₁]) (fun a => by
      change D.contracted V * (D.contracted V)ᴴ * generators A₁ V a =
        generators A₁ V a * (D.contracted V * (D.contracted V)ᴴ)
      rw [Matrix.mul_assoc,← D.contraction_star,← Matrix.mul_assoc,← D.contraction,
        Matrix.mul_assoc])
  have e : w = v := by
    apply smul_left_injective ℂ (D.nonzero hp)
    have eq := Matrix.mul_assoc (D.contracted V) (D.contracted V)ᴴ (D.contracted V)
    rwa [hw,hv,Matrix.smul_mul,Matrix.mul_smul,h₀,h₁] at eq
  obtain ⟨hr,hb⟩ := target_weight M' D hp hw
  exact ⟨⟨i,j,hi,hj,h₀,h₁,w.re,hb,by rw [hr,e,hv],by rw [hr,hw]⟩⟩

theorem factors [NeZero n] [NeZero m] [NeZero d]
    (hp : 0 < V.cT) (hh : 3 ≤ h) (h₀ : N*A₀.cT = levelCas s h)
    (h₁ : N*A₁.cT = levelCas (s+1) h) : Nonempty (Factors M M' D) := by
  classical
  have split : ∑ j, ∑ i, M'.P.P j * D.contracted V * M.P.P i = D.contracted V := by
    simp only [← Matrix.mul_sum,M.P.complete,Matrix.mul_one,← Matrix.sum_mul,
      M'.P.complete,Matrix.one_mul]
  obtain ⟨j,i,hji⟩ : ∃ j i, M'.P.P j * D.contracted V * M.P.P i ≠ 0 := by
    by_contra! h
    simp only [h,sum_const_zero] at split
    exact D.nonzero hp split.symm
  have sel := M.select M' D h₀ h₁ hh
  obtain ⟨hi,hj⟩ := sel i j hji
  have hs : M'.P.P j * D.contracted V * M.P.P i = D.contracted V := by
    rw [Finset.sum_eq_single j,Finset.sum_eq_single i] at split
    · exact split
    · intro k _ hki
      by_contra hn
      exact hki (M.f.injective ((sel k j hn).1.trans hi.symm))
    · exact fun hn => (hn (mem_univ i)).elim
    · intro k _ hkj
      refine sum_eq_zero fun l _ => ?_
      by_contra hn
      exact hkj (M'.f.injective ((sel l k hn).2.trans hj.symm))
    exact fun hn => (hn (mem_univ j)).elim
  refine factors_of_support M M' D hp i j hi hj ?_ ?_
  · conv_lhs => lhs; rw [← hs]
    rw [Matrix.mul_assoc _ (M.P.P i),M.P.idem,hs]
  conv_lhs => rhs; rw [← hs]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,M'.P.idem,hs]

end Modes
end ShortRoot
end Kpz.ThermalCurrent
