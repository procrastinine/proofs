import Kpz.ThermalCurrent.VertexRootDescend

/-!
# A unique highest weight on an irreducible summand

Any highest matrix is orthogonal to every nontrivial descendant,
since the adjoint of a lowering operator is a raising operator.
The eigenspace of each Cartan generator among the highest matrices
thus determines its action on all of them.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {k : F} {hV : V.cT ≠ 0} {a : I} {z : ℂ} {X Y : PairM (Fin d) α}

lemma Descendant.evaluate (h : Descendant P k R hV a z X)
    (hy : Y ∈ highest P k R hV) :
    Yᴴ * (lift B hV (R.H a) * X) = z • (Yᴴ * X) := by
  induction h with
  | start _ he => rw [he,mul_smul_comm]
  | zero => rw [mul_zero,mul_zero,smul_zero]
  | add _ _ hi hj => rw [mul_add,mul_add,hi,hj,mul_add,smul_add]
  | smul c _ hi => rw [mul_smul_comm,mul_smul_comm,hi,mul_smul_comm,smul_comm]
  | @lower j A _ _ =>
    have hh := congrArg Matrix.conjTranspose (hy.2 j)
    rw [conjTranspose_mul,lift_adjoint B hV (R.root j),conjTranspose_zero] at hh
    change Yᴴ * lift B hV (R.F j) = 0 at hh
    have he := lift_shift B hV R a j
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [← mul_assoc (lift B hV (R.H a)),he,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,mul_assoc (lift B hV (R.F j))]
    simp only [← mul_assoc Yᴴ,hh,zero_mul,smul_zero,zero_add]

lemma real_eigen {D : Type} [Fintype D] [DecidableEq D] {A X : Mat D}
    (ha : Aᴴ = A) (hx : X ≠ 0) (he : A * X = z • X) : (z.re:ℂ) = z := by
  have hn : Xᴴ * X ≠ 0 := fun h => hx (Matrix.conjTranspose_mul_self_eq_zero.mp h)
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,ha,conjTranspose_smul,Complex.star_def] at ht
  have hv := congrArg (· * X) ht
  rw [mul_assoc,he,mul_smul_comm,smul_mul_assoc] at hv
  exact Complex.conj_eq_iff_re.mp (smul_left_injective ℂ hn hv.symm)

theorem highest_weight (hV : V.cT ≠ 0) (hi : P.Irreducible)
    {u : I → ℝ} (hu : ∀ j, 0 < R.values u j) (k : F) (a : I) :
    ∃ c : ℝ, ∀ Y ∈ highest P k R hV, lift B hV (R.H a) * Y = (c:ℂ) • Y := by
  obtain ⟨z,X,hx,hn,he⟩ :=
    eigenvector (highest_nonempty P k R hV hu) (highest_H P k R hV a)
  have hg := real_eigen (lift_H B hV R a) hn he
  refine ⟨z.re,fun Y hy => ?_⟩
  have hf := (Descendant.start hx he).all hi hn
  have hh := congrArg Matrix.conjTranspose (hf.evaluate hy)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    lift_H B hV R a,P.herm,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose,P.herm,Complex.star_def,Complex.conj_eq_iff_re.mpr hg,
    (lift_inv hV P k (R.cartan a)).eq,mul_assoc,hy.1] at hh
  rw [hg]
  exact hh

/-- Compatibility of coordinates in two representations refers
only to their actions of the same Lie algebra elements. -/
structure Matching (R : RootBasis V I J) (B : Rep G α) (H : I → Mat α)
    (E : J → Mat α) : Prop where
  cartan : ∀ a, ∃ z, V.lc z = R.H a ∧ B.lc z = H a
  positive : ∀ i, ∃ z, V.lc z = R.E i ∧ B.lc z = E i

lemma Matching.lift_H (m : Matching R B H E) (hV : V.cT ≠ 0) (a : I) :
    lift B hV (R.H a) = joint (R.H a) (H a) := by
  obtain ⟨z,h,h'⟩ := m.cartan a
  rw [← h,lift_lc,h']

lemma Matching.lift_E (m : Matching R B H E) (hV : V.cT ≠ 0) (j : J) :
    lift B hV (R.E j) = joint (R.E j) (E j) := by
  obtain ⟨z,h,h'⟩ := m.positive j
  rw [← h,lift_lc,h']

theorem Matching.highest_sectors (m : Matching R B H E) (hV : V.cT ≠ 0)
    {u : I → ℝ} (hu : ∀ j, 0 < R.values u j) (hi : P.Irreducible) :
    ∃ wt, P.HighestSectors R H E wt := by
  choose wt hw using highest_weight hV hi hu
  refine ⟨wt,hi,m.cartan,m.positive,?_,?_⟩
  · intro k
    obtain ⟨X,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (highest_nonempty P k R hV hu)
    exact ⟨X,hn,hx.1,fun j => by rw [← m.lift_E hV]; exact hx.2 j⟩
  intro k X hx he a
  rw [← m.lift_H hV]
  exact hw k a X ⟨hx,fun j => by rw [m.lift_E hV]; exact he j⟩

end Reduction
end Kpz.ThermalCurrent
