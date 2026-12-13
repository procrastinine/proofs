module

public import Kpz.Profile.WaveUniformCompressed

/-!
# Simultaneous changes of basis in a partition of the columns

Within each group we number the columns so that the distinguished
index comes first. A block diagonal change of basis then makes the
column lengths equal to the ordered singular values of each
restriction. This is a pointwise construction, since measurability
is needed for the lengths alone.
-/

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular.Groups

variable {n t : ℕ} (P : Groups n t)

def first (b : Fin t) : Fin (P.width b) := ⟨0,P.width_pos b⟩

def places (b : Fin t) : Fin (P.width b) ≃ P.block b :=
  let e := Finset.equivFinOfCardEq (show (P.block b).card = P.width b from rfl)
  (Equiv.swap (P.first b) (e ⟨P.peak b,P.peak_mem b⟩)).trans e.symm

def slot (b : Fin t) (i : Fin (P.width b)) := (P.places b i).val

lemma slot_first (b : Fin t) : P.slot b (P.first b) = P.peak b := by
  unfold slot places
  dsimp only
  rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.symm_apply_apply]

lemma slot_label (b : Fin t) (i : Fin (P.width b)) : P.label (P.slot b i) = b :=
  (Finset.mem_filter.mp (P.places b i).property).2

lemma slot_injective (b : Fin t) : Function.Injective (P.slot b) :=
  fun _ _ h => (P.places b).injective (Subtype.ext h)

lemma slot_cover (i : Fin n) : ∃ j, P.slot (P.label i) j = i := by
  have h : i ∈ P.block (P.label i) := by simp [block]
  exact ⟨(P.places _).symm ⟨i,h⟩,congrArg Subtype.val ((P.places _).apply_symm_apply _)⟩

lemma slot_sum (b : Fin t) (f : Fin n → ℝ) :
    (∑ i ∈ P.block b, f i) = ∑ j, f (P.slot b j) := by
  have he := (P.places b).sum_comp (fun j => f j.val)
  exact ((Finset.sum_attach _ f).symm.trans he.symm)

def assemble (g : ∀ b, Fin (P.width b) → ℝ) (i : Fin n) :=
  g (P.label i) ((P.places (P.label i)).symm ⟨i,by simp [block]⟩)

lemma assemble_eq (g : ∀ b, Fin (P.width b) → ℝ) {b : Fin t} {i : Fin n} (hi : P.label i = b) :
    P.assemble g i = g b ((P.places b).symm ⟨i,by simp [block,hi]⟩) := by
  subst b
  rfl

lemma assemble_slot (g : ∀ b, Fin (P.width b) → ℝ) (b : Fin t) (j : Fin (P.width b)) :
    P.assemble g (P.slot b j) = g b j := by
  rw [P.assemble_eq g (P.slot_label b j)]
  exact congrArg _ ((P.places b).symm_apply_apply j)

def embed (b : Fin t) : Matrix (Fin n) (Fin (P.width b)) ℂ :=
  (1 : SquareMatrix n).submatrix id (P.slot b)

lemma embed_mul (b : Fin t) (A : SquareMatrix n) :
    A * P.embed b = A.submatrix id (P.slot b) :=
  Matrix.mul_submatrix_one (Equiv.refl _) (P.slot b) A

lemma embed_self (b : Fin t) : (P.embed b)ᴴ * P.embed b = 1 := by
  rw [embed,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_one,Matrix.one_mul,submatrix_one _ (P.slot_injective b)]

lemma embed_other {b c : Fin t} (h : b ≠ c) : (P.embed b)ᴴ * P.embed c = 0 := by
  rw [embed,embed,conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_one,Matrix.one_mul]
  ext i j : 1
  rw [submatrix_apply,Matrix.one_apply_ne,Matrix.zero_apply]
  intro he
  apply h
  exact (P.slot_label b i).symm.trans ((congrArg P.label he).trans (P.slot_label c j))

def glue (U : ∀ b, SquareMatrix (P.width b)) : SquareMatrix n :=
  ∑ b, P.embed b * U b * (P.embed b)ᴴ

lemma glue_restrict (U : ∀ b, SquareMatrix (P.width b)) (b : Fin t) :
    P.glue U * P.embed b = P.embed b * U b := by
  rw [glue,Matrix.sum_mul,Finset.sum_eq_single b]
  · rw [Matrix.mul_assoc,P.embed_self,Matrix.mul_one]
  · intro c _ h
    rw [Matrix.mul_assoc,P.embed_other h,Matrix.mul_zero]
  simp

lemma glue_adjoint (U : ∀ b, SquareMatrix (P.width b)) :
    (P.glue U)ᴴ = P.glue (fun b => (U b)ᴴ) := by
  unfold glue
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma glue_unit (U : ∀ b, SquareMatrix (P.width b)) (hu : ∀ b, (U b)ᴴ * U b = 1) :
    (P.glue U)ᴴ * P.glue U = 1 := by
  have he (b : Fin t) : ((P.glue U)ᴴ * P.glue U) * P.embed b = (1 : SquareMatrix n) * P.embed b := by
    rw [Matrix.mul_assoc,P.glue_restrict,← Matrix.mul_assoc,P.glue_adjoint,
      P.glue_restrict,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.one_mul]
  ext i j : 1
  obtain ⟨l,hl⟩ := P.slot_cover j
  have hh := he (P.label j)
  rw [P.embed_mul,P.embed_mul] at hh
  have hh' : ((P.glue U)ᴴ * P.glue U) i (P.slot (P.label j) l) =
      (1 : SquareMatrix n) i (P.slot (P.label j) l) := congrArg
    (fun C : Matrix (Fin n) (Fin (P.width (P.label j))) ℂ => C i l) hh
  rw [hl] at hh'
  exact hh'

def ordered (A : SquareMatrix n) := P.assemble fun b => lengths (A * P.embed b)

lemma ordered_slot (A : SquareMatrix n) (b : Fin t) (j : Fin (P.width b)) :
    P.ordered A (P.slot b j) = lengths (A * P.embed b) j :=
  P.assemble_slot _ _ _

lemma ordered_basis (A : SquareMatrix n) :
    ∃ U : SquareMatrix n, Uᴴ * U = 1 ∧ ∀ i, P.ordered A i = colLength (A * U) i := by
  choose U hu he using fun b => lengths_basis (A * P.embed b)
  refine ⟨P.glue U,P.glue_unit U hu,fun i => ?_⟩
  obtain ⟨j,hj⟩ := P.slot_cover i
  let b := P.label i
  have hh : ((A * P.glue U)ᴴ * (A * P.glue U)).submatrix (P.slot b) (P.slot b) =
      diagSq (lengths (A * P.embed b)) := by
    rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
    have hd : ((A * P.glue U)ᴴ).submatrix (P.slot b) id =
        ((A * P.glue U).submatrix id (P.slot b))ᴴ := by rw [conjTranspose_submatrix]
    rw [hd,← P.embed_mul,Matrix.mul_assoc,P.glue_restrict,← Matrix.mul_assoc A,
      conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (A * P.embed b)ᴴ,he]
  have hq := congrArg (fun C : SquareMatrix (P.width b) => C j j) hh
  simp only [submatrix_apply,diagSq,diagonal_apply_eq,b,hj] at hq
  rw [colLength,hq,Complex.ofReal_re,Real.sqrt_sq (show 0 ≤ lengths (A * P.embed (P.label i)) j from Real.sqrt_nonneg _)]
  exact (congrArg (P.ordered A) hj).symm.trans (P.ordered_slot A _ _)

end Kpz.Profile.UniformColour.Certificate.Angular.Groups
