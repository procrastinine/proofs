import Kpz.YangianEnergy.ChangeBasis

/-!
# A partition identity for an invariant subspace and a quotient

At the edge of a strip the intertwiner of two auxiliary spaces can
degenerate. The matrix need not split as a direct sum. A subspace
and a quotient already give the two contributions to its trace.
-/

noncomputable section
open Matrix Kpz.ThermalState Kpz.Yangian
open scoped Matrix.Norms.Frobenius Kronecker
namespace Kpz.ThermalDefect

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ]
    {H : Matrix ι ι ℂ} {K : Matrix κ κ ℂ} {L : Matrix μ μ ℂ}

lemma intertwine_weight {D : Matrix ι κ ℂ} (h : H * D = D * K) :
    weight H 1 * D = D * weight K 1 := by
  have ht (n : ℕ) : (-H)^n * D = D * (-K)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,Matrix.neg_mul,h,← Matrix.mul_neg,
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  let f : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι κ ℂ :=
    { toFun := fun W => W * D
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  let g : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι κ ℂ :=
    { toFun := fun W => D * W
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  have hf := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (-H)).map f
    f.continuous_of_finiteDimensional
  have hg := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (-K)).map g
    g.continuous_of_finiteDimensional
  rw [weight,weight,one_smul,one_smul]
  refine hf.unique (hg.congr_fun ?_)
  intro n
  simp only [Function.comp_apply,map_smul]
  exact congrArg (_ • ·) (ht n)

/-- A change of basis between spaces with possibly different labels. -/
structure Conjugacy (H : Matrix ι ι ℂ) (K : Matrix κ κ ℂ) where
  i : Matrix ι κ ℂ
  j : Matrix κ ι ℂ
  left : i*j = 1
  right : j*i = 1
  action : H*i = i*K

lemma Conjugacy.trace (D : Conjugacy H K) : H.trace = K.trace := by
  calc
    _ = (H * D.i * D.j).trace := by rw [Matrix.mul_assoc,D.left,Matrix.mul_one]
    _ = _ := by rw [D.action,trace_mul_cycle,D.right,Matrix.one_mul]

lemma Conjugacy.partition_eq (D : Conjugacy H K) : partition H 1 = partition K 1 :=
  (show Conjugacy (weight H 1) (weight K 1) from
    { D with action := intertwine_weight D.action }).trace

/-- Algebraic splitting of the vector space, with no orthogonality
or invariance required of the complementary subspace. -/
structure Extension (H : Matrix ι ι ℂ) (K : Matrix κ κ ℂ) (L : Matrix μ μ ℂ) where
  i : Matrix ι κ ℂ
  r : Matrix κ ι ℂ
  p : Matrix μ ι ℂ
  j : Matrix ι μ ℂ
  retract : r*i = 1
  section_eq : p*j = 1
  complete : i*r+j*p = 1
  subspace : H*i = i*K
  quotient : p*H = L*p

lemma Extension.trace (D : Extension H K L) : H.trace = K.trace + L.trace := by
  calc
    _ = (H * (D.i*D.r+D.j*D.p)).trace := by rw [D.complete,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_add,trace_add,← Matrix.mul_assoc,D.subspace,trace_mul_cycle,
        D.retract,Matrix.one_mul,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,
        D.quotient,Matrix.mul_assoc,D.section_eq,Matrix.mul_one]

lemma Extension.partition_eq (D : Extension H K L) :
    partition H 1 = partition K 1 + partition L 1 :=
  (show Extension (weight H 1) (weight K 1) (weight L 1) from
    { D with
      subspace := intertwine_weight D.subspace
      quotient := (intertwine_weight D.quotient.symm).symm }).trace

lemma shift_partition (H : Matrix ι ι ℂ) (x : ℝ) :
    partition (H - (x:ℂ) • 1) 1 = (Real.exp x:ℂ) * partition H 1 := by
  rw [partition,Periodic.scalar_weight,trace_smul,Complex.ofReal_exp,smul_eq_mul,partition]

end Kpz.ThermalDefect
