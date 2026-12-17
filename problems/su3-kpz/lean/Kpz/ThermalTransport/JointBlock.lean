import Kpz.ThermalTransport.TrainCut
import Kpz.ThermalState.Window
import Kpz.Rows.Absorb
import Kpz.Setting.Shift

/-!
# Blocks in the auxiliary register

A joint observable is a matrix indexed by the register, with entries
in the algebra of physical observables. Padding only the physical
entries embeds the entire joint algebra into a longer spin chain.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalTransport.Auxiliary

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def block (a b : α) : Matrix (α × ι) (α × ι) ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun M := Matrix.of fun i j => M (a,i) (b,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem ext_blocks {A B : Matrix (α × ι) (α × ι) ℂ}
    (h : ∀ a b, block a b A = block a b B) : A = B := by
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (h a b) i) j

variable (M N : Matrix (α × ι) (α × ι) ℂ) (a b : α)

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem block_apply (i j : ι) : block a b M i j = M (a,i) (b,j) := rfl

omit [DecidableEq α] [DecidableEq ι] in
theorem block_mul : block a b (M * N) = ∑ c, block a c M * block c b N := by
  ext i j
  simp only [block_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
theorem block_star : block a b Mᴴ = (block b a M)ᴴ := rfl

theorem block_aux (X : Matrix α α ℂ) : block a b (auxHom α ι X) = X a b • (1 : Matrix ι ι ℂ) := by
  ext i j
  rw [block_apply,auxHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]

theorem block_site (A : Matrix ι ι ℂ) : block a b (siteHom α ι A) = (1 : Matrix α α ℂ) a b • A := by
  ext i j
  rw [block_apply,siteHom_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
theorem ptrA_blocks : ptrA M = (Fintype.card α:ℂ)⁻¹ • ∑ a, block a a M := by
  ext i j
  simp only [ptrA,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,block_apply]

theorem decompose :
    M = ∑ a, ∑ b, siteHom α ι (block a b M) * auxHom α ι (Matrix.single a b 1) := by
  have he (i j : α) :
      siteHom α ι (block i j M) * auxHom α ι (Matrix.single i j 1) =
        Matrix.single i j (1:ℂ) ⊗ₖ block i j M := by
    rw [siteHom_apply,auxHom_apply,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp_rw [he]
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.sum_apply,Matrix.single_apply,block_apply,ite_and]

theorem norm_block [Nonempty ι] : ‖block a b M‖ ≤ ‖M‖ := by
  have he : block a b M = (put ι a)ᴴ * M * put ι b := by
    ext i j
    simp [block_apply,put,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,eq_comm,apply_ite]
  rw [he]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [put_norm,mul_one]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,put_norm,one_mul]

variable {d n m o : ℕ} [NeZero d]

/-- Identity on the register and ordinary padding on physical spins. -/
def pad (n o : ℕ) : Joint α d m →ₗ[ℂ] Joint α d n where
  toFun M := Matrix.of fun p q => padL d 0 n o m (block p.1 q.1 M) p.2 q.2
  map_add' _ _ := by ext ⟨a,i⟩ ⟨b,j⟩; simp only [Matrix.of_apply,map_add,Matrix.add_apply]
  map_smul' _ _ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [Matrix.of_apply,map_smul,Matrix.smul_apply,RingHom.id_apply]

variable (A B : Joint α d m)

omit [Fintype α] [DecidableEq α] in
theorem block_pad : block a b (pad n o A) = padL d 0 n o m (block a b A) := rfl

omit [DecidableEq α] in
theorem pad_mul (h : o + m ≤ n) :
    pad n o (A * B) = pad n o A * pad n o B := by
  refine ext_blocks fun a b => ?_
  simp only [block_pad,block_mul,map_sum,padL_mul h]

omit [Fintype α] [DecidableEq α] in
theorem pad_star : pad n o Aᴴ = (pad n o A)ᴴ := by
  refine ext_blocks fun a b => ?_
  rw [block_pad,block_star,block_star,block_pad,Experiment.pad_adjoint]

theorem pad_aux (X : Matrix α α ℂ) :
    pad n o (auxHom α (Cfg d m) X) = auxHom α (Cfg d n) X := by
  refine ext_blocks fun a b => ?_
  rw [block_pad,block_aux,block_aux,map_smul,padL_one]

theorem pad_one : pad n o (1 : Joint α d m) = 1 := by
  simpa only [map_one] using pad_aux (α := α) (n := n) (o := o) (d := d) (m := m) 1

theorem pad_site (D : Obs d m) :
    pad n o (siteHom α _ D) = siteHom α _ (padL d 0 n o m D) := by
  refine ext_blocks fun a b => ?_
  rw [block_pad,block_site,block_site,map_smul]

omit [DecidableEq α] in
theorem ptrA_pad : ptrA (pad n o A) = padL d 0 n o m (ptrA A) := by
  rw [ptrA_blocks,ptrA_blocks A,map_smul,map_sum]
  simp_rw [block_pad]

theorem pad_gate (R : Gate α d) (h : o + m ≤ n) (i : Fin m) (j : Fin n)
    (hj : j.val = o+i.val) : pad n o (R.Rg i) = R.Rg j := by
  have he {l : ℕ} (i : Fin l) (a b : α) : block a b (R.Rg i) = loc i (block a b R.R) := rfl
  refine ext_blocks fun a b => ?_
  rw [block_pad,he,he,padL_loc h 0 i j hj]

end Kpz.ThermalTransport.Auxiliary
