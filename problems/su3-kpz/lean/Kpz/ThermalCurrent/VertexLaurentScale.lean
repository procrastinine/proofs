import Kpz.ThermalCurrent.VertexLaurentBraid

/-!
# Operator estimates at large rapidity

Two scales occur in the interchange estimate. The relative widths
were measured by dyadic trace moments. Here we measure the reciprocal
rapidity ratio in the operator norm on the fresh register.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

def Bound {F : I → Type} [∀ i, Norm (F i)] (τ : Scale I)
    (k : ℕ) (f : ∀ i, F i) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖f i‖ ≤ C * τ.value i ^ k

def Scale.z (τ : Scale I) : I → ℂ := fun i => τ.value i

namespace Bound

variable {τ : Scale I} {F : I → Type} [∀ i, NormedRing (F i)] {f g : ∀ i, F i}

lemma add (hf : Bound τ k f) (hg : Bound τ k g) : Bound τ k (f+g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun i => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf i) (hg i))

lemma neg (hf : Bound τ k f) : Bound τ k (-f) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i => by rw [Pi.neg_apply,norm_neg]; exact hf i⟩

lemma sub (hf : Bound τ k f) (hg : Bound τ k g) : Bound τ k (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul (hf : Bound τ k f) (hg : Bound τ l g) : Bound τ (k+l) (f*g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,fun i => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact (norm_mul_le ..).trans (mul_le_mul (hf i) (hg i) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (τ.pos i).le _)))

lemma mono (hf : Bound τ k f) (hl : l ≤ k) : Bound τ l f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i => (hf i).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (τ.pos i).le (τ.small i) hl) hC)⟩

lemma one [∀ i, NormOneClass (F i)] : Bound τ 0 (1:∀ i, F i) :=
  ⟨1,zero_le_one,fun i => by simp⟩

lemma zero : Bound τ k (0:∀ i, F i) := ⟨0,le_rfl,fun _ => by simp⟩

lemma sum {J : Type*} {S : Finset J} {f : J → ∀ i, F i}
    (hf : ∀ i ∈ S, Bound τ k (f i)) : Bound τ k (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma const (z : ℂ) : Bound τ 0 (fun _ : I => z) := ⟨‖z‖,norm_nonneg _,fun _ => by simp⟩

lemma step : Bound τ 1 τ.z := by
  exact ⟨1,zero_le_one, fun i => by
    rw [Scale.z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (τ.pos i),pow_one,one_mul]⟩

lemma star {X : Family α} (hx : Bound τ k X) : Bound τ k (dagger X) := by
  obtain ⟨C,hC,hx⟩ := hx
  exact ⟨C,hC,fun i => by rw [dagger,Matrix.l2_opNorm_conjTranspose]; exact hx i⟩

lemma smul {z : I → ℂ} {X : Family α} (hz : Bound τ k z) (hx : Bound τ l X) :
    Bound τ (k+l) (z • X) := by
  obtain ⟨C,hC,hz⟩ := hz
  obtain ⟨D,hD,hx⟩ := hx
  refine ⟨C*D,mul_nonneg hC hD,fun i => ?_⟩
  rw [pow_add,mul_mul_mul_comm,Pi.smul_apply',norm_smul]
  exact mul_le_mul (hz i) (hx i) (norm_nonneg _) (mul_nonneg hC (pow_nonneg (τ.pos i).le _))

lemma uniform {X : Family α} (hx : Bound τ k X) : Uniform X := by
  obtain ⟨C,hC,hx⟩ := hx.mono (Nat.zero_le k)
  exact ⟨C,hC,fun i => by simpa using hx i⟩

end Bound

lemma Uniform.bound {X : Family α} (hx : Uniform X) (τ : Scale I) : Bound τ 0 X := by
  obtain ⟨C,hC,hx⟩ := hx
  exact ⟨C,hC,fun i => by simpa using hx i⟩

end Kpz.ThermalCurrent.Laurent
