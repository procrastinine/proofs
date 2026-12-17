import Kpz.ThermalCurrent.VertexLaurentQuadratic

/-!
# Uniform orders for matrices of varying dimension

An estimate of order k is required for every fixed dyadic trace
moment. This allows products of any fixed number of matrices, including
ones evaluated after conjugation by a register interchange.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}


abbrev Family (α : I → Type) := ∀ i, Mat (α i)

structure Scale (I : Type u) where
  value : I → ℝ
  pos : ∀ i, 0 < value i
  small : ∀ i, value i ≤ 1

variable {ε : Scale I} {X Y : Family α}

def Order (ε : Scale I) (k : ℕ) (X : Family α) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, Moment n (X i) (C * ε.value i ^ k)

def Uniform (X : Family α) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖X i‖ ≤ C

namespace Order

omit [∀ i, Nonempty (α i)] in
theorem zero (ε : Scale I) (k : ℕ) : Order ε k (0:Family α) := by
  intro n
  exact ⟨0,le_rfl,fun i => by rw [zero_mul]; exact Moment.zero n⟩

omit [∀ i, Nonempty (α i)] in
lemma add (hx : Order ε k X) (hy : Order ε k Y) : Order ε k (X+Y) := by
  intro n
  obtain ⟨C,hC,hX⟩ := hx n
  obtain ⟨D,hD,hY⟩ := hy n
  exact ⟨C+D,add_nonneg hC hD,fun i => by rw [add_mul]; exact (hX i).add (hY i)⟩

omit [∀ i, Nonempty (α i)] in
lemma mul (hx : Order ε k X) (hy : Order ε l Y) : Order ε (k+l) (X*Y) := by
  intro n
  obtain ⟨C,hC,hX⟩ := hx (n+1)
  obtain ⟨D,hD,hY⟩ := hy (n+1)
  exact ⟨C*D,mul_nonneg hC hD,fun i => by
    rw [pow_add,mul_mul_mul_comm]; exact (hX i).mul (hY i)⟩

omit [∀ i, Nonempty (α i)] in
lemma mono (hx : Order ε k X) (hl : l ≤ k) : Order ε l X := by
  intro n
  obtain ⟨C,hC,hX⟩ := hx n
  exact ⟨C,hC,fun i => (hX i).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (ε.pos i).le (ε.small i) hl) hC)⟩

omit [∀ i, Nonempty (α i)] in
lemma adjoint (hx : Order ε k X) : Order ε k (fun i => (X i)ᴴ) := by
  intro n
  obtain ⟨C,hC,hX⟩ := hx n
  exact ⟨C,hC,fun i => (hX i).star⟩

omit [∀ i, Nonempty (α i)] [∀ i, Nonempty (β i)] in
lemma map (f : ∀ i, Mat (α i) →ₐ[ℂ] Mat (β i))
    (hs : ∀ i Z, f i Zᴴ = (f i Z)ᴴ) (ht : ∀ i Z, ntr (f i Z) = ntr Z) (hx : Order ε k X) :
    Order ε k (fun i => f i (X i)) := by
  intro n
  obtain ⟨C,hC,hX⟩ := hx n
  exact ⟨C,hC,fun i => (hX i).map (f i) (hs i) (ht i)⟩

omit [∀ i, Nonempty (α i)] in
lemma hs (hx : Order ε k X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, normalizedHS (X i) ≤ C * ε.value i ^ k := by
  obtain ⟨C,hC,hX⟩ := hx 0
  exact ⟨C,hC,fun i => (hX i).hs⟩

end Order

lemma Uniform.order (hx : Uniform X) (ε : Scale I) : Order ε 0 X := by
  obtain ⟨C,hC,hX⟩ := hx
  intro n
  refine ⟨C+1,by positivity,fun i => Moment.of_bound ?_ ?_⟩
  · rw [pow_zero,mul_one]
    exact (hX i).trans (le_add_of_nonneg_right zero_le_one)
  rw [pow_zero,mul_one]
  positivity

omit [∀ i, Nonempty (α i)] in
lemma uniform_one : Uniform (1:Family α) := by
  refine ⟨1,zero_le_one,fun i => ?_⟩
  by_cases ha : Nonempty (α i)
  · change ‖(1:Mat (α i))‖ ≤ 1
    rw [norm_one]
  have : IsEmpty (α i) := not_nonempty_iff.mp ha
  rw [Subsingleton.elim ((1:Family α) i) 0,norm_zero]
  exact zero_le_one

omit [∀ i, Nonempty (α i)] in
lemma Uniform.mul (hx : Uniform X) (hy : Uniform Y) : Uniform (X*Y) := by
  obtain ⟨C,hC,hX⟩ := hx
  obtain ⟨D,hD,hY⟩ := hy
  exact ⟨C*D,mul_nonneg hC hD,fun i =>
    (norm_mul_le ..).trans (mul_le_mul (hX i) (hY i) (norm_nonneg _) hC)⟩

omit [∀ i, Nonempty (α i)] in
lemma Uniform.adjoint (hx : Uniform X) : Uniform (fun i => (X i)ᴴ) := by
  obtain ⟨C,hC,hX⟩ := hx
  exact ⟨C,hC,fun i => by rw [Matrix.l2_opNorm_conjTranspose]; exact hX i⟩

variable {B : ∀ i, Series (α i) d} {r : I → ℝ} {C : ℝ}

lemma entry_order (hb : ∀ i, Size (B i) C (ε.value i) (r i))
    (hc : 0 < C) (hr : ∀ i, r i ≤ 1) (a : Index d) :
    Order ε a.degree (fun i => entry (B i) a) := by
  rcases a with ⟨k,a,b,t⟩
  have h : Order ε k (fun i => blkM (B i k) a b) := by
    intro n
    let K := 1+2*k*2^n
    have := factor_pos K d
    refine ⟨(factor K d*C)^k,by positivity,fun i => ?_⟩
    have h := (hb i).moment hc (ε.pos i) (hr i) n k a b
    rw [envelope,← mul_assoc,mul_pow] at h
    exact h
  cases t
  · exact h
  exact h.adjoint

end Kpz.ThermalCurrent.Laurent
