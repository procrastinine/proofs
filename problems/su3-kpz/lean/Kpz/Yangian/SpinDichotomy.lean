import Kpz.Yangian.SpinContraction

/-!
# Invariant subalgebras of a simple irreducible spin

A unital star subalgebra stable under commutators with the spin
either contains all its components or consists only of scalars.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Rep G α} {B : Submodule ℂ (Matrix α α ℂ)}
    {P : Module.End ℂ (Matrix α α ℂ)}

namespace SpinAlgebra

variable (h : SpinAlgebra A B) (p : TraceProjection B P)

include h p

lemma orthogonal_trace {Y : Matrix α α ℂ} (hy : Y ∈ B) (X : Matrix α α ℂ) :
    ntr (Y * (X - P X)) = 0 := by
  rw [← h.trace p, h.left p hy,h.zero_projection p,Matrix.mul_zero,ntr_zero]

lemma compressed_trace :
    ∃ z : ℂ, ∀ i j, ntr (A.T i * (A.T j - P (A.T j))) = if i = j then z else 0 := by
  obtain ⟨z,hz⟩ := (h.complementary p).compressed
  refine ⟨z,fun i j => ?_⟩
  have he := congrFun (hz (fun k => if j = k then 1 else 0)) i
  rw [A.lc_single,one_smul] at he
  change ntr (A.T i * (A.T j - P (A.T j))) = z * (if j=i then 1 else 0) at he
  simpa only [eq_comm,mul_ite,one_mul,mul_one,mul_zero] using he

lemma contains (hz : ∀ i, ntr (A.T i * (A.T i - P (A.T i))) = 0) :
    ∀ i, A.T i ∈ B := by
  intro i
  have he : A.T i - P (A.T i) = 0 := by
    rw [← ms_eq_zero,ms,conjTranspose_sub,A.herm,Matrix.sub_mul,ntr_sub,hz,
      h.orthogonal_trace p (h.star _ (p.mem _)),sub_zero,Complex.zero_re]
  exact (sub_eq_zero.mp he).symm ▸ p.mem (A.T i)

lemma product_value [Nonempty α] {z : ℂ}
    (hz : ∀ i j, ntr (A.T i * (A.T j - P (A.T j))) = if i=j then z else 0) (i j) :
    P ((A.T i - P (A.T i)) * (A.T j - P (A.T j))) = (if i=j then z else 0) • 1 := by
  rw [h.central p _ (fun X hx => (h.residual p i hx).mul_left (h.residual p j hx))]
  rw [Matrix.sub_mul,ntr_sub,h.orthogonal_trace p (p.mem _),sub_zero,hz]

lemma vanishes [Nonempty α] {z : ℂ} (hn : z ≠ 0)
    (hz : ∀ i j, ntr (A.T i * (A.T j - P (A.T j))) = if i=j then z else 0) (j) :
    P (A.T j) = 0 := by
  have he := congrArg (fun X => P (X * (A.T j - P (A.T j)))) (h.orthogonal p)
  rw [Finset.sum_mul,map_sum,zero_mul,map_zero] at he
  simp only [Matrix.mul_assoc,h.left p (p.mem _),h.product_value p hz,
    mul_smul_comm,mul_one] at he
  simpa [ite_smul,hn,smul_eq_zero] using he

omit p in
theorem dichotomy [Nonempty α] :
    (∀ i, A.T i ∈ B) ∨ (∀ X ∈ B, ∃ z : ℂ, X = z • 1) := by
  obtain ⟨P,p⟩ := h.star.projection
  obtain ⟨z,hz⟩ := h.compressed_trace p
  by_cases hn : z = 0
  · exact Or.inl (h.contains p fun i => by rw [hz,hn,ite_self])
  right
  intro X hx
  apply A.irred
  intro i
  have he := (h.residual p i hx).symm.eq
  rwa [h.vanishes p hn hz,sub_zero] at he

end SpinAlgebra
end Kpz.Yangian
