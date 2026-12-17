import Kpz.ThermalRegister.RisingCost
import Kpz.ThermalCurrent.VertexMixedBound

/-!
# Local trace gains for general unitary vertices

The traced difference on a fresh input splits into a double commutator
and a skew product of the Hermitian parts of the vertex. The double
commutator has one gain before tracing and another after tracing.
It remains to bound the trace of the skew product.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α ι : Type} [Fintype α] [DecidableEq α] {n d : ℕ}
    {T : ι → Joint α d n} {g ε r q M L D K : ℝ} {i : Fin n} {X Y Z : Joint α d n}

variable {R : Gate α d} {A B : Joint α d n}

def skewProduct (A B Y : Joint α d n) := adM A Y * B - adM B Y * A

lemma split_defect (ha : R.Rg i = A + Complex.I • B)
    (hb : (R.Rg i)ᴴ = A - Complex.I • B) (Y : Joint α d n) :
    vertexDelta R i Y =
      (-(1/2):ℂ) • adM (R.Rg i)ᴴ (adM (R.Rg i) Y) + Complex.I • skewProduct A B Y := by
  have h₁ := (R.Rg_unitary i).1
  have h₂ := (R.Rg_unitary i).2
  have he : vertexDelta R i Y + (1/2:ℂ) • adM (R.Rg i)ᴴ (adM (R.Rg i) Y) =
      (1/2:ℂ) • (adM (R.Rg i)ᴴ Y * R.Rg i - adM (R.Rg i) Y * (R.Rg i)ᴴ) := by
    simp only [vertexDelta_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    rw [h₁,h₂,Matrix.mul_one,← Matrix.mul_assoc _ _ Y,h₁,Matrix.one_mul]
    module
  rw [neg_smul,add_comm (-_),← sub_eq_add_neg,eq_sub_iff_add_eq,he]
  rw [hb,ha]
  simp only [skewProduct,ad_apply,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  module

/-- Uniform bounds at a gate, including the extra gain on the
skew product for a traced input independent of the site. -/
structure VertexCosts (T : ι → Joint α d n) (g ε : ℝ) (R : Gate α d)
    (i : Fin n) (r q M L : ℝ) : Prop where
  regular : Cost T g ε i r M (R.Rg i)
  reverse : Cost T g ε i r M (R.Rg i)ᴴ
  large : 1 ≤ M
  radius : 2*(r*M) ≤ q
  extra : 0 ≤ L
  skew : ∃ A B, R.Rg i = A + Complex.I • B ∧ (R.Rg i)ᴴ = A - Complex.I • B ∧
    ∀ {D K Y}, Growth T g D K Y → (SU α i).Comm Y →
      Growth T g (D+q) (ε^2*L*(D+q)^2*K) ((SU α i).ptr (skewProduct A B Y))

namespace VertexCosts

variable (h : VertexCosts T g ε R i r q M L)
include h

lemma cost : r ≤ r*M := le_mul_of_one_le_right h.regular.reg.radius h.large

lemma twice : 2*r ≤ q := (mul_le_mul_of_nonneg_left h.cost (by norm_num)).trans h.radius

lemma nonneg : 0 ≤ q :=
  (mul_nonneg zero_le_two h.regular.reg.radius).trans h.twice

variable [Nonempty α] [NeZero d]

lemma unit : Growth T g (r*M) 1 (R.Rg i) :=
  h.regular.reg.sharpen (norm_unitary (R.Rg_unitary i).1).le h.cost le_rfl

lemma star : Growth T g (r*M) 1 (R.Rg i)ᴴ :=
  h.reverse.reg.sharpen (by rw [l2_opNorm_conjTranspose,norm_unitary (R.Rg_unitary i).1])
    h.cost le_rfl

lemma stay (hy : Growth T g D K Y) :
    Growth T g (D+q) K (localPass R i Y) :=
  ((h.star.mul hy).mul h.unit).mono (by linarith [h.radius]) (by simp)

lemma create (hy : Growth T g D K Y) (hf : (SU α i).Comm Y) :
    Growth T g (D+q) (ε*M*(D+q)*K) (vertexDelta R i Y) := by
  have he : vertexDelta R i Y = (-1:ℂ) • ((R.Rg i)ᴴ * adM (R.Rg i) Y) := by
    rw [vertexDelta_apply,neg_one_smul,ad_apply,Matrix.mul_sub,←Matrix.mul_assoc,
      (R.Rg_unitary i).1,Matrix.one_mul,neg_sub,Matrix.mul_assoc]
  have hk := hy.nonneg
  have hm := h.regular.reg.nonneg
  have hε := h.regular.scale
  have hr := h.regular.reg.radius
  rw [he]
  refine ((h.star.mul (h.regular.create hy hf)).smul (-1)).mono
    (by linarith [h.cost,h.radius]) ?_
  rw [show ‖(-1:ℂ)‖ = 1 by norm_num,one_mul,one_mul]
  gcongr
  linarith [h.twice]

lemma erase (hy : Growth T g D K Y) :
    Growth T g (D+q) (ε*M*(D+q)*K) ((SU α i).ptr (vertexDelta R i Y)) := by
  have he : vertexDelta R i Y = adM (R.Rg i)ᴴ (Y * R.Rg i) := by
    rw [vertexDelta_apply,ad_apply,Matrix.mul_assoc,Matrix.mul_assoc Y,
      (R.Rg_unitary i).2,Matrix.mul_one]
  have hk := hy.nonneg
  have hm := h.regular.reg.nonneg
  have hε := h.regular.scale
  rw [he]
  refine (h.reverse.erase (hy.mul h.unit)).mono (by linarith [h.cost,h.radius]) ?_
  rw [mul_one]
  gcongr ε*M*?_ * K
  linarith [h.cost,h.radius]

omit [Nonempty α] [NeZero d] in
lemma both (hy : Growth T g D K Y) (hf : (SU α i).Comm Y) :
    Growth T g (D+q) ((ε*(M+L+1)*(D+q))^2*K) ((SU α i).ptr (vertexDelta R i Y)) := by
  obtain ⟨A,B,ha,hb,hs⟩ := h.skew
  rw [split_defect ha hb,MU.ptr_add,MU.ptr_smul,MU.ptr_smul]
  have hk := hy.nonneg
  have hm := h.regular.reg.nonneg
  have hε := h.regular.scale
  have hr := h.regular.reg.radius
  have hd := hy.radius
  have hl := h.extra
  have hq := h.nonneg
  have hc := h.reverse.erase (h.regular.create hy hf)
  have ht := (hc.smul (-(1/2):ℂ)).mono (show D+r+r ≤ D+q by linarith [h.twice]) le_rfl
  refine (ht.add ((hs hy hf).smul Complex.I)).mono le_rfl ?_
  rw [Complex.norm_I,one_mul,show ‖(-(1/2):ℂ)‖ = 1/2 by norm_num]
  calc
    _ ≤ 1 * (ε*M*(D+q)*(ε*M*(D+q)*K)) + ε^2*L*(D+q)^2*K := by
      gcongr ?_ * (ε*M*?_ * (ε*M*?_ * K)) + _ <;> linarith [h.twice]
    _ = ε^2*(M^2+L)*(D+q)^2*K := by ring
    _ ≤ ε^2*(M+L+1)^2*(D+q)^2*K := by
      gcongr
      nlinarith
    _ = _ := by ring

lemma event_bound {S U F : Finset (Fin n)} {μ : ℝ}
    (hy : Growth T g D K Y) (hf : F ⊆ S) (hu : U ⊆ S) (hc : S ⊆ F ∪ U)
    (hY : ∀ j ∈ F, (SU α j).Comm Y)
    (hμ : ε*(M+L+1)*(D+q) ≤ μ) :
    Growth T g (D+q) (μ^weight F U i*K) (event R S U i Y) := by
  have hk := hy.nonneg
  have hm := h.regular.reg.nonneg
  have hε := h.regular.scale
  have hd := hy.radius
  have hl := h.extra
  have hq := h.nonneg
  have ht := le_trans (show ε*M*(D+q) ≤ ε*(M+L+1)*(D+q) by gcongr; linarith) hμ
  by_cases hs : i ∈ S
  · by_cases hu' : i ∈ U
    · by_cases hf' : i ∈ F
      · simp only [event,weight,ite_eq_left hs,ite_eq_left hu',ite_eq_left hf']
        exact (h.both hy (hY i hf')).mono le_rfl
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hμ 2) hk)
      · simp only [event,weight,ite_eq_left hs,ite_eq_left hu',ite_eq_right hf',zero_add,pow_one]
        exact (h.erase hy).mono le_rfl (mul_le_mul_of_nonneg_right ht hk)
    · have hf' := (mem_union.mp (hc hs)).resolve_right hu'
      simp only [event,weight,ite_eq_left hs,ite_eq_right hu',ite_eq_left hf',add_zero,pow_one]
      exact (h.create hy (hY i hf')).mono le_rfl (mul_le_mul_of_nonneg_right ht hk)
  · simp only [event,weight,ite_eq_right hs,ite_eq_right (notMem_mono hf hs),
      ite_eq_right (notMem_mono hu hs),add_zero,pow_zero,one_mul]
    exact h.stay hy

omit h in
def localRules (T : ∀ n : ℕ, ι → Joint α d n)
    (spin : ∀ {n} (X : Obs d n), Growth (T n) g 0 ‖X‖ (siteHom α _ X))
    (h : ∀ {n} (i : Fin n), VertexCosts (T n) g ε R i r q M L) :
    LocalRules R q (ε*(M+L+1)) where
  test n := Growth (T n) g
  radius := (h (0 : Fin 1)).nonneg
  rate := by
    have h₁ := (h (0 : Fin 1)).regular.scale
    have h₂ := (h (0 : Fin 1)).regular.reg.nonneg
    have h₃ := (h (0 : Fin 1)).extra
    positivity
  norm hy := hy.norm
  spin := spin
  transfer hy hf hu hc hY i := (h i).event_bound hy hf hu hc hY

end VertexCosts
end Kpz.ThermalCurrent.Sparse

