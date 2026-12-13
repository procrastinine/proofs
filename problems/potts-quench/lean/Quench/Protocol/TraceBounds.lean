module

public import Quench.Protocol.TraceHolder

/-!
# Factoring a word under the trace

A bound records an overall scalar and an ordered product of
normalized factors. Multiplication adds the real exponents and
multiplies the constants. Once the exponents sum to one, trace
Hölder yields the advertised scalar estimate.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def joinPowers (n : ℕ) (z w : ℕ → ℂ) (i : ℕ) := if i < n then z i else w (i-n)

theorem PowerFactor.product_append (L M : List (PowerFactor H)) (z w : ℕ → ℂ) :
    product (L ++ M) (joinPowers L.length z w) = product L z * product M w := by
  induction L generalizing z with
  | nil =>
    have he : joinPowers 0 z w = w := by ext; simp [joinPowers]
    rw [List.nil_append,List.length_nil,he,product,one_mul]
  | cons A L ih =>
    have he : (fun i => joinPowers (L.length+1) z w (i+1)) =
        joinPowers L.length (fun i => z (i+1)) w := by
      funext i; simp [joinPowers]
    rw [List.cons_append,List.length_cons,product,product,he,ih,mul_assoc]
    simp [joinPowers]

def TraceBound (A : H →ₗ[ℂ] H) (r C : ℝ) :=
  ∃ (L : List (PowerFactor H)) (z : ℕ → ℂ) (a : ℂ),
    (∀ i < L.length, 0 ≤ (z i).re) ∧ (∑ i ∈ range L.length, (z i).re) = r ∧
    ‖a‖ ≤ C ∧ A = a • PowerFactor.product L z

namespace TraceBound

variable {A B : H →ₗ[ℂ] H} {r s C D : ℝ}

theorem one : TraceBound (1 : H →ₗ[ℂ] H) 0 1 :=
  ⟨[],0,1,by simp,by simp,by simp,by simp [PowerFactor.product]⟩

theorem factor (P : PowerFactor H) {z : ℂ} (h : 0 ≤ z.re) : TraceBound (P.op z) z.re 1 :=
  ⟨[P],fun _ => z,1,fun _ _ => h,by simp,by simp,by simp [PowerFactor.product]⟩

theorem nonnegative (h : TraceBound A r C) : 0 ≤ C := by
  obtain ⟨_,_,_,_,_,ha,_⟩ := h
  exact (norm_nonneg _).trans ha

theorem mono (h : TraceBound A r C) (hc : C ≤ D) : TraceBound A r D := by
  obtain ⟨L,z,a,hz,hm,ha,he⟩ := h
  exact ⟨L,z,a,hz,hm,ha.trans hc,he⟩

theorem smul (h : TraceBound A r C) (u : ℂ) : TraceBound (u • A) r (‖u‖*C) := by
  obtain ⟨L,z,a,hz,hm,ha,rfl⟩ := h
  exact ⟨L,z,u*a,hz,hm,by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ha (norm_nonneg _),
    smul_smul _ _ _⟩

theorem mul (h : TraceBound A r C) (g : TraceBound B s D) :
    TraceBound (A*B) (r+s) (C*D) := by
  have hc := h.nonnegative
  obtain ⟨L,z,a,hz,hm,ha,rfl⟩ := h
  obtain ⟨M,w,d,hw,hn,hd,rfl⟩ := g
  refine ⟨L++M,joinPowers L.length z w,a*d,?_,?_,?_,?_⟩
  · intro i hi
    rw [List.length_append] at hi
    unfold joinPowers
    split
    · exact hz _ ‹_›
    exact hw _ (by omega)
  · rw [List.length_append,sum_range_add,← hm,← hn]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
    · simp [joinPowers,mem_range.mp hi]
    simp [joinPowers]
  · rw [norm_mul]
    exact mul_le_mul ha hd (norm_nonneg _) hc
  rw [PowerFactor.product_append,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem trace [FiniteDimensional ℂ H] (h : TraceBound A 1 C) :
    ‖LinearMap.trace ℂ H A‖ ≤ C := by
  obtain ⟨L,z,a,hz,hm,ha,rfl⟩ := h
  rw [map_smul,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PowerFactor.trace_holder L hz hm)).trans ha

end TraceBound

end Quench.Protocol
end
