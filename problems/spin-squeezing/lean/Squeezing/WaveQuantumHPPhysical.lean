module

public import Squeezing.WaveQuantumHPTriple

@[expose] public section

/-!
# Exact normalized spin matrices in an arbitrary number basis
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {S : Spins ι (E →L[ℂ] E)}

def Representation (M : ℕ) (e : HilbertBasis (Config ι) ℂ E)
    (S : Spins ι (E →L[ℂ] E)) : Prop := ∀ i a, Realizes e (matrix M i a) (S i a)

theorem Representation.longitudinal (h : Representation M e S) (i : ι) (v : E) (m : Config ι) :
    coeff e (S i .x v) m = ((M:ℂ)⁻¹*(level M (m i):ℂ))*coeff e v m := by
  rw [(h i .x).coeff_apply,matrix,normalized,cartesian,LinearMap.smul_apply,
    Pi.smul_apply,smul_eq_mul,axial_apply,mul_assoc]

theorem Representation.eigen (h : Representation M e S) (i : ι) (m : Config ι) :
    S i .x (e m) = ((M:ℂ)⁻¹*(level M (m i):ℂ)) • e m := by
  classical
  apply coeff_injective e
  funext n
  rw [h.longitudinal,coeff,coeff,inner_smul_right]
  change _*coeff e (e m) n = _*coeff e (e m) n
  rw [coeff_basis]
  by_cases hn : n=m
  · subst n
    simp
  simp [hn]

theorem Representation.polarized (h : Representation M e S) (hm : 0 < M) : Polarized S e := by
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun i => ?_,fun i m hi => ⟨_,?_,h.eigen i m⟩⟩
  · rw [h.eigen,Pi.zero_apply,level_zero,Complex.ofReal_natCast,inv_mul_cancel₀ hn,one_smul]
  intro he
  have hh := congrArg (fun z : ℂ => (M:ℂ)*z) he
  rw [mul_inv_cancel_left₀ hn,mul_one,←Complex.ofReal_natCast] at hh
  exact (level_strict hm hi).ne (Complex.ofReal_injective hh)

variable [CompleteSpace E]

theorem normalized_star {P Q : E →L[ℂ] E} (hx : star X = X) (hp : star P = Q)
    (M : ℕ) (a : Axis) :
    star (normalized M X P Q a) = normalized M X P Q a := by
  have hq : star Q = P := by rw [←hp,star_star]
  rw [normalized,star_smul,Complex.star_def,map_inv₀,Complex.conj_natCast]
  cases a
  · rw [cartesian,hx]
  · rw [cartesian,star_add,hp,hq,add_comm]
  rw [cartesian,star_smul,star_sub,hp,hq,Complex.star_def,map_neg,Complex.conj_I,
    neg_neg,←neg_sub P,smul_neg,neg_smul]

/-- The coefficient formulas define bounded spin matrices, including
on levels above `M`. The norm of a transverse component follows by a
quarter rotation of the longitudinal component. -/
theorem representation (e : HilbertBasis (Config ι) ℂ E) (hm : 0 < M) :
    ∃ S, Representation M e S ∧ Physical ((M:ℝ)/2) S := by
  choose D hD hDn using fun i => axial_realize M i e
  choose P hP _ using fun i => plus_realize M i e
  choose Q hQ _ using fun i => minus_realize M i e
  let S i := normalized M (D i) (P i) (Q i)
  have hs : Representation M e S := by
    intro i a
    apply Realizes.smul
    cases a
    · exact hD i
    · exact (hP i).add (hQ i)
    exact ((hP i).sub (hQ i)).smul _
  refine ⟨S,hs,(realized_triple hm hs).physical
    (fun i => normalized_star (axial_star (hD i)) (plus_star (hP i) (hQ i)) M) ?_⟩
  intro i
  change ‖(M:ℂ)⁻¹ • D i‖ ≤ 1
  rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_one]
  exact hDn i

theorem Representation.physical (h : Representation M e S) (hm : 0 < M) :
    Physical ((M:ℝ)/2) S := by
  obtain ⟨S',h',hp⟩ := representation e hm
  have he : S = S' := funext fun i => funext fun a => (h i a).unique (h' i a)
  exact he.symm ▸ hp

end HP
end Spin
end Squeezing.WaveQuantum
