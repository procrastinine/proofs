module

public import Squeezing.WaveQuantumColumn

@[expose] public section

/-!
# Adjunction on finite occupation rectangles
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A B F : Mode E} {r n m l q : ℕ} {R D c d : ℝ}

def AdjointOn (l : ℕ) (A B : Mode E) : Prop :=
  ∀ i < l, ∀ j < l, ∀ x y : E,
    ⟪x,A (source j y) i⟫_ℂ = ⟪B (source i x) j,y⟫_ℂ

theorem AdjointOn.center (h : AdjointOn l A B) :
    AdjointOn l (WaveQuantum.center A) (WaveQuantum.center B) := by
  intro i hi j hj x y
  change ⟪x,A (source j y) i-vacuum A (source j y i)⟫_ℂ =
    ⟪B (source i x) j-vacuum B (source i x j),y⟫_ℂ
  rw [inner_sub_right,inner_sub_left,h i hi j hj]
  by_cases he : i=j
  · subst j
    rw [source_self,source_self]
    exact congrArg (_ - ·) (h 0 (by omega) 0 (by omega) x y)
  simp [source,he,Ne.symm he]

theorem segment_inner (u v : ℕ → E) (l : ℕ) :
    ⟪segment l u,segment l v⟫_ℂ = ∑ i ∈ range l, ⟪u i,v i⟫_ℂ := by
  rw [PiLp.inner_apply]
  exact Fin.sum_univ_eq_sum_range (fun i => ⟪u i,v i⟫_ℂ) l

theorem AdjointOn.rectangle (h : AdjointOn l A B) (hr : r ≤ l) (u v : ℕ → E) :
    ⟪segment r u,segment r (A (trim l v))⟫_ℂ =
      ⟪segment l (B (trim r u)),segment l v⟫_ℂ := by
  rw [segment_inner,segment_inner,trim_expand,trim_expand,map_sum,map_sum]
  simp only [Finset.sum_apply,inner_sum,sum_inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i hi
  exact h i ((mem_range.mp hi).trans_le hr) j (mem_range.mp hj) (u i) (v j)

theorem AdjointOn.rows (h : AdjointOn l A B) (hb : Variation l D B)
    (hr : r ≤ l) (v : ℕ → E) :
    mass r (WaveQuantum.center A (trim l v)) ≤ 4*r*D*mass l v := by
  let u := WaveQuantum.center A (trim l v)
  change mass r u ≤ _
  rcases (mass_nonneg r u).eq_or_lt with h0|h0
  · rw [←h0]
    exact mul_nonneg (mul_nonneg (by positivity) hb.positive) (mass_nonneg _ _)
  apply (mul_le_mul_iff_left₀ h0).mp
  have he : ‖⟪segment r u,segment r u⟫_ℂ‖ = mass r u ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    rfl
  rw [←sq,←he]
  change ‖⟪segment r u,segment r (WaveQuantum.center A (trim l v))⟫_ℂ‖ ≤ _
  rw [h.center.rectangle hr]
  apply (norm_inner_le_norm _ _).trans
  change mass l (WaveQuantum.center B (trim r u))*mass l v ≤ _
  have hh := mul_le_mul_of_nonneg_right (hb.columns hr u) (mass_nonneg l v)
  exact hh.trans (le_of_eq (by ring))

theorem commutator_bound (h : AdjointOn l A B) (ha : Variation l D A) (hb : Variation l D B)
    (hr : r ≤ l) (hf : Supported r F) (hc : 0 ≤ c) (hcomm : F*lift (vacuum A)=lift (vacuum A)*F)
    (hbound : ∀ v, mass l (F v) ≤ c*mass r v) (v : ℕ → E) :
    mass l (bracket F A (trim l v)) ≤ 8*r*c*D*mass l v := by
  have ho : F (trim l v) = trim r (F (trim l v)) := by
    funext i
    rw [trim]
    split
    · rfl
    next hhi => exact hf.out _ _ (by omega)
  have ht := hbound (trim l v)
  have ht' := (mass_mono hr _).trans (ht.trans (mul_le_mul_of_nonneg_left
    ((mass_mono hr _).trans (trim_mass l v).le) hc))
  have hx := (hbound (center A (trim l v))).trans (mul_le_mul_of_nonneg_left (h.rows hb hr v) hc)
  have hy := (ha.columns hr (F (trim l v))).trans
    (mul_le_mul_of_nonneg_left ht' (mul_nonneg (by positivity) hb.positive))
  rw [←ho] at hy
  rw [←bracket_center _ _ hcomm,bracket,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  apply (norm_sub_le (segment l (F (center A (trim l v))))
    (segment l (center A (F (trim l v))))).trans
  exact (add_le_add hx hy).trans (le_of_eq (by ring))

end Squeezing.WaveQuantum
