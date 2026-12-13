import Kpz.Profile.WaveTodaCommon

/-!
# Common phase correlations

Both the usual scalar product and the frequency-weighted form are
sesquilinear on the finite span of the row variables. We compute
their restrictions to the common component directly from the
single-row means and the mixed two-point formula. Only the first
height mode survives.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

open scoped ComplexConjugate InnerProductSpace

variable {d : ℕ}

lemma cross_symm (h : ℕ → ℝ) (i j : Plane d) : cross d h i j = cross d h j i := by
  have hh := congrArg (fun A => A j i) (kernel_symmetric d h)
  simp only [Matrix.transpose_apply] at hh
  simp only [cross,Matrix.smul_apply,hh]

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The normalized sum of the row differences `c_a = 1-F_a`. -/
def common (c : Plane d → E) : E := ((6/(d:ℝ):ℝ):ℂ) • ∑ i, c i

/-- The common observable `Z_d`, with `e` the constant vector. -/
def phase (e : E) (c : Plane d → E) : E := e - (1/3:ℂ) • common c

/-- At a particular height take away the predicted component. -/
def remainder (c : Plane d → E) (i : Plane d) := c i - (gain i : ℂ) • common c

@[simp] lemma phase_two (e : E) (c : Plane 2 → E) :
    phase e c = e - c 0 := by
  have hs : ∑ i, c i = c 0 := by
    change (∑ i : Fin 1, c i) = _
    rw [Fin.sum_univ_one]
  rw [phase,common,hs,smul_smul]
  norm_num

variable (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) {c f : Plane d → E} {e : E}
  {a b t : ℂ} {h : ℕ → ℝ}

theorem common_first (hd : 2 ≤ d)
    (h₁ : ∀ i, B e (c i) = (gain i:ℂ) * a) :
    B e (common c) = a := by
  simp only [common,map_smul,map_sum,h₁,smul_eq_mul,← Finset.sum_mul,
    ← Complex.ofReal_sum,← mul_assoc,← Complex.ofReal_mul,cross_mean hd,Complex.ofReal_one,one_mul]

theorem common_second (hd : 2 ≤ d)
    (h₁ : ∀ i, B (c i) e = (gain i:ℂ) * a) :
    B (common c) e = a := by
  simp only [common,map_smulₛₗ,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    Complex.conj_ofReal,h₁,smul_eq_mul,← Finset.sum_mul,← Complex.ofReal_sum,← mul_assoc,
    ← Complex.ofReal_mul,cross_mean hd,Complex.ofReal_one,one_mul]

theorem common_pair_right
    (hc : ∀ i j, B (c i) (f j) = (cross d h i j:ℂ) * b) (i : Plane d) :
    B (c i) (common f) = (gain i:ℂ) * (3*(h 1:ℂ)*b) := by
  simp only [common,map_smul,map_sum,hc,smul_eq_mul,← Finset.sum_mul,
    ← Complex.ofReal_sum,← mul_assoc,← Complex.ofReal_mul,cross_row]
  push_cast
  ring

theorem common_pair_left
    (hc : ∀ i j, B (c i) (f j) = (cross d h i j:ℂ) * b) (j : Plane d) :
    B (common c) (f j) = (gain j:ℂ) * (3*(h 1:ℂ)*b) := by
  have he (i : Plane d) : B (c i) (f j) = (cross d h j i:ℂ) * b := by
    rw [hc,cross_symm]
  simp only [common,map_smulₛₗ,map_sum,LinearMap.sum_apply,LinearMap.smul_apply,
    Complex.conj_ofReal,he,smul_eq_mul,← Finset.sum_mul,← Complex.ofReal_sum,← mul_assoc,
    ← Complex.ofReal_mul,cross_row]
  push_cast
  ring

theorem common_pair (hd : 2 ≤ d)
    (hc : ∀ i j, B (c i) (f j) = (cross d h i j:ℂ) * b) :
    B (common c) (common f) = 3 * (h 1:ℂ) * b :=
  common_first B hd (common_pair_left B hc)

theorem phase_mean (hd : 2 ≤ d)
    (h₁ : ∀ i, B e (c i) = (gain i:ℂ) * a) :
    B e (phase e c) = B e e - a / 3 := by
  rw [phase,map_sub,map_smul,common_first B hd h₁,smul_eq_mul]
  ring

/-- No dimension occurs on the right. The scalar quantities can come
from either of the two forms, with their respective one-row means. -/
theorem phase_pair (hd : 2 ≤ d)
    (hl : ∀ i, B (c i) e = (gain i:ℂ) * a)
    (hr : ∀ j, B e (f j) = (gain j:ℂ) * t)
    (hc : ∀ i j, B (c i) (f j) = (cross d h i j:ℂ) * b) :
    B (phase e c) (phase e f) = B e e - (a+t)/3 + (h 1:ℂ)*b/3 := by
  simp only [phase,map_sub,LinearMap.sub_apply,map_smul,map_smulₛₗ,LinearMap.smul_apply,
    common_second B hd hl,common_first B hd hr,common_pair B hd hc,smul_eq_mul,
    map_div₀,map_one,map_ofNat]
  ring

theorem remainder_first (hd : 2 ≤ d)
    (h₁ : ∀ i, B e (c i) = (gain i:ℂ) * a) (i : Plane d) :
    B e (remainder c i) = 0 := by
  rw [remainder,map_sub,h₁,map_smul,common_first B hd h₁,smul_eq_mul,sub_self]

theorem remainder_pair (hd : 2 ≤ d)
    (hc : ∀ i j, B (c i) (f j) = (cross d h i j:ℂ) * b) (j : Plane d) :
    B (common c) (remainder f j) = 0 := by
  rw [remainder,map_sub,common_pair_left B hc,map_smul,common_pair B hd hc,smul_eq_mul,sub_self]

variable {X : Type*} {row : X → Plane d → E} {m : X → ℂ} {κ : X → X → ℂ}
  {coeff : X → X → ℕ → ℝ}

/-- For the frequency-weighted form the finite span suffices. -/
theorem remainder_orthogonal (hd : 2 ≤ d)
    (hm : ∀ x i, B e (row x i) = (gain i:ℂ) * m x)
    (hc : ∀ x y i j, B (row x i) (row y j) =
      (cross d (coeff x y) i j:ℂ) * κ x y)
    (x : X) (i : Plane d) {v : E}
    (hv : v ∈ Submodule.span ℂ (insert e (Set.range fun y => common (row y)))) :
    B v (remainder (row x) i) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rcases hv with rfl | ⟨y,rfl⟩
    · exact remainder_first B hd (hm x) i
    · exact remainder_pair B hd (hc y x) i
  | zero => rw [map_zero,LinearMap.zero_apply]
  | add _ _ _ _ ih jh => rw [map_add,LinearMap.add_apply,ih,jh,add_zero]
  | smul _ _ _ ih => rw [map_smulₛₗ,LinearMap.smul_apply,ih,smul_zero]

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def commonSpace (u : F) (r : X → Plane d → F) : Submodule ℂ F :=
  (Submodule.span ℂ (insert u (Set.range fun x => common (r x)))).topologicalClosure

instance commonSpace_complete [CompleteSpace F] (u : F) (r : X → Plane d → F) :
    CompleteSpace (commonSpace u r) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable [CompleteSpace F] {u : F} {r : X → Plane d → F}
  (hd : 2 ≤ d)
  (hm : ∀ x i, ⟪u,r x i⟫_ℂ = (gain i:ℂ) * m x)
  (hc : ∀ x y i j, ⟪r x i,r y j⟫_ℂ = (cross d (coeff x y) i j:ℂ) * κ x y)

include hd hm hc

theorem common_projection (x : X) (i : Plane d) :
    (commonSpace u r).starProjection (r x i) = (gain i : ℂ) • common (r x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply Submodule.smul_mem
    apply (Submodule.span ℂ _).le_topologicalClosure
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self x))
  · rw [commonSpace,Submodule.orthogonal_closure]
    intro v hv
    exact remainder_orthogonal (innerₛₗ ℂ) hd hm hc x i hv

/-- The recovered fraction of the squared norm is exactly `3 g_a`. -/
theorem common_fraction (x : X) (i : Plane d)
    (h₀ : ∀ k : Plane d, coeff x x (height k) = 1) :
    ‖(commonSpace u r).starProjection (r x i)‖^2 = 3 * gain i * ‖r x i‖^2 := by
  let : NeZero (d-1) := ⟨by omega⟩
  have h₁ : coeff x x 1 = 1 := by simpa [height] using h₀ 0
  have hh : ⟪common (r x),common (r x)⟫_ℂ = 3 * (coeff x x 1:ℂ) * κ x x :=
    common_pair (innerₛₗ ℂ) hd (hc x x)
  have norm_sq (v : F) : (‖v‖:ℂ)^2 = ⟪v,v⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,norm_sq,norm_sq,
    common_projection hd hm hc,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    hh,h₁,hc,cross_initial h₀]
  push_cast
  ring

end Hilbert

end Kpz.Profile.Toda
