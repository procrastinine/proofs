module

public import Squeezing.WaveQuantumSupport

@[expose] public section

/-!
# One-site matrix blocks and their vacuum compression
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

def source (k : ℕ) (w : E) (i : ℕ) := if i = k then w else 0

omit [NormedSpace ℂ E] in
theorem source_self (k : ℕ) (w : E) : source k w k = w := ite_eq_left rfl

theorem source_scale (k : ℕ) (w : E) (z : ℂ) :
    source k (z • w) = z • source k w := by
  funext i
  simp [source,smul_ite]

omit [NormedSpace ℂ E] in
theorem source_add (k : ℕ) (w u : E) : source k (w+u) = source k w + source k u := by
  funext i
  simp only [source,Pi.add_apply]
  split <;> simp

def trim (r : ℕ) (v : ℕ → E) (i : ℕ) := if i < r then v i else 0

omit [NormedSpace ℂ E] in
theorem trim_expand (r : ℕ) (v : ℕ → E) :
    trim r v = ∑ i ∈ range r, source i (v i) := by
  funext j
  simp [trim,source]

omit [NormedSpace ℂ E] in
theorem trim_source (r k : ℕ) (w : E) (hk : k < r) : trim r (source k w) = source k w := by
  funext i
  by_cases he : i = k
  · subst i
    simp [trim,hk]
  simp [trim,source,he]

omit [NormedSpace ℂ E] in
theorem trim_mass (r : ℕ) (v : ℕ → E) : mass r (trim r v) = mass r v := by
  rw [←sq_eq_sq₀ (mass_nonneg _ _) (mass_nonneg _ _),mass_sq,mass_sq]
  exact sum_congr rfl (fun i hi => by rw [trim,ite_eq_left (mem_range.mp hi)])

omit [NormedSpace ℂ E] in
theorem mass_source (l k : ℕ) (w : E) : mass l (source k w) ≤ ‖w‖ := by
  rw [←sq_le_sq₀ (mass_nonneg _ _) (norm_nonneg _),mass_sq]
  have he (i : ℕ) : ‖source k w i‖^2 = if i = k then ‖w‖^2 else 0 := by
    rw [source]
    split <;> simp
  simp only [he,sum_ite_eq',mem_range]
  split
  · exact le_rfl
  exact sq_nonneg _

omit [NormedSpace ℂ E] in
theorem value_mass (v : ℕ → E) (i : ℕ) (hi : i < l) : ‖v i‖ ≤ mass l v := by
  rw [←sq_le_sq₀ (norm_nonneg _) (mass_nonneg _ _),mass_sq]
  exact single_le_sum (f:=fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hi)

theorem down_source_succ (k : ℕ) (w : E) :
    down (source (k+1) w) = (Real.sqrt (k+1):ℂ) • source k w := by
  funext i
  by_cases he : i = k
  · subst i
    simp [down_apply,source]
  simp [down_apply,source,he]

theorem down_source (k : ℕ) (w : E) :
    down (source k w) = (Real.sqrt k:ℂ) • source (k-1) w := by
  cases k with
  | zero => funext i; simp [down_apply,source]
  | succ k =>
    rw [down_source_succ,Nat.cast_succ,Nat.succ_sub_one]

def lift (f : E →ₗ[ℂ] E) : Mode E where
  toFun v i := f (v i)
  map_add' v w := by funext i; simp
  map_smul' a v := by funext i; simp

def vacuum (A : Mode E) : E →ₗ[ℂ] E where
  toFun v := A (source 0 v) 0
  map_add' v w := by rw [source_add,map_add]; rfl
  map_smul' a v := by rw [source_scale,map_smul]; rfl

def center (A : Mode E) := A-lift (vacuum A)

theorem center_zero (A : Mode E) (w : E) : center A (source 0 w) 0 = 0 := by
  change A (source 0 w) 0 - A (source 0 (source 0 w 0)) 0 = 0
  rw [source_self,sub_self]

theorem lift_letter (f : E →ₗ[ℂ] E) (b : Bool) :
    letter b * lift f = lift f * letter b := by
  apply LinearMap.ext
  intro v
  funext i
  cases b
  · exact (map_smul f (Real.sqrt (i+1):ℂ) (v (i+1))).symm
  exact (map_smul f (Real.sqrt i:ℂ) (v (i-1))).symm

theorem lift_diag (f : E →ₗ[ℂ] E) (g : Weight) :
    diag g * lift f = lift f * diag g := by
  apply LinearMap.ext
  intro v
  funext i
  exact (map_smul f (g i:ℂ) (v i)).symm

theorem Form.scalar (h : Form R D q n c A) (f : E →ₗ[ℂ] E) :
    A*lift f = lift f*A := by
  induction h with
  | zero => simp
  | one => simp
  | basic b => exact lift_letter f b
  | weight h => exact lift_diag f _
  | scale z _ ih => rw [smul_mul_assoc,mul_smul_comm,ih]
  | add _ _ ih ig => rw [add_mul,mul_add,ih,ig]
  | mul _ _ ih ig => rw [mul_assoc,ig,←mul_assoc,ih,mul_assoc]
  | grow _ _ _ ih => exact ih

theorem bracket_center (A B : Mode E) (h : B*lift (vacuum A)=lift (vacuum A)*B) :
    bracket B (center A) = bracket B A := by
  rw [center,bracket,mul_sub,sub_mul,h,bracket]
  abel

end Squeezing.WaveQuantum
