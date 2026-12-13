module

public import Squeezing.WaveQuantumHPShift
public import Squeezing.WaveQuantumLimited
public import Squeezing.WaveQuantumTail

@[expose] public section

/-!
# A single number variable in a many-body sequence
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

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

def replace (i : ι) (m : Config ι) (n : ℕ) : Config ι := by
  classical
  exact Function.update m i n

theorem replace_at (i : ι) (m : Config ι) (n : ℕ) : replace i m n i = n := by
  simp [replace]

theorem replace_eq (i : ι) (m : Config ι) : replace i m (m i) = m := by
  simp [replace]

theorem replace_other (h : i ≠ j) (m : Config ι) (n : ℕ) : replace i m n j = m j := by
  simp [replace,Ne.symm h]

theorem replace_replace (i : ι) (m : Config ι) (n l : ℕ) :
    replace i (replace i m n) l = replace i m l := by simp [replace]

theorem replace_swap (h : i ≠ j) (m : Config ι) (n l : ℕ) :
    replace i (replace j m n) l = replace j (replace i m l) n := by
  classical
  unfold replace
  rw [Function.update_comm h]

def strand (i : ι) (m : Config ι) : (Config ι → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun v n := v (replace i m n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem strand_apply (i : ι) (m : Config ι) (v : Config ι → ℂ) (n : ℕ) :
    strand i m v n = v (replace i m n) := rfl

theorem strand_at (i : ι) (m : Config ι) (v : Config ι → ℂ) : strand i m v (m i) = v m := by
  rw [strand_apply,replace_eq]

theorem strand_replace (i : ι) (m : Config ι) (n : ℕ) : strand i (replace i m n) = strand i m := by
  apply LinearMap.ext
  intro v
  funext l
  rw [strand_apply,strand_apply,replace_replace]

def onSite (i : ι) : Mode ℂ →ₐ[ℂ] Observable ι ℂ where
  toFun D :=
    { toFun := fun v m => D (strand i m v) (m i)
      map_add' := by intro v w; funext m; rw [map_add,map_add,Pi.add_apply]; rfl
      map_smul' := by intro z v; funext m; rw [map_smul,map_smul,Pi.smul_apply]; rfl }
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    apply LinearMap.ext
    intro v
    funext m
    exact strand_at i m v
  map_mul' := by
    intro D F
    apply LinearMap.ext
    intro v
    funext m
    change D (F (strand i m v)) (m i) = D (strand i m (fun n => F (strand i n v) (n i))) (m i)
    have he : strand i m (fun n => F (strand i n v) (n i)) = F (strand i m v) := by
      funext l
      rw [strand_apply,strand_replace,replace_at]
    rw [he]
  commutes' := by
    intro z
    apply LinearMap.ext
    intro v
    funext m
    change z*strand i m v (m i) = z*v m
    rw [strand_at]

theorem onSite_apply (i : ι) (D : Mode ℂ) (u : Config ι → ℂ) (m : Config ι) :
    onSite i D u m = D (strand i m u) (m i) := rfl

theorem strand_onSite (i : ι) (D : Mode ℂ) (u : Config ι → ℂ) (m : Config ι) :
    strand i m (onSite i D u) = D (strand i m u) := by
  funext n
  rw [strand_apply,onSite_apply,strand_replace,replace_at]

theorem onSite_diag (i : ι) (f : Weight) : onSite i (diag f) = shift i id (fun n => f n) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [onSite_apply,diag_apply,strand_at,smul_eq_mul,shift_apply,jump_id]

theorem onSite_down (i : ι) : onSite i down = annihilate i := rfl

def create (i : ι) := onSite i up

theorem create_apply (i : ι) (u : Config ι → ℂ) (m : Config ι) :
    create i u m = (Real.sqrt (m i):ℂ)*u (lower i m) := rfl

theorem onSite_raise (i : ι) : onSite i down = shift i (fun n => n+1) (fun n => Real.sqrt (n+1)) :=
  rfl

theorem onSite_lower (i : ι) : onSite i up = shift i (fun n => n-1) (fun n => Real.sqrt n) :=
  rfl

end HP
end Spin
end Squeezing.WaveQuantum
