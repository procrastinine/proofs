module

public import Squeezing.WaveQuantumDifference

@[expose] public section

/-!
# Mean values of higher differences on a unit mesh
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset


/-- A real base point allows the mean value theorem to shift the mesh. -/
def mesh : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | m+1, f => fun x => mesh m f (x+1) - mesh m f x

theorem mesh_integral (m : ℕ) (f : ℝ → ℝ) (x : ℤ) :
    diff m (fun i => f i) x = mesh m f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [diff_succ,mesh,ih,ih]
    push_cast
    rfl

variable {f g : ℝ → ℝ} {m : ℕ} {x s : ℝ}

theorem mesh_derivative (h : ∀ y, y ≤ s → HasDerivAt f (g y) y) (hx : x+m ≤ s) :
    HasDerivAt (mesh m f) (mesh m g x) x := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hx
    exact h _ hx
  | succ m ih =>
    push_cast at hx
    have hh := ih (x:=x+1) (by linarith only [hx])
    have hd := hh.comp x ((hasDerivAt_id' x).add_const 1)
    rw [mul_one] at hd
    exact hd.sub (ih (by linarith only [hx]))

theorem mesh_mean (h : ∀ y, y ≤ s → HasDerivAt f (g y) y) (hx : x+(↑(m+1):ℝ) ≤ s) :
    ∃ y, y + m ≤ s ∧ mesh (m+1) f x = mesh m g y := by
  push_cast at hx
  have hd : ∀ z ∈ Set.Icc x (x+1), HasDerivAt (mesh m f) (mesh m g z) z :=
    fun z hz => mesh_derivative h (by linarith only [hx,hz.2])
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (mesh m f) (mesh m g)
    (lt_add_one x) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  refine ⟨y,by linarith only [hy.2,hx],?_⟩
  rw [he,show x+1-x=1 by ring,div_one]
  rfl

theorem mesh_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mesh m (fun y => c*f y) x = c*mesh m f x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [mesh,ih,mul_sub]

theorem mesh_sub_const (m : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mesh (m+1) (fun y => f y-c) x = mesh (m+1) f x := by
  induction m generalizing x with
  | zero => simp [mesh]
  | succ m ih =>
    change mesh (m+1) _ (x+1) - mesh (m+1) _ x = _
    rw [ih,ih]
    rfl

end Squeezing.WaveQuantum
