module

public import Quench.Potts.Columns.BlockObserved

/-!
# A single tilted moment bound suffices for the moving detector
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)


open Kubo NormedSpace
open scoped Matrix.Norms.Operator

omit [Fintype C] [DecidableEq C] in
theorem reflect_hermitian {D : Op n} (h : D.IsHermitian) :
    (reflect D).IsHermitian := by
  rw [IsHermitian]
  ext x y
  rw [conjTranspose_apply]
  simp only [reflect,of_apply]
  exact congrArg star (h.apply _ _)

omit [Fintype C] [DecidableEq C] in
theorem join_hermitian {D : Op n} {E : Op l} (h : D.IsHermitian) (he : E.IsHermitian) :
    (join D E).IsHermitian := by
  rw [IsHermitian]
  ext x y
  rw [conjTranspose_apply]
  simp only [join,of_apply,star_mul', h.apply, he.apply]

omit [Fintype C] [DecidableEq C] in
theorem reflect_zero (n : ℕ) : reflect (0 : Op n) = 0 := by
  ext; simp [reflect]

theorem reflected_mesh (hβ : 0 < β) (a : C → ℝ) (hn : 0 < n) (hp : 0 < p)
    (D E : Op n) :
    markedMesh β a (reflect E) (reflect D) p = star (markedMesh β a D E p) := by
  obtain ⟨Z,hZ,U,hU⟩ := interface_gram (C := C) p hβ (by positivity : 0 < (p:ℝ)⁻¹)
  rw [marked_eq hU.symm hn hp,marked_eq hU.symm hn hp,← reflect_step,← reflect_step,
    slab_reflect,slab_reflect,← conjTranspose_mul,trace_conjTranspose]

variable [Nonempty C]

theorem reflected_insert (hβ : 0 < β) (a : C → ℝ) (hn : 0 < n) (D E : Op n) :
    insert β a (reflect E) (reflect D) = star (insert β a D E) := by
  refine tendsto_nhds_unique (marked_limit _ _ _ _) ((marked_limit β a D E).star.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact (reflected_mesh hβ a hn hp D E).symm

theorem reflected_trace (hβ : 0 < β) (a : C → ℝ) (hn : 0 < n) (D : Op n) :
    trace (exp (X β a (n+n) + back n (reflect D))) =
    star (trace (exp (X β a (n+n) + front n D))) := by
  have h := reflected_insert hβ a hn D (0 : Op n)
  have h₁ : join (1 : Op n) (0 : Op n) = 0 := by ext; simp [join]
  have h₂ : join (0 : Op n) (1 : Op n) = 0 := by ext; simp [join]
  rwa [reflect_zero,insert,insert,h₁,h₂,add_zero,add_zero] at h

theorem reflected_tilt (hβ : 0 < β) (hn : 0 < n) {D : Op n} {M R : ℝ}
    (hd : D.IsHermitian)
    (h : BoundedTilt M (X β a (n+n)) (front n D) R) :
    BoundedTilt M (X β a (n+n)) (back n (reflect D)) R := by
  have he : (back n (reflect D)).IsHermitian :=
    join_hermitian isHermitian_one (reflect_hermitian hd)
  refine ⟨he,fun y hy => ⟨(X_hermitian _ _ _).add (he.smul (by rfl)),?_⟩⟩
  have ht := reflected_trace hβ a hn ((y:ℂ) • D)
  rw [reflect_smul,Complex.star_def, Complex.conj_ofReal,back_smul,front_smul] at ht
  have hs (W : Op (n+n)) : (y:ℂ) • W = y • W := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  rw [hs,hs] at ht
  rw [ht,Complex.conj_re]
  exact (h.2 y hy).2

theorem tilt_comparison {r R M : ℝ} {k m l' : ℕ} (hβ : 0 < β)
    (hn : 0 < n) (hk : 0 < k) (hm : m = k * n)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : Z β a n ^ 2 < (1+r) * Z β a (2*n))
    {D : Op m} (hR : 0 < R) (hM : 0 < M) (hd : D.IsHermitian)
    (h : BoundedTilt (M * Z β a (m+m)) (X β a (m+m)) (front m D) R) :
    ‖expected β a D l - expected β a D l'‖ ≤
      4 * r^(2*k) * Real.sqrt (2*M) / (R/2) := by
  refine expected_comparison hβ hn hk hm hl hl' hr hr' he (half_pos hR) ?_
  intro z hz
  exact h.bidisc (reflected_tilt hβ (hm.symm ▸ Nat.mul_pos hk hn) hd h)
    (mul_pos hM (Z_pos _ _ _)) hz (by rwa [norm_star])

end Quench.Potts.Spatial.Slab
end
