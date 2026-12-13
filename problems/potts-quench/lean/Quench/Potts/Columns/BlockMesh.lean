module

public import Quench.Potts.Columns.BlockRow
public import Quench.Matrices.GramCut

/-!
# A two-length estimate with a complex mark on every slice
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


theorem interface_gram (p : ℕ) (hβ : 0 < β) (hd : 0 < d) :
    Gram (interface (C := C) β d p) := by
  let w := fun _ : Fin p => d*β
  have hw (x : Ω p) : 0 < Real.sqrt (columnWeight w x) := by
    refine Real.sqrt_pos.mpr (prod_pos fun i _ => ?_)
    exact add_pos_of_nonneg_of_pos (δ_nonneg _ _) (mul_pos hd hβ)
  obtain ⟨Z,hZ,V,hV⟩ := column_gram (C := C) (show ∀ i, 0 ≤ w i from
    fun _ => (mul_pos hd hβ).le)
  let U : Matrix (Ω p) Z ℝ := fun x j => V x j / Real.sqrt (columnWeight w x)
  refine ⟨Z,hZ,U,?_⟩
  ext x y
  rw [interface,of_apply,Matrix.mul_apply]
  have h := congrArg (fun M : Matrix (Ω p) (Ω p) ℝ => M x y) hV
  simp only [column,Matrix.mul_apply,transpose_apply] at h
  simp only [transpose_apply]
  simp only [U,div_mul_div_comm,← sum_div,← h]
  rw [mul_div_cancel_left₀ _ (mul_pos (hw x) (hw y)).ne']
  rfl

def bareMesh (β : ℝ) (a : C → ℝ) (n p : ℕ) :=
  (trace (close β (p:ℝ)⁻¹ (step β a (p:ℝ)⁻¹ (0 : Op n)) ^ p)).re

def markedMesh (β : ℝ) (a : C → ℝ) (D : Op n) (E : Op l) (p : ℕ) :=
  trace (close β (p:ℝ)⁻¹ (join (step β a (p:ℝ)⁻¹ D) (step β a (p:ℝ)⁻¹ E)) ^ p)

def meshRatio (β : ℝ) (a : C → ℝ) (D : Op n) (l p : ℕ) :=
  markedMesh β a D (0 : Op l) p / ((bareMesh β a (n+l) p : ℝ) : ℂ)

variable {U : Matrix (Fin p → C) Y ℝ}

theorem bare_eq (hU : U * Uᵀ = interface β (p:ℝ)⁻¹ p) (hn : 0 < n) (hp : 0 < p) :
    bareMesh β a n p = trace (transfer U β a (p:ℝ)⁻¹ ^ n) := by
  rw [bareMesh,← slab_trace hU hn hp,slab_power]
  simp [trace]

theorem marked_eq (hU : U * Uᵀ = interface β (p:ℝ)⁻¹ p) (hn : 0 < n) (hp : 0 < p)
    (D : Op n) (E : Op l) :
    markedMesh β a D E p =
      trace (slab U (step β a (p:ℝ)⁻¹ D) * slab U (step β a (p:ℝ)⁻¹ E)) := by
  rw [markedMesh,← slab_trace hU (by omega) hp,slab_join]

theorem ratio_eq (hU : U * Uᵀ = interface β (p:ℝ)⁻¹ p) (hn : 0 < n) (hp : 0 < p)
    (D : Op n) (l : ℕ) :
    meshRatio β a D l p = blockRatio (transfer U β a (p:ℝ)⁻¹)
      (slab U (step β a (p:ℝ)⁻¹ D)) n l := by
  rw [meshRatio,blockRatio,bare_eq hU (by omega) hp,marked_eq hU hn hp,slab_power]

theorem mesh_cut {r : ℝ} {k m l' : ℕ} (hβ : 0 < β) (hp : 0 < p)
    (hn : 0 < n) (hk : 0 < k) (hm : m = k * n)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hz : 0 < bareMesh β a n p)
    (he : bareMesh β a n p ^ 2 ≤ (1+r) * bareMesh β a (2*n) p)
    (D : Op m) :
    ‖meshRatio β a D l p - meshRatio β a D l' p‖ ≤
      4 * r^(2*k) * Real.sqrt
        (2 * ‖markedMesh β a D (reflect D) p‖ / bareMesh β a (2*m) p) := by
  obtain ⟨Z,hZ,U,hU⟩ := interface_gram (C := C) p hβ (by positivity : 0 < (p:ℝ)⁻¹)
  symm at hU
  rw [bare_eq hU hn hp] at hz
  have : Nonempty Z := by
    by_contra h
    have : IsEmpty Z := not_nonempty_iff.mp h
    simp [trace] at hz
  obtain ⟨P⟩ := Peak.exists_of_power (gram U a hβ.le (by positivity : 0 ≤ (p:ℝ)⁻¹)) hn hz
  have hb : 0 < m := hm.symm ▸ Nat.mul_pos hk hn
  rw [bare_eq hU hn hp, bare_eq hU (by omega) hp] at he
  have he' : P.excess (2*m) ≤ r^(2*k) := by
    rw [hm, ← Nat.mul_assoc]
    exact (P.excess_mul n (by omega)).trans
      (pow_le_pow_left₀ (P.excess_nonneg _) (P.criterion hr he) _)
  rw [ratio_eq hU hb hp,ratio_eq hU hb hp,bare_eq hU (by omega) hp,marked_eq hU hb hp,
    ← reflect_step,slab_reflect]
  exact P.block_cut he' (pow_le_one₀ hr hr') hl hl' _

end Quench.Potts.Spatial.Slab
end
