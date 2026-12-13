module

public import Quench.Matrices.GramWire

/-!
# Slicing a spatially uniform preparation with an arbitrary block insertion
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


/-- Two consecutive time slices at one site, weighted by a real field. -/
def across (β : ℝ) (a : C → ℝ) (d : ℝ) (b c : C) :=
  Real.exp (d * a c) * (δ c b + d*β)

/-- One spatial edge. -/
def along (β d : ℝ) (c c' : C) :=
  1 + q C * (d*β) * δ c' c

/-- A block of one-site steps with an arbitrary simultaneous first-order mark. -/
def step (β : ℝ) (a : C → ℝ) (d : ℝ) (D : Op n) : Op n :=
  of fun b c => ((∏ i, across β a d (b i) (c i) : ℝ) : ℂ) + d * D b c

def bonds (β d : ℝ) (x : Ω n) :=
  ∏ i, along β d (x i) (x (finRotate n i))

def close (β d : ℝ) (M : Op n) : Op n :=
  of fun b c => M b c * bonds β d c

def join (M : Op n) (N : Op l) : Op (n+l) :=
  of fun b c => M (fun i => b (i.castAdd l)) (fun i => c (i.castAdd l)) *
    N (fun i => b (i.natAdd n)) (fun i => c (i.natAdd n))

omit [Fintype C] [DecidableEq C] in
theorem join_append (M : Op n) (N : Op l) (b c : Ω n) (b' c' : Ω l) :
    join M N (Fin.append b b') (Fin.append c c') = M b c * N b' c' := by
  simp [join,Fin.append_left,Fin.append_right]

def reflect (M : Op n) : Op n :=
  of fun b c => star (M (fun i => b i.rev) (fun i => c i.rev))

omit [Fintype C] in
theorem reflect_step (D : Op n) : reflect (step β a d D) = step β a d (reflect D) := by
  ext b c
  simp only [reflect,step,of_apply,star_add,star_mul',Complex.star_def,Complex.conj_ofReal]
  congr 2
  exact Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => across β a d (b i) (c i))

def timeWeight (M : Op n) (x : Fin n → Ω p) :=
  ∏ t, M (fun i => x i t) (fun i => x i (finRotate p t))

def path (β : ℝ) (a : C → ℝ) (d : ℝ) (x : Ω p) :=
  ∏ t, across β a d (x t) (x (finRotate p t))

def interface (β d : ℝ) (p : ℕ) : Matrix (Ω p) (Ω p) ℝ :=
  of fun x y => ∏ t, along β d (x (finRotate p t)) (y (finRotate p t))

def slab (U : Matrix (Ω p) Y ℝ) (M : Op n) :=
  Block.packet U (timeWeight M)

def transfer (U : Matrix (Ω p) Y ℝ) (β : ℝ) (a : C → ℝ) (d : ℝ) :=
  Block.column U (path β a d)

variable {U : Matrix (Fin p → C) Y ℝ}

omit [Fintype Y] [DecidableEq Y] in
theorem gram (U : Matrix (Ω p) Y ℝ) (a : C → ℝ) (hβ : 0 ≤ β) (hd : 0 ≤ d) :
    Gram (transfer U β a d) := by
  refine Block.column_gram fun x => prod_nonneg fun t _ => ?_
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg (δ_nonneg _ _) (mul_nonneg hd hβ))

omit [DecidableEq C] in
theorem slab_join (U : Matrix (Ω p) Y ℝ) (M : Op n) (N : Op l) :
    slab U (join M N) = slab U M * slab U N := by
  refine (Block.packet_join _ _ (fun x y => ?_)).symm
  unfold timeWeight
  rw [← prod_mul_distrib]
  simp only [join,of_apply,Fin.append_left,Fin.append_right]

omit [DecidableEq C] in
theorem slab_reflect (U : Matrix (Ω p) Y ℝ) (M : Op n) :
    slab U (reflect M) = (slab U M)ᴴ := by
  rw [slab,slab,Block.packet_reflect]
  congr 1
  funext x
  simp [timeWeight,reflect]

theorem slab_power (U : Matrix (Ω p) Y ℝ) (n : ℕ) :
    slab U (step β a d (0 : Op n)) = (transfer U β a d ^ n).map Complex.ofReal := by
  rw [slab,transfer,← Block.packet_power]
  congr 1
  funext x
  simp only [timeWeight,step,of_apply,Matrix.zero_apply,mul_zero,add_zero,
    ← Complex.ofReal_prod,path]
  rw [Finset.prod_comm]

theorem slab_trace (hU : U * Uᵀ = interface (C := C) β d p) (hn : 0 < n) (hp : 0 < p)
    (M : Op n) : trace (slab U M) = trace ((close β d M) ^ p) := by
  rw [slab,Block.packet_trace hn, hU, ← ringProduct_const,ringProduct_trace hp]
  let swap : (Fin n → Ω p) ≃ (Fin p → Ω n) :=
    ⟨fun x i j => x j i, fun y i j => y j i, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv swap _ _ fun x => ?_
  simp only [timeWeight,close,of_apply,interface,bonds,swap,Equiv.coe_fn_mk,prod_mul_distrib,
    ← Complex.ofReal_prod]
  rw [Finset.prod_comm (s := univ) (t := univ)]

end Quench.Potts.Spatial.Slab
end
