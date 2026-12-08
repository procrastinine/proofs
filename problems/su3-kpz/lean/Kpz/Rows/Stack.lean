import Kpz.Rows.Commute

/-!
# Stacked gates and lem:row-powers for an arbitrary gate

For gates `G` on `Aux_A ⊗ ℂ^d` and `H` on `Aux_B ⊗ ℂ^d`, the stacked gate
`G.stack H = (1_A ⊗ R_H)(R_G ⊗ 1_B)` acts on `(Aux_A ⊗ Aux_B) ⊗ ℂ^d`: the gate of `H` acts on
the site after the gate of `G`. Its finite channel is the composition of the two channels
(`TcU_stack`): this is lem:row-powers, `T_G T_H` is the row of the stacked gate.

`G.pow n` is the gate on `n` registers `Aux^{⊗n}` (`Regs α n`), `R^{(n-1)} ⋯ R^{(0)}` with
`R^{(k)}` acting on register `k` and the site; `TcU_pow`: its channel is the `n`-th power of the
channel of `G`, so `T^n` is the row of `G.pow n` (lem:row-powers, proof of thm:lax-family).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Rows.Finite

section Stack

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {d r : ℕ}

variable (α β d) in
/-- `((a,b),x) ↦ ((a,x),b)`. -/
def eqA1 : (α × β) × Fin d ≃ (α × Fin d) × β := swap23 _ _ _

variable (α β d) in
/-- `((a,b),x) ↦ ((b,x),a)`. -/
def eqB1 : (α × β) × Fin d ≃ (β × Fin d) × α :=
  (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (swap23 _ _ _)

variable (β) in
/-- `X ↦ X ⊗ 1_B` from `Aux_A ⊗ ℂ^d` to `(Aux_A ⊗ Aux_B) ⊗ ℂ^d`. -/
def gA : Matrix (α × Fin d) (α × Fin d) ℂ →ₐ[ℂ] Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ :=
  embA (eqA1 α β d)

variable (α) in
/-- `Y ↦ 1_A ⊗ Y` from `Aux_B ⊗ ℂ^d` to `(Aux_A ⊗ Aux_B) ⊗ ℂ^d`. -/
def gB : Matrix (β × Fin d) (β × Fin d) ℂ →ₐ[ℂ] Matrix ((α × β) × Fin d) ((α × β) × Fin d) ℂ :=
  embA (eqB1 α β d)

lemma gA_apply (X : Matrix (α × Fin d) (α × Fin d) ℂ) (a a' : α) (b b' : β) (x x' : Fin d) :
    gA β X ((a, b), x) ((a', b'), x') = X (a, x) (a', x') * if b = b' then 1 else 0 := by
  rw [gA, embA_apply]; rfl

lemma gB_apply (Y : Matrix (β × Fin d) (β × Fin d) ℂ) (a a' : α) (b b' : β) (x x' : Fin d) :
    gB α Y ((a, b), x) ((a', b'), x') = Y (b, x) (b', x') * if a = a' then 1 else 0 := by
  rw [gB, embA_apply]; rfl

lemma gA_conjTranspose (X : Matrix (α × Fin d) (α × Fin d) ℂ) : (gA β X)ᴴ = gA β Xᴴ :=
  conjTranspose_embA _ _

lemma gB_conjTranspose (Y : Matrix (β × Fin d) (β × Fin d) ℂ) : (gB α Y)ᴴ = gB α Yᴴ :=
  conjTranspose_embA _ _

lemma thA_gA (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    thA j (gA β X) = eA2 β (thA j X) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eA2_apply, thA_apply, thA_apply]
  simp only [thF, gA_apply]
  split_ifs <;> simp

lemma thA_gB (j : Fin r) (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    thA j (gB α Y) = eB2 α (thA j Y) := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  rw [eB2_apply, thA_apply, thA_apply]
  simp only [thF, gB_apply]
  split_ifs <;> simp

lemma auxHom_siteHom_eq_sum (M : Matrix β β ℂ) :
    auxHom (α × β) (Cfg d r) (siteHom α β M) = ∑ b, ∑ b', M b b' • (VB2 α β d r).E b b' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, VB2_E]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [← map_smul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Gates of different registers at different sites commute. -/
lemma comm_eA2_eB2 {i j : Fin r} (hij : i ≠ j) (X : Matrix (α × Fin d) (α × Fin d) ℂ)
    (Y : Matrix (β × Fin d) (β × Fin d) ℂ) :
    Commute (eA2 β (thA i X)) (eB2 α (thA j Y)) := by
  refine kron_induction (α := β) (β := Fin d) ((eB2 α).comp (thA j))
    (fun z => Commute (eA2 β (thA i X)) z) (Commute.zero_right _)
    (fun x y hx hy => hx.add_right hy) (fun c x hx => hx.smul_right c) (fun M E => ?_) Y
  simp only [AlgHom.comp_apply, thA_aux, thA_site, eB2_aux, eB2_site]
  refine Commute.mul_right ?_ ?_
  · rw [auxHom_siteHom_eq_sum]
    refine Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun b' _ => ?_
    exact Commute.smul_right (VB2_comm_eA2 (thA i X) b b') _
  · rw [← eA2_site (β := β)]
    refine Commute.map ?_ (eA2 β)
    exact (commute_siteHom_thA (fun a b => loc_comm (Ne.symm hij) _ _) X).symm

namespace Gate

/-- The stacked gate `(1_A ⊗ R_H)(R_G ⊗ 1_B)` on `(Aux_A ⊗ Aux_B) ⊗ ℂ^d`. -/
def stack (G : Gate α d) (H : Gate β d) : Gate (α × β) d where
  R := gB α H.R * gA β G.R
  unit_left := by
    rw [conjTranspose_mul, gA_conjTranspose, gB_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gB α H.Rᴴ), ← map_mul, H.unit_left, map_one, Matrix.one_mul, ← map_mul,
      G.unit_left, map_one]
  unit_right := by
    rw [conjTranspose_mul, gA_conjTranspose, gB_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gA β G.R), ← map_mul, G.unit_right, map_one, Matrix.one_mul, ← map_mul,
      H.unit_right, map_one]

variable (G : Gate α d) (H : Gate β d)

lemma stack_R : (G.stack H).R = gB α H.R * gA β G.R := rfl

/-- The gate of the adjoint `R^*`. -/
def dagger (G : Gate α d) : Gate α d where
  R := G.Rᴴ
  unit_left := by rw [conjTranspose_conjTranspose]; exact G.unit_right
  unit_right := by rw [conjTranspose_conjTranspose]; exact G.unit_left

lemma dagger_R : G.dagger.R = G.Rᴴ := rfl

lemma stack_Rg (j : Fin r) : (G.stack H).Rg j = eB2 α (H.Rg j) * eA2 β (G.Rg j) := by
  unfold Rg; rw [stack_R, map_mul, thA_gA, thA_gB]

lemma stack_Ug : (G.stack H).Ug (r := r) = eB2 α H.Ug * eA2 β G.Ug := by
  unfold Ug
  have h := list_prod_mul_distrib (fun j => eB2 α (H.Rg j)) (fun j => eA2 β (G.Rg j)) (lI r)
    (lI_nodup r) (fun a _ a' _ haa => comm_eA2_eB2 haa _ _)
  rw [List.map_congr_left (fun j _ => stack_Rg G H j), h, map_list_prod (eB2 α),
    map_list_prod (eA2 β), List.map_map, List.map_map]
  rfl

/-- **lem:row-powers, two gates**: the channel of the stacked gate is the composition of the
channels, `𝒯^{G·H}_I = 𝒯^G_I ∘ 𝒯^H_I`. -/
theorem TcU_stack [NeZero d] [Nonempty α] [Nonempty β] (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (G.stack H).TcU Y = G.TcU (H.TcU Y) := by
  rw [TcU_comp, TcU, stack_Ug]

/-- The trivial gate on `Unit ⊗ ℂ^d`. -/
def unitGate (d : ℕ) : Gate Unit d where
  R := 1
  unit_left := by simp
  unit_right := by simp

lemma unitGate_Ug : (unitGate d).Ug (r := r) = 1 := by
  unfold Ug
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  show thA j 1 = 1
  exact map_one _

lemma TcU_unitGate (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : (unitGate d).TcU Y = Y := by
  rw [TcU, unitGate_Ug, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, ptrA_siteHomG]

end Gate

end Stack

/-! ### Registers and powers of a gate -/

/-- `n` registers `Aux^{⊗n}`, as `Aux × (Aux × ⋯ × Unit)`. -/
def Regs (α : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => α × Regs α n

instance Regs.instFintype (α : Type) [Fintype α] : ∀ n, Fintype (Regs α n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := Regs.instFintype α n; inferInstanceAs (Fintype (α × Regs α n))

instance Regs.instDecidableEq (α : Type) [DecidableEq α] : ∀ n, DecidableEq (Regs α n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := Regs.instDecidableEq α n; inferInstanceAs (DecidableEq (α × Regs α n))

instance Regs.instNonempty (α : Type) [Nonempty α] : ∀ n, Nonempty (Regs α n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => letI := Regs.instNonempty α n; inferInstanceAs (Nonempty (α × Regs α n))

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

/-- The gate of `n` stacked copies of `G`: `R^{(0)}` acts first, on the first register. -/
def pow (G : Gate α d) : ∀ n : ℕ, Gate (Regs α n) d
  | 0 => unitGate d
  | n + 1 => G.stack (pow G n)

lemma pow_zero' (G : Gate α d) : G.pow 0 = unitGate d := rfl

lemma pow_succ' (G : Gate α d) (n : ℕ) : G.pow (n + 1) = G.stack (G.pow n) := rfl

/-- **lem:row-powers**: the channel of `G.pow n` is the `n`-th power of the channel of `G`. -/
theorem TcU_pow [NeZero d] [Nonempty α] (G : Gate α d) :
    ∀ (n : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), (G.pow n).TcU Y = (G.TcU)^[n] Y
  | 0, Y => TcU_unitGate Y
  | n + 1, Y => by
    rw [Function.iterate_succ_apply', ← TcU_pow G n Y]
    exact TcU_stack G (G.pow n) Y

end Gate

end Kpz.Rows
