import Kpz.ThermalPressure.KernelThread
import Kpz.ThermalPressure.LazyCellEnergy
import Kpz.Profile.ScatterNearExchange

/-!
# A gate compared with a probe row

Two gates act on different registers and on the same site, and a unitary
matrix on the two registers exchanges their order. Suppose that a matrix on
the first register almost commutes with the first gate. We conjugate it by
the exchange. In the average over the site, the first gate then acts on the
result in almost the same way as the second gate. When the second gate
multiplies every traceless matrix on its register by one number, the part of
the conjugated matrix that is traceless in the second register is an
approximate eigenvector of a contraction that does not involve this register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.Profile Kpz.Profile.Scatter
open Kpz.ThermalCurrent.Laurent (Swaps)
open Kpz.Yangian.Mixed (left right firstTwo entry_extend left_adj right_adj ext_entry
  entry_aux_mul entry_mul_aux)
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalPressure.Kernel

section Averages
variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The part of a matrix on a register and a site that is traceless on the site. -/
def offset (Y : PairM α (Fin k)) : PairM α (Fin k) := Y - auxHom α (Fin k) (trR Y)

omit [Fintype α] [DecidableEq α] in
lemma trace_blocks (M : PairM α (Fin k)) :
    trR M = (Fintype.card (Fin k) : ℂ)⁻¹ • ∑ x, Mixed.entry x x M := by
  ext a b
  simp only [trR,of_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rfl

lemma trace_between (A B : Mat α) (Y : PairM α (Fin k)) :
    trR (auxHom α (Fin k) A * Y * auxHom α (Fin k) B) = A * trR Y * B := by
  rw [trace_blocks,trace_blocks,Matrix.mul_smul,Matrix.smul_mul,mul_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [entry_mul_aux,entry_aux_mul]

lemma offset_smul (z : ℂ) (Y : PairM α (Fin k)) : offset (z • Y) = z • offset Y := by
  rw [offset,trR_smul,map_smul,← smul_sub,offset]

lemma offset_add (X Y : PairM α (Fin k)) : offset (X + Y) = offset X + offset Y := by
  rw [offset,trR_add,map_add,offset,offset]
  abel

variable [NeZero k]

lemma trace_aux (X : Mat α) : trR (auxHom α (Fin k) X) = X := by
  rw [auxHom_apply,trR_kron_one]

lemma offset_aux (X : Mat α) : offset (auxHom α (Fin k) X) = 0 := by
  rw [offset,trace_aux,sub_self]

lemma trace_offset (Y : PairM α (Fin k)) : trR (offset Y) = 0 := by
  rw [offset,trR_sub,trace_aux,sub_self]

variable [Nonempty α]

lemma hs_aux {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ] (X : Mat α) :
    normalizedHS (auxHom α γ X) = normalizedHS X :=
  normalizedHS_hom ({ auxHom α γ with
    map_star' := fun X => (conjTranspose_auxHom X).symm } : Mat α →⋆ₐ[ℂ] PairM α γ) X

lemma trace_small (M : PairM α (Fin k)) : normalizedHS (trR M) ≤ normalizedHS M := by
  rw [← hs_aux (γ:=Fin k)]
  exact div_le_div_of_nonneg_right (Quadratic.center_norm M) (Real.sqrt_nonneg _)

lemma offset_small (M : PairM α (Fin k)) : normalizedHS (offset M) ≤ normalizedHS M := by
  refine div_le_div_of_nonneg_right (le_of_sq_le_sq ?_ (hn_nonneg _)) (Real.sqrt_nonneg _)
  rw [Quadratic.center_norm_sq M]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Averages

section Passing
variable {α : Type} [Fintype α] [DecidableEq α] {k n : ℕ}

/-- The average of a matrix over the site of the first gate. -/
def forward (V : Gate α n) (Y : PairM α (Fin k)) : PairM α (Fin k) :=
  trR (left α (Fin k) (Fin n) V.R * auxHom (α × Fin k) (Fin n) Y * left α (Fin k) (Fin n) V.Rᴴ)

/-- The average over the site of the second gate, in the opposite direction. -/
def backward (S : Gate (Fin k) n) (Y : PairM α (Fin k)) : PairM α (Fin k) :=
  trR (right α (Fin k) (Fin n) S.Rᴴ * auxHom (α × Fin k) (Fin n) Y * right α (Fin k) (Fin n) S.R)

lemma forward_sub (V : Gate α n) (X Y : PairM α (Fin k)) :
    forward V (X - Y) = forward V X - forward V Y := by
  unfold forward
  rw [map_sub,Matrix.mul_sub,Matrix.sub_mul,trR_sub]

lemma forward_add (V : Gate α n) (X Y : PairM α (Fin k)) :
    forward V (X + Y) = forward V X + forward V Y := by
  unfold forward
  rw [map_add,Matrix.mul_add,Matrix.add_mul,trR_add]

lemma forward_smul (V : Gate α n) (z : ℂ) (Y : PairM α (Fin k)) :
    forward V (z • Y) = z • forward V Y := by
  unfold forward
  rw [map_smul,Matrix.mul_smul,Matrix.smul_mul,trR_smul]

lemma left_unit (V : Gate α n) :
    left α (Fin k) (Fin n) V.R * left α (Fin k) (Fin n) V.Rᴴ = 1 ∧
      left α (Fin k) (Fin n) V.Rᴴ * left α (Fin k) (Fin n) V.R = 1 := by
  rw [← map_mul,← map_mul,V.unit_right,V.unit_left,map_one]
  exact ⟨rfl,rfl⟩

lemma right_unit (S : Gate (Fin k) n) :
    right α (Fin k) (Fin n) S.R * right α (Fin k) (Fin n) S.Rᴴ = 1 ∧
      right α (Fin k) (Fin n) S.Rᴴ * right α (Fin k) (Fin n) S.R = 1 := by
  rw [← map_mul,← map_mul,S.unit_right,S.unit_left,map_one]
  exact ⟨rfl,rfl⟩

/-- A register matrix, extended to both registers and the site, does not see the second register. -/
lemma register_left (X : Mat α) :
    auxHom (α × Fin k) (Fin n) (auxHom α (Fin k) X) = left α (Fin k) (Fin n) (auxHom α (Fin n) X) :=
  (Cut.extend_auxHom _ _ _).symm

lemma right_register (S : PairM (Fin k) (Fin n)) (X : Mat α) :
    Commute (right α (Fin k) (Fin n) S) (auxHom (α × Fin k) (Fin n) (auxHom α (Fin k) X)) := by
  refine ext_entry fun i j => ?_
  rw [entry_mul_aux,entry_aux_mul,entry_extend]
  exact (aux_site_comm X _).symm

omit [DecidableEq α] in
lemma entry_product {γ : Type} [Fintype γ] [DecidableEq γ] (A B : PairM α γ) (i j : γ) :
    Mixed.entry i j (A * B) = ∑ x, Mixed.entry i x A * Mixed.entry x j B := by
  ext a b
  simp only [Mixed.entry,LinearMap.coe_mk,AddHom.coe_mk,blkM,of_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.sum_apply]
  exact sum_comm

lemma forward_blocks (V : Gate α n) (Y : PairM α (Fin k)) :
    forward V Y = (Fintype.card (Fin n) : ℂ)⁻¹ • ∑ x, ∑ y,
      auxHom α (Fin k) (Mixed.entry x y V.R) * Y * auxHom α (Fin k) (Mixed.entry y x V.Rᴴ) := by
  rw [forward,trace_blocks]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [entry_product]
  refine sum_congr rfl fun y _ => ?_
  rw [entry_mul_aux,entry_extend,entry_extend]

/-- The first gate does not change the order of the average over the second register. -/
lemma trace_forward (V : Gate α n) (Y : PairM α (Fin k)) :
    trR (forward V Y) = trR (V.R * auxHom α (Fin n) (trR Y) * V.Rᴴ) := by
  rw [forward_blocks,trR_smul,trR_sum,trace_blocks (V.R * _ * _)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [trR_sum,entry_product]
  refine sum_congr rfl fun y _ => ?_
  rw [trace_between,entry_mul_aux]

lemma forward_aux [NeZero k] (V : Gate α n) (X : Mat α) :
    forward V (auxHom α (Fin k) X) = auxHom α (Fin k) (trR (V.R * auxHom α (Fin n) X * V.Rᴴ)) := by
  rw [forward_blocks,trace_blocks,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [entry_product,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [entry_mul_aux,map_mul,map_mul]

lemma offset_forward [NeZero k] (V : Gate α n) (Y : PairM α (Fin k)) :
    offset (forward V Y) = forward V (offset Y) := by
  rw [offset,trace_forward,offset,forward_sub,forward_aux]

lemma forward_small [NeZero k] [NeZero n] [Nonempty α] (V : Gate α n) (Y : PairM α (Fin k)) :
    normalizedHS (forward V Y) ≤ normalizedHS Y := by
  refine (trace_small _).trans_eq ?_
  have hu : (left α (Fin k) (Fin n) V.Rᴴ) * (left α (Fin k) (Fin n) V.Rᴴ)ᴴ = 1 := by
    rw [left_adj,conjTranspose_conjTranspose,(left_unit V).2]
  have h := normalizedHS_conj hu (auxHom (α × Fin k) (Fin n) Y)
  rw [left_adj,conjTranspose_conjTranspose] at h
  rw [h,hs_aux]

/-- The second gate multiplies the traceless part by a number and leaves the rest unchanged. -/
lemma backward_eq [NeZero k] [NeZero n] {S : Gate (Fin k) n} {κ : ℂ}
    (hs : ∀ B : Mat (Fin k), ntr B = 0 → Quadratic.singleton S B = κ • B) (Y : PairM α (Fin k)) :
    backward S Y = auxHom α (Fin k) (trR Y) + κ • offset Y := by
  have he (Z : PairM α (Fin k)) : backward S Z = (Fintype.card (Fin n) : ℂ)⁻¹ • ∑ x, ∑ y,
      siteHom α (Fin k) (Mixed.entry x y S.Rᴴ) * Z * siteHom α (Fin k) (Mixed.entry y x S.R) := by
    rw [backward,trace_blocks]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [entry_product]
    refine sum_congr rfl fun y _ => ?_
    rw [entry_mul_aux,entry_extend,entry_extend]
  have hp (B : Mat (Fin k)) : Quadratic.singleton S B = (Fintype.card (Fin n) : ℂ)⁻¹ • ∑ x, ∑ y,
      Mixed.entry x y S.Rᴴ * B * Mixed.entry y x S.R := by
    rw [HalfLine.singleton_formula,trace_blocks]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [entry_product]
    refine sum_congr rfl fun y _ => ?_
    rw [entry_mul_aux]
  have hb (a b : α) : block a b (backward S Y) = Quadratic.singleton S (block a b Y) := by
    rw [he,hp,map_smul,map_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [block_mul,block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,ite_mul,zero_mul,
      mul_ite,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
  refine ext_blocks fun a b => ?_
  set B := block a b Y with hB
  have ht : (trR Y) a b = ntr B := rfl
  have h₀ : ntr (B - ntr B • 1) = 0 := by rw [ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]
  have h₁ : Quadratic.singleton S 1 = 1 := by
    rw [HalfLine.singleton_formula,map_one,Matrix.mul_one,S.unit_left,← map_one (auxHom (Fin k) (Fin n)),
      trace_aux]
  have h₂ := hs _ h₀
  rw [map_sub,map_smul,h₁] at h₂
  rw [hb,map_add,map_smul,offset,map_sub,block_aux,ht,← hB,← h₂]
  abel

section Main
variable [NeZero k] [NeZero n] [Nonempty α] {G : PairM α (Fin k)} {V : Gate α n}
  {S : Gate (Fin k) n}

/-- The conjugated matrix has nearly the same average for both gates. -/
lemma passing (hg : G * Gᴴ = 1) (hg' : Gᴴ * G = 1) (h : Swaps G V.R S.R) (X : Mat α) :
    let Y := G * auxHom α (Fin k) X * Gᴴ
    ∃ E : PairM (α × Fin k) (Fin n), normalizedHS E = normalizedHS (HalfLine.defect V X) ∧
      right α (Fin k) (Fin n) S.Rᴴ * auxHom (α × Fin k) (Fin n) Y * right α (Fin k) (Fin n) S.R =
        left α (Fin k) (Fin n) V.R * auxHom (α × Fin k) (Fin n) Y * left α (Fin k) (Fin n) V.Rᴴ + E := by
  intro Y
  set g := auxHom (α × Fin k) (Fin n) G with hgd
  set v := left α (Fin k) (Fin n) V.R
  set v' := left α (Fin k) (Fin n) V.Rᴴ
  set s := right α (Fin k) (Fin n) S.R
  set s' := right α (Fin k) (Fin n) S.Rᴴ
  set x := auxHom (α × Fin k) (Fin n) (auxHom α (Fin k) X)
  have h₁ : v * v' = 1 := (left_unit V).1
  have h₂ : v' * v = 1 := (left_unit V).2
  have h₃ : s * s' = 1 := (right_unit S).1
  have h₄ : s' * s = 1 := (right_unit S).2
  have hgg : g * gᴴ = 1 := by rw [hgd,conjTranspose_auxHom,← map_mul,hg,map_one]
  have hgg' : gᴴ * g = 1 := by rw [hgd,conjTranspose_auxHom,← map_mul,hg',map_one]
  have hw : g * (v * s) = s * v * g := h
  have hy : auxHom (α × Fin k) (Fin n) Y = g * x * gᴴ := by
    rw [hgd,conjTranspose_auxHom,← map_mul,← map_mul]
  have hx : s' * x * s = x := by
    rw [(right_register S.Rᴴ X).eq,Matrix.mul_assoc,h₄,Matrix.mul_one]
  -- the exchange moved to the other side
  have m₁ : s' * g = v * g * s' * v' := by
    calc
      _ = s' * (g * (v * s)) * (s' * v') := by
        rw [Matrix.mul_assoc s',Matrix.mul_assoc g,show v * s * (s' * v') = v * (s * s') * v' by
          simp only [Matrix.mul_assoc],h₃,Matrix.mul_one,h₁,Matrix.mul_one]
      _ = (s' * s) * v * g * (s' * v') := by rw [hw]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₄,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have m₂ : gᴴ * s = v * s * gᴴ * v' := by
    calc
      _ = gᴴ * (s * v * g) * gᴴ * v' := by
        rw [show gᴴ * (s * v * g) * gᴴ * v' = gᴴ * (s * v) * (g * gᴴ) * v' by
          simp only [Matrix.mul_assoc],hgg,Matrix.mul_one]
        rw [show gᴴ * (s * v) * v' = gᴴ * s * (v * v') by simp only [Matrix.mul_assoc],h₁,
          Matrix.mul_one]
      _ = (gᴴ * g) * (v * s) * gᴴ * v' := by rw [← hw]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hgg',Matrix.one_mul]
  let W := v * g * s'
  let D := v' * x * v - x
  refine ⟨W * D * (s * gᴴ * v'),?_,?_⟩
  · have hW : s * gᴴ * v' = Wᴴ := by
      change _ = (v * g * s')ᴴ
      rw [conjTranspose_mul,conjTranspose_mul,left_adj,right_adj,conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hu : Wᴴ * W = 1 := by
      rw [← hW]
      calc
        _ = s * gᴴ * (v' * v) * g * s' := by simp only [W,Matrix.mul_assoc]
        _ = s * (gᴴ * g) * s' := by rw [h₂,Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgg',Matrix.mul_one,h₃]
    have hn := normalizedHS_conj (U:=Wᴴ) (by rwa [conjTranspose_conjTranspose]) D
    rw [conjTranspose_conjTranspose] at hn
    rw [hW,hn]
    have hD : D = left α (Fin k) (Fin n) (HalfLine.defect V X) := by
      rw [HalfLine.defect,map_sub,map_mul,map_mul,← register_left]
    rw [hD]
    exact normalizedHS_hom ({ left α (Fin k) (Fin n) with
      map_star' := fun X => (left_adj X).symm } : PairM α (Fin n) →⋆ₐ[ℂ] _) _
  · rw [hy]
    calc
      _ = (s' * g) * x * (gᴴ * s) := by simp only [Matrix.mul_assoc]
      _ = v * g * s' * (v' * x * v) * s * gᴴ * v' := by rw [m₁,m₂]; simp only [Matrix.mul_assoc]
      _ = v * g * (s' * x * s) * gᴴ * v' + W * D * (s * gᴴ * v') := by
        simp only [W,D]; noncomm_ring
      _ = _ := by rw [hx]; simp only [Matrix.mul_assoc]

/-- The part of the conjugated matrix that is traceless in the second register is an approximate
eigenvector of the first average. -/
theorem probe_eigen (hg : G * Gᴴ = 1) (hg' : Gᴴ * G = 1) (h : Swaps G V.R S.R) {κ : ℂ}
    (hs : ∀ B : Mat (Fin k), ntr B = 0 → Quadratic.singleton S B = κ • B) (X : Mat α) :
    normalizedHS (forward V (offset (G * auxHom α (Fin k) X * Gᴴ)) -
      κ • offset (G * auxHom α (Fin k) X * Gᴴ)) ≤ normalizedHS (HalfLine.defect V X) := by
  obtain ⟨E,hE,he⟩ := passing hg hg' h X
  set Y := G * auxHom α (Fin k) X * Gᴴ
  have h₁ : backward S Y = forward V Y + trR E := by
    rw [backward,he,trR_add,forward]
  rw [backward_eq hs] at h₁
  have h₂ := congrArg offset h₁
  rw [offset_add,offset_add,offset_aux,zero_add,offset_smul,offset_forward] at h₂
  have hi : offset (offset Y) = offset Y := by
    rw [offset,trace_offset,map_zero,sub_zero]
  rw [hi] at h₂
  rw [h₂,sub_add_cancel_left,hs_neg,← hE]
  exact (offset_small _).trans (trace_small _)

/-- The transported matrix almost commutes with the first gate. -/
theorem probe_defect (hg : G * Gᴴ = 1) (hg' : Gᴴ * G = 1) (h : Swaps G V.R S.R) (X : Mat α) :
    normalizedHS (HalfLine.defect V (trR (G * auxHom α (Fin k) X * Gᴴ))) ≤
      normalizedHS (HalfLine.defect V X) + 2 * normalizedHS (offset (G * auxHom α (Fin k) X * Gᴴ)) := by
  obtain ⟨E,hE,he⟩ := passing hg hg' h X
  set Y := G * auxHom α (Fin k) X * Gᴴ
  set ρ := trR Y
  set Δ := offset Y with hΔ
  have hY : Y = auxHom α (Fin k) ρ + Δ := by rw [hΔ,offset]; abel
  set v := left α (Fin k) (Fin n) V.R with hv
  set v' := left α (Fin k) (Fin n) V.Rᴴ with hv'
  set s := right α (Fin k) (Fin n) S.R with hsd
  set s' := right α (Fin k) (Fin n) S.Rᴴ with hsd'
  set r := auxHom (α × Fin k) (Fin n) (auxHom α (Fin k) ρ)
  set δ := auxHom (α × Fin k) (Fin n) Δ
  have hr : s' * r * s = r := by
    rw [(right_register S.Rᴴ ρ).eq,Matrix.mul_assoc,(right_unit S).2,Matrix.mul_one]
  have hvu : v' * v'ᴴ = 1 := by rw [hv',left_adj,conjTranspose_conjTranspose,(left_unit V).2]
  have hsu : s * sᴴ = 1 := by rw [hsd,right_adj,(right_unit S).1]
  have hvs : v'ᴴ = v := by rw [hv',left_adj,conjTranspose_conjTranspose]
  have hss : sᴴ = s' := by rw [hsd,right_adj]
  have hd : v * r * v' - r = s' * δ * s - v * δ * v' - E := by
    have h₁ : s' * (r + δ) * s = v * (r + δ) * v' + E := by
      have : r + δ = auxHom (α × Fin k) (Fin n) Y := by rw [hY,map_add]
      rw [this]; exact he
    have h₂ : s' * r * s + s' * δ * s = v * r * v' + v * δ * v' + E := by
      rw [← Matrix.add_mul,← Matrix.mul_add,h₁,Matrix.mul_add,Matrix.add_mul]
    rw [hr] at h₂
    rw [show v * r * v' = r + s' * δ * s - v * δ * v' - E by rw [h₂]; abel]
    abel
  have h₁ := normalizedHS_conj hsu δ
  have h₂ := normalizedHS_conj hvu δ
  rw [hss] at h₁
  rw [hvs] at h₂
  have h₃ : normalizedHS δ = normalizedHS Δ := hs_aux _
  have h₄ : normalizedHS (HalfLine.defect V ρ) = normalizedHS (v * r * v' - r) := by
    have h₅ : HalfLine.defect V ρ = -(V.Rᴴ * (V.R * auxHom α (Fin n) ρ * V.Rᴴ - auxHom α (Fin n) ρ) * V.R) := by
      rw [HalfLine.defect,Matrix.mul_sub,Matrix.sub_mul]
      rw [show V.Rᴴ * (V.R * auxHom α (Fin n) ρ * V.Rᴴ) * V.R =
        (V.Rᴴ * V.R) * auxHom α (Fin n) ρ * (V.Rᴴ * V.R) by simp only [Matrix.mul_assoc],V.unit_left,
        Matrix.one_mul,Matrix.mul_one,neg_sub]
    rw [h₅,hs_neg,normalizedHS_conj V.unit_right]
    have h₆ : v * r * v' - r = left α (Fin k) (Fin n)
        (V.R * auxHom α (Fin n) ρ * V.Rᴴ - auxHom α (Fin n) ρ) := by
      rw [map_sub,map_mul,map_mul,← register_left]
    rw [h₆]
    exact (normalizedHS_hom ({ left α (Fin k) (Fin n) with
      map_star' := fun X => (left_adj X).symm } : PairM α (Fin n) →⋆ₐ[ℂ] _) _).symm
  rw [h₄,hd]
  refine (hs_sub _ _).trans ?_
  rw [hE]
  have := hs_sub (s' * δ * s) (v * δ * v')
  rw [h₁,h₂,h₃] at this
  linarith

end Main

end Passing

end Kpz.ThermalPressure.Kernel
