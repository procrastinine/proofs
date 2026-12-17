import Kpz.ThermalTransport.LocalMatrix
import Kpz.Rows.Stack

/-!
# Transporting boundary couplings through a second row

For two consecutive sweeps, the incoming perturbation of the second
register must be conjugated back through the first sweep. All vertices
except the first commute with that perturbation. At the outgoing end
the roles are exchanged and only the last vertex is needed.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.ThermalState Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {d n : ℕ} [NeZero d] {i j : Fin (n+1)}
    {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {X : Joint α d (n+1)} {Y : Joint γ d (n+1)} {B : ℝ}

omit [NeZero d] in
theorem OnSite.left (h : OnSite i X) (γ : Type) [Fintype γ] [DecidableEq γ] :
    OnSite i (eA2 γ X) := by
  intro A hA
  simpa only [eA2_site] using (h A hA).map (eA2 γ)

omit [NeZero d] in
theorem OnSite.right (h : OnSite i Y) (α : Type) [Fintype α] [DecidableEq α] :
    OnSite i (eB2 α Y) := by
  intro A hA
  simpa only [eB2_site] using (h A hA).map (eB2 α)

omit [NeZero d] in
theorem Perturbation.left (h : Perturbation i X B) (γ : Type) [Fintype γ] [DecidableEq γ] :
    Perturbation i (eA2 γ X) B where
  site := h.site.left γ
  herm := by rw [← eA2_conjTranspose,h.herm]
  bound := by
    let f : Joint α d (n+1) →⋆ₐ[ℂ] Joint (α × γ) d (n+1) :=
      { eA2 γ with map_star' := fun M => eA2_conjTranspose M }
    exact (NonUnitalStarAlgHom.norm_apply_le f _).trans h.bound

omit [NeZero d] in
theorem Perturbation.right (h : Perturbation i Y B) (α : Type) [Fintype α] [DecidableEq α] :
    Perturbation i (eB2 α Y) B where
  site := h.site.right α
  herm := by rw [← eB2_conjTranspose,h.herm]
  bound := by
    let f : Joint γ d (n+1) →⋆ₐ[ℂ] Joint (α × γ) d (n+1) :=
      { eB2 α with map_star' := fun M => eB2_conjTranspose M }
    exact (NonUnitalStarAlgHom.norm_apply_le f _).trans h.bound

omit [NeZero d] in
theorem OnSite.away_left (h : OnSite i Y) (hij : j ≠ i) (R : Gate α d) :
    Commute (eB2 α Y) (eA2 γ (R.Rg j)) := by
  refine kron_induction (α := α) (β := Fin d) ((eA2 γ).comp (thA j))
    (Commute (eB2 α Y)) (Commute.zero_right _)
    (fun x y hx hy => hx.add_right hy) (fun c x hx => hx.smul_right c) (fun M E => ?_) R.R
  simp only [AlgHom.comp_apply,thA_aux,thA_site,eA2_site]
  refine Commute.mul_right ?_ ((h.right α) _ (fun a b => ?_))
  · conv_rhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => ?_
    have he : Matrix.single a b (M a b) = M a b • Matrix.single a b (1:ℂ) := by
      rw [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul]
    exact Commute.smul_right (VA2_comm_eB2 Y a b) _
  · rw [siteMU_E,loc_comm hij]

omit [NeZero d] in
theorem OnSite.away_right (h : OnSite i X) (hij : j ≠ i) (S : Gate γ d) :
    Commute (eA2 γ X) (eB2 α (S.Rg j)) := by
  refine kron_induction (α := γ) (β := Fin d) ((eB2 α).comp (thA j))
    (Commute (eA2 γ X)) (Commute.zero_right _)
    (fun x y hx hy => hx.add_right hy) (fun c x hx => hx.smul_right c) (fun M E => ?_) S.R
  simp only [AlgHom.comp_apply,thA_aux,thA_site,eB2_aux,eB2_site]
  refine Commute.mul_right ?_ ((h.left γ) _ (fun a b => ?_))
  · rw [auxHom_siteHom_eq_sum]
    exact Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      Commute.smul_right (VB2_comm_eA2 X a b) _
  · rw [siteMU_E,loc_comm hij]

omit [NeZero d] in
theorem OnSite.first (h : OnSite (endSite false n) Y) (R : Gate α d) :
    SemiconjBy (eA2 γ R.Ug)
      ((eA2 γ (R.Rg (endSite false n)))ᴴ * eB2 α Y * eA2 γ (R.Rg (endSite false n)))
      (eB2 α Y) := by
  let V := ((((List.finRange n).map Fin.succ).reverse).map R.Rg).prod
  have hu : R.Ug = V * R.Rg (endSite false n) := by
    rw [Gate.Ug,lI,List.finRange_succ,List.reverse_cons,List.map_append,List.prod_append]
    simp [V,endSite]
  have hc : Commute (eB2 α Y) (eA2 γ V) := by
    unfold V
    rw [map_list_prod]
    refine Commute.list_prod_right _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨_,⟨a,_,rfl⟩,rfl⟩,rfl⟩ := hz
    exact h.away_left (Fin.succ_ne_zero a) R
  rw [SemiconjBy,hu,map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (eA2 γ _)
    (eA2 γ _)ᴴ,← eA2_conjTranspose,← map_mul,(R.Rg_unitary _).2,map_one,Matrix.mul_one,
    ← hc.eq,Matrix.mul_assoc]

omit [NeZero d] in
theorem OnSite.last (h : OnSite (endSite true n) X) (S : Gate γ d) :
    SemiconjBy (eB2 α S.Ug) (eA2 γ X)
      (eB2 α (S.Rg (endSite true n)) * eA2 γ X * (eB2 α (S.Rg (endSite true n)))ᴴ) := by
  let V := ((((List.finRange n).map Fin.castSucc).reverse).map S.Rg).prod
  have hu : S.Ug = S.Rg (endSite true n) * V := by
    rw [Gate.Ug,lI,List.finRange_succ_last,List.reverse_append,List.map_append,List.prod_append]
    simp [V,endSite]
  have hc : Commute (eA2 γ X) (eB2 α V) := by
    unfold V
    rw [map_list_prod]
    refine Commute.list_prod_right _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨_,⟨a,_,rfl⟩,rfl⟩,rfl⟩ := hz
    exact h.away_right (Fin.castSucc_ne_last a) S
  rw [SemiconjBy,hu,map_mul,← Matrix.mul_assoc _ (eB2 α (S.Rg _)),
    Matrix.mul_assoc _ (eB2 α _)ᴴ,← eB2_conjTranspose,← map_mul (eB2 α) (S.Rg _)ᴴ,
    (S.Rg_unitary _).1,map_one,Matrix.mul_one,Matrix.mul_assoc,← hc.eq,Matrix.mul_assoc]

end Kpz.ThermalTransport.Auxiliary
