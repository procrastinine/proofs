import Kpz.YangianCorrected.CellAction

/-!
# Connected components for a unitary row

A single join estimate on a short window controls every number
of adjacent differences. Its cost is independent of the physical
lengths and of the sizes of the register and site matrices.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

open Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [Nontrivial A]
    {d k l : ℕ} {b ε : ℝ} {U W : Steps A}

abbrev rotate (A : Type*) [NormedRing A] [StarRing A] :=
  action (unitary A).subtype

omit [Nontrivial A] in
theorem inverse_edge (W : Steps A) (d k : ℕ) :
    ‖(edge W d k:A) - 1‖ = ‖(join W (k-d) k (k+d):A) - 1‖ := by
  let j := join W (k-d) k (k+d)
  change ‖(j⁻¹ : unitary A).val - 1‖ = ‖(j:A) - 1‖
  rw [← CStarRing.norm_coe_unitary_mul j, mul_sub, mul_one]
  change ‖((j * j⁻¹ : unitary A):A) - (j:A)‖ = _
  rw [mul_inv_cancel,Submonoid.coe_one,norm_sub_rev]

theorem real_bound (hb : 0 ≤ b) (t : List ℕ)
    (he : ∀ i, k ≤ i → i+d ≤ k+t.sum → ‖(edge W d i:A)-1‖ ≤ b)
    (ht : ∀ j ∈ t, d ≤ j) (x : A) :
    ‖linked (rotate A) (cells W d k t) x‖ ≤ (2*b)^t.length * ‖x‖ := by
  induction t generalizing k with
  | nil =>
    rw [cells,List.length_nil,pow_zero,one_mul]
    exact le_rfl
  | cons n t ih =>
    have hn := ht n (by simp)
    have hk := he k le_rfl (by rw [List.sum_cons];omega)
    have h₁ := ih (k:=k+n) (by
      intro i hi hj
      exact he i (by omega) (by rw [List.sum_cons];omega))
      (fun j hj => ht j (by simp [hj]))
    rw [cells,linked_step,List.length_cons,pow_succ',mul_assoc]
    refine (factor (unitary A).subtype _ _).trans ?_
    simp only [Submonoid.subtype_apply,CStarRing.norm_coe_unitary,mul_one]
    gcongr

theorem short_bound (hu : Consistent U d ε) (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (hj : ∀ m k, m+d = k → ‖(U m (k+d) : A) - (U k (k+d) : A) * U m k‖ ≤ b)
    (hk : d ≤ k) (t : List ℕ) (ht : ∀ j ∈ t, d ≤ j) (x : A) :
    ‖linked (rotate A) (cells (truncate U d) d k t) x‖ ≤
      (2*(b + (6 * (d:ℝ) + 3) * ε))^t.length * ‖x‖ := by
  refine real_bound (by positivity) t ?_ ht x
  intro i hi _
  rw [inverse_edge]
  exact hu.join_near_one hε hj (by omega) le_rfl

end Kpz.Yangian.Corrected.CellWord
