import Kpz.ThermalCorrected.WindowSize

/-!
# Currents with operators on the registers

An observable at one cut of a chain is a sum of averaged currents, each multiplied by an operator on the registers, and a remainder. A long
row rotates the currents. If the operators on the registers almost commute with the row, then the rotated sum is again of this form, with
operators that are multiplied by the entries of the rotor. Such a sum is almost orthogonal to all operators on one side of the cut.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Four operators, each multiplied by an operator on the registers. -/
def carried (O : Fin 2 → Fin 2 → Mat α) (J : Fin 2 → Fin 2 → Joint α d n) : Joint α d n := ∑ i, ∑ l, auxHom α (Cfg d n) (O i l)*J i l

theorem carried_box {a b : ℕ} (O : Fin 2 → Fin 2 → Mat α) {J : Fin 2 → Fin 2 → Joint α d n} (hJ : ∀ i l, J i l ∈ box α d n a b) : carried O J ∈ box α d n a b :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun l _ => OnSites.mul (OnSites.aux _) (hJ i l)

theorem sum_four {f : Fin 2 → Fin 2 → ℝ} {r : ℝ} (h : ∀ i l, f i l ≤ r) : ∑ i, ∑ l, f i l ≤ 4*r := by
  refine (sum_le_sum fun i _ => sum_le_sum fun l _ => h i l).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem sum_swap {M : Type*} [AddCommMonoid M] (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → M) : ∑ i', ∑ k, ∑ i, ∑ l, f i' k i l = ∑ i, ∑ l, ∑ i', ∑ k, f i' k i l := by
  calc _ = ∑ i', ∑ i, ∑ k, ∑ l, f i' k i l := sum_congr rfl fun i' _ => sum_comm
    _ = ∑ i, ∑ i', ∑ k, ∑ l, f i' k i l := sum_comm
    _ = ∑ i, ∑ i', ∑ l, ∑ k, f i' k i l := sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm

theorem aux_norm_le [NeZero d] (F : Mat α) : ‖auxHom α (Cfg d n) F‖ ≤ ‖F‖ := NonUnitalStarAlgHom.norm_apply_le (Laurent.auxStar α (Cfg d n)) F

section Norms
variable [NeZero d] [Nonempty α]

theorem carried_norm {O : Fin 2 → Fin 2 → Mat α} {J : Fin 2 → Fin 2 → Joint α d n} {N B : ℝ} (hO : ∀ i l, ‖O i l‖ ≤ N) (hJ : ∀ i l, ‖J i l‖ ≤ B) :
    ‖carried O J‖ ≤ 4*(N*B) := by
  have hN : 0 ≤ N := (norm_nonneg _).trans (hO 0 0)
  refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun l _ => ?_).trans (sum_four fun _ _ => le_rfl)
  exact (norm_mul_le _ _).trans (mul_le_mul ((aux_norm_le _).trans (hO i l)) (hJ i l) (norm_nonneg _) hN)

theorem hs_register (F : Mat α) : normalizedHS (auxHom α (Cfg d n) F) = normalizedHS F := normalizedHS_hom (Laurent.auxStar α (Cfg d n)) F

theorem hs_sum {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] (f : κ → Mat ι) {r : κ → ℝ} (h : ∀ i, normalizedHS (f i) ≤ r i) : normalizedHS (∑ i, f i) ≤ ∑ i, r i := by
  classical
  have h₁ (s : Finset κ) : normalizedHS (∑ i ∈ s, f i) ≤ ∑ i ∈ s, r i := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,Size.hs.zero]
    | insert a s ha ih =>
      rw [sum_insert ha,sum_insert ha]
      exact (normalizedHS_add_le _ _).trans (add_le_add (h a) ih)
  exact h₁ univ

theorem carried_size {O : Fin 2 → Fin 2 → Mat α} {J : Fin 2 → Fin 2 → Joint α d n} {μ B : ℝ} (hO : ∀ i l, normalizedHS (O i l) ≤ μ) (hJ : ∀ i l, ‖J i l‖ ≤ B) :
    normalizedHS (carried O J) ≤ 4*(μ*B) := by
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (hO 0 0)
  refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans (sum_four fun _ _ => le_rfl)
  exact (Scatter.hs_mul_right _ _).trans (mul_le_mul ((hs_register _).trans_le (hO i l)) (hJ i l) (norm_nonneg _) hμ)

/-- A unitary matrix that rotates the four operators changes the sum by the rotation of the operators on the registers. -/
theorem carried_turn {U : Joint α d n} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) {O : Fin 2 → Fin 2 → Mat α} {J : Fin 2 → Fin 2 → Joint α d n} (w : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Mat α)
    {μ B a e : ℝ} (hO : ∀ i l, normalizedHS (O i l) ≤ μ) (hJ : ∀ i l, ‖J i l‖ ≤ B) (ha : ∀ i l, normalizedHS ⁅U,auxHom α (Cfg d n) (O i l)⁆ ≤ a)
    (he : ∀ i l, ‖turnBy U (J i l)-∑ i', ∑ k, auxHom α (Cfg d n) (w i l i' k)*J i' k‖ ≤ e) :
    normalizedHS (turnBy U (carried O J)-carried (fun i' k => ∑ i, ∑ l, O i l*w i l i' k) J) ≤ 4*(a*B+μ*e) := by
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (hO 0 0)
  have ha₀ : 0 ≤ a := (normalizedHS_nonneg _).trans (ha 0 0)
  have h₁ : carried (fun i' k => ∑ i, ∑ l, O i l*w i l i' k) J = ∑ i, ∑ l, auxHom α (Cfg d n) (O i l)*∑ i', ∑ k, auxHom α (Cfg d n) (w i l i' k)*J i' k := by
    simp only [carried,map_sum,map_mul,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
    exact sum_swap _
  have h₂ (F X : Joint α d n) : turnBy U (F*X) = ⁅U,F⁆*X*Uᴴ+F*turnBy U X := by
    simp only [turnBy,Ring.lie_def,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have h₃ : turnBy U (carried O J)-carried (fun i' k => ∑ i, ∑ l, O i l*w i l i' k) J =
      ∑ i, ∑ l, (⁅U,auxHom α (Cfg d n) (O i l)⁆*J i l*Uᴴ+auxHom α (Cfg d n) (O i l)*(turnBy U (J i l)-∑ i', ∑ k, auxHom α (Cfg d n) (w i l i' k)*J i' k)) := by
    rw [h₁,carried,turnBy_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [turnBy_sum,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [h₂,Matrix.mul_sub]
    abel
  rw [h₃]
  refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans (sum_four fun _ _ => le_rfl)
  refine (normalizedHS_add_le _ _).trans (add_le_add ?_ ?_)
  · have k₁ : ‖Uᴴ‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose]
      exact Rotor.norm_of_unit hU.2
    refine (Scatter.hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) k₁).trans ?_)
    exact (Scatter.hs_mul_right _ _).trans (mul_le_mul (ha i l) (hJ i l) (norm_nonneg _) ha₀)
  · exact (Scatter.hs_mul_right _ _).trans (mul_le_mul ((hs_register _).trans_le (hO i l)) (he i l) (norm_nonneg _) hμ)

end Norms

section Flow
variable [NeZero d] (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ)

/-- The averaged currents at a cut of a chain with registers. -/
def cutFlow (α : Type) [Fintype α] [DecidableEq α] (n c R : ℕ) (i l : Fin 2) : Joint α d (n+1) := siteHom α _ (Rotor.pauli (meanFlow η ξ S β (around n c R) c) i l)

/-- The averaged currents are bounded and local. -/
theorem flow_bounds : ∃ B : ℝ, 0 < B ∧ ∀ {n c R : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α], c+2 ≤ n+1 → ∀ i l,
    ‖cutFlow η ξ S β α n c R i l‖ ≤ B ∧ cutFlow η ξ S β α n c R i l ∈ box α d (n+1) (c-(R+1)) (c+2+R+1) := by
  obtain ⟨C,hC,h₁⟩ := imaginary_around η β (le_refl (2:ℝ))
  have hf := flowSize_nonneg ξ S
  refine ⟨C*(flowSize ξ S+1),by positivity,fun {n c R α} _ _ _ hc i l => ⟨?_,?_⟩⟩
  · rw [cutFlow,meanFlow_site]
    refine average_bound fun t ht => (h₁ (flow_sites hc i l α) t ht R _ subset_rfl).2.1.trans ?_
    refine mul_le_mul_of_nonneg_left (((norm_siteHom α _).trans (flow_size ξ S hc i l)).trans (by linarith)) hC.le
  · rw [cutFlow,meanFlow_site]
    intro j hj a b
    have k₁ : Commute ((SU α j).E a b) (siteHom α (Cfg d (n+1)) (bondEnergy η (around n c R))) := (around_sites η α n c R j hj a b).symm
    have k₂ : Commute ((SU α j).E a b) (siteHom α (Cfg d (n+1)) (Rotor.pauli (flow ξ S (n+1) c) i l)) :=
      ((flow_sites hc i l α).mono (between_mono (by omega) (by omega)) j hj a b).symm
    have k₃ := average_factor k₁.symm β (siteHom α (Cfg d (n+1)) (Rotor.pauli (flow ξ S (n+1) c) i l))
    exact k₃.2.symm.trans ((congrArg _ k₂.eq.symm).trans k₃.1)

variable {η ξ S β}

/-- An operator on other sites commutes with the averaged currents. -/
theorem flow_commute {n c R : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (hc : c+2 ≤ n+1) {U : Joint α d (n+1)} {a b : ℕ}
    (hU : U ∈ box α d (n+1) a b) (hs : b ≤ c-(R+1) ∨ c+2+R+1 ≤ a) (i l : Fin 2) : Commute U (cutFlow η ξ S β α n c R i l) := by
  obtain ⟨B,_,hB⟩ := flow_bounds η ξ S β
  have k₂ := (hB (R:=R) (α:=α) hc i l).2
  rw [mem_box,cutFlow,physical_iff] at k₂
  refine OnSites.commute_physical hU fun j hj => k₂ j fun hj' => ?_
  rw [mem_between] at hj hj'
  omega

/-- A sum of currents is unchanged by a row that does not meet them, and the operators on the registers move to the row. -/
theorem carried_side {n c R : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (hc : c+2 ≤ n+1) {U : Joint α d (n+1)} {a b : ℕ}
    (hU : U ∈ box α d (n+1) a b) (hs : b ≤ c-(R+1) ∨ c+2+R+1 ≤ a) (h : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (O : Fin 2 → Fin 2 → Mat α) :
    turnBy U (carried O (cutFlow η ξ S β α n c R)) = ∑ i, ∑ l, turnBy U (auxHom α (Cfg d (n+1)) (O i l))*cutFlow η ξ S β α n c R i l := by
  rw [carried,turnBy_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [turnBy_sum]
  refine sum_congr rfl fun l _ => ?_
  have k₁ : Commute U (cutFlow η ξ S β α n c R i l) := flow_commute hc hU hs i l
  rw [turnBy_mul h.2]
  congr 1
  rw [turnBy,k₁.eq,Matrix.mul_assoc,h.1,Matrix.mul_one]

end Flow
end Kpz.ThermalCorrected
