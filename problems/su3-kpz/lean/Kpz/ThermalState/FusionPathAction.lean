import Kpz.ThermalState.FusionCentral

/-!
# Substituting the contents of a Young path

On a common eigenspace the Jucys--Murphy operators in the ordered
product can be replaced by their eigenvalues, starting at the last
factor. No assertion about invariance under each factor is required.
-/

noncomputable section

open Equiv Finset
namespace Kpz.ThermalState.Fusion

variable {n : ℕ} {R : Type*} [Ring R]
namespace Couplings

variable {S : Perm (Fin n) →* R} {X : Fin n → R}
    (h : Couplings S X) {p q : Fin n}

include h in
lemma late_coupling (hp : p < q) : Commute (jucys S p) (X q) := by
  refine Commute.sum_left _ _ _ ?_
  intro j hj
  have hjq := (mem_Iio.mp hj).trans hp
  exact (h.permute (swap j p) q).trans (by rw [swap_apply_of_ne_of_ne hjq.ne' hp.ne'])

lemma translate [Algebra ℂ R] (h : Couplings S X) (u : ℂ) :
    Couplings S (fun p => u • (1:R) + X p) where
  permute σ p := by rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,h.permute]
  bracket p q hp := by
    rw [add_sub_add_left_eq_sub,← h.bracket p q hp]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add]
    abel

end Couplings

def shiftedCoupling [Algebra ℂ R] (X : Fin n → R) (c : Fin n → ℂ) (p : Fin n) :=
  X p + c p • (1:R)

open Matrix
variable {α : Type*} [Fintype α] [DecidableEq α]
  {S : Perm (Fin n) →* Matrix α α ℂ} {X : Fin n → Matrix α α ℂ}

def PathSpace (S : Perm (Fin n) →* Matrix α α ℂ) (c : Fin n → ℂ) (v : α → ℂ) : Prop :=
  ∀ p, jucys S p *ᵥ v = c p • v

variable {v : α → ℂ} {c : Fin n → ℂ} (h : Couplings S X) (hv : PathSpace S c v)
include h hv

theorem Couplings.substitute {l : List (Fin n)} (hl : l.Pairwise (· < ·)) :
    (l.map (shiftedCoupling X c)).prod *ᵥ v = (l.map (increment S X)).prod *ᵥ v := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp hl
    have hc : Commute (jucys S p) (l.map (shiftedCoupling X c)).prod := by
      refine Commute.list_prod_right _ _ ?_
      intro z hz
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      exact (h.late_coupling (hp q hq)).add_right ((Commute.one_right _).smul_right _)
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mulVec_mulVec,
      ← mulVec_mulVec,← ih hl,shiftedCoupling,increment,add_mulVec,add_mulVec,
      smul_mulVec,one_mulVec,mulVec_mulVec _ (jucys S p),hc.eq,← mulVec_mulVec,
      hv p,mulVec_smul]

theorem Couplings.preserves :
    PathSpace S c (((List.finRange n).map (shiftedCoupling X c)).prod *ᵥ v) := by
  rw [h.substitute hv (List.pairwise_lt_finRange n)]
  intro p
  change jucys S p *ᵥ (contentProduct S X *ᵥ v) = c p • (contentProduct S X *ᵥ v)
  rw [mulVec_mulVec,(h.symmetric p).eq,← mulVec_mulVec,hv p,mulVec_smul]

end Kpz.ThermalState.Fusion
