import Kpz.Ballistic.Average
import Kpz.ThermalOrder.CurrentSize

/-!
# Influence of the attached spin on a block of currents

At fixed time, finite propagation bounds the commutator between the
coupling and the time integral of a distant current. We sum this
estimate in operator norm before taking any Gibbs expectations.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder Kpz.Singlet

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H A : Matrix ι ι ℂ}

lemma drift_herm (hh : Hᴴ = H) (ha : Aᴴ = A) (t : ℝ) :
    (drift H A t)ᴴ = drift H A t := by
  let L := (starL ℝ : Matrix ι ι ℂ ≃L[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  change L (∫ s in (0:ℝ)..t, evo H s A) = _
  rw [← L.intervalIntegral_comp_comm ((evo_continuous H A).intervalIntegrable 0 t)]
  change (∫ s in (0:ℝ)..t, (evo H s A)ᴴ) = _
  simp only [evo_conjTranspose hh,ha,drift]

lemma generator_le (H A : Matrix ι ι ℂ) : ‖spinDeriv H A‖ ≤ 2 * ‖H‖ * ‖A‖ := by
  rw [spinDeriv,norm_smul,Complex.norm_I,one_mul,two_mul,add_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_mul_le _ _) ((norm_mul_le _ _).trans_eq (mul_comm _ _)))
end

omit [Nonempty α] in
lemma window_herm (η : Bond d) (hq : qᴴ = q) (n a m : ℕ) :
    (window η q n a m)ᴴ = window η q n a m := by
  rw [window,conjTranspose_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [placeAt]
  split
  · rw [← Experiment.pad_adjoint,η.jcur2_conjTranspose hq]
  · exact conjTranspose_zero

def endAction (X : Term α d) (n : ℕ) : Obs d (n+1) →ₗ[ℂ] Joint α d (n+1) :=
  let H := thA (endSite false n) X
  (Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)).comp
    (siteHom α _).toLinearMap

omit [Nonempty α] [NeZero d] in
lemma endAction_apply (X : Term α d) (A : Obs d (n+1)) :
    endAction X n A = spinDeriv (thA (endSite false n) X) (siteHom α _ A) := rfl

omit [Nonempty α] [NeZero d] in
lemma endAction_norm (X : Term α d) (A : Obs d (n+1)) :
    ‖endAction X n A‖ ≤ 2*‖X‖*‖A‖ := by
  rw [endAction_apply]
  exact (generator_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (term_norm _ _)
    (by norm_num)) (norm_siteHom _ _) (norm_nonneg _) (by positivity))

omit [Nonempty α] in
lemma window_local (η : Bond d) (q : One d) (X : Term α d) :
    ∃ k : ℝ, 0 < k ∧ ∀ n a m r : ℕ, 2+r < a → a+m ≤ n → ∀ t : ℝ, 0 ≤ t →
      ‖endAction X n (evo (η.HZ 0 (n+1)) t (window η q n a m))‖ ≤
        (m:ℝ) * (2*‖X‖*(‖η.jcur2 q‖*(1/2:ℝ)^r*Real.exp (k*t))) := by
  obtain ⟨k,hk,h⟩ := local_motion η
  refine ⟨k,hk,fun n a m r ha hn t ht => ?_⟩
  rw [window,evo,Matrix.mul_sum,Matrix.sum_mul,map_sum]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs => rw [← strip_card a m,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hx' := mem_Ico.mp hx
  let A := placeAt (η.jcur2 q) n x
  obtain ⟨K,_,he⟩ := h n 2 r x A (placeAt_near _ _ _) (fun _ => by omega)
  have h₁ : (siteMU (endSite false n)).Comm (evo K t A) := by
    apply (he t ht).1
    simp only [endSite,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,zero_sub,abs_neg]
    exact lt_of_lt_of_le (by exact_mod_cast (show ((2+r:ℕ):ℤ) < x by omega))
      (le_abs_self _)
  have hz : endAction X n (evo K t A) = 0 := by
    rw [endAction_apply,spinDeriv,(term_on _ X _ h₁).eq,sub_self,smul_zero]
  change ‖endAction X n (evo _ t A)‖ ≤ _
  rw [← sub_zero (endAction X _ _),← hz,← map_sub]
  refine (endAction_norm X _).trans (mul_le_mul_of_nonneg_left
    ((he t ht).2.trans ?_) (by positivity))
  gcongr
  exact placeAt_norm _ _ _

end Kpz.Ballistic
