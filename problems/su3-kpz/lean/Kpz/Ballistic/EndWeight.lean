import Kpz.Ballistic.Pass
import Kpz.Ballistic.Distant
import Kpz.ThermalCorrected.FieldBond

/-!
# A Gibbs exponent with one attached register

Put the field on the site of each bond farther from the attachment.
Then precisely one copy of the field remains to be included in
the boundary term. This convention works at zero inverse temperature
as well.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}

def shiftedBond (hp : ψᴴ = ψ) : Bond d :=
  Bond.ofHerm (loc 1 ψ) (by rw [conjTranspose_loc,hp])

lemma shiftedBond_HZ (hp : ψᴴ = ψ) (n : ℕ) :
    (shiftedBond hp).HZ 0 (n+1) = ∑ i : Fin n, loc i.succ ψ := by
  rw [HZ_bonds]
  refine sum_congr rfl fun i _ => ?_
  rw [Bond.bondF,dite_eq_left (by omega)]
  change padL d 0 (n+1) ((i.val:ℤ)-0).toNat 2 (loc 1 ψ) = _
  rw [sub_zero,Int.toNat_natCast,padL_loc (r:=2) (L:=n+1) (o:=i.val) (by omega) 0 1 i.succ rfl]

def fieldAt (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (b : Bool) :=
  let hm : (-ψ)ᴴ = -ψ := by rw [conjTranspose_neg,hp]
  affineBond (if b then fieldBond hm else shiftedBond hm) η β

lemma fieldAt_HZ (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (b : Bool) (n : ℕ) :
    (fieldAt η β hp b).HZ 0 (n+1) = fieldEnergy η β ψ n + loc (endSite b n) ψ := by
  rw [fieldAt,affineBond_HZ,fieldEnergy,Complex.coe_smul]
  cases b
  · rw [Fin.sum_univ_succ]
    simp only [Bool.false_eq_true,↓reduceIte,shiftedBond_HZ,loc_neg,sum_neg_distrib,endSite]
    change -(∑ i : Fin n, loc i.succ ψ) + _ = _ + loc (0:Fin (n+1)) ψ
    abel
  · rw [Fin.sum_univ_castSucc]
    simp only [↓reduceIte,fieldBond_HZ,loc_neg,sum_neg_distrib,endSite]
    abel

def endWeight (η : Bond d) (β : ℝ) (ψ : One d) (X : Term α d) (b : Bool) (n : ℕ) :=
  siteHom α _ (fieldEnergy η β ψ n) + thA (endSite b n) X

def adjusted (ψ : One d) (X : Term α d) := X - siteHom α _ ψ

omit [Nonempty α] [NeZero d] in
lemma adjust_local (hp : ψᴴ = ψ) (hx : Xᴴ = X) (b : Bool) (n : ℕ) :
    Perturbation (endSite b n) (thA (endSite b n) (adjusted ψ X)) ‖adjusted ψ X‖ := by
  refine ⟨term_on _ _,?_,term_norm _ _⟩
  rw [← thA_conjTranspose,adjusted,conjTranspose_sub,conjTranspose_siteHom,hx,hp]

omit [Nonempty α] in
lemma weight_eq (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (X : Term α d) (b : Bool) (n : ℕ) :
    endWeight η β ψ X b n =
      free (fieldAt η β hp b) α n + thA (endSite b n) (adjusted ψ X) := by
  rw [endWeight,Auxiliary.free,fieldAt_HZ,map_add,adjusted,map_sub,thA_site]
  abel

omit [Nonempty α] in
lemma weight_herm (hp : ψᴴ = ψ) (hx : Xᴴ = X) :
    (endWeight η β ψ X b n)ᴴ = endWeight η β ψ X b n := by
  rw [weight_eq η β hp]
  exact (adjust_local hp hx b n).hermitian _


theorem physical_size (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (hx : Xᴴ = X) (b : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ∀ A : Obs d (n+1),
      deviation (endWeight η β ψ X b n) 1 (siteHom α _ A) ≤
        C * deviation (fieldEnergy η β ψ n) 1 A := by
  let θ := fieldAt η β hp b
  let F := fun Z : Term α d => Real.sqrt (comparison θ 1 ‖adjusted ψ Z‖)
  refine ⟨F X * F 0 + 1,by unfold F; positivity,fun n A => ?_⟩
  have hw : free θ α n + thA (endSite b n) (adjusted ψ (0 : Term α d)) =
      siteHom α _ (fieldEnergy η β ψ n) := by
    rw [← weight_eq,endWeight,map_zero,add_zero]
  have h := deviation_perturbed_rev θ 1 (adjust_local hp (X:=(0 : Term α d)) conjTranspose_zero b n)
    (siteHom α _ A)
  rw [hw,deviation_free] at h
  rw [weight_eq η β hp]
  refine (deviation_perturbed θ 1 (adjust_local hp hx b n) _).trans
    ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

theorem pass_size (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (hx : Xᴴ = X) (b : Bool)
    {R : Gate α d} (Y : Term α d) (hs : Admits (fieldAt η β hp b) 1 R (passSum R Y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m, m ≤ n+1 →
      deviation (endWeight η β ψ X b n) 1 (pad (n+1) 0 (passSum R Y m)) ≤
        C * Real.sqrt (n+1:ℕ) := by
  let θ := fieldAt η β hp b
  obtain ⟨C,hC,hc⟩ := (pass_additive R Y).free_size θ 1 hs
  let D := Real.sqrt (comparison θ 1 ‖adjusted ψ X‖)
  let P := correctionBound θ (1/2)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D * (P^4 * C)+1,by positivity,fun n m hm => ?_⟩
  rw [weight_eq η β hp]
  refine (deviation_perturbed θ 1 (adjust_local hp hx b n) _).trans ?_
  cases m with
  | zero =>
    rw [(pass_additive R Y).1,map_zero]
    have h := ThermalOrder.dev_norm (β:=(1:ℝ)) (free_herm (α:=α) (n:=n) θ) 0
    rw [norm_zero] at h
    exact (mul_nonpos_of_nonneg_of_nonpos hd h).trans (by positivity)
  | succ m =>
    refine (mul_le_mul_of_nonneg_left ((deviation_pad_joint θ 1 (by omega) _).trans
      (mul_le_mul_of_nonneg_left (hc m) (by positivity))) hd).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (by rw [mul_assoc]; exact le_add_of_nonneg_right zero_le_one)
      (Real.sqrt_le_sqrt (by exact_mod_cast hm)) (by positivity) (by positivity)


theorem end_decay (η : Bond d) (β : ℝ) (hp : ψᴴ = ψ) (hx : Xᴴ = X) (b : Bool) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ {n r : ℕ} {A : Obs d (n+1)}, Far b r A → 3*r+2 ≤ n → ∀ E : Term α d,
      ‖connected (endWeight η β ψ X b n) 1 (siteHom α _ A) (thA (endSite b n) E)‖ ≤
        C * ρ^r * ‖E‖ * ‖A‖ := by
  let θ := fieldAt η β hp b
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound θ (1/2))
  have hq := L.qpos
  have hc := endConstant_pos θ 1 L ‖adjusted ψ X‖
  refine ⟨_,L.q⁻¹,hc,by positivity,inv_lt_one_of_one_lt₀ L.rate,?_⟩
  intro n r A ha hr E
  rw [weight_eq η β hp]
  refine (distant_end θ 1 L (adjust_local hp hx b n) (term_on _ E) ha hr).trans ?_
  gcongr
  exact term_norm _ _

end Kpz.Ballistic
