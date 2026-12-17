import Kpz.YangianBoundary.IsolatedEstimate

/-!
# The untouched register in the reference state

The term at site zero consists only of the field. Its Gibbs state
therefore factors from the physical interval, even at nonzero field.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

lemma separated_product {p : ℕ} {A B X Y : Obs d L}
    (ha : Aᴴ = A) (hb : Bᴴ = B) (hl : Before p A) (hr : After p B)
    (hx : Before p X) (hy : After p Y) (β : ℝ) :
    gibbs (A+B) β (X*Y) = gibbs A β X * gibbs B β Y := by
  have h : (A+B)ᴴ = A+B := by rw [conjTranspose_add,ha,hb]
  rw [gibbs_ntr h,gibbs_ntr ha,gibbs_ntr hb,weight_split (commute_separate hl hr),
    (commute_separate hx (hr.boltzmann β)).symm.mul_mul_mul_comm,
    ntr_separate ((hl.boltzmann _).mul hx) ((hr.boltzmann _).mul hy),
    ntr_separate (hl.boltzmann _) (hr.boltzmann _),div_mul_div_comm]

lemma gibbs_single (i : Fin L) {A : One d} (ha : Aᴴ = A) (X : One d) (β : ℝ) :
    gibbs (loc i A) β (loc i X) = gibbs A β X := by
  have hl : (loc i A)ᴴ = loc i A := by rw [conjTranspose_loc,ha]
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (locAlg i)
    (locAlg (d:=d) i).toLinearMap.continuous_of_finiteDimensional (β • (-A))
    ((NormedSpace.expSeries_radius_eq_top ℂ (One d)).symm ▸ edist_lt_top _ _)
  rw [← Complex.coe_smul,map_smul,map_neg,Complex.coe_smul] at he
  have hv : weight (loc i A) β = loc i (weight A β) := he.symm
  rw [gibbs_ntr hl,hv,loc_mul_loc,ntr_loc,ntr_loc]
  unfold gibbs partition ntr
  rw [mul_div_mul_left _ _ (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))]

def openH (L : ℕ) [NeZero L] (x : Flows) :=
  field v μ V L + interaction Q (plain L) x

lemma openH_star (L : ℕ) [NeZero L] (x : Flows) :
    (openH Q v μ L x)ᴴ = openH Q v μ L x := by
  rw [openH,conjTranspose_add,field_herm,interaction_star]

lemma raised_pad (L : ℕ) [NeZero L] (x : Flows) :
    interaction Q (raised L) x = padL d 0 (L+1) 1 L (interaction Q (plain L) x) :=
  rename_interaction Q (liftSite L) (padStar (by omega : 1 + L ≤ L+1) 0)
    (fun i A => padL_loc (by omega : 1 + L ≤ L+1) 0 i _ (by simp [liftSite,add_comm]) A) (plain L) x

lemma reference_pad (L : ℕ) [NeZero L] (x : Flows) :
    reference Q v μ L x = loc 0 ((-μ) • V.act v) + padL d 0 (L+1) 1 L (openH Q v μ L x) := by
  rw [reference,raised_pad,openH,map_add,← add_assoc]
  have he : 1 + L ≤ L + 1 := by omega
  have hp (i : Fin L) : padL d 0 (L+1) 1 L (loc i (V.act v)) = loc i.succ (V.act v) :=
    padL_loc he _ _ _ (by simp [add_comm]) _
  simp only [field,charge,Fin.sum_univ_succ,← Complex.coe_smul,loc_smul,map_smul,
    map_sum,smul_add,hp]

lemma reference_product (L : ℕ) [NeZero L] (x : Flows) (X : One d) (Y : Obs d L) :
    gibbs (reference Q v μ L x) 1 (loc 0 X * padL d 0 (L+1) 1 L Y) =
      gibbs ((-μ) • V.act v) 1 X * gibbs (openH Q v μ L x) 1 Y := by
  have he : 1 + L ≤ L + 1 := by omega
  have hl : ((-μ) • V.act v)ᴴ = (-μ) • V.act v := by
    rw [conjTranspose_smul,star_trivial,V.act_herm]
  have hr := openH_star Q v μ L x
  have hr' : (padL d 0 (L+1) 1 L (openH Q v μ L x))ᴴ =
      padL d 0 (L+1) 1 L (openH Q v μ L x) := by
    change star (padStar he 0 (openH Q v μ L x)) = padStar he 0 (openH Q v μ L x)
    rw [← map_star, star_eq_conjTranspose,hr]
  have hl' : (loc (0:Fin (L+1)) ((-μ) • V.act v))ᴴ = loc 0 ((-μ) • V.act v) := by
    rw [conjTranspose_loc,hl]
  rw [reference_pad,separated_product (p:=1) hl' hr'
    (loc_before (0:Fin (L+1)) ((-μ) • V.act v)) (pad_after _) (loc_before (0:Fin (L+1)) X) (pad_after Y),
    gibbs_single _ hl,pad_gibbs he hr]

end Kpz.Yangian.BoundaryRow
