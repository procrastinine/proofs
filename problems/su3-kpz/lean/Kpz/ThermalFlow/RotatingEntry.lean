import Kpz.ThermalFlow.FreeCancellation
import Kpz.ThermalRegister.CutPower
import Kpz.ThermalCurrent.VertexTrain

/-!
# Spin bounds for a train

An invariant endpoint correction satisfies the same commutator
estimate as a gate. For a whole sweep the bound grows only with the
length of the interval, independently of the spin on the register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


variable [NeZero d] {F : Fin N → One d} {η : Bond d} {R : Gate α d}
    {D : PairM α (Fin d)} {V₀ : Two d}

omit [DecidableEq ι] in
private lemma adjoint_commute {U X : Mat ι} (h : Commute U X) (hh : Xᴴ = X) :
    Commute Uᴴ X := by
  have hc := congrArg Matrix.conjTranspose h.symm.eq
  rw [conjTranspose_mul,conjTranspose_mul,hh] at hc
  exact hc

structure RotatingEntry (F : Fin N → One d) (A : Rep G α) (H : Train η R) : Prop where
  fixed : H.FixedEnds
  rotates : ∀ x b, Commute (H.C x false)
    (auxHom α _ (A.T b) + siteHom α _ (loc (endSite false x) (F b)))

variable [Nonempty α]

lemma rotating_entry (he : η.h = toCfg V₀) (hr : TraceTrain.Relation V₀ R D)
    (h : ConservedRotations η R F A.T) (hf : ∀ b, (F b)ᴴ = F b)
    (hd : ∀ b, Commute D (auxHom α _ (A.T b) + siteHom α _ (F b))) :
    ∃ H : Train η R, H.B = ‖D‖ ∧ RotatingEntry F A H := by
  obtain ⟨H,hH,hc⟩ := hr.train_data he
  let E : Bool → PairM α (Fin d) := fun b =>
    Train.herm (Complex.I • (if b then D*R.Rᴴ else R.Rᴴ*D))
  have hE (n b) : H.C n b = thA (endSite b n) (E b) := by
    rw [hc]
    simp only [E,Train.herm,map_smul,map_add,thA_conjTranspose]
  refine ⟨H,hH,⟨E,hE⟩,?_⟩
  intro x b
  let Y := auxHom α _ (A.T b) + siteHom α _ (F b)
  have hy : Yᴴ = Y := by
    unfold Y
    rw [conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,
      A.herm,hf]
  have hz : Commute (Complex.I • (R.Rᴴ * D)) Y :=
    ((adjoint_commute (h.rotates b) hy).mul_left (hd b)).smul_left _
  have hx : Commute (E false) Y :=
    (hz.add_left (adjoint_commute hz hy)).smul_left _
  have hm := hx.map (thA (endSite false x))
  unfold Y at hm
  rw [map_add,thA_aux,thA_site] at hm
  rw [hE]
  exact hm

def entryCost (F : Fin N → One d) (n : ℕ) : ℝ := 2*‖F‖*n

omit [NeZero d] in
lemma entryCost_nonneg (F : Fin N → One d) (n : ℕ) : 0 ≤ entryCost F n := by
  unfold entryCost
  positivity

omit [NeZero d] [Nonempty α] in
private lemma slow_bound {X : Joint α d n} {B : ℝ} (hb : ‖X‖ ≤ B)
    (hs : ∀ b, ∃ Y : Obs d n, Commute X (auxHom α _ (A.T b) + siteHom α _ Y) ∧
      ‖Y‖ ≤ ‖F‖*n) :
    Slow (Set.range A.T) (entryCost F n * B) X := by
  rintro _ ⟨b,rfl⟩
  obtain ⟨Y,hY,hy⟩ := hs b
  have ha : adM (auxHom α _ (A.T b)) X = -adM (siteHom α _ Y) X := by
    have ha := hY.symm.eq
    rw [Matrix.add_mul,Matrix.mul_add] at ha
    rw [ad_apply,ad_apply]
    linear_combination (norm := abel) ha
  rw [ha,norm_neg]
  refine (ad_bound ..).trans ?_
  rw [entryCost,mul_assoc 2 ‖F‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_siteHom _ _).trans hy) (by norm_num))
    hb (norm_nonneg _) (by positivity)

lemma slow_sweep (h : ConservedRotations η R F A.T) (x : ℕ) :
    Slow (Set.range A.T) (entryCost F (x+1)) (R.Ug (r:=x+1)) := by
  rw [← mul_one (entryCost ..)]
  refine slow_bound (norm_unitary R.Ug_unitary.1).le fun b =>
    ⟨_,sweep_commutes (h.rotates b) _,(Block.norm_loc_sum _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm F b) (by positivity)

private lemma norm_entry (F : Fin N → One d) (x : ℕ) (b : Fin N) :
    ‖loc (endSite false x) (F b)‖ ≤ ‖F‖*(↑(x+1:ℕ):ℝ) := by
  refine (Kpz.Experiment.norm_loc_op_le ..).trans ((norm_le_pi_norm F b).trans ?_)
  exact le_mul_of_one_le_right (norm_nonneg _) (by simp)

lemma slow_entry (h : ConservedRotations η R F A.T) (x : ℕ) :
    Slow (Set.range A.T) (entryCost F (x+1)) (R.Rg (endSite false x)) := by
  rw [← mul_one (entryCost ..)]
  refine slow_bound (norm_unitary (R.Rg_unitary _).1).le fun b =>
    ⟨_,?_,norm_entry F x b⟩
  have hm := (h.rotates b).map (thA (endSite false x))
  rw [map_add,thA_aux,thA_site] at hm
  exact hm

omit [Nonempty α] in
lemma slow_correction {H : Train η R} (h : RotatingEntry F A H) (x : ℕ) :
    Slow (Set.range A.T) (entryCost F (x+1) * H.B) (H.C x false) :=
  slow_bound (H.local_term _ _).bound fun b => ⟨_,h.rotates x b,norm_entry F x b⟩

end Kpz.ThermalFlow
