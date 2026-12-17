import Kpz.ThermalPressure.LazyGenerator

/-!
# Equivariance of conditional projections at a thermal cut
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

lemma project_unique (T : Train η R) (β : ℝ)
    (hy : Y ∈ localHalf α d false n r)
    (he : ∀ Z ∈ localHalf α d false n r, gibbs (T.centre n) β (Zᴴ * Y) =
      gibbs (T.centre n) β (Zᴴ * X)) : project T β n r X = Y := by
  by_contra hh
  let W := project T β n r X - Y
  have hw : W ∈ localHalf α d false n r := Submodule.sub_mem _ (project_mem _ _ _ _ _) hy
  have ho : gibbs (T.centre n) β (Wᴴ * W) = 0 := by
    conv_lhs => arg 3; arg 2; rw [show W = project T β n r X-Y from rfl]
    rw [Matrix.mul_sub,gibbs_sub,test_project _ _ _ _ _ hw,he _ hw,sub_self]
  have hp := gibbs_positive (T.centre n) W β (T.centre_herm n) (sub_ne_zero.mpr hh)
  rw [ho,Complex.zero_re] at hp
  exact lt_irrefl _ hp

def localMap (T : Train η R) (β : ℝ) (n r : ℕ) : Module.End ℂ (Joint α d (edges n+1)) where
  toFun := project T β n r
  map_add' X Y := by
    apply project_unique _ _ (Submodule.add_mem _ (project_mem _ _ _ _ _) (project_mem _ _ _ _ _))
    intro Z hz
    rw [Matrix.mul_add,Matrix.mul_add,gibbs_add,gibbs_add,
      test_project _ _ _ _ _ hz,test_project _ _ _ _ _ hz]
  map_smul' a X := by
    apply project_unique _ _ (Submodule.smul_mem _ _ (project_mem _ _ _ _ _))
    intro Z hz
    rw [RingHom.id_apply,Matrix.mul_smul,Matrix.mul_smul,gibbs_smul,gibbs_smul,
      test_project _ _ _ _ _ hz]

omit [Nonempty α] [NeZero d] in
lemma ad_site {X : Joint α d n} {j : Fin n} (hx : (SU α j).Comm X)
    (Q : Matrix α α ℂ) (q : One d) :
    (SU α j).Comm (adM (pair Q (sumSpin q n)) X) := by
  have ht : Commute (siteHom α _ (loc j q)) X := by
    rw [matrix_eq_sum_eu q]
    simp only [loc_sum,loc_smul,map_sum,map_smul]
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun k _ =>
      Commute.smul_left ?_ _
    have h := hx i k
    rw [SU_E] at h
    exact h.symm
  have hh : (SU α j).Comm
      (auxHom α (Cfg d n) Q + siteHom α _ (∑ i ∈ Finset.univ.erase j,loc i q)) := by
    apply (SU α j).comm_add
    · intro i k
      rw [SU_E,aux_site_comm]
    intro i k
    rw [SU_E,← map_mul,← map_mul]
    apply congrArg (siteHom α _)
    rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu => loc_comm_eu (Finset.mem_erase.mp hu).1 q i k
  rw [Mixed.pair,sumSpin,← Finset.sum_erase_add _ _ (Finset.mem_univ j),map_add,
    ← add_assoc,ad_apply,
    Matrix.add_mul,Matrix.mul_add,ht.eq,add_sub_add_right_eq_sub]
  exact (SU α j).comm_sub ((SU α j).comm_mul hh hx) ((SU α j).comm_mul hx hh)

omit [Nonempty α] [NeZero d] in
lemma ad_local (hx : X ∈ localHalf α d false n r)
    (Q : Matrix α α ℂ) (q : One d) :
    adM (pair Q (sumSpin q (edges n+1))) X ∈ localHalf α d false n r :=
  ⟨fun i hi => ad_site (hx.1 i hi) _ _, fun b i hi => ad_site (hx.2 b i hi) _ _⟩

omit [Nonempty α] [NeZero d] in
lemma star_local (hx : X ∈ localHalf α d false n r) :
    Xᴴ ∈ localHalf α d false n r := ⟨hx.1.star,hx.2.adjoint⟩

lemma project_ad (T : Train η R) (β : ℝ) {Q : Matrix α α ℂ} {q : One d}
    (hc : Commute (T.centre n) (pair Q (sumSpin q (edges n+1)))) (r : ℕ)
    (X : Joint α d (edges n+1)) :
    project T β n r (adM (pair Q (sumSpin q (edges n+1))) X) =
      adM (pair Q (sumSpin q (edges n+1))) (project T β n r X) := by
  apply project_unique _ _ (ad_local (project_mem _ _ _ _ _) _ _)
  intro Y hy
  let J := pair Q (sumSpin q (edges n+1))
  have h (Z : Joint α d (edges n+1)) :
      gibbs (T.centre n) β (Yᴴ * adM J Z) = -gibbs (T.centre n) β (adM J Yᴴ * Z) := by
    have he := gibbs_cycle (T.centre n) J (Yᴴ * Z) β hc
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,gibbs_sub,gibbs_sub,
      Matrix.mul_assoc J,he,neg_sub]
    simp only [Matrix.mul_assoc]
  have he := test_project T β n r X (star_local (ad_local (star_local hy) Q q))
  rw [conjTranspose_conjTranspose] at he
  rw [h,h,he]

end HalfLine

end Kpz.ThermalPressure

