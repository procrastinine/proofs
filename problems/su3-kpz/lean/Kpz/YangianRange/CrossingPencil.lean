import Kpz.YangianRange.CrossingEquation
import Kpz.Yangian.CasimirDual

/-!
# Scalarity of the shifted channel

On the part annihilating the identity, the leading operator of the
spectral pencil is injective by irreducibility of the spin. Thus all
but finitely many complex rapidities force dependence on the trace.
For an irreducible physical site the output is then scalar too.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => auxHom (Fin d) ι
local notation "P" => siteHom (Fin d) ι
local notation "Jt" => PairM (Fin d) ι

lemma pencil {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] (D B : E →ₗ[ℂ] F)
    (ha : ∀ x, D x = 0 → x = 0) :
    ∀ᶠ t : ℂ in cofinite, ∀ x, t • D x = B x → x = 0 := by
  obtain ⟨L,hL⟩ := D.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr ha)
  let M : Module.End ℂ E := L.comp B
  filter_upwards [show ∀ᶠ t : ℂ in cofinite, ¬ M.HasEigenvalue t from
    by
      apply Filter.mem_cofinite.mpr
      exact M.finite_hasEigenvalue.subset (fun _ ht => not_not.mp ht)]
    with t ht
  intro x he
  by_contra h
  apply ht
  apply Module.End.hasEigenvalue_iff.mpr
  intro hz
  have hm : x ∈ M.eigenspace t := by
    rw [Module.End.mem_eigenspace_iff]
    change L (B x) = t • x
    rw [← he,map_smul,← LinearMap.comp_apply,hL,LinearMap.id_apply]
  rw [hz] at hm
  exact h ((Submodule.mem_bot ℂ).mp hm)

abbrev Map (d : ℕ) (ι : Type) := One d →ₗ[ℂ] Mat ι
abbrev Probe (d N : ℕ) (ι : Type) := Mat ι × (Fin N → One d → Mat ι)

omit [Fintype ι] [DecidableEq ι] in
theorem linear_zero (V : Rep G (Fin d)) (C : Map d ι)
    (hc : C 1 = 0) (ha : ∀ a X, C (adM (V.T a) X) = 0) : C = 0 := by
  apply LinearMap.ext
  intro X
  ext i j
  let f : Module.Dual ℂ (One d) :=
    { toFun := fun Z => C Z i j
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  exact dual_zero_of_ad V f (by change C 1 i j = 0; rw [hc]; rfl)
    (fun a Z => by change C _ i j = 0; rw [ha]; rfl) X

def leading (V : Rep G (Fin d)) : Map d ι →ₗ[ℂ] Probe d N ι where
  toFun C := (C 1,fun a X => C (adM (V.T a) X))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (V : Rep G (Fin d)) (Y : Fin N → Mat ι) :
    Map d ι →ₗ[ℂ] Probe d N ι where
  toFun C := (0,fun a X => shift G • C (X * V.T a) - part V Y C a X)
  map_add' C D := by
    apply Prod.ext
    · exact (zero_add _).symm
    funext a X
    change shift G • (C _ + D _) - part V Y (C+D) a X = (_ - _) + (_ - _)
    simp only [part,LinearMap.add_apply,Matrix.add_mul,add_sub_add_comm,
      smul_add,Finset.sum_add_distrib]
  map_smul' z C := by
    apply Prod.ext
    · exact (smul_zero _).symm
    funext a X
    change shift G • (z • C _) - part V Y (z • C) a X = z • (_ - _)
    simp only [part,LinearMap.smul_apply,smul_mul_assoc,← smul_sub]
    simp_rw [smul_comm _ z,← Finset.smul_sum,smul_sub]

def scalarMap (Z : Mat ι) : Map d ι where
  toFun X := ntr X • Z
  map_add' _ _ := by rw [ntr_add,add_smul]
  map_smul' _ _ := by rw [ntr_smul,smul_smul,RingHom.id_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem scalarMap_apply (Z : Mat ι) (X : One d) : scalarMap Z X = ntr X • Z := rfl


variable [NeZero d]

lemma lower_scalar (V : Rep G (Fin d)) (Y : Fin N → Mat ι) (Z : Mat ι) :
    lower V Y (scalarMap Z) = 0 := by
  refine Prod.ext rfl ?_
  funext a X
  exact sub_eq_zero.mpr (part_trace V Y (scalarMap Z) (fun T => by
    rw [scalarMap_apply,scalarMap_apply,ntr_one,one_smul]) a X).symm

lemma generic (V : Rep G (Fin d)) (Y : Fin N → Mat ι) :
    ∀ᶠ u : ℂ in cofinite, ∀ C : Map d ι, (∀ a X, u • C (adM (V.T a) X) =
        shift G • C (X * V.T a) - part V Y C a X) → C = scalarMap (C 1) := by
  have hinj (C : Map d ι) (hc : leading V C = 0) : C = 0 :=
    linear_zero V C (congrArg Prod.fst hc)
      (fun a X => congrFun (congrFun (congrArg Prod.snd hc) a) X)
  filter_upwards [pencil (leading V) (lower V Y) hinj] with u hu
  intro C hc
  apply sub_eq_zero.mp
  apply hu
  rw [map_sub (lower V Y),lower_scalar,sub_zero]
  apply Prod.ext
  · change u • (C 1 - scalarMap (C 1) 1) = 0
    rw [scalarMap_apply,ntr_one,one_smul,sub_self,smul_zero]
  funext a X
  change u • (C _ - scalarMap (C 1) (adM (V.T a) X)) = _
  have hs : ntr (adM (V.T a) X) = 0 := by rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self]
  rw [scalarMap_apply,hs,zero_smul,sub_zero,hc]
  rfl


omit [NeZero d] in
lemma covariance {M W : Jt} {T : One d} {Y : Mat ι}
    (hm : Commute M (A T + P Y)) (hw : Commute W (A T + P Y)) (X : One d) :
    adM Y (channel M W X) = channel M W (adM T X) := by
  have h := congrArg ptrAL (sand_action hm hw X)
  rw [map_sub,cyclic,sub_zero,ad_apply,map_sub,ptrAL_apply,ptrAL_apply,
    ptrA_siteHom_mul,ptrA_mul_siteHom] at h
  exact h

def Contracts (M W : Jt) : Prop :=
  ∃ c : ℂ, ∀ X, channel M W X = (ntr X * c) • (1 : Mat ι)

theorem crossed (V : Rep G (Fin d)) :
    ∀ᶠ u : ℂ in cofinite, ∀ M W : Two d,
      (∀ a, Commute M (total (V.T a))) → (∀ a, Commute W (total (V.T a))) →
      relation V V.T u M → relation V V.T (-(u + shift G)) W → Contracts M W := by
  filter_upwards [generic V V.T] with u hu
  intro M W hm hw hm' hw'
  have hh := hu _ (recurrence (V:=V) (Y:=V.T) hm hw hm' hw')
  obtain ⟨c,hc⟩ := V.irred (channel M W 1) fun a => by
    have h := covariance (T:=V.T a) (Y:=V.T a) (hm a) (hw a) 1
    rw [ad_apply (V.T a) 1,Matrix.mul_one,Matrix.one_mul,sub_self,map_zero] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨c,fun X => ?_⟩
  rw [hh,scalarMap_apply,hc,smul_smul]

end Kpz.Yangian.Range.Crossing
