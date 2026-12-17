import Kpz.ThermalCurrent.VertexQuadraticEnds
import Kpz.ThermalCurrent.Compose
import Kpz.ThermalTransport.ThermalSlide
import Kpz.LaxChain.RowCoefficient

/-!
# A joint Gibbs weight with the exit coupling

The train identity converts a register test on this density into a
swept register observable multiplied by the entrance perturbation.
The normalization is that of the free physical chain.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

def cocycle (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d))
    (t : Bool) : (n : ℕ) → Joint α d n
  | 0 => 1
  | n+1 => relative (free η α n) (free η α n + thA (endSite t n) (E t)) β

def density (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d)) (n : ℕ) : Mat α :=
  contract (freeState η β n) (cocycle η β E true n)

def sizeBound (η : Bond d) (β a : ℝ) := 12 * (|β| * (2 * (a * localityFactor η β)))

omit [NeZero d] in
lemma on_site (X : PairM α (Fin d)) (i : Fin (n+1)) : OnSite i (thA i X) :=
  fun _ h => (commute_siteHom_thA (fun _ _ => h _ _) X).symm

private lemma exact_weight (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d))
    (t : Bool) (n : ℕ) :
    siteHom α _ (freeState η β (n+1)) * cocycle η β E t (n+1) =
      (ThermalState.normalizer (η.HZ 0 (n+1)) β)⁻¹ •
        ThermalState.weight (free η α n + thA (endSite t n) (E t)) β := by
  rw [freeState,← Complex.coe_smul,map_smul,← weight_siteHom,Matrix.smul_mul,cocycle,
    ← show free η α n = siteHom α _ (η.HZ 0 (n+1)) from rfl,relative_mul,Complex.coe_smul]

private lemma contract_unit (η : Bond d) (β : ℝ) (n : ℕ) :
    contract (freeState η β n) (1 : Joint α d n) = 1 := by
  rw [← map_one (auxHom α _),contract_aux,freeState_normalized,one_smul]

theorem initial (η : Bond d) (β : ℝ) (E : Bool → PairM α (Fin d)) :
    density η β E 0 = 1 := contract_unit η β 0

namespace Ends

variable (h : Ends η R T V L ε a E)
include h

theorem hermitian (β : ℝ) (n : ℕ) : (density η β E n)ᴴ = density η β E n := by
  cases n with
  | zero => rw [initial,conjTranspose_one]
  | succ n =>
    rw [density,contract_eq,exact_weight,← trR_conjTranspose,← Complex.coe_smul,
      conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,weight_conjTranspose _ _ _]
    rw [conjTranspose_add,free_herm,← thA_conjTranspose,h.herm]

theorem spin_at (t : Bool) (j : Fin n) (i : Fin N) :
    Commute (thA j (E t))
      (auxHom α (Cfg d n) (T i) + siteHom α _ (sumSpin (V i) n)) := by
  have hj := (h.spin t i).map (thA j)
  rw [map_add,thA_aux,thA_site] at hj
  unfold sumSpin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),map_add,← add_assoc,map_sum]
  refine Commute.add_right hj ?_
  rw [commute_iff_eq,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact (commute_siteHom_thA (loc_comm_eu (Finset.mem_erase.mp hk).1 _) _).symm.eq

theorem invariant (hc : ∀ i, η.Conserves (V i)) (β : ℝ) (n : ℕ) (i : Fin N) :
    Commute (density η β E n) (T i) := by
  cases n with
  | zero => rw [initial]; exact Commute.one_left _
  | succ n =>
    let D := sumSpin (V i) (n+1)
    have hd : Commute (η.HZ 0 (n+1)) D := η.HZ_comm_total (hc i) _ _
    have h₁ : Commute (free η α n) (auxHom α _ (T i) + siteHom α _ D) :=
      Commute.add_right (aux_site_comm _ _).symm (hd.map (siteHom α _))
    have h₂ := h₁.add_left (h.spin_at true (endSite true n) i)
    have h₃ := (commute_weight _ (-β) h₁).mul_left (commute_weight _ β h₂)
    have h₄ : Commute (freeState η β (n+1)) D := (commute_weight _ β hd).smul_left _
    apply Commute.symm
    rw [commute_iff_eq,← sub_eq_zero,← ad_apply,density,← contract_ad _ _ _ h₄,ad_apply,
      cocycle,relative,h₃.symm.eq,sub_self,map_zero]

theorem exit (β : ℝ) (n : ℕ) (X : Mat α) :
    ntr (density η β E (n+1) * X) =
      ntr (contract (freeState η β (n+1)) (cocycle η β E false (n+1) *
        registerSweep R X (n+1))) := by
  rw [density,← contract_right,contract_eq,contract_eq,Kpz.LaxChain.ntr_trR,
    Kpz.LaxChain.ntr_trR,← Matrix.mul_assoc,← Matrix.mul_assoc,exact_weight,exact_weight,
    Matrix.smul_mul,Matrix.smul_mul,← Complex.coe_smul,← Complex.coe_smul,ntr_smul,ntr_smul,
    registerSweep,← Matrix.mul_assoc _ _ R.Ug,ntr_mul_comm _ R.Ug,← Matrix.mul_assoc R.Ug,
    (slide_weight β (h.slide n)).eq,Matrix.mul_assoc,← Matrix.mul_assoc R.Ug,
    R.Ug_unitary.2,Matrix.one_mul]

variable [Nonempty α]

theorem small (β : ℝ) (hε : 0 ≤ ε)
    (ha : sizeBound η β a ≤ 1) (n : ℕ) :
    Smooth L ε (density η β E n - 1) (sizeBound η β a) := by
  have hp := freeState_nonnegative η β n
  have hn := freeState_normalized η β n
  have hm : Smooth (lift L (Cfg d n)) ε (cocycle η β E true n - 1)
      (sizeBound η β a) := by
    cases n with
    | zero =>
      have ha' := (h.bound true).nonneg
      have hf := (localityFactor_pos η β)
      have hu : 0 ≤ sizeBound η β a := by unfold sizeBound; positivity
      rw [cocycle,sub_self]
      exact Smooth.of_bounds (by simpa) (fun _ => by rw [map_zero,norm_zero]; positivity)
        (fun _ _ => by rw [map_zero,map_zero,norm_zero]; positivity)
    | succ n =>
      exact relative_smooth η β hε (lift_at _ (h.bound true)) (on_site _ _)
        (by unfold sizeBound at ha; linarith)
  have he (j : I) (M : Joint α d n) :
      adM (L j) (contract (freeState η β n) M) =
        contract (freeState η β n) (adM (lift L (Cfg d n) j) M) := by
    rw [ad_apply,ad_apply,lift,map_sub,contract_left,contract_right]
  rw [density,← contract_unit (α:=α) η β n,← map_sub]
  refine Smooth.of_bounds ((contract_norm hp hn _).trans hm.norm) (fun i => ?_) (fun i j => ?_)
  · rw [he]
    exact (contract_norm hp hn _).trans (hm.first i)
  · rw [he,he,sq,mul_assoc]
    exact (contract_norm hp hn _).trans ((hm.next j).first i)

end Ends
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
