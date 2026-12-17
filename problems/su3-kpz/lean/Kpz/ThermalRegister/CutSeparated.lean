import Kpz.ThermalRegister.CutEnds
import Kpz.ThermalRegister.CutConjugate

/-!
# Tests separated from one endpoint

A cut observable can reach one boundary when the corresponding
half-sweep is undone. The other boundary stays sufficiently far
away for the free Gibbs clustering estimate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable {r t : ℕ} {b : Bool}

def Separated (b : Bool) (n r : ℕ) (A : Joint α d (edges n+1)) : Prop :=
  ∀ j, (if b then n+1+r+1 ≤ j.val else j.val < n+1-r) → (SU α j).Comm A

def Middle (n r : ℕ) (A : Joint α d (edges n+1)) : Prop :=
  ∀ b, Separated b n r A

variable {A D : Joint α d (edges n+1)}

lemma Separated.mul (h : Separated b n r A) (h' : Separated b n r D) :
    Separated b n r (A * D) :=
  fun j hj => (SU α j).comm_mul (h j hj) (h' j hj)

lemma separated_one : Separated b n r (1 : Joint α d (edges n+1)) :=
  fun j _ => (SU α j).comm_one

lemma adjoint_site {j : Fin k} {X : Joint α d k} (h : (SU α j).Comm X) :
    (SU α j).Comm Xᴴ := by
  intro u v
  have he := congrArg Matrix.conjTranspose (h v u)
  simpa only [SU_E,Matrix.conjTranspose_mul,conjTranspose_siteHom,conjTranspose_loc,
    conjTranspose_eu] using he.symm

lemma Separated.adjoint (h : Separated b n r A) : Separated b n r Aᴴ :=
  fun j hj => adjoint_site (h j hj)

lemma Middle.mul (h : Middle n r A) (h' : Middle n r D) : Middle n r (A * D) :=
  fun e => (h e).mul (h' e)

lemma Middle.adjoint (h : Middle n r A) : Middle n r Aᴴ :=
  fun e => (h e).adjoint

lemma Middle.head [NeZero d] (h : Middle n r A) (R : Gate α d) (hk : k ≤ n+1+r+1) :
    Separated true n r (turnBy (R.Uk k)ᴴ A) := by
  intro j hj
  simp only [ite_true] at hj
  have he := R.comm_Uk_right (j := j) k (hk.trans hj)
  rw [turnBy,Matrix.conjTranspose_conjTranspose]
  exact (SU α j).comm_mul ((SU α j).comm_mul he.2 (h true j hj)) he.1

lemma Middle.tail [NeZero d] (h : Middle n r A) (R : Gate α d) (hk : n+1-r ≤ k) :
    Separated false n r (turnBy (tailRow R k) A) := by
  intro j hj
  simp only [Bool.false_eq_true,ite_false] at hj
  have he := R.comm_Pk k (j := j) (lt_of_lt_of_le hj hk) (edges n+1-k)
  exact (SU α j).comm_mul ((SU α j).comm_mul he.1 (h false j hj)) he.2

lemma ptr_away {j : Fin k} {X : Joint α d k} (h : (SU α j).Comm X) :
    (siteMU j).Comm (ptrA X) := by
  intro a c
  rw [← ptrA_mul_siteHom,← ptrA_siteHom_mul]
  exact congrArg ptrA (h a c)

variable [NeZero d] {η : Bond d} {β : ℝ}

lemma Separated.patch {Y : Joint α d (edges n+1)} (h : Separated b n r A)
    (hy : OnSite (endSite (!b) (edges n)) Y) (ht : 3*t + r + 1 ≤ n) :
    Separated b n r (A * (ratio η (endSite (!b) (edges n)) 0 Y β t)ᴴ) := by
  refine h.mul (Separated.adjoint ?_)
  intro j hj
  have he : t < (offset (endSite (!b) (edges n)) j).natAbs := by
    cases b <;> simp [offset,endSite,edges] at hj ⊢ <;> omega
  intro u v
  exact ((commute_weight _ β (patch_away η (zero_onSite _) he u v)).mul_left
    (commute_weight _ (-β) (patch_away η hy he u v))).eq

theorem Separated.distant (L : Buffer (correctionBound η (β/2)))
    {W : Obs d (edges n+1)} (ha : Separated b n r A)
    (hw : ∀ j, t < (offset (endSite b (edges n)) j).natAbs → (siteMU j).Comm W)
    (ht : 3*t + r + 1 ≤ n) :
    ‖connected (chainH η n) β W (ptrA A)‖ ≤ L.coeff * ‖W‖ * ‖ptrA A‖ * L.q⁻¹^t := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos L.qpos _)]
  have he : bondEnergy η (Finset.univ : Finset (Fin (edges n))) = chainH η n := by
    rw [bondEnergy,chainH,Yangian.HZ_bonds]
  rw [← he]
  cases b with
  | false =>
    have hW : Before (t+1) W := by
      intro j hj
      apply hw
      simp only [offset,endSite,Bool.false_eq_true,ite_false]
      omega
    have hA : After (n+1-r) (ptrA A) := fun j hj => ptr_away (ha j hj)
    exact finite_decay η _ L le_rfl hW hA (by unfold edges; omega) (Or.inr (by omega))
  | true =>
    have hW : After (edges n-t) W := by
      intro j hj
      apply hw
      simp only [offset,endSite,ite_true,Fin.val_last]
      omega
    have hA : Before (n+1+r+1) (ptrA A) := fun j hj => ptr_away (ha j hj)
    have hc := commute_separate (Before.weaken hA
      (show n+1+r+1 ≤ edges n-t by unfold edges; omega)) hW
    have hs : connected (bondEnergy η (Finset.univ : Finset (Fin (edges n)))) β W (ptrA A) =
        connected (bondEnergy η (Finset.univ : Finset (Fin (edges n)))) β (ptrA A) W := by
      rw [connected,connected,hc.eq,mul_comm (gibbs _ β W)]
    rw [hs,mul_right_comm L.coeff]
    exact finite_decay η _ L le_rfl hA hW (by omega) (Or.inr (by unfold edges; omega))

end Auxiliary
end Kpz.ThermalTransport
