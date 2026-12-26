import Kpz.ThermalCorrected.MeanLocal
import Kpz.ThermalCorrected.FieldBond

/-!
# Orthogonality of physical currents in product states

When the weights come entirely from a field, they commute with
the spin on either side of a cut. A current is a commutator with
that spin. Its imaginary-time average is still such a commutator,
so the one-sided orthogonality is exact.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing



variable {d n : ℕ} [NeZero d] {ψ : One d} {η : Bond d} {S : Cartesian (One d)}

theorem field_bond (hp : ψᴴ = ψ) (j : Fin n) :
    (fieldBond hp).bondF 0 (n+1) (j.val : ℤ) = loc j.castSucc ψ := by
  rw [bond_pad]
  change padL d 0 (n+1) j.val 2 (loc 0 ψ) = _
  rw [padL_loc (r:=2) (L:=n+1) (o:=j.val) (by omega) 0 0 j.castSucc rfl]

theorem field_side (hp : ψᴴ = ψ) (hs : ∀ a, Commute ψ (S a))
    (I : Finset (Fin n)) (b : Bool) (c : ℕ) (i k : Fin 2) :
    Commute (bondEnergy (fieldBond hp) I) (Rotor.pauli (sideSpin S (n+1) b c) i k) := by
  refine Commute.sum_left _ _ _ fun j _ => ?_
  rw [field_bond]
  have h (l m : ℕ) (a : Fin 3) :
      Commute (loc j.castSucc ψ) (SpinMoment.spinOn S (n+1) l m a) := by
    refine Commute.sum_right _ _ _ fun x _ => ?_
    split
    · rename_i hx
      by_cases he : j.castSucc = ⟨x,hx⟩
      · rw [he,commute_iff_eq,loc_mul_loc,loc_mul_loc,(hs a).eq]
      exact loc_comm he _ _
    · exact Commute.zero_right _
  have ht (a : Fin 3) : Commute (loc j.castSucc ψ) (sideSpin S (n+1) b c a) := by
    rw [sideSpin]
    split <;> apply h
  fin_cases i <;> fin_cases k <;> simp only [Rotor.pauli]
  · exact ht 2
  · exact (ht 0).sub_right ((ht 1).smul_right _)
  · exact (ht 0).add_right ((ht 1).smul_right _)
  · exact (ht 2).neg_right

theorem gibbs_average_commutator {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H K G Q : Mat ι} (hH : Commute H Q) (hK : Commute K Q) (hG : Commute G Q)
    (D : Mat ι) (β : ℝ) :
    gibbs H β (G * imagAverage K β (spinDeriv D Q)) = 0 := by
  have h := gibbs_spinDeriv H Q (G * imagAverage K β D) β hH
  have ha := average_factor hK β D
  rw [spinDeriv,map_smul,map_sub,ha.1,ha.2,Matrix.mul_smul,Matrix.mul_sub,← Matrix.mul_assoc G Q,
    hG.eq,Matrix.mul_assoc Q,← Matrix.mul_assoc G _ Q,← neg_sub,smul_neg,gibbs_neg]
  exact neg_eq_zero.mpr h

theorem FlowPair.product (hp : ψᴴ = ψ) (hs : ∀ a, Commute ψ (S a)) (hη : Isotropic η S) :
    FlowPair (fieldBond hp) η S where
  thermal := ⟨hη.herm,hη.vector,fun i => fieldBond_conserves hp (hs i)⟩
  physical := hη
  orthogonal β B m q hq := by
    refine ⟨1,one_pos,fun {n c R α} _ _ _ {b V G} hV hv hB hG hc hn i k => ?_⟩
    let Q := siteHom α (Cfg d (n+1)) (Rotor.pauli (sideSpin S (n+1) b (c+1)) i k)
    have hGQ : Commute G Q := by
      cases b
      · exact OnSites.commute_physical hG fun j hj => sideSpin_sites false (c+1) i k (mem_between.mp hj).1
      · exact OnSites.commute_physical hG fun j hj => sideSpin_sites true (c+1) i k (mem_between.mp hj).2
    have hVQ : Commute V Q := by
      cases b
      · exact OnSites.commute_physical hv fun j hj => sideSpin_sites false (c+1) i k
          (show c+1 ≤ j.val by have := (mem_between.mp hj).1; omega)
      · exact OnSites.commute_physical hv fun j hj => sideSpin_sites true (c+1) i k
          (show j.val < c+1 by have := (mem_between.mp hj).2; omega)
    have hcomm (I : Finset (Fin n)) :
        Commute (siteHom α _ (bondEnergy (fieldBond hp) I)) Q :=
      (field_side hp hs I b (c+1) i k).map _
    have h := gibbs_average_commutator ((hcomm univ).add_left hVQ)
      (hcomm (around n c R)) hGQ (siteHom α _ (bondEnergy η univ)) β
    have he : spinDeriv (siteHom α _ (bondEnergy η univ)) Q =
        siteHom α _ (spinDeriv (bondEnergy η univ)
          (Rotor.pauli (sideSpin S (n+1) b (c+1)) i k)) := by
      simp only [Q,spinDeriv,map_smul,map_sub,map_mul]
    rw [he,side_current_pauli hη (by omega) b i k,map_smul,map_smul,Matrix.mul_smul,gibbs_smul] at h
    have hz := (mul_eq_zero.mp h).resolve_left (by cases b <;> simp)
    rw [meanFlow_site,cutEnergy,hz,norm_zero]
    positivity

end Kpz.ThermalCorrected
