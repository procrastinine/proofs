module

public import Squeezing.SpectrumPairs

@[expose] public section

/-!
# Time differentiation of local sums
-/

noncomputable section
namespace Squeezing.Ward
open Filter
open scoped Topology

open TowerIdentity ChainOperators

variable {N k l : ℕ} {A B H : Op N} {J K T U C R : ℝ}

variable {ι : Type} [Fintype ι] {X : ι → Op N}
  {S : ι → Finset (Fin N)} {P : Finset (Fin N)}

theorem OnSite.brackets (hj : OnSite S (fun i => ‖X i‖) J) (hJ : 0 ≤ J)
    (hx : ∀ i, Supported (S i) (X i))
    (hb : Supported P B) (hl : P.card ≤ l) :
    (∑ i, ‖comm (X i) B‖) ≤ (2*J*l)*‖B‖ := by
  have he (i : ι) : ‖comm (X i) B‖ ≤
      (∑ x ∈ P, if x ∈ S i then ‖X i‖ else 0)*(2*‖B‖) := by
    by_cases h : Disjoint (S i) P
    · have hz : comm (X i) B = 0 := sub_eq_zero.mpr ((hx i).disjoint hb h).eq
      rw [hz,norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => by
        split; exacts [norm_nonneg _,le_rfl]) (by positivity)
    obtain ⟨x,hx',hp⟩ := Finset.not_disjoint_iff.mp h
    have hu := incident_bound _ (norm_nonneg (X i)) hx' hp
    apply (TowerEnergy.norm_bracket _ _).trans
    exact (show 2*‖X i‖*‖B‖ = ‖X i‖*(2*‖B‖) by ring).trans_le
      (mul_le_mul_of_nonneg_right hu (by positivity))
  apply (Finset.sum_le_sum fun i _ => he i).trans
  rw [←Finset.sum_mul]
  have ht := (hj.restrict P).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hJ)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*‖B‖)).trans_eq (by ring)

theorem Expansion.bracket (a : Expansion A k J T) (b : Expansion B l K U) :
    Expansion (comm A B) (k+l) ((2*K*k)*J+(2*J*l)*K) ((2*J*l)*U) := by
  obtain ⟨ι,hι,X,S,ha,hx,hk,hne,hj,_⟩ := a.parts
  obtain ⟨ν,hν,Y,P,hb,hy,hl,_,hp,hu⟩ := b.parts
  have he : comm A B = ∑ i, ∑ j, comm (X i) (Y j) := by
    rw [ha,hb]
    change (∑ i, X i)*(∑ j, Y j)-(∑ j, Y j)*(∑ i, X i) =
      ∑ i, ∑ j, (X i*Y j-Y j*X i)
    simp only [Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  have hK := b.positive
  have hJ := a.positive
  rw [he]
  refine Expansion.pairs (X:=X) (Y:=Y) (fun i j => comm (X i) (Y j))
    (by positivity) (by positivity) hJ hK hj hp hu hk hl hne
    (fun i j => (hx i).bracket (hy j)) ?_ (fun j => hj.brackets hJ hx (hy j) (hl j))
  intro i
  have hu := hp.brackets hK hy (hx i) (hk i)
  exact (Finset.sum_congr rfl (fun j _ => norm_sub_rev (X i*Y j) (Y j*X i))).trans_le hu

/-- The derivative has a bounded total norm even when the observed
spins form a small part of the system. -/
theorem Fluctuation.velocity (f : Fluctuation B k C R) (h : Expansion H k K (K*N))
    (hr : 0 < R) : Fluctuation (Complex.I • comm H B) (2*k) (4*k*K*C) R := by
  have hc := f.positive hr
  have hk := h.positive
  have hf : Expansion B k (C/R) (C*R) := f
  apply ((h.bracket hf).smul Complex.I).grow
  · omega
  · rw [Complex.norm_I]
    exact le_of_eq (by ring)
  · rw [Complex.norm_I]
    linarith only [show 0 ≤ k*K*C*R by positivity]

end Squeezing.Ward
