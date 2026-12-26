import Kpz.ThermalTransport.BondOscillator
import Kpz.ThermalTransport.TestPacket
import Kpz.ThermalTransport.StaticMass

/-!
# A spin wave on a finite interval

An interior bond contributes at most the squared lattice momentum to
the energy of the spatial profile. Each end contributes at most one.
After division by the number of sites the cost of the ends vanishes.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

open GibbsLimit

variable {d n N : ℕ} [NeZero d] {η : Bond d} {q : One d}

def coefficient (L N : ℕ) (k : ℝ) (i : ℕ) : ℂ :=
  if i ∈ Ico L (L+N) then ph k (i-L : ℕ) else 0

lemma adjacent (L N : ℕ) (k : ℝ) (i : ℕ) :
    ‖coefficient L N k i - coefficient L N k (i+1)‖^2 ≤
      (if i ∈ Ico L (L+N) then Dk k ^ 2 else 0) +
      (if i = L-1 then 1 else 0) + (if i = L+N-1 then 1 else 0) := by
  have hz (j : ℕ) : (0:ℝ) ≤ if i = j then 1 else 0 := by split <;> norm_num
  unfold coefficient
  by_cases h : i ∈ Ico L (L+N)
  · rw [ite_eq_left h,ite_eq_left h]
    have hi := mem_Ico.mp h
    by_cases he : i+1 ∈ Ico L (L+N)
    · rw [ite_eq_left he,show i+1-L = i-L+1 by omega,Nat.cast_add,ph_add,
        show ph k (↑(i-L)) - ph k (↑(i-L))*ph k (↑(1:ℕ)) =
          ph k (↑(i-L)) * (1 - ph k (↑(1:ℕ))) by ring,
        norm_mul,norm_ph,one_mul,norm_sub_rev,Test.ph_change,Nat.cast_one,mul_one]
      linarith [hz (L-1),hz (L+N-1)]
    · have he' : i = L+N-1 := by simp only [mem_Ico] at he; omega
      rw [ite_eq_right he,sub_zero,norm_ph,ite_eq_left he']
      linarith [hz (L-1),sq_nonneg (Dk k)]
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases he : i+1 ∈ Ico L (L+N)
    · have hi : i = L-1 := by simp only [mem_Ico] at *; omega
      rw [ite_eq_left he,zero_sub,norm_neg,norm_ph,ite_eq_left hi]
      linarith [hz (L+N-1)]
    rw [ite_eq_right he,sub_zero,norm_zero]
    linarith [hz (L-1),hz (L+N-1)]

lemma gradient (L N n : ℕ) (k : ℝ) :
    ∑ j : Fin n, ‖coefficient L N k j.castSucc.val - coefficient L N k j.succ.val‖^2 ≤
      N * Dk k^2 + 2 := by
  change ∑ j : Fin n, ‖coefficient L N k j.val - coefficient L N k (j.val+1)‖^2 ≤ _
  rw [← Finset.sum_range (fun i => ‖coefficient L N k i - coefficient L N k (i+1)‖^2)]
  refine (sum_le_sum (s:=range n) fun i _ => adjacent L N k i).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    sum_ite_eq',sum_ite_eq']
  have hs : ((range n).filter fun i => i ∈ Ico L (L+N)).card ≤ N := by
    have h := card_le_card (show (range n).filter (fun i => i ∈ Ico L (L+N)) ⊆
        Ico L (L+N) from fun _ hi => (mem_filter.mp hi).2)
    simpa using h
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hs) (sq_nonneg (Dk k))
  split_ifs <;> linarith

lemma wave_inBox (q : One d) (k : ℝ) (hn : N ≤ n) :
    inBox n 0 (localWave (spinDensity q) k N) =
      profile q (fun i => coefficient (n+1) N k i.val) := by
  let W := ∑ i ∈ range N, ph k i • Kpz.ThermalTransport.translate i (spinDensity q)
  change boxMap n 0 W = _
  unfold W profile
  rw [map_sum]
  let s := (univ : Finset (Fin (edges n+1))).filter fun i => i.val ∈ Ico (n+1) (n+1+N)
  symm
  rw [← sum_subset (f:=fun i : Fin (edges n+1) => coefficient (n+1) N k i.val • loc i q) (show s ⊆ univ from filter_subset _ _) (by
    intro i hi he
    have h : i.val ∉ Ico (n+1) (n+1+N) := fun h => he (mem_filter.mpr ⟨hi,h⟩)
    rw [coefficient,ite_eq_right h,zero_smul])]
  symm
  refine sum_bij (fun i hi => ⟨n+1+i,by have := mem_range.mp hi; unfold edges; omega⟩)
    (fun i hi => mem_filter.mpr ⟨mem_univ _,mem_Ico.mpr (by have := mem_range.mp hi; simp; omega)⟩)
    (fun i _ j _ h => by have := congrArg Fin.val h; simp only at this; omega) ?_ ?_
  · intro j hj
    have h := mem_Ico.mp (mem_filter.mp hj).2
    exact ⟨j.val-(n+1),mem_range.mpr (by omega),Fin.ext (by simp only; omega)⟩
  · intro i hi
    have h := mem_range.mp hi
    obtain ⟨j,hj,he⟩ := inBox_spin_at q i n (by omega)
    have e : j.val = n+1+i := by
      rw [offset,show (middle n).castSucc.val = n+1 from rfl] at hj
      push_cast at hj
      omega
    dsimp only
    rw [map_smul,coefficient,ite_eq_left (mem_Ico.mpr (by omega))]
    simp only [Nat.add_sub_cancel_left]
    rw [show (⟨n+1+i,_⟩ : Fin (edges n+1)) = j from Fin.ext e.symm]
    exact congrArg (ph k i • ·) he

lemma wave_bound (hc : η.Conserves q) (hq : qᴴ = q) (k : ℝ) (hn : N ≤ n) :
    let X := inBox n 0 (localWave (spinDensity q) k N)
    ‖bracket Xᴴ (bracket (chainH η n) X)‖ ≤ cost η q * (N * Dk k^2 + 2) := by
  dsimp only
  rw [wave_inBox _ _ hn]
  exact (double_chain hc hq _).trans (mul_le_mul_of_nonneg_left (gradient _ _ _ _) (cost_nonneg _ _))

end Kpz.ThermalTransport.SumRule
