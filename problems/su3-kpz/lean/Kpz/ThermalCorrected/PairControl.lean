import Kpz.ThermalCorrected.BoundarySignal
import Kpz.ThermalFlow.FreeCancellation

/-!
# A bond correlation in a finite interval with one heated register

Real evolution of the measured operators is unaffected by changing
the opposite end up to an exponentially small error. The bound is
uniform in the dimension of the register and in both bond positions
given their distances from the two endpoints.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

def Neutral (η : Bond d) (β : ℝ) (J : Two d) : Prop :=
  ∀ n, ∀ i : Fin (edges n), gibbs (chainH η n) β (place i J) = 0

def leftWave (q : One d) (i : Fin n) :=
  padL d 0 (n+1) 0 (i.val+1) (Kpz.ThermalState.Block.sumSpin q (i.val+1))

lemma left_derivative {q : One d} (hc : η.Conserves q) {J : Two d}
    (hj : toCfg J = η.jcur2 q) (i : Fin n) :
    spinDeriv (η.HZ 0 (n+1)) (leftWave q i) = -place i J := by
  change Complex.I • (adM _ _) = _
  rw [leftWave,Kpz.ThermalFlow.continuity hc (by omega),smul_smul,Complex.I_mul_I,
    neg_one_smul,place_apply,hj]

theorem current_neutral {q : One d} (hc : η.Conserves q) {J : Two d}
    (hj : toCfg J = η.jcur2 q) (β : ℝ) : Neutral η β J := by
  intro n i
  have h := gibbs_spinDeriv (chainH η n) (chainH η n) (leftWave q i) β (Commute.refl _)
  rw [chainH,left_derivative hc hj,gibbs_neg,neg_eq_zero] at h
  exact h

theorem physical_pair (G : GibbsLimit η β) (J : Two d) (hj : Jᴴ = J)
    (hz : Neutral η β J) (L : Buffer (correctionBound η β))
    {i j : Fin (edges n)} (hi : Inside n r i) (hj' : Inside n r j)
    (hv : 0 < v) (hc : 4*‖η.h‖ ≤ v) (ht : 0 ≤ t)
    (hρ : 3/4 ≤ ρ) (hq : L.q⁻¹ ≤ ρ) (hk : speedFor v*t ≤ r) :
    ‖gibbs (chainH η n) β (place i J * evo (chainH η n) t (place j J)) -
      G.bondPair J J t ((j.val:ℤ)-i.val)‖ ≤ 2*(4+3*(2*L.change))*‖toCfg J‖^2*ρ^r := by
  unfold Inside at hi hj'
  let o := 3*r+2
  let m := edges n-2*o
  let a : Fin m := ⟨i.val-o,by unfold m o; omega⟩
  let b : Fin m := ⟨j.val-o,by unfold m o; omega⟩
  have he : (j.val:ℤ)-i.val = (b.val:ℤ)-a.val := by simp only [a,b,o]; omega
  have hl : 1+r ≤ b.val := by simp only [b,o]; omega
  have hr : b.val+(1+r) ≤ m := by simp only [b,m,o]; omega
  have h₁ := open_measurement (o:=o) L le_rfl le_rfl hρ hq J J a b i j
    (by simp only [a,o]; omega) (by simp only [b,o]; omega) le_rfl
      (by unfold m o;omega) hl hr hv hc ht hk
  have h₂ := G.bondPair_measurement L le_rfl le_rfl hρ hq J J hj a b hl hr hv hc ht hk
  have hh : bondEnergy η (univ : Finset (Fin (edges n))) = chainH η n :=
    (HZ_all η _).symm
  rw [hh,connected,hz n i,zero_mul,sub_zero] at h₁
  rw [he]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ (norm_sub_rev _ _ |>.trans_le h₂)).trans_eq (by ring))

theorem end_control (G : GibbsLimit η β) (J : Two d) (hj : Jᴴ = J) (hz : Neutral η β J)
    (B : ℝ) :
    ∃ S C ρ : ℝ, 0 < S ∧ 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {r n : ℕ} {b : Bool} {X : Joint α d (edges n+1)},
      Perturbation (endSite b (edges n)) X B →
      ∀ {i j : Fin (edges n)}, Inside n r i → Inside n r j →
      ∀ t : ℝ, 0 ≤ t → S*t ≤ r →
      ‖endPair η X β t J i j - G.bondPair J J t ((j.val:ℤ)-i.val)‖ ≤ C*ρ^r := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  obtain ⟨M⟩ := buffer_exists (one_le_correctionBound η β)
  let ρ := max (3/4) (max L.q⁻¹ M.q⁻¹)
  let C := (3+boundaryPrice L B + 2*(4+3*(2*M.change)))*‖toCfg J‖^2+1
  let v := max 1 (max (4*‖η.h‖) (2*B))
  have hl : 3/4 ≤ ρ := le_max_left ..
  have hq : L.q⁻¹ ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hm : M.q⁻¹ ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  have hr : ρ < 1 := max_lt (by norm_num) (max_lt
    (inv_lt_one_of_one_lt₀ L.rate) (inv_lt_one_of_one_lt₀ M.rate))
  have hr' : 0 < ρ := by linarith
  have hc := boundaryPrice_pos L B
  have hc' := M.change_pos
  have hv : 0 < v := zero_lt_one.trans_le (le_max_left ..)
  have hd : 4*‖η.h‖ ≤ v := (le_max_left ..).trans (le_max_right ..)
  have hb : 2*B ≤ v := (le_max_right ..).trans (le_max_right ..)
  refine ⟨speedFor v,C,ρ,speedFor_pos hv,by unfold C; positivity,hr',hr,?_⟩
  intro α _ _ _ r n b X hx i j hi hj' t ht hk
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (pair_free L hx J hi hj' hv hd hb ht hl hq hk)
      (physical_pair G J hj hz M hi hj' hv hd ht hl hm hk)).trans ?_)
  unfold C
  linarith [show 0 ≤ ρ^r by positivity]

end Kpz.ThermalTransport.FiniteRow
