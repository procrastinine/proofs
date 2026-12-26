import Kpz.YangianCorrected.RotorProbe

/-!
# Commutators of entries are small

The bounds are uniform in the registers and in the operator that is tested.
In a pairing the Jacobi identity moves one of the two commutators to the
other operator, which gives a full power of the small number.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Pencil
open Rotor (drift)
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ : ℝ} (G : Rotor α K δ)

theorem entry_places (X Y : PairM α (Fin 2)) (i j k l : Fin 2) :
    entry ![i,k] ![j,l] (thA (r:=2) 0 X * thA (r:=2) 1 Y) = entry i j X * entry k l Y := by
  ext a b
  rw [entry_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single ![j,k]]
  · simp only [thA_apply,thF,entry_apply]
    rw [ite_eq_left (by ext n; fin_cases n <;> simp),ite_eq_left (by ext n; fin_cases n <;> simp)]
    simp
  · intro z _ hz
    simp only [thA_apply,thF]
    by_cases h₀ : z = Function.update ![i,k] 0 (z 0)
    · by_cases h₁ : ![j,l] = Function.update z 1 (![j,l] 1)
      · exfalso
        apply hz
        have e₀ := congrFun h₀ 1
        have e₁ := congrFun h₁ 0
        have e₂ : z 1 = k := by simpa using e₀
        have e₃ : j = z 0 := by simpa using e₁
        ext n
        fin_cases n
        · exact congrArg Fin.val e₃.symm
        · exact congrArg Fin.val e₂
      · rw [ite_eq_right h₁,mul_zero]
    · rw [ite_eq_right h₀,zero_mul]
  · simp

theorem entry_places' (X Y : PairM α (Fin 2)) (i j k l : Fin 2) :
    entry ![i,k] ![j,l] (thA (r:=2) 1 Y * thA (r:=2) 0 X) = entry k l Y * entry i j X := by
  ext a b
  rw [entry_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single ![i,l]]
  · simp only [thA_apply,thF,entry_apply]
    rw [ite_eq_left (by ext n; fin_cases n <;> simp),ite_eq_left (by ext n; fin_cases n <;> simp)]
    simp
  · intro z _ hz
    simp only [thA_apply,thF]
    by_cases h₀ : z = Function.update ![i,k] 1 (z 1)
    · by_cases h₁ : ![j,l] = Function.update z 0 (![j,l] 0)
      · exfalso
        apply hz
        have e₀ := congrFun h₀ 0
        have e₁ := congrFun h₁ 1
        have e₂ : z 0 = i := by simpa using e₀
        have e₃ : l = z 1 := by simpa using e₁
        ext n
        fin_cases n
        · exact congrArg Fin.val e₂
        · exact congrArg Fin.val e₃.symm
      · rw [ite_eq_right h₁,mul_zero]
    · rw [ite_eq_right h₀,zero_mul]
  · simp

theorem commutator_entry (i j k l : Fin 2) : ‖⁅G.at' 0 i j,G.at' 0 k l⁆‖ ≤ K*δ := by
  have h : entry ![i,k] ![j,l] ⁅thA (r:=2) 0 (flatten (G.coefficient 0)),
      thA (r:=2) 1 (flatten (G.coefficient 0))⁆ = ⁅G.at' 0 i j,G.at' 0 k l⁆ := by
    rw [Ring.lie_def,map_sub,entry_places,entry_places',G.at_zero]
    rfl
  rw [← h]
  exact (norm_entry _ _ _).trans G.commutator

end Rotor

namespace Probe
variable {K : ℝ} {h : ℕ}

/-- Entries at a bounded rapidity are regular. -/
theorem tame_entry (hK : 0 ≤ K) (h : ℕ) (W : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (x : Probe K h) (w : ℂ),
    ‖w‖ ≤ W → ∀ i j, x.Tame C (x.G.at' w i j) := by
  obtain ⟨C,hC,hs⟩ := Rotor.drift_shift hK W h
  refine ⟨Real.exp (|W|)+2*C+(K+2*(|W| * Real.exp (|W|))),by positivity,fun x w hw i j => ?_⟩
  have hl := x.load_nonneg
  have hδ := x.pos
  have hwW : ‖w‖ ≤ |W| := hw.trans (le_abs_self W)
  have hy₀ : 0 ≤ x.δ*‖w‖ := by positivity
  have hy : x.δ*‖w‖ ≤ |W| := (mul_le_of_le_one_left (norm_nonneg _) x.small).trans hwW
  have h₁ : ‖x.G.at' w i j‖ ≤ Real.exp (|W|) := (Rotor.block_norm _ i j).trans
    ((x.G.at_norm hδ.le w).trans (Real.exp_le_exp.mpr hy))
  have h₂ : normalizedHS ⁅x.G.at' w i j,x.F⁆ ≤ 2*C*x.load := by
    refine (Rotor.drift_entry _ _ i j).trans ?_
    have := hs x.G x.F w hδ x.small hw
    unfold load
    linarith
  have h₃ (k l) : ‖⁅x.G.at' 0 k l,x.G.at' w i j⁆‖ ≤ (K+2*(|W| * Real.exp (|W|)))*x.δ := by
    have he : ⁅x.G.at' 0 k l,x.G.at' w i j⁆ = ⁅x.G.at' 0 k l,x.G.at' 0 i j⁆ +
        ⁅x.G.at' 0 k l,(x.G.at' w - x.G.at' 0) i j⁆ := by
      rw [Matrix.sub_apply,← lie_add,add_sub_cancel]
    have hg₀ : ‖x.G.at' 0 k l‖ ≤ 1 := (Rotor.block_norm _ k l).trans (by simpa using x.G.at_norm hδ.le 0)
    have hg : ‖(x.G.at' w - x.G.at' 0) i j‖ ≤ |W| * Real.exp (|W|)*x.δ := by
      refine (Rotor.block_norm _ i j).trans ?_
      rw [map_sub]
      refine (x.G.at_near hδ.le w).trans ?_
      have hx : Real.exp (x.δ*‖w‖)-1 ≤ x.δ*‖w‖*Real.exp (x.δ*‖w‖) := by
        have h₁ := Real.add_one_le_exp (-(x.δ*‖w‖))
        have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg (x.δ*‖w‖))
        rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₂
        linarith
      refine hx.trans ?_
      calc _ ≤ x.δ*|W| * Real.exp (|W|) := by gcongr
        _ = _ := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (x.G.commutator_entry k l i j)
      ((Rotor.lie_norm _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hg₀ hg (norm_nonneg _) zero_le_one) zero_le_two))).trans_eq ?_)
    ring
  have hw₀ : 0 ≤ |W| * Real.exp (|W|) := by positivity
  have he₀ := Real.exp_nonneg (|W|)
  exact ⟨by linarith,h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hl),
    fun k l => (h₃ k l).trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)⟩

/-- One of two commutators can be moved to the other factor of a trace. -/
theorem jacobi_trace {α : Type} [Fintype α] [DecidableEq α] (X Y F Q : Mat α) :
    ntr (⁅⁅X,Y⁆,F⁆*Q) = ntr (⁅Y,F⁆*⁅Q,X⁆) - ntr (⁅X,F⁆*⁅Q,Y⁆) := by
  have h : ⁅⁅X,Y⁆,F⁆*Q = ⁅Y,F⁆*⁅Q,X⁆ - ⁅X,F⁆*⁅Q,Y⁆ + ((X*(Y*F*Q) - Y*F*Q*X) +
      (X*F*Q*Y - Y*(X*F*Q)) + (Y*(F*X*Q) - F*X*Q*Y) + (F*Y*Q*X - X*(F*Y*Q))) := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h,ntr_add,ntr_sub,ntr_add,ntr_add,ntr_add]
  simp only [ntr_comm_zero,add_zero]

theorem small_bracket (hK : 0 ≤ K) (h : ℕ) (W : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (x : Probe K h) (w : ℂ), ‖w‖ ≤ W → ∀ i j k l,
      x.Small false C ⁅x.G.at' w i j,x.G.at' 0 k l⁆ := by
  obtain ⟨A,hA,ht⟩ := tame_entry hK h W
  obtain ⟨B,hB,hb⟩ := Rotor.lie_bracket hK W h
  refine ⟨A+B,by positivity,fun x w hw i j k l => ?_⟩
  have hδ := x.pos
  refine Small.mono (e:=max A B) ⟨?_,?_⟩ (max_le (by linarith) (by linarith))
  · rw [← lie_skew,norm_neg]
    exact ((ht x w hw i j).regular k l).trans
      (mul_le_mul (le_max_left _ _) (x.le_rate false) hδ.le (hA.le.trans (le_max_left _ _)))
  · intro Q q hq
    have hl := x.load_nonneg
    refine (pairing_le _ _).trans (mul_le_mul ?_ hq.size (normalizedHS_nonneg _) ?_)
    · exact (hb x.G x.F w i j k l hδ x.small hw).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) hl)
    · exact mul_nonneg (mul_nonneg (hB.le.trans (le_max_right _ _)) (x.rate_pos false).le) hl

/-- A product can be tested without resolving the sign of the rotation. -/
structure PairBound (x : Probe K h) (c : ℝ) (A : Mat x.α) : Prop where
  tame : x.Tame c A
  regular : ∀ B b, x.Tame b B → ‖⁅A,B⁆‖ ≤ c*b*x.δ
  test : ∀ Q q, x.Test true Q q → normalizedHS ⁅Q,A⁆ ≤ c*x.δ*q

theorem pair_bound {x : Probe K h} {c d : ℝ} {A : Mat x.α} {i j k l : Fin 2}
    (ha : x.Tame c A) (hd : ‖A-x.G.at' 0 i j*x.G.at' 0 k l‖ ≤ d*x.δ) :
    PairBound x (c+2*d+4) A := by
  have hδ := x.pos
  have hc := ha.nonneg
  have hd' : 0 ≤ d := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hd) hδ
  let Z := x.G.at' 0 i j*x.G.at' 0 k l
  have he : A = A-Z+Z := (sub_add_cancel _ _).symm
  refine ⟨ha.mono (by linarith),fun B b hb => ?_,fun Q q hq => ?_⟩
  · have hb' := hb.nonneg
    rw [he,add_lie]
    refine (norm_add_le _ _).trans ((add_le_add ((Rotor.lie_norm _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hd hb.norm (norm_nonneg _) (by positivity)) zero_le_two))
      (hb.pair_regular i j k l)).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hc hb') hδ.le,mul_nonneg hb' hδ.le]
  · have hq' := hq.nonneg
    rw [← lie_skew,← neg_one_smul ℂ,hs_smul,norm_neg,norm_one,one_mul,he]
    refine (Rotor.lie_hs_add _ _ _).trans ((add_le_add ((Rotor.lie_hs_trivial _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hd hq.size (normalizedHS_nonneg _) (by positivity)) zero_le_two))
      (hq.regular i j k l)).trans ?_)
    change 2*(d*x.δ*q)+4*(x.δ*q) ≤ _
    nlinarith [mul_nonneg (mul_nonneg hc hδ.le) hq']

theorem PairBound.bracket {x : Probe K h} {a b : ℝ} {A B : Mat x.α}
    (ha : PairBound x a A) (hb : PairBound x b B) : x.Small true (2*a*b) ⁅A,B⁆ := by
  have h₁ := ha.tame.nonneg
  have h₂ := hb.tame.nonneg
  have hδ := x.pos
  refine ⟨(ha.regular _ _ hb.tame).trans ?_,fun Q q hq => ?_⟩
  · change a*b*x.δ ≤ 2*a*b*x.δ
    nlinarith [mul_nonneg (mul_nonneg h₁ h₂) hδ.le]
  · have hl := x.load_nonneg
    rw [jacobi_trace]
    refine (norm_sub_le _ _).trans ((add_le_add
      ((pairing_le _ _).trans (mul_le_mul hb.tame.load (ha.test _ _ hq) (normalizedHS_nonneg _) (by positivity)))
      ((pairing_le _ _).trans (mul_le_mul ha.tame.load (hb.test _ _ hq) (normalizedHS_nonneg _) (by positivity)))).trans_eq ?_)
    change b*x.load*(a*x.δ*q)+a*x.load*(b*x.δ*q) = 2*a*b*x.δ*x.load*q
    ring

theorem near_zero (x : Probe K h) (w : ℂ) (i j : Fin 2) :
    ‖x.G.at' w i j-x.G.at' 0 i j‖ ≤ ‖w‖*Real.exp ‖w‖*x.δ := by
  rw [← Matrix.sub_apply]
  refine (Rotor.block_norm _ _ _).trans ?_
  rw [map_sub]
  refine (x.G.at_near x.pos.le w).trans ?_
  have hx : x.δ*‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) x.small
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x.δ*‖w‖))) (Real.exp_nonneg (x.δ*‖w‖))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have hδ := x.pos
  have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (show 0 ≤ x.δ*‖w‖ by positivity)
  linarith

theorem pair_entry (hK : 0 ≤ K) (h : ℕ) (v w : ℂ) : ∃ c, ∀ (x : Probe K h) i j k l,
    PairBound x c (x.G.at' v i j*x.G.at' w k l) := by
  obtain ⟨a,ha,ht⟩ := tame_entry hK h ‖v‖
  obtain ⟨b,hb,hu⟩ := tame_entry hK h ‖w‖
  refine ⟨2*(a*b)+2*(a*(‖w‖*Real.exp ‖w‖)+‖v‖*Real.exp ‖v‖)+4,fun x i j k l =>
    pair_bound (i:=i) (j:=j) (k:=k) (l:=l) ((ht x v le_rfl i j).mul (hu x w le_rfl k l)) ?_⟩
  have hδ := x.pos
  rw [show x.G.at' v i j*x.G.at' w k l-x.G.at' 0 i j*x.G.at' 0 k l =
    x.G.at' v i j*(x.G.at' w k l-x.G.at' 0 k l)+(x.G.at' v i j-x.G.at' 0 i j)*x.G.at' 0 k l by noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (ht x v le_rfl i j).norm (near_zero x w k l) (norm_nonneg _) ha.le))
    ((norm_mul_le _ _).trans (mul_le_mul (near_zero x v i j) (x.entry_one k l) (norm_nonneg _)
      (by positivity)))).trans_eq ?_)
  ring

end Probe
end Kpz.Yangian.Corrected
