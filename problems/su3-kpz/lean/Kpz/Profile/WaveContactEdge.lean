import Kpz.Profile.WaveContactLift

/-!
# The real multipliers at heights one and d−1

The two end rows have the identity as a neighbour. For these rows
the charge variance is s(d+s)/(d+1), so the scalar prediction
estimate gives the same power of d as at an interior height.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}



namespace Contact

variable {a s : ℕ}

omit [NeZero d] in
lemma end_variance (hd : 2 ≤ d) (hs : d ≤ s)
    (ha : a = 1 ∨ a+1 = d) :
    traceFactor d a s * d ≤ 2*(s:ℝ)^2/d := by
  have hd₀ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₁ : (0:ℝ) < d := by linarith
  have hsq : (0:ℝ) < (d:ℝ)^2-1 := by nlinarith
  have h₁ : (a:ℝ)*((d:ℝ)-a) = d-1 := by
    rcases ha with ha|ha
    · simp [ha]
    · have h : (a:ℝ)+1 = d := by exact_mod_cast ha
      rw [←h]; ring
  have hp : 0 < (d:ℝ)+1 := by positivity
  calc
    _ = (s:ℝ)*(d+s)/(d+1) := by
      unfold traceFactor
      rw [show (a:ℝ)*s*(d-a)=a*(d-(a:ℝ))*s by ring,h₁]
      field_simp
      ring
    _ ≤ (s:ℝ)*(s+s)/d := by
      have hs' : (d:ℝ) ≤ s := by exact_mod_cast hs
      gcongr
      linarith
    _ = _ := by ring

end Contact

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation) [IsMarkovKernel κ]

theorem edge_chord (i : RowIndex d) (hs : d ≤ i.2+1)
    (ha : i.1.val+1 = 1 ∨ i.1.val+1+1 = d) (u : ℝ) :
    ∀ᵐ k ∂brillouin, Integrable (fun z => ‖A.F (k,z) i u - 1‖^2) (κ k) ∧
      (∫ z, ‖A.F (k,z) i u - 1‖^2 ∂κ k) ≤
        80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2 := by
  have ha' : rectangularRows S hS i u (qv Q 0) ∈ J.spectrum.space :=
    (J.diagonal i u).stable _ J.spectrum.charge
  have hn : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (qv Q 0) p = 1 := by
    rw [J.spectrum.coefficient_of_mem J.spectrum.charge]
    exact J.spectrum.normalized
  have hc := ChargeSpectrum.gradient_mem ha' J.spectrum.charge (J.row_centered i u)
    (J.row_gradient i u)
  have hg := ChargeSpectrum.gradient_density ha' J.spectrum.charge (J.row_centered i u)
    (J.row_gradient i u) (F := fun p => A.F p i u) (G := fun _ => 1) (A.on_rows i u) hn
  let W := Increment.weight (↑(i.1.val+1)) (↑(i.2+1)) u
  have hw : Predicted W (0:Hs d) := ⟨(J.row_predicted i u).width, by simp, by simp⟩
  have h := ChargeSpectrum.predicted_density hc (J.spectrum.space.zero_mem) (J.row_predicted i u)
    hw (K := 0) (by simp)
  simp only [sub_zero,mul_zero,zero_mul,add_zero] at h
  have hV : ‖J.rowVector i u‖^2 ≤ 2*(↑(i.2+1):ℝ)^2/d := by
    let R := exteriorRectangle (row_height i) (i.2+1)
    rw [rowVector,Contact.cut_norm S hS R (Nat.succ_pos _) (row_height_lt i)
      J.hermitian J.traceless,normalizedHS_sq,R.action_herm J.hermitian,
      R.action_variance (row_height_lt i).le S.two_le J.traceless
        (J.spectrum.trace_square J.hermitian)]
    exact Contact.end_variance S.two_le hs ha
  have hw' : W+W ≤ 4*((↑(i.2+1):ℝ)+|u|)^2 := by
    have h' : i.2+1+(i.1.val+1) ≤ 2*(i.2+1) := by have := row_height_lt i; omega
    simpa only [max_self] using (Contact.weight_long (Nat.cast_nonneg (i.2+1))
      (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg (i.1.val+1))) le_rfl
      (by exact_mod_cast h') u u).1
  filter_upwards [hg,h] with k h₁ h₂
  simp_rw [norm_sub_rev (A.F _ i _)]
  refine ⟨h₁.1,h₁.2.trans_le (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _) |>.trans ?_)⟩
  change Dk k^2 * (24*π*(W+W)*‖J.rowVector i u‖^2) ≤ _
  calc
    _ ≤ Dk k^2 * (24*4*(4*((↑(i.2+1):ℝ)+|u|)^2)*(2*(↑(i.2+1):ℝ)^2/d)) := by
      have hp := Real.pi_lt_four.le
      have hp' : 0 ≤ W := zero_le_one.trans hw.width
      gcongr
    _ = 768/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2 := by rw [Nat.cast_succ]; ring
    _ ≤ _ := by gcongr; norm_num


def EdgeControl (k : ℝ) : Prop :=
  ∀ i : RowIndex d, d ≤ i.2+1 → i.1.val+1 = 1 ∨ i.1.val+1+1 = d → ∀ u : ℝ,
    (∫ z, ‖A.F (k,z) i u - 1‖^2 ∂κ k) ≤
      80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2

theorem edge_control : ∀ᵐ k ∂brillouin, A.EdgeControl k := by
  apply ae_all_iff.mpr
  intro i
  by_cases hs : d ≤ i.2+1 ∧ (i.1.val+1 = 1 ∨ i.1.val+1+1 = d)
  · let f := fun (k u : ℝ) (z : Ω) => ‖A.F (k,z) i u - 1‖^2
    let b := fun (k u : ℝ) => 80000/d*Dk k^2*((i.2:ℝ)+1)^2*((i.2:ℝ)+1+|u|)^2
    have hm (k u : ℝ) : Measurable (f k u) := by
      have hf : Measurable (fun z => A.F (k,z) i u) :=
        (A.measurable_fibre k i).comp measurable_prodMk_right
      exact (hf.sub measurable_const).norm.pow_const 2
    have hc (k : ℝ) (z : Ω) : Continuous (fun u => f k u z) := by
      have ht : Continuous (fun u : ℝ => A.F (k,z) i u) :=
        (A.phase i (k,z)).analytic.continuousOn.comp_continuous
          Complex.continuous_ofReal strip_real
      exact (ht.sub continuous_const).norm.pow _
    have hh := simultaneous_bound (μ := brillouin) (fun k => κ k) f b (fun _ => univ) hm
      (fun _ _ _ => sq_nonneg _) hc (by intro k; unfold b; fun_prop) (fun _ => isOpen_univ)
      (fun u => (A.edge_chord i hs.1 hs.2 u).mono fun _ hk _ => hk)
    exact hh.mono fun _ hk _ _ u => (hk u (mem_univ _)).2
  exact .of_forall fun _ hd ha => (hs ⟨hd,ha⟩).elim


end Continuation
end JointRows
end Kpz.Profile.Cut
