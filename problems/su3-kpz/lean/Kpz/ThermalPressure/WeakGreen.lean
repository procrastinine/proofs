import Kpz.ThermalPressure.WeakRim
import Kpz.ThermalPressure.AxisBound

/-!
# The linear Green identity with a contact term
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

/-- After a shift up and down the regular part is the sum over horizontal
and vertical neighbors. A singular part can persist at one rectangle. -/
def WeakGreen (site : RowIndex d) (F G : Family d) (D : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ i, WeakRim (F i) ((hor (F-G) + ver G) i) (if i = site then D else 0)

namespace WeakGreen

lemma smooth (h : WeakGreen site F G D) : SmoothAxis F :=
  fun i u => (h i).strip u (by norm_num)

lemma add (h : WeakGreen site F G D) (g : WeakGreen site M X E) :
    WeakGreen site (F+M) (G+X) (D+E) := by
  intro i
  rw [add_sub_add_comm,hor_add,ver_add,add_add_add_comm (hor (F-G))]
  simp only [Pi.add_apply]
  convert (h i).add (g i) using 1
  split <;> simp

lemma smul (h : WeakGreen site F G D) (c : ℂ) :
    WeakGreen site (c • F) (c • G) (c • D) := by
  have hp (F : Family d) : hor (c • F) = c • hor F := by
    funext i z
    simp [hor,Finset.mul_sum]
  have hq (F : Family d) : ver (c • F) = c • ver F := by
    funext i z
    simp [ver,Finset.mul_sum]
  intro i
  rw [←smul_sub,hp,hq,←smul_add]
  convert (h i).smul c using 1
  split <;> simp

lemma sum {ι : Type} (s : Finset ι) (f g : ι → Family d) (D : ι → (ℝ → ℂ) → ℂ)
    (h : ∀ a ∈ s, WeakGreen site (f a) (g a) (D a)) :
    WeakGreen site (∑ a ∈ s, f a) (∑ a ∈ s, g a) (∑ a ∈ s, D a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    have h0 : (hor (0-0) + ver 0 : Family d) i = 0 := by
      funext z
      simp [hor,ver]
    simpa only [Finset.sum_empty,h0,ite_self,Pi.zero_apply] using WeakRim.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma derive (h : WeakGreen site F G D) (hg : SmoothAxis G) :
    WeakGreen site (species F 1) (species G 1) (fun φ => -D (deriv φ)) := by
  intro i
  let R := hor (F-G) + ver G
  let S := hor (species F 1-species G 1) + ver (species G 1)
  have ha (x : ℝ) : HasDerivAt (R i) (S i x) x := by
    have hu (j : RowIndex d) : HasDerivAt (F j) (species F 1 j x) x :=
      by simpa only [species,iteratedDeriv_one] using (h.smooth j x).differentiableAt.hasDerivAt
    have hv (j : RowIndex d) : HasDerivAt (G j) (species G 1 j x) x :=
      by simpa only [species,iteratedDeriv_one] using (hg j x).differentiableAt.hasDerivAt
    exact (HasDerivAt.fun_sum (u:=H i) fun j _ => (hu j).sub (hv j)).add
      (HasDerivAt.fun_sum (u:=V i) fun j _ => hv j)
  have he : ∀ x : ℝ, AnalyticAt ℂ (S i) x := by
    intro x
    exact (Finset.analyticAt_fun_sum (H i) fun j _ => ((h.smooth.jet 1) j x).sub
      (hg.jet 1 j x)).add (Finset.analyticAt_fun_sum (V i) fun j _ => hg.jet 1 j x)
  have hc (φ : ℝ → ℂ) : axisPairing φ (deriv (R i)) = axisPairing φ (S i) :=
    integral_congr_ae <| Eventually.of_forall fun x => congrArg (φ x * ·) (ha x).deriv
  have hd : (fun φ => -(if i = site then D else 0) (deriv φ)) =
      (if i = site then (fun φ => -D (deriv φ)) else 0) := by
    split
    · rfl
    · funext φ;simp
  have hd' : species F 1 i = deriv (F i) := by simp [species]
  rw [hd',←hd]
  refine ⟨(h i).differentiated.strip,he,fun φ hφ hφc => ?_⟩
  change Tendsto _ _ (𝓝 (axisPairing φ (S i) + _))
  rw [←hc]
  exact (h i).differentiated.tendsto φ hφ hφc


lemma prior_higher (h : WeakGreen site F (priorWeight*F) D) (j : ℕ) :
    WeakGreen site (species F j) (priorWeight * species F j)
      (fun φ => (-1:ℂ)^j * D (iteratedDeriv j φ)) := by
  induction j with
  | zero => simpa [show species F 0 = F by funext i;simp [species]] using h
  | succ j ih =>
    have he : (fun φ => (-1:ℂ)^(j+1) * D (iteratedDeriv (j+1) φ)) =
        fun φ => -((-1:ℂ)^j * D (iteratedDeriv j (deriv φ))) := by
      funext φ
      rw [iteratedDeriv_succ',pow_succ]
      ring
    have ha : SmoothAxis (priorWeight*species F j) :=
      fun i x => analyticAt_const.mul (ih.smooth i x)
    have hd := ih.derive ha
    rw [he]
    have hf : species (species F j) 1 = species F (j+1) := by
      funext i
      simp [species,iteratedDeriv_succ]
    rw [hf] at hd
    have hg : species (priorWeight*species F j) 1 = priorWeight * species F (j+1) := by
      rw [←hf]
      funext i x
      simp only [species,iteratedDeriv_one,Pi.mul_apply,priorWeight]
      exact deriv_const_mul_field (base i : ℂ)
    rw [hg] at hd
    exact hd

lemma flow (h : WeakGreen site F (priorWeight*F) D) (c : Flows) :
    WeakGreen site (rationalSource F c) (priorWeight * rationalSource F c)
      (fun φ => ∑ j ∈ c.support, (c j:ℂ) * D (iteratedDeriv j φ)) := by
  rw [rationalSource,Finset.mul_sum]
  have he : (fun φ => ∑ j ∈ c.support, (c j:ℂ) * D (iteratedDeriv j φ)) =
      ∑ j ∈ c.support, ((c j:ℂ)*(-1)^j) • (fun φ => (-1:ℂ)^j * D (iteratedDeriv j φ)) := by
    funext φ
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc,←mul_assoc ((-1:ℂ)^j),←mul_pow]
    simp
  rw [he]
  apply WeakGreen.sum
  intro j _
  rw [mul_smul_comm]
  exact (h.prior_higher j).smul _

end WeakGreen

end Kpz.ThermalPressure
