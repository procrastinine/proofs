import Kpz.ThermalCorrected.MeanLocal
import Kpz.ThermalCorrected.WordSpin
import Kpz.ThermalCorrected.StageWaves

/-!
# The averaged current of a chain with two end interactions

The thermal average of a current far from both ends depends only on the bonds near it. A wave of such averages can therefore be replaced by the wave of the local averages,
which the average over the words of the registers uses.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d]

/-- The sites near the two ends of a chain. -/
def endsSites (n m : ℕ) : Finset (Fin (n+1)) := between (n+1) 0 m ∪ between (n+1) (n+1-m) (n+1)

/-- Interactions at both ends do not change the average of an operator on two sites far from the ends, up to an exponentially small error. -/
theorem average_ends (η : Bond d) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n x R : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {V : Joint α d (n+1)} {X₀ : Obs d (n+1)}, OnSites (endsSites n m) V → ‖V‖ ≤ B → OnSites (between (n+1) x (x+2)) (siteHom α _ X₀) → m+2*R+2 ≤ x → x+2*R+4+m ≤ n+1 →
      ‖imagAverage (cutEnergy η α V) β (siteHom α _ X₀)-imagAverage (siteHom α _ (bondEnergy η (around n x R))) β (siteHom α _ X₀)‖ ≤ C*‖siteHom α (Cfg d (n+1)) X₀‖*(1/q)^R := by
  obtain ⟨C,hC,h⟩ := imaginary_far η β B (2*(m+1)) (2+2) hq
  refine ⟨C,hC,fun {n x R α} _ _ _ {V X₀} hV hB hX h₁ h₂ => ?_⟩
  refine imagAverage_difference _ _ β _ fun t ht => ?_
  refine h ((interval_growth (n:=n) 0 m).union (interval_growth (n+1-m) (n+1))) ?_ hV hB hX t ht R fun j hj => ?_
  · refine (card_union_le _ _).trans ?_
    have k₁ := bondsNear_card (n:=n) 0 m
    have k₂ := bondsNear_card (n:=n) (n+1-m) (n+1)
    omega
  · have hj' : j ∈ Growth.region (bondsNear n 0 m) (between (n+1) 0 m) R ∨ j ∈ Growth.region (bondsNear n (n+1-m) (n+1)) (between (n+1) (n+1-m) (n+1)) R := by
      rcases mem_union.mp hj with hj | hj
      · rcases mem_union.mp hj with hj | hj
        · exact .inl (mem_union_left _ hj)
        · exact .inr (mem_union_left _ hj)
      · obtain ⟨b,hb,hh⟩ := mem_touched.mp hj
        rcases mem_union.mp hb with hb | hb
        · exact .inl (mem_union_right _ (mem_touched.mpr ⟨b,hb,hh⟩))
        · exact .inr (mem_union_right _ (mem_touched.mpr ⟨b,hb,hh⟩))
    rcases hj' with hj | hj
    · have k := mem_between.mp (region_between _ _ _ hj)
      rw [mem_between]
      omega
    · have k := mem_between.mp (region_between _ _ _ hj)
      rw [mem_between]
      have := j.isLt
      omega

/-- One component of a spin `1/2`, as an operator on a chain with one site. -/
def component (a : Fin 3) : Mat (Cfg 2 1) := loc 0 (HalfSpin.basis a)

theorem component_apply (a : Fin 3) (i l : Fin 2) : component a (fun _ => l) (fun _ => i) = HalfSpin.basis a l i := by
  rw [component,loc_apply,if_pos]
  funext x
  rw [Subsingleton.elim x 0,Function.update_self]

theorem component_norm (a : Fin 3) (i l : Fin 2) : ‖component a (fun _ => l) (fun _ => i)‖ ≤ 1 := by
  rw [component_apply]
  fin_cases a <;> fin_cases i <;> fin_cases l <;> norm_num [HalfSpin.basis,HalfSpin.sigma]

/-- The components are eigenvectors of the total spin squared. -/
theorem component_lap (a : Fin 3) : physicalLap (Laurent.generators HalfSpin.doublet 1) (component a) = ((4:ℝ):ℂ)•component a := by
  have h₁ (b : Fin 3) : Laurent.generators HalfSpin.doublet 1 b = loc 0 (HalfSpin.doublet.T b) := by
    rw [Laurent.generators,Block.sumSpin,Fin.sum_univ_one]
  have h₂ : ∑ b, (HalfSpin.doublet.T b*(HalfSpin.doublet.T b*HalfSpin.basis a-HalfSpin.basis a*HalfSpin.doublet.T b)-
      (HalfSpin.doublet.T b*HalfSpin.basis a-HalfSpin.basis a*HalfSpin.doublet.T b)*HalfSpin.doublet.T b) = ((4:ℝ):ℂ)•HalfSpin.basis a := by
    have k (b : Fin 3) (X : Mat (Fin 2)) : HalfSpin.doublet.T b*(HalfSpin.doublet.T b*X-X*HalfSpin.doublet.T b)-(HalfSpin.doublet.T b*X-X*HalfSpin.doublet.T b)*HalfSpin.doublet.T b =
        (2:ℂ)•(HalfSpin.basis b*(HalfSpin.basis b*X-X*HalfSpin.basis b)-(HalfSpin.basis b*X-X*HalfSpin.basis b)*HalfSpin.basis b) := by
      rw [HalfSpin.doublet_letter,← HalfSpin.sqrt_two]
      simp only [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul]
    simp only [k,Fin.sum_univ_three]
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [HalfSpin.basis,HalfSpin.sigma,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> norm_num
  have h₃ (X Y : Mat (Fin 2)) : (loc 0 X-loc 0 Y : Mat (Cfg 2 1)) = loc 0 (X-Y) := ((locL (0 : Fin 1)).map_sub X Y).symm
  unfold physicalLap component
  simp only [h₁,loc_mul_loc,h₃]
  have h₄ := congrArg (locL (0 : Fin 1)) h₂
  rw [map_sum,map_smul] at h₄
  exact h₄

section Component
variable (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ) {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} (V : Network HalfSpin.rows)

/-- The sum over the entries of a component is the component of the averaged current. -/
theorem component_flow (a : Fin 3) (n c r : ℕ) :
    carried (R.amplitude V (component a) []) (cutFlow η ξ S β Ω n c r) =
      imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n c r))) β (siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) c a)) := by
  rw [← imagAverage_hom]
  change _ = siteHom Ω (Cfg d (n+1)) (meanFlow η ξ S β (around n c r) c a)
  have h (i l : Fin 2) : auxHom Ω (Cfg d (n+1)) (R.amplitude V (component a) [] i l)*cutFlow η ξ S β Ω n c r i l =
      siteHom Ω (Cfg d (n+1)) (HalfSpin.basis a l i•Rotor.pauli (meanFlow η ξ S β (around n c r) c) i l) := by
    rw [Registers.amplitude_nil,component_apply,map_smul,map_one,smul_mul_assoc,one_mul,cutFlow,map_smul]
  simp only [carried,h]
  simp only [← map_sum]
  congr 1
  rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  fin_cases a <;> simp [HalfSpin.basis,HalfSpin.sigma,Rotor.pauli] <;> first | module | (match_scalars <;> ring_nf <;> norm_num [Complex.I_sq])

end Component

set_option maxHeartbeats 800000 in
/-- The wave of the averaged currents, carried through the registers and averaged over the words, is the wave of the local averages. -/
theorem words_average (η ξ : Bond d) (S : Cartesian (One d)) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧ ∀ {n r N : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {κ : Type} [Fintype κ] {p : κ → ℝ} (_ : ∀ j, 0 ≤ p j) (_ : ∑ j, p j = 1) {U V : κ → Joint Ω d (n+1)}, (∀ j, U j*(U j)ᴴ = 1) → (∀ j, OnSites (endsSites n m) (V j)) →
      (∀ j, ‖V j‖ ≤ B) → ∀ {c : ℕ → ℕ}, (∀ x < N, m+2*r+2 ≤ c x ∧ c x+2*r+4+m ≤ n+1) → ∀ (a : Fin 3) (k : ℝ),
        ‖∑ j, (p j:ℂ)•turnBy (U j)ᴴ (imagAverage (cutEnergy η Ω (V j)) β (plane k N fun x => siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (c x) a)))-
          plane k N (fun x => ∑ j, (p j:ℂ)•turnBy (U j)ᴴ (imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (c x) a))))‖ ≤
        N*(C*(1/q)^r) := by
  obtain ⟨C,hC,h⟩ := average_ends η β B m hq
  let D := ∑ a, ‖ξ.jcur2 (S a)‖
  have hD : 0 ≤ D := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C*(D+1),by positivity,fun {n r N Ω} _ _ _ {κ} _ {p} hp hs {U V} hU hV hB {c} hc a k => ?_⟩
  have hq₀ : 0 < q := by linarith
  let J (x : ℕ) : Joint Ω d (n+1) := siteHom Ω (Cfg d (n+1)) (flow ξ S (n+1) (c x) a)
  let A (x : ℕ) (j : κ) : Joint Ω d (n+1) := imagAverage (cutEnergy η Ω (V j)) β (J x)-imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (J x)
  have hA (x : ℕ) (hx : x < N) (j : κ) : ‖A x j‖ ≤ C*(D+1)*(1/q)^r := by
    obtain ⟨h₁,h₂⟩ := hc x hx
    have hcn : c x+2 ≤ n+1 := by omega
    have k₁ : ‖J x‖ ≤ D := (NonUnitalStarAlgHom.norm_apply_le (Laurent.siteStar Ω (Cfg d (n+1))) _).trans ((Experiment.norm_padL_le hcn 0 _).trans (single_le_sum (f:=fun a => ‖ξ.jcur2 (S a)‖) (fun _ _ => norm_nonneg _) (mem_univ a)))
    have k₂ : OnSites (between (n+1) (c x) (c x+2)) (J x) := by
      rw [physical_iff]
      intro j hj
      rw [mem_between] at hj
      exact pad_site_outside j (by omega) _
    refine (h (hV j) (hB j) k₂ h₁ h₂).trans ?_
    gcongr
    linarith
  have h₁ : ∑ j, (p j:ℂ)•turnBy (U j)ᴴ (imagAverage (cutEnergy η Ω (V j)) β (plane k N J))-
      plane k N (fun x => ∑ j, (p j:ℂ)•turnBy (U j)ᴴ (imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (J x))) =
      ∑ x ∈ range N, ph k (x:ℕ)•∑ j, (p j:ℂ)•turnBy (U j)ᴴ (A x j) := by
    have e (j : κ) (x : ℕ) : turnBy (U j)ᴴ (ph k x•imagAverage (cutEnergy η Ω (V j)) β (J x)) = ph k x•turnBy (U j)ᴴ (imagAverage (cutEnergy η Ω (V j)) β (J x)) := by
      rw [turnBy,turnBy,Matrix.mul_smul,Matrix.smul_mul]
    have e' (j : κ) (x : ℕ) : turnBy (U j)ᴴ (A x j) = turnBy (U j)ᴴ (imagAverage (cutEnergy η Ω (V j)) β (J x))-
        turnBy (U j)ᴴ (imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (J x)) := turnBy_sub _ _ _
    simp only [plane,map_sum,map_smul,turnBy_sum,e,e',smul_sub,sum_sub_distrib,smul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => smul_comm _ _ _
  change ‖_-plane k N (fun x => ∑ j, (p j:ℂ)•turnBy (U j)ᴴ (imagAverage (siteHom Ω (Cfg d (n+1)) (bondEnergy η (around n (c x) r))) β (J x)))‖ ≤ _
  rw [h₁]
  refine (norm_sum_le_of_le _ (f:=fun x : ℕ => ph k x•∑ j, (p j:ℂ)•turnBy (U j)ᴴ (A x j)) (n:=fun _ => C*(D+1)*(1/q)^r) fun x hx => ?_).trans ?_
  · rw [norm_smul,norm_ph,one_mul]
    refine (norm_sum_le_of_le _ (n:=fun j => p j*(C*(D+1)*(1/q)^r)) fun j _ => ?_).trans ?_
    · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hp j)]
      refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (turnBy_norm_eq ?_ _) (hA x (mem_range.mp hx) j)) (hp j)
      rw [conjTranspose_conjTranspose]
      exact hU j
    · rw [← sum_mul,hs,one_mul]
  · rw [sum_const,card_range,nsmul_eq_mul]

end Kpz.ThermalCorrected
