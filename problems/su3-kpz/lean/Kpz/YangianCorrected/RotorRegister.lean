import Kpz.YangianCorrected.RotorFit

/-!
# One register follows its rotor

For a fixed window the matrix of one large register is, on every string of the
atlas, close to a number times the ordered product of the gates. The gates are
the values of the rotor of the register, up to a common normalization.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings Phase
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor

/-- The size of the rotor in terms of the rapidity parameter. -/
theorem length_size {s : ℕ} (hs : 0 < s) {z : ℝ} (hz : 0 < z) : Rotor.length (s/z) s = s/z*Phase.size s z := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [Rotor.length,Phase.size,← Real.sqrt_sq (show (0:ℝ) ≤ s/z by positivity),← Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show (0:ℝ) ≤ s/z by positivity)]
  congr 1
  field_simp

/-- The gate is the value of the rotor times the common size. -/
theorem gate_single {s : ℕ} (hs : 0 < s) {z : ℝ} (hz : 0 < z) (u : ℂ) : Gate.gate s u z =
    ((Phase.size s z:ℝ):ℂ)•flatten ((single (s/z) s).at' (Complex.I*u/2)) := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hp : (0:ℝ) < Phase.size s z := by
    rw [Phase.size]
    exact Real.sqrt_pos.mpr (by positivity)
  have hp' : ((Phase.size s z:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : (1:Block (Mat (SymIdx 2 s)))+(z:ℂ)•Rotor.direction s u =
      ((Phase.size s z:ℝ):ℂ)•(single (s/z) s).at' (Complex.I*u/2) := by
    rw [single_at,length_size hs hz,Rotor.direction,Rotor.gate]
    push_cast
    match_scalars <;> field_simp <;> ring
  have h' := congrArg flatten h
  rw [map_add,map_one,map_smul,map_smul] at h'
  exact h'

end Rotor

/-- A product of numbers close to one. -/
theorem prod_near_one {ι : Type*} (l : List ι) (f : ι → ℂ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i ∈ l, ‖f i-1‖ ≤ a) :
    ‖(l.map f).prod-1‖ ≤ Real.exp (l.length*a)-1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h₁ := h i List.mem_cons_self
    have h₂ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have h₃ : ‖f i‖ ≤ Real.exp a := by
      have := norm_le_norm_sub_add (f i) 1
      rw [norm_one] at this
      linarith [Real.add_one_le_exp a]
    have he : (List.map f (i::l)).prod-1 = f i*((l.map f).prod-1)+(f i-1) := by
      rw [List.map_cons,List.prod_cons]
      ring
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h₄ := mul_le_mul h₃ h₂ (norm_nonneg _) (Real.exp_nonneg _)
    linarith [Real.add_one_le_exp a]

variable {ω : Type} [Fintype ω] [DecidableEq ω] [Nonempty ω] {S J : Triple (Mat ω)}

/-- The matrix of one large register follows the rotor of the register. -/
theorem register_follows (W : StringAtlas S J) {M : ℕ → Block (Mat ω)} (hm : Solution S J M) (p : ℕ)
    (hp : 1 ≤ p) {z₀ : ℝ} (hz₀ : 0 < z₀) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop,
    ∀ z : ℝ, z₀ ≤ z → z ≤ 1/2 → ∀ U : PairM (SymIdx 2 s) ω, ‖U‖ ≤ 1 → ‖U-trial M p s z‖ ≤ B/(s:ℝ)^p →
      W.Follows (Rotor.single (s/z) s) C (C/(s:ℝ)^p) U := by
  have h₁ (e : W.atlas.E) := string_gates (W.sites e) (W.nodup e) p
  choose C₁ hC₁ h₁ using h₁
  have h₂ (e : W.atlas.E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ a ∈ W.sites e, ∀ z : ℝ, |z| ≤ 1/2 →
      ‖Phase.phase p s a.2.2 z*Phase.size s z-1‖ ≤ C/s := by
    induction W.sites e with
    | nil => exact ⟨0,le_rfl,Eventually.of_forall fun s a ha => absurd ha List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨K₁,hK₁,e₁⟩ := ih
      obtain ⟨K₂,hK₂,e₂⟩ := phase_near a.2.2 p hp
      refine ⟨K₁+K₂,by positivity,?_⟩
      filter_upwards [e₁,e₂] with s a₁ a₂ b hb z hz
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (a₂ z hz).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg s))
      · exact (a₁ b hb z hz).trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg s))
  choose C₂ hC₂ h₂ using h₂
  let A := ∑ e, (W.sites e).length*C₂ e*(2/z₀)
  let D := ∑ e, ‖W.q e‖*(B+C₁ e)
  have hA (e : W.atlas.E) : (W.sites e).length*C₂ e*(2/z₀) ≤ A :=
    Finset.single_le_sum (f:=fun e => (W.sites e).length*C₂ e*(2/z₀))
      (fun e _ => by have := hC₂ e; positivity) (mem_univ e)
  have hD (e : W.atlas.E) : ‖W.q e‖*(B+C₁ e) ≤ D :=
    Finset.single_le_sum (f:=fun e => ‖W.q e‖*(B+C₁ e))
      (fun e _ => by have := hC₁ e; positivity) (mem_univ e)
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun e _ => by have := hC₂ e; positivity
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun e _ => by have := hC₁ e; positivity
  refine ⟨A+D,by positivity,?_⟩
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂,Gate.eventually_large 0] with s e₁ e₂ hs z hz hz' U hU hUt
  have hz₁ : 0 < z := hz₀.trans_le hz
  have hzn : ‖(z:ℂ)‖ ≤ 1/2 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz₁]
  have hza : |z| ≤ 1/2 := by rwa [abs_of_pos hz₁]
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs.pos
  have hsz : 0 < Phase.size s z := Real.sqrt_pos.mpr (by positivity)
  have hsz₂ : Phase.size s z ≤ 2 := by
    have := size_le hs (z:=z) (hza.trans (by norm_num))
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsz] at this
  let δ := (Rotor.length (s/z) s)⁻¹
  have hl : Rotor.length (s/z) s = s/z*Phase.size s z := Rotor.length_size hs.pos hz₁
  have hδ : 0 < δ := inv_pos.mpr (by rw [hl]; positivity)
  have hsδ : (s:ℝ)⁻¹ ≤ 2/z₀*δ := by
    simp only [δ]
    rw [hl]
    have h₃ : 2/z₀*(s/z*Phase.size s z)⁻¹ = (2/Phase.size s z)*(z/z₀)*(s:ℝ)⁻¹ := by field_simp
    rw [h₃]
    have h₄ : 1 ≤ 2/Phase.size s z := (one_le_div hsz).mpr hsz₂
    have h₅ : 1 ≤ z/z₀ := (one_le_div hz₀).mpr hz
    nlinarith [inv_pos.mpr hs₀,mul_le_mul h₄ h₅ zero_le_one (by positivity)]
  refine ⟨hU,fun e => ?_⟩
  let l := W.sites e
  let φ := (l.map fun a => Phase.phase p s a.2.2 z*Phase.size s z).prod
  refine ⟨φ,?_,?_⟩
  · refine (prod_near_one l (fun a => Phase.phase p s a.2.2 z*Phase.size s z) (a:=C₂ e/s)
      (by have := hC₂ e; positivity) fun a ha => e₂ e a ha z hza).trans ?_
    refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) _
    have hC := hC₂ e
    calc (l.length:ℝ)*(C₂ e/s) = l.length*C₂ e*(s:ℝ)⁻¹ := by ring
      _ ≤ l.length*C₂ e*(2/z₀*δ) := by gcongr
      _ = l.length*C₂ e*(2/z₀)*δ := by ring
      _ ≤ A*δ := by gcongr; exact hA e
      _ ≤ (A+D)*δ := by gcongr; linarith
  · have hg : along (gateAt s (z:ℂ)) l = (l.map fun _ => ((Phase.size s z:ℝ):ℂ)).prod•(Rotor.single (s/z) s).ribbon l := by
      rw [Rotor.ribbon,← along_smul (fun _ => ((Phase.size s z:ℝ):ℂ))]
      congr 1
      funext i u
      rw [gateAt,Rotor.gate_single hs.pos hz₁,map_smul]
    have hφ : φ = (l.map fun a => Phase.phase p s a.2.2 z).prod*(l.map fun _ => ((Phase.size s z:ℝ):ℂ)).prod :=
      List.prod_map_mul
    have ht : trial M p s z*((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e) =
        ((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e)*trial (whole l) p s z :=
      trial_slide (fun n a b => hm.rectangular (solution_string (W.nodup e)) (W.spin e) (W.level e) n a b) p s z
    have hd : U*((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e)-φ•(((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e)*(Rotor.single (s/z) s).ribbon l) =
        (U-trial M p s z)*((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e)+((1 : Mat (SymIdx 2 s)) ⊗ₖ W.q e)*
          (trial (whole l) p s z-(l.map fun a => Phase.phase p s a.2.2 z).prod•along (gateAt s (z:ℂ)) l) := by
      rw [hg,hφ,Matrix.sub_mul,Matrix.mul_sub,ht,smul_smul,Matrix.mul_smul]
      abel
    rw [hd]
    have hq := norm_constant (σ:=SymIdx 2 s) (W.q e)
    have hp₀ : (0:ℝ) < (s:ℝ)^p := by positivity
    have hC := hC₁ e
    calc _ ≤ B/(s:ℝ)^p*‖W.q e‖+‖W.q e‖*(C₁ e/(s:ℝ)^p) := by
          refine (norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans ?_) ((Matrix.l2_opNorm_mul _ _).trans ?_))
          · exact mul_le_mul hUt hq (norm_nonneg _) (by positivity)
          · exact mul_le_mul hq (e₁ e z hzn) (norm_nonneg _) (norm_nonneg _)
      _ = ‖W.q e‖*(B+C₁ e)/(s:ℝ)^p := by ring
      _ ≤ (A+D)/(s:ℝ)^p := div_le_div_of_nonneg_right ((hD e).trans (by linarith)) hp₀.le
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by have := W.weight_total; positivity))

end Kpz.Yangian.Corrected
