import Kpz.ThermalDefect.RectangularRoots
import Kpz.ThermalFlow.CellBuffer
import Kpz.ThermalPressure.CutFamily

/-!
# The register estimate for the rows of a rectangular site

A row at a real rapidity forgets its register after a number of sites
that is the square of its length, up to a logarithm and a fixed power
of the angle of the rapidity. This holds in both directions, for cells
of sites, at every inverse temperature.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Filter Kpz.ThermalRegister
open Kpz.ThermalRegister.Casimir (angle angle_pos angle_le_one)
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalDefect.Slots Kpz.Profile Kpz.ThermalFlow
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Kernel

section Phase
variable {α : Type} [Fintype α] [DecidableEq α] {e : ℕ}

lemma prod_scaled {A : Type} [Ring A] [Algebra ℂ A] {ι : Type} (z : ℂ) (f : ι → A) (l : List ι) :
    (l.map fun j => z • f j).prod = z^l.length • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,List.length_cons,pow_succ',
      smul_mul_smul_comm]

/-- A phase of the gate gives a phase of every sweep. -/
lemma sweep_phase {G W : Gate α e} {z : ℂ} (hz : star z * z = 1) (h : W.R = z • G.R) (r : ℕ) :
    ∃ w : ℂ, star w * w = 1 ∧ W.Ug (r:=r) = w • G.Ug (r:=r) := by
  refine ⟨z^(CurrentBound.lI r).length,by rw [star_pow,← mul_pow,hz,one_pow],?_⟩
  have he : W.Rg (r:=r) = fun j => z • G.Rg (r:=r) j := by
    funext j
    rw [Gate.Rg,Gate.Rg,h,map_smul]
  rw [Gate.Ug,he,prod_scaled]
  rfl

variable [NeZero e] (η : Bond e) (β : ℝ)

lemma weighted_phase {G W : Gate α e} {z : ℂ} (hz : star z * z = 1) (h : W.R = z • G.R) :
    weightedStep η β W = weightedStep η β G ∧ reverseWeight η β W = reverseWeight η β G := by
  have h₁ (Q : Matrix α α ℂ) (k : ℕ) : registerSweep W Q k = registerSweep G Q k := by
    obtain ⟨w,hw,he⟩ := sweep_phase hz h k
    rw [registerSweep,registerSweep,he,conjTranspose_smul,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,smul_smul,hw,one_smul]
  have h₂ (Q : Matrix α α ℂ) (k : ℕ) : rightRegister W Q k = rightRegister G Q k := by
    obtain ⟨w,hw,he⟩ := sweep_phase hz h k
    rw [rightRegister,rightRegister,he,conjTranspose_smul,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,smul_smul,mul_comm,hw,one_smul]
  constructor
  · funext k
    simp only [weightedStep,registerStep,h₁]
  funext k
  simp only [reverseWeight,reverseStep,h₂]

end Phase

lemma decay_mono {K L : ℝ} {P R s : ℕ} {f : ℕ → ℝ} (h : BufferDecay K P s f) (hK : 0 < K)
    (hs : 1 ≤ s) (hKL : K ≤ L) (hP : P ≤ R) : BufferDecay L R s f := by
  intro k
  refine (GateBounds.enlarge h hs hK hKL k).trans ?_
  have h₁ : (1:ℝ) ≤ s + ((k:ℝ)+1) := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have : (0:ℝ) ≤ s := Nat.cast_nonneg _
    linarith
  have := hK.trans_le hKL
  gcongr

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)) {m : ℕ} [NeZero m] {c : Flows}
  (hc : Periodic.width c + 1 ≤ m)

/-- The length of a row, as an integer. -/
abbrev span (i : RowIndex d) : ℕ := i.2+1

omit [NeZero m] in
/-- The gate of a row and the gate normalized at the top sector differ by a phase. -/
lemma row_phase (i : RowIndex d) (u : ℝ) :
    (cellGate (rowGate (rectangleRow hS D (register i)) u) m).R = (-Complex.I)^m •
      (cellGate (ThermalRegister.spectralGate
        ((data (register i) D hS (rank_bound i) (rank_bound site)).phases (root (register i) D)) u)
          m).R := by
  have h : (rowGate (rectangleRow hS D (register i)) u).R = (-Complex.I) •
      (ThermalRegister.spectralGate
        ((data (register i) D hS (rank_bound i) (rank_bound site)).phases
          (root (register i) D)) u).R := by
    have h₁ := Fusion.raw_labels (chart (register i) D hS (rank_bound i) (rank_bound site))
      (root (register i) D) (at_root (register i) D hS (rank_bound i) (rank_bound site)) u
    change (spectrum (register i) D hS (rank_bound i) (rank_bound site)).op
      (Fusion.rawComplex (chart (register i) D hS (rank_bound i) (rank_bound site)) u) =
        (-Complex.I) • (Complex.I • (spectrum (register i) D hS (rank_bound i)
          (rank_bound site)).op ((chart (register i) D hS (rank_bound i)
            (rank_bound site)).labels (root (register i) D) u))
    rw [h₁,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  exact (congrArg (blockGate m) h).trans (block_smul _ _)

variable (β : ℝ)

/-- **The register estimate for the rows of a rectangular site** of one height, at every real
rapidity. -/
theorem height_buffer (j : Fin (d-1)) : ∃ (K T : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ (k : ℕ) (u : ℝ),
    T ≤ ((k+1:ℕ):ℝ)*angle ((k+1:ℕ):ℝ) u^18 →
      BufferDecay (K/angle ((k+1:ℕ):ℝ) u^P) P (k+1)
        (weightedStep ((square D hS (rank_bound site)).cellEnergy hc) β
          (cellGate (rowGate (rectangleRow hS D (register (j,k))) u) m)) ∧
      BufferDecay (K/angle ((k+1:ℕ):ℝ) u^P) P (k+1)
        (reverseWeight ((square D hS (rank_bound site)).cellEnergy hc) β
          (cellGate (rowGate (rectangleRow hS D (register (j,k))) u) m)) := by
  obtain ⟨I,inst,q,t,T,l,hq,ht,hdim,h⟩ := row_absorption hS D (rank_bound site)
    (spin_positive hS D) (Nat.succ_pos j.val) (height_lt ((j,0) : RowIndex d))
  obtain ⟨S₀,hdim⟩ := eventually_atTop.mp hdim
  obtain ⟨l₂,hl⟩ := RootSteps.uniform (bondSetting (square D hS (rank_bound site))
    (spin_positive hS D) (spin_count hS)).𝔤 one_pos hq
  obtain ⟨b,H,hb,hH,hr⟩ := thermal_rate ((square D hS (rank_bound site)).cellEnergy hc) β
  obtain ⟨r,hrI⟩ : ∃ r, r = Fintype.card I := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ : ∃ C, C = ThermalRegister.cost
    ((square D hS (rank_bound site)).cellEnergy hc) β H := ⟨_,rfl⟩
  have hC₀ : 0 ≤ C := by rw [hC]; exact cost_nonneg _ _ hH.le
  obtain ⟨K,hK⟩ : ∃ K, K = max 1 (max (C*(2*t)^(2*r)) (t/b)) := ⟨_,rfl⟩
  have hK₁ : 1 ≤ K := by rw [hK]; exact le_max_left _ _
  have hK₂ : C*(2*t)^(2*r) ≤ K := by
    rw [hK]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : t/b ≤ K := by rw [hK]; exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,max T S₀,max (18*(2*r)+18) (degree (max l l₂) r),hK₁,fun k u hu => ?_⟩
  have hs₁ : 1 ≤ k+1 := by omega
  have hs₀ : (0:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast hs₁
  obtain ⟨γ,hγ⟩ : ∃ γ, γ = angle ((k+1:ℕ):ℝ) u := ⟨_,rfl⟩
  have hγ₀ : 0 < γ := by rw [hγ]; exact angle_pos hs₀ u
  have hγ₁ : γ ≤ 1 := by rw [hγ]; exact angle_le_one _ _
  rw [← hγ] at hu ⊢
  have hsize : S₀ ≤ k+1 := by
    have h₁ : (S₀:ℝ) ≤ ((k+1:ℕ):ℝ) := ((le_max_right _ _).trans hu).trans
      (mul_le_of_le_one_right hs₀.le (pow_le_one₀ hγ₀.le hγ₁))
    exact_mod_cast h₁
  have : NeZero (Module.finrank ℂ (exteriorPower (row_height ((j,k) : RowIndex d)) (k+1)).hilbert) :=
    ⟨(Fin.pos_iff_nonempty.mpr (Primitive.nonempty_index _)).ne'⟩
  obtain ⟨⟨Sec,e,hcas,⟨W⟩⟩,habs⟩ := h (k+1) (by omega) (register ((j,k) : RowIndex d))
  have hM := habs u (by rw [← hγ]; exact (le_max_left _ _).trans hu) Sec
  rw [← hγ] at hM
  have hd := hdim (k+1) hsize
  subst hrI
  let L := W.leading one_pos hq
  have hle : (((k+1:ℕ):ℝ)+1)^l₂ ≤ (((k+1:ℕ):ℝ)+1)^(max l l₂) :=
    pow_le_pow_right₀ (by linarith) (le_max_right ..)
  have hgr : GradeBounds (S:=bondSetting (square D hS (rank_bound site))
      (spin_positive hS D) (spin_count hS))
      (A:=unitScale ((register ((j,k) : RowIndex d)).aux S hS (rank_bound ((j,k) : RowIndex d))))
      Sec L.grade L.D ((((k+1:ℕ):ℝ)+1)^(max l l₂)) (Fintype.card I) := by
    refine ⟨fun i => Nat.sub_le _ _,fun i => (hl W i).1,fun i => ?_⟩
    have h₁ := (hl W i).2
    exact h₁.trans hle
  have hT : 0 < t/γ^18 := by positivity
  obtain ⟨E,hE⟩ : ∃ E, E = K/γ^(18*(2*Fintype.card I)+18) := ⟨_,rfl⟩
  have hE₀ : 0 < E := by rw [hE]; positivity
  have h₁ : C*(2*(t/γ^18))^(2*Fintype.card I) ≤ E := by
    have h₂ : C*(2*(t/γ^18))^(2*Fintype.card I) = C*(2*t)^(2*Fintype.card I)/γ^(18*(2*Fintype.card I)) := by
      rw [← mul_div_assoc,div_pow,← pow_mul,mul_div_assoc]
    rw [h₂,hE]
    exact div_le_div₀ (by linarith) hK₂ (by positivity)
      (pow_le_pow_of_le_one hγ₀.le hγ₁ (Nat.le_add_right _ _))
  have h₂ : t/γ^18/b ≤ E := by
    rw [div_right_comm,hE]
    exact div_le_div₀ (by linarith) hK₃ (by positivity)
      (pow_le_pow_of_le_one hγ₀.le hγ₁ (Nat.le_add_left _ _))
  have hfin := row_buffer (S:=bondSetting (square D hS (rank_bound site))
      (spin_positive hS D) (spin_count hS)) (m:=m) (s:=k+1) (l:=max l l₂)
    ((data (register ((j,k) : RowIndex d)) D hS (rank_bound (j,k)) (rank_bound site)).phases
      (root (register (j,k)) D)) u (hcas:=hcas) L hgr
    (ξ:=(square D hS (rank_bound site)).cellEnergy hc) (fun i => ?_) β hb hH.le hr hs₁ ?_ hT
    (by rw [← hC]; exact h₁) h₂ (hM.mono (le_of_eq (by ring)))
  · have hp : E ≤ K/γ^(max (18*(2*Fintype.card I)+18) (degree (max l l₂) (Fintype.card I))) := by
      rw [hE]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (pow_le_pow_of_le_one hγ₀.le hγ₁ (le_max_left _ _))
    have hz : star ((-Complex.I)^m) * (-Complex.I)^m = 1 := by
      rw [star_pow,← mul_pow]
      simp
    obtain ⟨e₁,e₂⟩ := weighted_phase ((square D hS (rank_bound site)).cellEnergy hc) β hz
      (row_phase hS D (m:=m) (j,k) u)
    rw [e₁,e₂]
    exact ⟨decay_mono hfin.1 hE₀ hs₁ hp (le_max_right _ _),
      decay_mono hfin.2 hE₀ hs₁ hp (le_max_right _ _)⟩
  · have h₃ := (square D hS (rank_bound site)).cell_conservation hc (Pi.single i 1)
    rwa [Rep.act_single] at h₃
  · exact hd.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))

end Kpz.ThermalPressure.Kernel
