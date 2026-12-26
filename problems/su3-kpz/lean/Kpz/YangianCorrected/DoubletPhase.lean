import Kpz.YangianCorrected.WindowTrial
import Kpz.Profile.ScatterBlockNorm

/-!
# The numerical factor of the doublet

The register matrix of a doublet is the gate times a function with values in
the numbers. Two doublets contain an invariant vector if their rapidities
differ by two. On this vector the product of the two matrices is one, which
determines the numerical factor up to the inverse of the register size.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Axis Gate Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Phase

/-- The register matrix of one doublet. -/
abbrev single (p s : ℕ) (u z : ℂ) : PairM (SymIdx 2 s) (Fin 2) :=
  trial (Fundamental.series (T : Triple (Block ℂ)) (u•T)) p s z

/-- One diagonal entry of an operator. -/
def corner {β : Type} [Fintype β] [DecidableEq β] (b : β) : Mat β →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ b b)

theorem corner_norm {β : Type} [Fintype β] [DecidableEq β] (b : β) : ‖corner b‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by
    haveI : Nonempty β := ⟨b⟩
    rw [one_mul]
    exact Kpz.Profile.Scatter.norm_coefficient X b b

theorem corner_one {β : Type} [Fintype β] [DecidableEq β] (b : β) : corner b 1 = 1 :=
  Matrix.one_apply_eq b

/-- An index of the register and the doublet. -/
def first (s : ℕ) : SymIdx 2 s × Fin 2 := Classical.arbitrary _

/-- The factor between the register matrix of a doublet and its gate. -/
def phase (p s : ℕ) (u z : ℂ) : ℂ := corner (first s) (inverse s u z*single p s u z)

theorem single_phase (u : ℂ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, phase p s u 0 = 1 ∧
    DifferentiableOn ℂ (phase p s u) (Metric.ball 0 1) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ‖phase p s u z‖ ≤ C) ∧
    ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖single p s u z-phase p s u z•gate s u z‖ ≤ C/(s:ℝ)^p := by
  obtain ⟨K,hK,h⟩ := regular_trial (doublet_solution u) p
  refine ⟨2*(2*(5*K)),by positivity,?_⟩
  filter_upwards [h,eventually_large u] with s hr hl
  obtain ⟨c,-,hc⟩ := Rotor.formal_doublet hl.pos u (doublet_solution u)
  have hj := hr.jet
  rw [hc] at hj
  have h := Jet.scalar_factor hl.pos hr.differentiable hl.inverse_differentiable hr.bound
    (fun z hz => hl.inverse_le hz) (fun z hz => hl.gate_le hz)
    (fun z hz => (inverse_mul hl.pos (hl.factor_ne hz)).1)
    (fun z hz => (inverse_mul hl.pos (hl.factor_ne hz)).2) hj
    (gate_jet (Doublet.order_pos p s) s u) hr.initial (by rw [gate,zero_smul,add_zero])
    (corner (first s)) (corner_norm _) (corner_one _)
  refine ⟨h.1,(corner (first s)).differentiable.comp_differentiableOn
    (hl.inverse_differentiable.mul hr.differentiable),fun z hz => ?_,h.2⟩
  have h₁ := (corner (first s)).le_of_opNorm_le (corner_norm _) (inverse s u z*single p s u z)
  have h₂ := (norm_mul_le (inverse s u z) (single p s u z)).trans
    (mul_le_mul (hl.inverse_le hz) (hr.bound z hz) (norm_nonneg _) (by norm_num))
  rw [one_mul] at h₁
  exact (h₁.trans h₂).trans (by linarith)

/-- Changing the rapidity changes the factor by the inverse of the register size. -/
theorem phase_difference (u v : ℂ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ z : ℂ, ‖z‖ < 1 →
    ‖phase p s u z-phase p s v z‖ ≤ C/s := by
  obtain ⟨K,hK,h⟩ := regular_trial (doublet_solution u) p
  obtain ⟨D,hD,h'⟩ := trial_difference (doublet_solution u) (doublet_solution v) p
  refine ⟨5*(‖v-u‖*5)*K+5*D,by positivity,?_⟩
  filter_upwards [h,h',eventually_large u,eventually_large v] with s hr hd hu hv z hz
  have hs : (0:ℝ) < s := by exact_mod_cast hu.pos
  have hg : gate s v z-gate s u z = (z*((s:ℂ)⁻¹*Complex.I*((v-u)/2)))•1 := by
    rw [gate,gate,rate,rate,Rotor.direction,Rotor.direction,map_smul,map_smul,map_add,map_add,
      map_smul,map_smul,map_one]
    module
  have hg' : ‖gate s v z-gate s u z‖ ≤ ‖v-u‖/s := by
    rw [hg,norm_smul,norm_one,mul_one,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
      Complex.norm_I,mul_one,norm_div,Complex.norm_ofNat]
    calc _ ≤ 1*((s:ℝ)⁻¹*(‖v-u‖/2)) := by gcongr
      _ = ‖v-u‖/s/2 := by ring
      _ ≤ _ := half_le_self (by positivity)
  have hi : inverse s u z-inverse s v z = inverse s u z*(gate s v z-gate s u z)*inverse s v z := by
    rw [mul_sub,sub_mul,mul_assoc,(inverse_mul hv.pos (hv.factor_ne hz)).2,
      (inverse_mul hu.pos (hu.factor_ne hz)).1,mul_one,one_mul]
  have he : inverse s u z*single p s u z-inverse s v z*single p s v z =
      (inverse s u z*(gate s v z-gate s u z)*inverse s v z)*single p s u z+
        inverse s v z*(single p s u z-single p s v z) := by
    rw [← hi]
    noncomm_ring
  rw [phase,phase,← map_sub,he]
  refine ((corner (first s)).le_of_opNorm_le (corner_norm _) _).trans ?_
  rw [one_mul]
  have h₁ : ‖inverse s u z*(gate s v z-gate s u z)*inverse s v z‖ ≤ 5*(‖v-u‖/s)*5 := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) (hv.inverse_le hz)
      (norm_nonneg _) (by positivity))
    exact mul_le_mul (hu.inverse_le hz) hg' (norm_nonneg _) (by norm_num)
  calc _ ≤ 5*(‖v-u‖/s)*5*K+5*(D/s) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_mul_le _ _).trans (mul_le_mul h₁ (hr.bound z hz) (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul (hv.inverse_le hz) (hd z hz.le) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The invariant vector of two doublets, as a map from the trivial window. -/
def pairing : Matrix (Fin 2 → Fin 2) (Fin 0 → Fin 2) ℂ := Matrix.of fun x _ => Spin.singlet x

/-- A vector of two doublets as a two by two matrix. -/
def vector (V : Block ℂ) : Matrix (Fin 2 → Fin 2) (Fin 0 → Fin 2) ℂ := Matrix.of fun x _ => V (x 0) (x 1)

theorem place_first (X V : Block ℂ) : (Strings.place 0 X : Mat (Fin 2 → Fin 2))*vector V = vector (X*V) := by
  ext y e
  change ∑ x, Spin.site 0 X y x*V (x 0) (x 1) = (X*V) (y 0) (y 1)
  simp only [Spin.sum_two,Spin.site,Spin.tensor,Matrix.of_apply,Fin.prod_univ_two,Matrix.mul_apply,Fin.sum_univ_two]
  generalize y 0 = i
  generalize y 1 = j
  fin_cases i <;> fin_cases j <;> simp [Pi.mulSingle_eq_of_ne]

theorem place_second (Y V : Block ℂ) : (Strings.place 1 Y : Mat (Fin 2 → Fin 2))*vector V = vector (V*Yᵀ) := by
  ext y e
  change ∑ x, Spin.site 1 Y y x*V (x 0) (x 1) = (V*Yᵀ) (y 0) (y 1)
  simp only [Spin.sum_two,Spin.site,Spin.tensor,Matrix.of_apply,Fin.prod_univ_two,Matrix.mul_apply,
    Fin.sum_univ_two,Matrix.transpose_apply]
  generalize y 0 = i
  generalize y 1 = j
  fin_cases i <;> fin_cases j <;> simp [Pi.mulSingle_eq_of_ne] <;> ring

theorem pairing_vector : pairing = vector !![0,1;-1,0] := rfl

theorem vector_add (V W : Block ℂ) : vector (V+W) = vector V+vector W := rfl

/-- The rapidities u and u-2 have an invariant vector. -/
theorem pairing_invariant (u : ℂ) (i : Axis) :
    spins [((0 : Fin 2),true,u),(1,true,u-2)] i*pairing = 0 ∧
    levels [((0 : Fin 2),true,u),(1,true,u-2)] i*pairing = 0 := by
  have h₀ : vector 0 = 0 := rfl
  have hs (c : ℂ) (V : Block ℂ) : c•vector V = vector (c•V) := rfl
  have hd (V W : Block ℂ) : vector V-vector W = vector (V-W) := rfl
  constructor
  · change (Strings.place 0 (T i)+(Strings.place 1 (T i)+0))*pairing = 0
    rw [add_zero,Matrix.add_mul,pairing_vector,place_first,place_second,← vector_add,← h₀]
    congr 1
    ext a b
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    cases i <;> fin_cases a <;> fin_cases b <;> simp [T]
  · have hj : levels [((0 : Fin 2),true,u),(1,true,u-2)] i =
        u•Strings.place 0 (T i)+(u-2)•Strings.place 1 (T i)+twist (spinAt 0) (spinAt 1) i := by
      cases i <;> simp [levels,joint,spins,spinAt,twist]
    rw [hj,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,pairing_vector,place_first,place_second]
    have ht (a b : Axis) : (spinAt (0 : Fin 2) a*spinAt 1 b)*vector !![0,1;-1,0] =
        vector (T a*(!![0,1;-1,0]*(T b)ᵀ)) := by
      rw [Matrix.mul_assoc]
      change Strings.place 0 (T a)*(Strings.place 1 (T b)*_) = _
      rw [place_second,place_first]
    cases i
    · simp only [twist,Matrix.sub_mul,ht,hs,hd,← vector_add,← h₀]
      congr 1
      ext a b
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases a <;> fin_cases b <;> simp [T] <;> ring
    · simp only [twist,Matrix.sub_mul,ht,hs,hd,← vector_add,← h₀]
      congr 1
      ext a b
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases a <;> fin_cases b <;> simp [T] <;> ring
    · simp only [twist,two_mul,Matrix.add_mul,Matrix.sub_mul,ht,hs,hd,← vector_add,← h₀]
      congr 1
      ext a b
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.transpose_apply]
      fin_cases a <;> fin_cases b <;> simp [T] <;> ring

/-- The gates at two rapidities that differ by two. -/
theorem gate_cross {s : ℕ} (hs : 0 < s) (u z : ℂ) :
    (1+z•Rotor.direction s u)*sharp (1+z•Rotor.direction s (u-2)) = factor s u z•1 := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h := Rotor.gate_square s
  have hp : sharp (Rotor.pauli (Symmetric.spin s)) = -Rotor.pauli (Symmetric.spin s) := by
    ext i j : 1
    rw [sharp_apply]
    fin_cases i <;> fin_cases j <;> simp [Rotor.pauli]
  rw [Rotor.direction,Rotor.direction,sharp_add,sharp_one,sharp_smul,sharp_smul,sharp_add,sharp_smul,sharp_one,hp,
    factor,Gate.trace,Gate.det]
  generalize Rotor.pauli (Symmetric.spin s) = x at h ⊢
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_one,one_mul,smul_add,mul_neg,h]
  match_scalars <;> field_simp <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- The two gates act on the invariant vector by the determinant. -/
theorem gates_pairing {s : ℕ} (hs : 0 < s) (u z : ℂ) :
    (amplify (SymIdx 2 s) (Strings.place (0 : Fin 2)) (gate s u z)*
      amplify (SymIdx 2 s) (Strings.place (1 : Fin 2)) (gate s (u-2) z))*((1 : Mat (SymIdx 2 s)) ⊗ₖ pairing) =
      factor s u z•((1 : Mat (SymIdx 2 s)) ⊗ₖ pairing) := by
  have hc := gate_cross hs u z
  set X : Block (Mat (SymIdx 2 s)) := 1+z•Rotor.direction s u with hX
  set Y : Block (Mat (SymIdx 2 s)) := 1+z•Rotor.direction s (u-2) with hY
  have hx : gate s u z = flatten X := by rw [hX,map_add,map_one,map_smul]; rfl
  have hy : gate s (u-2) z = flatten Y := by rw [hY,map_add,map_one,map_smul]; rfl
  have hv (i j : Fin 2) : X i 0*Y j 1-X i 1*Y j 0 = (factor s u z*(!![0,1;-1,0] : Block ℂ) i j)•1 := by
    have h := fun k => congrFun (congrFun hc i) k
    have h₀ := h 0
    have h₁ := h 1
    simp only [Matrix.mul_apply,Fin.sum_univ_two,sharp_apply,Matrix.smul_apply] at h₀ h₁
    fin_cases j
    · have : X i 0*Y 0 1-X i 1*Y 0 0 = -(factor s u z•(1 : Block (Mat (SymIdx 2 s))) i 1) := by
        rw [← h₁]
        simp
        abel
      change X i 0*Y 0 1-X i 1*Y 0 0 = _
      rw [this]
      fin_cases i <;> simp [Matrix.one_apply]
    · have : X i 0*Y 1 1-X i 1*Y 1 0 = factor s u z•(1 : Block (Mat (SymIdx 2 s))) i 0 := by
        rw [← h₀]
        simp
        abel
      change X i 0*Y 1 1-X i 1*Y 1 0 = _
      rw [this]
      fin_cases i <;> simp [Matrix.one_apply]
  let U (a b : SymIdx 2 s) : Block ℂ := Matrix.of fun i j => X i j a b
  let V (a b : SymIdx 2 s) : Block ℂ := Matrix.of fun i j => Y i j a b
  have hm (a b : SymIdx 2 s) (y : Fin 2 → Fin 2) (e : Fin 0 → Fin 2) :
      ((amplify (SymIdx 2 s) (Strings.place (0 : Fin 2)) (flatten X)*
        amplify (SymIdx 2 s) (Strings.place (1 : Fin 2)) (flatten Y))*
          ((1 : Mat (SymIdx 2 s)) ⊗ₖ pairing)) (a,y) (b,e) =
        ∑ c, ((Strings.place 0 (U a c)*Strings.place 1 (V c b) : Mat (Fin 2 → Fin 2))*pairing) y e := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,ite_mul,one_mul,
      zero_mul,mul_ite,mul_zero]
    rw [Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun x _ => by simp [hc]) (by simp)]
    simp only [ite_true,Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  ext ⟨a,y⟩ ⟨b,e⟩
  rw [hx,hy,hm]
  have he (c : SymIdx 2 s) : ((Strings.place 0 (U a c)*Strings.place 1 (V c b) : Mat (Fin 2 → Fin 2))*pairing) y e =
      X (y 0) 0 a c*Y (y 1) 1 c b-X (y 0) 1 a c*Y (y 1) 0 c b := by
    rw [Matrix.mul_assoc,pairing_vector,place_second,place_first]
    change (U a c*((!![0,1;-1,0] : Block ℂ)*(V c b)ᵀ) : Block ℂ) (y 0) (y 1) = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    simp [U,V]
    ring
  rw [Finset.sum_congr rfl fun c _ => he c,Finset.sum_sub_distrib,← Matrix.mul_apply,← Matrix.mul_apply,
    ← Matrix.sub_apply,hv]
  simp only [Matrix.smul_apply,smul_eq_mul,kronecker_apply]
  rw [mul_assoc]
  congr 1
  exact mul_comm _ _

/-- A complex function whose square is close to one stays close to one. -/
theorem near_one_of_square {w : ℝ → ℂ} {a η : ℝ} (ha : 0 ≤ a) (hc : ContinuousOn w (Set.Icc (-a) a))
    (h₀ : w 0 = 1) (hη : η ≤ 1/2) (h : ∀ x ∈ Set.Icc (-a) a, ‖w x^2-1‖ ≤ η) :
    ∀ x ∈ Set.Icc (-a) a, ‖w x-1‖ ≤ η := by
  have h0 : (0:ℝ) ∈ Set.Icc (-a) a := ⟨by linarith,ha⟩
  have hn (x : ℝ) (hx : x ∈ Set.Icc (-a) a) : (w x).re ≠ 0 := by
    intro hr
    have h₁ := (Complex.abs_re_le_norm (w x^2-1)).trans (h x hx)
    rw [Complex.sub_re,pow_two,Complex.mul_re,hr,Complex.one_re,zero_mul,zero_sub,abs_le] at h₁
    nlinarith [mul_self_nonneg (w x).im]
  have hp (x : ℝ) (hx : x ∈ Set.Icc (-a) a) : 0 < (w x).re := by
    by_contra hneg
    have hs : Set.uIcc (0:ℝ) x ⊆ Set.Icc (-a) a := (Set.ordConnected_Icc.uIcc_subset h0 hx)
    have hr : ContinuousOn (fun x => (w x).re) (Set.uIcc 0 x) :=
      Complex.continuous_re.comp_continuousOn (hc.mono hs)
    obtain ⟨y,hy,hy₀⟩ := intermediate_value_uIcc hr
      (show (0:ℝ) ∈ Set.uIcc ((w 0).re) ((w x).re) by
        rw [h₀,Complex.one_re,Set.mem_uIcc]
        exact Or.inr ⟨not_lt.mp hneg,zero_le_one⟩)
    exact hn y (hs hy) hy₀
  intro x hx
  have h₁ : 1 ≤ ‖w x+1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.add_re,Complex.one_re]
    exact le_trans (by linarith [hp x hx]) (le_abs_self _)
  have h₂ : ‖w x-1‖*‖w x+1‖ ≤ η := by
    rw [← norm_mul]
    refine le_trans (le_of_eq ?_) (h x hx)
    congr 1
    ring
  exact (le_mul_of_one_le_right (norm_nonneg _) h₁).trans h₂

/-- The normalization of the gate at rapidity zero. -/
def size (s : ℕ) (z : ℝ) : ℝ := Real.sqrt (1+z^2*(((s:ℝ)+1)/(2*s))^2)

theorem size_sq (s : ℕ) (z : ℝ) : ((size s z:ℝ):ℂ)^2 = factor s 0 z := by
  rw [← Complex.ofReal_pow,size,Real.sq_sqrt (by positivity),factor,Gate.trace,Gate.det]
  push_cast
  ring

section Along
variable {κ : Type} {A : Type*} [NormedRing A] [NormOneClass A] {g g' : κ → ℂ → A} {K ε : ℝ}

theorem along_close (hK : 1 ≤ K) (hε : 0 ≤ ε) (l : Sites κ)
    (h : ∀ a ∈ l, ‖g a.1 a.2.2‖ ≤ K ∧ ‖g' a.1 a.2.2‖ ≤ K ∧ ‖g a.1 a.2.2-g' a.1 a.2.2‖ ≤ ε) :
    ‖along g l‖ ≤ K^l.length ∧ ‖along g' l‖ ≤ K^l.length ∧
      ‖along g l-along g' l‖ ≤ l.length*K^l.length*ε := by
  induction l with
  | nil => simp [along]
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    obtain ⟨h₁,h₂,h₃⟩ := h (i,b,u) List.mem_cons_self
    obtain ⟨e₁,e₂,e₃⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hp : 0 ≤ K^l.length := by positivity
    have hp₁ : K^l.length ≤ K^l.length*K := le_mul_of_one_le_right hp hK
    simp only [List.length_cons,pow_succ,Nat.cast_add,Nat.cast_one]
    have hd (x y x' y' : A) (hx : ‖x‖ ≤ K) (hy' : ‖y'‖ ≤ K^l.length) (h₁ : ‖x-x'‖ ≤ ε)
        (h₂ : ‖y-y'‖ ≤ l.length*K^l.length*ε) :
        ‖x*y-x'*y'‖ ≤ ((l.length:ℝ)+1)*(K^l.length*K)*ε ∧ ‖y*x-y'*x'‖ ≤ ((l.length:ℝ)+1)*(K^l.length*K)*ε := by
      have hb : K*(l.length*K^l.length*ε)+ε*K^l.length ≤ ((l.length:ℝ)+1)*(K^l.length*K)*ε := by
        nlinarith [mul_le_mul_of_nonneg_right hp₁ hε]
      constructor
      · have he : x*y-x'*y' = x*(y-y')+(x-x')*y' := by noncomm_ring
        rw [he]
        refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hb)
        · exact (norm_mul_le _ _).trans (mul_le_mul hx h₂ (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul h₁ hy' (norm_nonneg _) hε)
      · have he : y*x-y'*x' = (y-y')*x+y'*(x-x') := by noncomm_ring
        rw [he]
        refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hb)
        · exact (norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul hx h₂ (norm_nonneg _) (by positivity)))
        · exact (norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul h₁ hy' (norm_nonneg _) hε))
    have hm (x y : A) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K^l.length) :
        ‖x*y‖ ≤ K^l.length*K ∧ ‖y*x‖ ≤ K^l.length*K :=
      ⟨(norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul hy hx (norm_nonneg _) hp)),
        (norm_mul_le _ _).trans (mul_le_mul hy hx (norm_nonneg _) hp)⟩
    cases b
    · exact ⟨(hm _ _ h₁ e₁).2,(hm _ _ h₂ e₂).2,(hd _ _ _ _ h₁ e₂ h₃ e₃).2⟩
    · exact ⟨(hm _ _ h₁ e₁).1,(hm _ _ h₂ e₂).1,(hd _ _ _ _ h₁ e₂ h₃ e₃).1⟩

omit [NormOneClass A] in
theorem along_smul [NormedAlgebra ℂ A] (c : ℂ → ℂ) (l : Sites κ) :
    along (fun i u => c u•g i u) l = (l.map fun a => c a.2.2).prod•along g l := by
  induction l with
  | nil => simp [along]
  | cons a l ih =>
    obtain ⟨i,b,u⟩ := a
    cases b <;> simp [along,ih,smul_smul,mul_comm]

end Along

/-- The gate at one site of a string. -/
def gateAt {κ : Type} [Fintype κ] [DecidableEq κ] (s : ℕ) (z : ℂ) (i : κ) (u : ℂ) :
    PairM (SymIdx 2 s) (κ → Fin 2) := amplify (SymIdx 2 s) (Strings.place i) (gate s u z)

/-- The register matrix of a string is a number times the ordered product of its gates. -/
theorem string_gates {κ : Type} [Fintype κ] [DecidableEq κ] (l : Sites κ) (hl : (l.map Prod.fst).Nodup)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖trial (whole l) p s z-
      (l.map fun a => phase p s a.2.2 z).prod•along (gateAt s z) l‖ ≤ C/(s:ℝ)^p := by
  obtain ⟨C,hC,h⟩ := trial_string l hl p
  have hd (l : Sites κ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ s : ℕ in atTop, ∀ a ∈ l, ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ‖single p s a.2.2 z‖ ≤ K ∧ ‖phase p s a.2.2 z•gate s a.2.2 z‖ ≤ K ∧
        ‖single p s a.2.2 z-phase p s a.2.2 z•gate s a.2.2 z‖ ≤ K/(s:ℝ)^p := by
    induction l with
    | nil => exact ⟨1,le_rfl,Eventually.of_forall fun s a ha => absurd ha List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨K₁,hK₁,h₁⟩ := ih
      obtain ⟨K₂,hK₂,h₂⟩ := regular_trial (doublet_solution a.2.2) p
      obtain ⟨K₃,hK₃,h₃⟩ := single_phase a.2.2 p
      let K := K₁+K₂+2*K₃
      refine ⟨K,by simp only [K]; linarith,?_⟩
      filter_upwards [h₁,h₂,h₃,eventually_large a.2.2] with s e₁ e₂ e₃ hs b hb z hz
      have hz' : ‖z‖ < 1 := by linarith
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨(e₂.bound z hz').trans (by simp only [K]; linarith),?_,(e₃.2.2.2 z hz).trans
          (div_le_div_of_nonneg_right (by simp only [K]; linarith) (by positivity))⟩
        rw [norm_smul]
        exact (mul_le_mul (e₃.2.2.1 z hz') (hs.gate_le hz') (norm_nonneg _) hK₃).trans
          (by simp only [K]; linarith)
      · obtain ⟨a₁,a₂,a₃⟩ := e₁ b hb z hz
        have hK : K₁ ≤ K := by simp only [K]; linarith
        exact ⟨a₁.trans hK,a₂.trans hK,a₃.trans (div_le_div_of_nonneg_right hK (by positivity))⟩
  obtain ⟨K,hK,h'⟩ := hd l
  refine ⟨C+l.length*K^l.length*K,by positivity,?_⟩
  filter_upwards [h,h'] with s e e' z hz
  have hn (i : κ) (X : PairM (SymIdx 2 s) (Fin 2)) : ‖amplify (SymIdx 2 s) (Strings.place i) X‖ ≤ ‖X‖ :=
    NonUnitalStarAlgHom.norm_apply_le (amplify (SymIdx 2 s) (Strings.place i)) X
  have hc := (along_close (g:=fun i u => amplify (SymIdx 2 s) (Strings.place i) (single p s u z))
    (g':=fun i u => phase p s u z•gateAt s z i u) hK (show 0 ≤ K/(s:ℝ)^p by positivity) l fun a ha => by
      obtain ⟨h₁,h₂,h₃⟩ := e' a ha z hz
      have hg : phase p s a.2.2 z•gateAt s z a.1 a.2.2 =
          amplify (SymIdx 2 s) (Strings.place a.1) (phase p s a.2.2 z•gate s a.2.2 z) := (map_smul _ _ _).symm
      refine ⟨(hn _ _).trans h₁,?_,?_⟩
      · rw [hg]
        exact (hn _ _).trans h₂
      · rw [hg,← map_sub]
        exact (hn _ _).trans h₃).2.2
  rw [along_smul (fun u => phase p s u z)] at hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (e z hz) hc).trans_eq ?_)
  ring

/-- The product of the factors of an invariant pair. -/
theorem phase_pair (u : ℂ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1/2 →
    ‖phase p s u z*phase p s (u-2) z*factor s u z-1‖ ≤ C/(s:ℝ)^p := by
  let l : Sites (Fin 2) := [(0,true,u),(1,true,u-2)]
  have hl : (l.map Prod.fst).Nodup := by simp [l]
  obtain ⟨C,hC,h⟩ := string_gates l hl p
  obtain ⟨K,hK,h'⟩ := regular_trial (solution_nil (κ:=Fin 0)) p
  refine ⟨C+(K+1),by positivity,?_⟩
  filter_upwards [h,h',eventually_ge_atTop 1] with s e e' hs z hz
  let W := (1 : Mat (SymIdx 2 s)) ⊗ₖ pairing
  have hW : W ≠ 0 := by
    intro h
    have h₁ := congrFun (congrFun h ((first s).1,![0,1])) ((first s).1,Fin.elim0)
    simp [W,kronecker_apply,pairing,Spin.singlet] at h₁
  have ht := trial_slide (d:=pairing) (M:=whole l) (N:=Fundamental.delta (Block (Mat (Fin 0 → Fin 2))))
    (fun n a b => (solution_string hl).rectangular solution_nil
      (fun i => by rw [(pairing_invariant u i).1]; exact (Matrix.mul_zero _).symm)
      (fun i => by rw [(pairing_invariant u i).2]; exact (Matrix.mul_zero _).symm) n a b) p s z
  rw [formal_nil] at e'
  have h₁ := e'.close hs Regular.one hz
  have h₂ := e z hz
  have hg : along (gateAt s z) l*W = factor s u z•W := by
    have := gates_pairing (s:=s) hs u z
    rw [← this]
    change gateAt s z 0 u*(gateAt s z 1 (u-2)*1)*W = _
    rw [mul_one]
    rfl
  let φ := phase p s u z*phase p s (u-2) z
  have hφ : (l.map fun a => phase p s a.2.2 z).prod = φ := by simp [l,φ]
  rw [hφ] at h₂
  set X := trial (whole l) p s z
  set Y := trial (Fundamental.delta (Block (Mat (Fin 0 → Fin 2)))) p s z
  have hc : (φ*factor s u z-1)•W = W*(Y-1)-(X-φ•along (gateAt s z) l)*W := by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,hg,Matrix.mul_one,sub_smul,one_smul,mul_smul,
      show W*Y = X*W from ht.symm]
    abel
  have hn := congrArg norm hc
  rw [norm_smul] at hn
  have hb : ‖φ*factor s u z-1‖*‖W‖ ≤ (C+(K+1))/(s:ℝ)^p*‖W‖ := by
    rw [hn]
    refine (norm_sub_le _ _).trans ((add_le_add ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))).trans_eq ?_)
    ring
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hW)

theorem factor_le {s : ℕ} (hs : Large s 0) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖factor s 0 z‖ ≤ 2 := by
  have h₁ : ‖z^2*Gate.det s 0‖ ≤ 1*(2/5) := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) hs.det_le (norm_nonneg _) zero_le_one
  have h₂ : factor s 0 z = 1+z^2*Gate.det s 0 := by rw [factor,Gate.trace]; ring
  rw [h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  linarith

theorem size_le {s : ℕ} (hs : Large s 0) {z : ℝ} (hz : |z| ≤ 1) : ‖((size s z:ℝ):ℂ)‖ ≤ 2 := by
  have h := factor_le hs (z:=(z:ℂ)) (by rwa [Complex.norm_real,Real.norm_eq_abs])
  rw [← size_sq,norm_pow] at h
  nlinarith [norm_nonneg ((size s z:ℝ):ℂ)]

/-- The numerical factor is the inverse of the size of the gate, up to the inverse of the register size. -/
theorem phase_near (u : ℂ) (p : ℕ) (hp : 1 ≤ p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, ∀ z : ℝ, |z| ≤ 1/2 →
    ‖phase p s u z*size s z-1‖ ≤ C/s := by
  obtain ⟨C,hC,h⟩ := phase_pair 0 p
  obtain ⟨K,hK,h₁⟩ := single_phase 0 p
  obtain ⟨D,hD,h₂⟩ := phase_difference 0 (0-2) p
  obtain ⟨E,hE,h₃⟩ := phase_difference u 0 p
  let A := C+K*D*2
  have hA : 0 ≤ A := by positivity
  refine ⟨A+E*2,by positivity,?_⟩
  filter_upwards [h,h₁,h₂,h₃,eventually_large 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*A))] with s e e₁ e₂ e₃ hs hA' z hz
  have hs₀ : (0:ℝ) < s := by exact_mod_cast hs.pos
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs.pos
  have hmem (x : ℝ) (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)) : ‖(x:ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx
  have hsq (x : ℝ) (hx : x ∈ Set.Icc (-(1/2:ℝ)) (1/2)) : ‖(phase p s 0 x*size s x)^2-1‖ ≤ A/s := by
    have hx₁ := hmem x hx
    have hx₂ : ‖(x:ℂ)‖ < 1 := by linarith
    have he : (phase p s 0 x*size s x)^2-1 = (phase p s 0 x*phase p s (0-2) x*factor s 0 x-1)+
        phase p s 0 x*(phase p s 0 x-phase p s (0-2) x)*factor s 0 x := by
      rw [mul_pow,size_sq]
      ring
    rw [he]
    have a₁ : C/(s:ℝ)^p ≤ C/s := div_le_div_of_nonneg_left hC hs₀ (le_self_pow₀ hs₁ (by omega))
    have a₂ : ‖phase p s 0 x*(phase p s 0 x-phase p s (0-2) x)*factor s 0 x‖ ≤ K*(D/s)*2 := by
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (e₁.2.2.1 _ hx₂) (e₂ _ hx₂) (norm_nonneg _) hK)
        (factor_le hs hx₂.le) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add ((e _ hx₁).trans a₁) a₂).trans_eq ?_)
    simp only [A]
    ring
  have hcont : ContinuousOn (fun x : ℝ => phase p s 0 x*size s x) (Set.Icc (-(1/2)) (1/2)) := by
    refine ContinuousOn.mul (e₁.2.1.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun x hx => ?_) ?_
    · rw [Metric.mem_ball,dist_zero_right]
      linarith [hmem x hx]
    · refine (Complex.continuous_ofReal.comp ?_).continuousOn
      unfold size
      fun_prop
  have hz' : z ∈ Set.Icc (-(1/2:ℝ)) (1/2) := abs_le.mp hz
  have h₀ := near_one_of_square (w:=fun x => phase p s 0 x*size s x) (a:=1/2) (η:=A/s) (by norm_num) hcont
    (by simp [size,e₁.1]) ((div_le_iff₀ hs₀).mpr (by linarith)) hsq z hz'
  have hz₂ : ‖(z:ℂ)‖ < 1 := by linarith [hmem z hz']
  have he : phase p s u z*size s z-1 = (phase p s 0 z*size s z-1)+(phase p s u z-phase p s 0 z)*size s z := by ring
  rw [he]
  have h₅ : ‖(phase p s u z-phase p s 0 z)*size s z‖ ≤ E/s*2 := by
    rw [norm_mul]
    exact mul_le_mul (e₃ _ hz₂) (size_le hs (hz.trans (by norm_num))) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add h₀ h₅).trans_eq ?_)
  ring

end Phase
end Kpz.Yangian.Corrected
