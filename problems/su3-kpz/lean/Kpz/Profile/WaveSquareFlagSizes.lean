import Kpz.Profile.WaveSquareFlagAngles
import Kpz.Profile.WaveSquareFlagValidity

/-!
# Sizes of the intervals and of their projections

Rounding a rank costs less than one coordinate. For grid spacing
at least a hundred, the surplus dimension bounds and the angular
moment parameters survive this rounding uniformly in the interval.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}


lemma projection_contraction {A : Operator n} (ha : Aᴴ = A) (hp : A*A = A) :
    ‖A‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [ha,hp] at h
  nlinarith only [h]

namespace Lattice

variable (P : Lattice n m w) {U V U' V' : Group n}

include P

lemma surplus {i j : ℕ} (h : i < j) : 0.99*w ≤ (grid w j:ℝ)-grid w i := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ (j:ℝ)-i by linarith) P.nonneg
  linarith only [hx,P.spacing h]

lemma strict : StrictMono (grid w) := by
  intro i j h
  have he : (grid w i:ℝ) < grid w j := by linarith only [P.surplus h,P.wide]
  exact_mod_cast he

lemma active_width (i : Fin m) :
    (grid w (i.val+1):ℝ)-grid w (i.val-1) ≤ 2.01*w := by
  have h : ((i.val+1:ℕ):ℝ) ≤ ((i.val-1:ℕ):ℝ)+2 := by exact_mod_cast (show i.val+1 ≤ i.val-1+2 by omega)
  linarith only [mul_le_mul_of_nonneg_right h P.nonneg,P.grid_high (i.val+1),
    grid_low w (i.val-1),P.wide]

lemma ambient (i : Fin m) :
    0.99*((i.val:ℝ)+1)*w ≤ (grid w (i.val+1):ℝ) := by
  have h := P.spacing (i:=0) (j:=i.val+1) (by omega)
  simpa [show grid w 0 = 0 by simp [grid]] using h

lemma room (i j : Fin m) (hij : i.val ≤ j.val) :
    0.99*(Nat.dist i.val j.val:ℝ)*w ≤ ((grid w (j.val+1)-grid w (i.val-1):ℕ):ℝ) := by
  rw [Nat.dist_eq_sub_of_le hij,Nat.cast_sub hij,Nat.cast_sub (P.grid_mono (by omega))]
  have h := P.spacing (i:=i.val-1) (j:=j.val+1) (by omega)
  have hi : ((i.val-1:ℕ):ℝ) ≤ i.val := by exact_mod_cast Nat.sub_le _ _
  have ht := mul_le_mul_of_nonneg_right hi P.nonneg
  push_cast at h
  linarith only [h,ht,P.nonneg]

lemma E_norm (h : Regular U V) (i : Fin m) : ‖P.E U V i‖ ≤ 1 :=
  projection_contraction ((P.E_planes h).hermitian i) ((P.E_planes h).idempotent i)

lemma X_norm (U : Group n) (i : Fin m) : ‖P.X U i‖ ≤ 1 := by
  apply projection_contraction _ (layer_square U _ _ (P.lt i).le)
  rw [layer,conjTranspose_sub,screen_adjoint,screen_adjoint]

lemma lift_initial (h : Regular U V) (i : Fin m) (hi : i.val ≤ 2) :
    P.L U V i = P.E U V i := by
  have hx : grid w (i.val-2) = 0 := by simp [Nat.sub_eq_zero_of_le hi,grid]
  have hy : P.X U i = screen U.val (P.upper i) := by
    rw [X,layer,screen_empty _ hx,sub_zero]
  have he := P.E_planes h
  have hn : screen U.val (P.upper i) * P.E U V i = P.E U V i :=
    ((P.E_range h i _).mp (he.idempotent i)).1
  have hb : extend (screen U.val (P.upper i)) (P.E U V i) = 1 := by
    rw [extend,Matrix.mul_assoc,Matrix.sub_mul,hn,Matrix.one_mul,sub_self,Matrix.mul_zero,add_zero]
  rw [L,hy,inverseOn,hb,inv_one,Matrix.mul_one,hn,he.hermitian]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → Group n}

private lemma endpoint (h : HaarPair μ U V) (j : Fin (m+1)) {a : ℝ} (ha : ‖a‖ ≤ 1) :
    Backward μ (fun x => if j.val=m then a else
      ‖inverseOn (screen (U x).val (P.now j)) (screen (V x).val (P.prior j))‖)
      (0.99*w) (m*w) (m*w) := by
  by_cases hm : j.val = m
  · simp only [hm,ite_true]
    exact Or.inl ⟨aestronglyMeasurable_const,Filter.Eventually.of_forall (fun _ => ha)⟩
  simp only [ite_eq_right hm]
  by_cases hp : grid w (j.val-1) = 0
  · simp only [screen_empty _ hp,inverseOn,Matrix.mul_zero,Matrix.zero_mul,norm_zero]
    exact Or.inl ⟨aestronglyMeasurable_const,Filter.Eventually.of_forall (by simp)⟩
  have hi : j.val-1 < j.val := by
    by_contra hn
    have hz : j.val-1 = 0 := by omega
    exact hp (by simp [hz,grid])
  refine Or.inr ⟨_,_,_,Nat.pos_of_ne_zero hp,P.surplus hi,?_,?_,P.now j,
    _,_,frame_iso (P.now j),frame_iso (P.prior j),h.prefix_inverse _ _⟩
  · rw [P.exact_size]
    exact_mod_cast P.now j
  · exact P.exact_size.ge

lemma first_bound (h : HaarPair μ U V) (j : Fin (m+1)) :
    Backward μ (fun x => ‖P.R₀ (U x) (V x) j‖) (0.99*w) (m*w) (m*w) := by
  have ho : ‖‖(1 : Operator n)‖‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact projection_contraction (by simp) (by simp)
  simp only [R₀,apply_ite Norm.norm]
  exact P.endpoint h j ho

lemma second_bound (h : HaarPair μ U V) (j : Fin (m+1)) :
    Backward μ (fun x => ‖P.B (U x) (V x) j‖) (0.99*w) (m*w) (m*w) := by
  simp only [B,apply_ite Norm.norm,norm_zero,Matrix.l2_opNorm_conjTranspose]
  exact P.endpoint h.flip j (show ‖(0:ℝ)‖ ≤ 1 by simp)


end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
