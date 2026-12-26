import Kpz.LaxFamily.WedgeAux
import Kpz.ThermalRegister.RootMetric
import Kpz.Yangian.LieScale

/-!
# The root basis of the defining representation of SU(d)

The matrix units above the diagonal are the raising operators. Real
diagonal matrices of trace zero form the Cartan algebra, and an
orthonormal basis of the vectors with zero sum gives its coordinates.
In the normalization where every root has squared length two, these
matrices satisfy all the relations of a normalized root basis.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace Kpz.Yangian.Unitary

variable {d : ℕ}

/-! ### Coordinates of the vectors with zero sum -/

/-- The multiples of the constant vector. -/
def line (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ {WithLp.toLp 2 (fun _ => 1)}

abbrev Axis (d : ℕ) := Fin (Module.finrank ℝ (line d)ᗮ)

def axis (a : Axis d) (i : Fin d) : ℝ := (stdOrthonormalBasis ℝ (line d)ᗮ a).val i

lemma mem_line (v : EuclideanSpace ℝ (Fin d)) : v ∈ (line d)ᗮ ↔ ∑ i, v i = 0 := by
  rw [line,Submodule.mem_orthogonal_singleton_iff_inner_right,PiLp.inner_apply]
  simp

lemma axis_sum (a : Axis d) : ∑ i, axis a i = 0 :=
  (mem_line _).mp (stdOrthonormalBasis ℝ (line d)ᗮ a).property

lemma axis_orth (a b : Axis d) : ∑ i, axis a i * axis b i = if a = b then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ (line d)ᗮ).orthonormal a b
  rw [Submodule.coe_inner,PiLp.inner_apply] at h
  simpa only [axis,RCLike.inner_apply,conj_trivial,mul_comm] using h

private def tilt (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => (if i = j then 1 else 0) - 1/(d:ℝ))

lemma axis_pair [NeZero d] (i j : Fin d) :
    ∑ a : Axis d, axis a i * axis a j = (if i = j then 1 else 0) - 1/(d:ℝ) := by
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have ht (i : Fin d) : tilt i ∈ (line d)ᗮ := by
    rw [mem_line]
    simp [tilt,Finset.sum_sub_distrib,hd]
  have hi (i : Fin d) (a : Axis d) :
      ⟪(⟨tilt i,ht i⟩ : (line d)ᗮ),stdOrthonormalBasis ℝ (line d)ᗮ a⟫_ℝ = axis a i := by
    rw [Submodule.coe_inner,PiLp.inner_apply]
    have hz := axis_sum a
    simp only [axis] at hz
    simp only [tilt,RCLike.inner_apply,conj_trivial,mul_sub,Finset.sum_sub_distrib,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true,← Finset.sum_mul,hz,zero_mul,sub_zero,
      axis]
  have h := (stdOrthonormalBasis ℝ (line d)ᗮ).sum_inner_mul_inner ⟨tilt i,ht i⟩ ⟨tilt j,ht j⟩
  simp only [hi,fun a => (real_inner_comm (⟨tilt j,ht j⟩ : (line d)ᗮ)
    (stdOrthonormalBasis ℝ (line d)ᗮ a)).trans (hi j a)] at h
  rw [h,Submodule.coe_inner,PiLp.inner_apply]
  simp only [tilt,RCLike.inner_apply,conj_trivial,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,
    ite_mul,one_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true,
    Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [eq_comm (a:=j) (b:=i)]
  field_simp
  ring

/-- Coordinates of the projection of a vector to zero sum. -/
def coords (v : Fin d → ℝ) (a : Axis d) : ℝ := ∑ i, axis a i * v i

lemma coords_sub (u v : Fin d → ℝ) : coords (u-v) = coords u - coords v := by
  funext a
  simp only [coords,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma coords_smul (c : ℝ) (v : Fin d → ℝ) : coords (c • v) = c • coords v := by
  funext a
  simp only [coords,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma coords_pair [NeZero d] (u v : Fin d → ℝ) :
    coords u ⬝ᵥ coords v = u ⬝ᵥ v - (∑ i, u i)*(∑ i, v i)/d := by
  calc coords u ⬝ᵥ coords v
      = ∑ i, ∑ j, (∑ a : Axis d, axis a i * axis a j) * (u i * v j) := by
        simp only [dotProduct,coords,Finset.sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact sum_congr rfl fun a _ => by ring
    _ = _ := by
        simp only [axis_pair,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
          Finset.sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum,← Finset.sum_mul,dotProduct]
        ring

/-- Every coordinate vector comes from a vector with zero sum. -/
lemma coords_lift (u : Axis d → ℝ) : ∃ v : Fin d → ℝ, ∑ i, v i = 0 ∧ coords v = u := by
  refine ⟨fun i => ∑ a, u a * axis a i,?_,?_⟩
  · rw [sum_comm]
    simp only [← Finset.mul_sum,axis_sum,mul_zero,sum_const_zero]
  funext b
  simp only [coords,Finset.mul_sum]
  rw [sum_comm]
  simp only [show ∀ a i, axis b i * (u a * axis a i) = u a * (axis b i * axis a i) from
    fun a i => by ring,← Finset.mul_sum,axis_orth,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    mem_univ,ite_true]

/-! ### Positive roots -/

abbrev Pair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

def direction (p : Pair d) : Fin d → ℝ := Pi.single p.val.1 1 - Pi.single p.val.2 1

lemma direction_pair (v : Fin d → ℝ) (p : Pair d) :
    v ⬝ᵥ direction p = v p.val.1 - v p.val.2 := by
  simp [direction,dotProduct_sub]

lemma direction_sum (p : Pair d) : ∑ i, direction p i = 0 := by
  simp [direction,Finset.sum_sub_distrib]

lemma coords_direction [NeZero d] (v : Fin d → ℝ) (p : Pair d) :
    coords v ⬝ᵥ coords (direction p) = v p.val.1 - v p.val.2 := by
  rw [coords_pair,direction_sum,mul_zero,zero_div,sub_zero,direction_pair]

def unit (q : Fin d × Fin d) : One d := Matrix.single q.1 q.2 1

lemma unit_star (q : Fin d × Fin d) : (unit q)ᴴ = unit (q.2,q.1) := by
  simp [unit,Matrix.conjTranspose_single]

lemma unit_bracket (p q : Fin d × Fin d) : adM (unit p) (unit q) =
    (if p.2 = q.1 then unit (p.1,q.2) else 0) - if q.2 = p.1 then unit (q.1,p.2) else 0 := by
  rw [ad_apply]
  congr 1
  · split_ifs with h
    · rw [unit,unit,h,Matrix.single_mul_single_same,one_mul,unit]
    exact Matrix.single_mul_single_of_ne _ _ _ _ h _
  split_ifs with h
  · rw [unit,unit,h,Matrix.single_mul_single_same,one_mul,unit]
  exact Matrix.single_mul_single_of_ne _ _ _ _ h _

/-- A structure constant selects at most one root. -/
def hit (P : Prop) [Decidable P] (q : Fin d × Fin d) (k : Pair d) : ℝ :=
  if P ∧ k.val = q then 1 else 0

lemma hit_sum {M : Type*} [AddCommGroup M] [Module ℂ M] (P : Prop) [Decidable P]
    (q : Fin d × Fin d) (f : Fin d × Fin d → M) :
    ∑ k : Pair d, (hit P q k : ℂ) • f k.val = if P ∧ q.1 < q.2 then f q else 0 := by
  by_cases h : P ∧ q.1 < q.2
  · rw [ite_eq_left h,sum_eq_single ⟨q,h.2⟩]
    · simp [hit,h.1]
    · intro k _ hk
      have : k.val ≠ q := fun he => hk (Subtype.ext he)
      simp [hit,this]
    · exact fun hn => (hn (mem_univ _)).elim
  rw [ite_eq_right h]
  refine sum_eq_zero fun k _ => ?_
  have : ¬ (P ∧ k.val = q) := fun he => h ⟨he.1,he.2 ▸ k.property⟩
  simp [hit,this]

def bracket (i j k : Pair d) : ℝ :=
  hit (i.val.2 = j.val.1) (i.val.1,j.val.2) k - hit (j.val.2 = i.val.1) (j.val.1,i.val.2) k

lemma bracket_turn (i j k : Pair d) : bracket i k j =
    hit (i.val.1 = j.val.1) (i.val.2,j.val.2) k - hit (i.val.2 = j.val.2) (j.val.1,i.val.1) k := by
  unfold bracket hit
  congr 1
  · refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff,Prod.ext_iff]
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₂.symm,h₁.symm,h₃.symm⟩
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff,Prod.ext_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₃.symm,h₂.symm,h₁⟩
  rintro ⟨h₁,h₂,h₃⟩
  exact ⟨h₃,h₂.symm,h₁.symm⟩

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d}

lemma traceless_mem (hS : IsDefiningSU S) {M : One d} (hM : trace M = 0) :
    M ∈ lieImage (unitScale S.V) := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  refine ⟨fun b => (2*trace (S.V.T b * M)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹,?_⟩
  rw [Rep.lc_apply]
  conv_rhs => rw [hS.complete M hM]
  refine sum_congr rfl fun b _ => ?_
  change _ • (((Real.sqrt 2 : ℝ) : ℂ) • S.V.T b) = _
  rw [smul_smul,inv_mul_cancel_right₀ hr]

lemma unit_coupling (hS : IsDefiningSU S) (i j k l : Fin d) :
    coupling (unitScale S.V) (i,k) (j,l) =
      (if i = l ∧ j = k then 1 else 0) - (if i = j ∧ k = l then 1 else 0)/(d:ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)*((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h := hS.completeness i j k l
  rw [coupling,Matrix.sum_apply]
  have he (b : Fin n) : ((unitScale S.V).T b ⊗ₖ (unitScale S.V).T b) (i,k) (j,l) =
      2*(S.V.T b i j * S.V.T b k l) := by
    change (((Real.sqrt 2 : ℝ) : ℂ) • S.V.T b) i j * (((Real.sqrt 2 : ℝ) : ℂ) • S.V.T b) k l = _
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
    linear_combination (S.V.T b i j * S.V.T b k l) * hs
  rw [sum_congr rfl fun b _ => he b,← Finset.mul_sum,h]
  ring

lemma unit_apply (q : Fin d × Fin d) (i j : Fin d) :
    unit q i j = if (i,j) = q then 1 else 0 := by
  rw [unit,Matrix.single_apply]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff]
  exact and_congr eq_comm eq_comm

/-- The root basis of the defining representation. -/
def roots (hS : IsDefiningSU S) : RootBasis (unitScale S.V) (Axis d) (Pair d) where
  E p := unit p.val
  N := bracket
  anti i j k := by unfold bracket; ring
  raise i j := by
    rw [unit_bracket]
    simp only [bracket,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,hit_sum]
    congr 1
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨h,i.property.trans (h ▸ j.property)⟩,And.left⟩
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨h,j.property.trans (h ▸ i.property)⟩,And.left⟩
  mixed i j hij := by
    rw [unit_star,unit_bracket]
    simp only [bracket_turn,unit_star,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,hit_sum,hit_sum _ _ (fun q : Fin d × Fin d => unit (q.2,q.1))]
    have hn : ¬ (i.val.1 = j.val.1 ∧ i.val.2 = j.val.2) := fun h =>
      hij (Subtype.ext (Prod.ext h.1 h.2))
    by_cases h₁ : i.val.1 = j.val.1
    · have h₂ : i.val.2 ≠ j.val.2 := fun h => hn ⟨h₁,h⟩
      rcases lt_or_gt_of_ne h₂ with h | h
      · simp [h₁,h₂,h₂.symm,h,h.not_gt]
      simp [h₁,h₂,h₂.symm,h,h.not_gt]
    by_cases h₂ : i.val.2 = j.val.2
    · rcases lt_or_gt_of_ne h₁ with h | h
      · simp [h₁,Ne.symm h₁,h₂,h,h.not_gt]
      simp [h₁,Ne.symm h₁,h₂,h,h.not_gt]
    simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  H a := diagonal fun i => (axis a i : ℂ)
  w a p := axis a p.val.1 - axis a p.val.2
  cartan a := traceless_mem hS (by
    rw [trace_diagonal,← Complex.ofReal_sum,axis_sum,Complex.ofReal_zero])
  root p := traceless_mem hS (by
    rw [unit,Matrix.trace_single_eq_of_ne _ _ _ p.property.ne])
  herm a := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => Complex.conj_ofReal _)
  abelian a b := by
    rw [ad_apply,diagonal_mul_diagonal,diagonal_mul_diagonal,sub_eq_zero]
    exact congrArg diagonal (funext fun i => mul_comm _ _)
  eig a p := by
    rw [ad_apply]
    apply Matrix.ext
    intro i j
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,unit_apply,smul_eq_mul]
    split_ifs with h
    · rw [← h]
      push_cast
      ring
    simp
  nonzero p := by
    have : NeZero d := ⟨by have := p.val.1.isLt; omega⟩
    by_contra! hn
    have h₁ := axis_pair p.val.1 p.val.1
    have h₂ := axis_pair p.val.1 p.val.2
    have he : ∑ a : Axis d, axis a p.val.1 * axis a p.val.1 =
        ∑ a : Axis d, axis a p.val.1 * axis a p.val.2 :=
      sum_congr rfl fun a _ => by rw [sub_eq_zero.mp (hn a)]
    rw [h₁,h₂,ite_eq_left rfl,ite_eq_right p.property.ne] at he
    linarith
  additive a i j k h := by
    change bracket i j k ≠ 0 at h
    change axis a k.val.1 - axis a k.val.2 =
      axis a i.val.1 - axis a i.val.2 + (axis a j.val.1 - axis a j.val.2)
    unfold bracket hit at h
    by_cases h₁ : i.val.2 = j.val.1 ∧ k.val = (i.val.1,j.val.2)
    · rw [h₁.2,h₁.1]
      ring
    by_cases h₂ : j.val.2 = i.val.1 ∧ k.val = (j.val.1,i.val.2)
    · rw [h₂.2,h₂.1]
      ring
    rw [ite_eq_right h₁,ite_eq_right h₂] at h
    exact (h (sub_zero _)).elim
  dual_basis := by
    have hd : NeZero d := ⟨by have := S.two_le; omega⟩
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [unit_coupling hS,Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply]
    have h₁ : ∑ a : Axis d, (diagonal (fun i => (axis a i : ℂ)) ⊗ₖ
        diagonal fun i => (axis a i : ℂ)) (i,k) (j,l) =
        if i = j ∧ k = l then (if i = k then 1 else 0) - 1/(d:ℂ) else 0 := by
      by_cases hij : i = j
      · by_cases hkl : k = l
        · subst hij hkl
          simp only [kronecker_apply,diagonal_apply_eq,and_self,ite_true]
          have h := congrArg Complex.ofReal (axis_pair i k)
          simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
            Complex.ofReal_one,Complex.ofReal_natCast,apply_ite Complex.ofReal,
            Complex.ofReal_zero] using h
        rw [ite_eq_right fun h => hkl h.2]
        exact sum_eq_zero fun a _ => by
          rw [kronecker_apply,diagonal_apply_ne _ hkl,mul_zero]
      rw [ite_eq_right fun h => hij h.1]
      exact sum_eq_zero fun a _ => by
        rw [kronecker_apply,diagonal_apply_ne _ hij,zero_mul]
    have h₂ : ∑ p : Pair d, (unit p.val ⊗ₖ (unit p.val)ᴴ + (unit p.val)ᴴ ⊗ₖ unit p.val)
        (i,k) (j,l) = if (i = l ∧ j = k) ∧ i ≠ j then 1 else 0 := by
      have he (p : Pair d) : (unit p.val ⊗ₖ (unit p.val)ᴴ + (unit p.val)ᴴ ⊗ₖ unit p.val)
          (i,k) (j,l) = (hit (i = l ∧ j = k) (i,j) p : ℂ) • (1:ℂ) +
            (hit (i = l ∧ j = k) (j,i) p : ℂ) • (1:ℂ) := by
        obtain ⟨⟨a,b⟩,hab⟩ := p
        rw [Matrix.add_apply,kronecker_apply,kronecker_apply,unit_star,unit_apply,unit_apply,
          unit_apply,unit_apply]
        simp only [hit,Prod.mk.injEq,smul_eq_mul,mul_one]
        congr 1
        · by_cases h : i = a ∧ j = b
          · obtain ⟨rfl,rfl⟩ := h
            simp only [and_self,ite_true,one_mul,and_true]
            by_cases h' : i = l ∧ j = k
            · rw [ite_eq_left ⟨h'.2.symm,h'.1.symm⟩,ite_eq_left h',Complex.ofReal_one]
            rw [ite_eq_right fun e => h' ⟨e.2.symm,e.1.symm⟩,ite_eq_right h',Complex.ofReal_zero]
          rw [ite_eq_right h,zero_mul,ite_eq_right fun e => h ⟨e.2.1.symm,e.2.2.symm⟩,Complex.ofReal_zero]
        by_cases h : i = b ∧ j = a
        · obtain ⟨rfl,rfl⟩ := h
          simp only [and_self,ite_true,one_mul,and_true]
          by_cases h' : i = l ∧ j = k
          · rw [ite_eq_left ⟨h'.2.symm,h'.1.symm⟩,ite_eq_left h',Complex.ofReal_one]
          rw [ite_eq_right fun e => h' ⟨e.2.symm,e.1.symm⟩,ite_eq_right h',Complex.ofReal_zero]
        rw [ite_eq_right h,zero_mul,ite_eq_right fun e => h ⟨e.2.2.symm,e.2.1.symm⟩,Complex.ofReal_zero]
      rw [sum_congr rfl fun p _ => he p,Finset.sum_add_distrib,
        hit_sum _ _ (fun _ => (1:ℂ)),hit_sum _ _ (fun _ => (1:ℂ))]
      by_cases h : i = l ∧ j = k
      · simp only [h,and_self,true_and]
        rcases lt_trichotomy l k with h' | h' | h'
        · simp [h',h'.not_gt,h'.ne]
        · simp [h']
        simp [h',h'.not_gt,h'.ne']
      simp only [h,false_and,ite_false,add_zero]
    rw [h₁,h₂]
    by_cases hij : i = j
    · by_cases hkl : k = l
      · subst hij hkl
        by_cases hik : i = k <;> simp [hik]
      have : ¬ (i = l ∧ j = k) := fun h => hkl (h.2.symm.trans (hij.symm.trans h.1))
      simp [hkl,this]
    simp [hij]

lemma roots_weight (hS : IsDefiningSU S) (p : Pair d) :
    (roots hS).rootWeight p = coords (direction p) := by
  funext a
  exact (direction_pair (axis a) p).symm

lemma roots_values (hS : IsDefiningSU S) (v : Fin d → ℝ) (p : Pair d) :
    (roots hS).values (coords v) p = v p.val.1 - v p.val.2 := by
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  rw [← coords_direction,← roots_weight hS]
  rfl

/-- Half the sum of the positive roots. -/
def half (d : ℕ) : Axis d → ℝ := (2:ℝ)⁻¹ • ∑ p : Pair d, coords (direction p)

theorem frame (hS : IsDefiningSU S) : RootFrame (roots hS) (half d) where
  faithful p h := by
    have he := congrFun (congrFun h p.val.1) p.val.2
    change unit p.val p.val.1 p.val.2 = 0 at he
    rw [unit_apply,ite_eq_left rfl] at he
    exact one_ne_zero he
  distinct p q h := by
    have : NeZero d := ⟨by have := S.two_le; omega⟩
    rw [roots_weight,roots_weight] at h
    have hv (v : Fin d → ℝ) : v p.val.1 - v p.val.2 = v q.val.1 - v q.val.2 := by
      rw [← coords_direction,← coords_direction,h]
    have h₁ := hv (Pi.single p.val.1 1)
    have h₂ := hv (Pi.single p.val.2 1)
    have hp := p.property.ne
    rw [Pi.single_eq_same,Pi.single_eq_of_ne hp.symm] at h₁
    rw [Pi.single_eq_same,Pi.single_eq_of_ne hp] at h₂
    refine Subtype.ext (Prod.ext ?_ ?_)
    · by_contra hn
      rw [Pi.single_eq_of_ne (Ne.symm hn)] at h₁
      by_cases h' : q.val.2 = p.val.1
      · rw [h',Pi.single_eq_same] at h₁
        norm_num at h₁
      rw [Pi.single_eq_of_ne h'] at h₁
      norm_num at h₁
    by_contra hn
    rw [Pi.single_eq_of_ne (Ne.symm hn)] at h₂
    by_cases h' : q.val.1 = p.val.2
    · rw [h',Pi.single_eq_same] at h₂
      norm_num at h₂
    rw [Pi.single_eq_of_ne h'] at h₂
    norm_num at h₂
  chamber := ⟨coords fun i => -(i.val:ℝ),fun p => by
    rw [roots_values]
    have : (p.val.1.val:ℝ) < p.val.2.val := by exact_mod_cast p.property
    linarith⟩
  short p := by
    have : NeZero d := ⟨by have := S.two_le; omega⟩
    rw [roots_weight,coords_direction]
    simp [direction,p.property.ne,p.property.ne']
    norm_num
  half := by
    rw [half,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
    exact sum_congr rfl fun p _ => roots_weight hS p

theorem full (hS : IsDefiningSU S) : FullRank (roots hS).rootWeight := by
  have : NeZero d := ⟨by have := S.two_le; omega⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := coords_lift u
  have hc (i j : Fin d) (hij : i < j) : v i = v j := by
    have h := hu ⟨(i,j),hij⟩
    rw [roots_weight,coords_direction] at h
    exact sub_eq_zero.mp h
  have he (i : Fin d) : v i = v 0 := by
    rcases eq_or_lt_of_le (Fin.zero_le i) with h | h
    · rw [← h]
    exact (hc _ _ h).symm
  have hz : v 0 = 0 := by
    rw [sum_congr rfl fun i _ => he i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne d))
  funext a
  exact sum_eq_zero fun i _ => by rw [he i,hz,mul_zero]

/-- The weight of a row of height a has grade zero or one on every root. -/
def ray (d a : ℕ) : Axis d → ℝ := coords fun i => if i.val < a then 1 else 0

lemma ray_grade [NeZero d] (a : ℕ) (p : Pair d) :
    ray d a ⬝ᵥ coords (direction p) = if p.val.1.val < a ∧ a ≤ p.val.2.val then 1 else 0 := by
  have hp : p.val.1.val < p.val.2.val := p.property
  rw [ray,coords_direction]
  by_cases h₁ : p.val.1.val < a <;> by_cases h₂ : p.val.2.val < a
  · simp [h₁,h₂]
  · simp [h₁,h₂,not_lt.mp h₂]
  · omega
  simp [h₁,h₂]

end Kpz.Yangian.Unitary
