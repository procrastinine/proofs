import Kpz.YangianCorrected.UnitaryWindows
import Kpz.YangianCorrected.CoefficientMap
import Kpz.YangianCorrected.PhysicalSymbol

/-!
# Unitary windows under star homomorphisms

The unitary matrix of an interval is computed from the spins and the
corrections by algebraic operations and one convergent iteration. It is
therefore compatible with every star homomorphism of the physical matrix
algebra.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected

variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ]

section Amplify

private lemma one_entry (φ : Mat α →⋆ₐ[ℂ] Mat β) (i j : κ) :
    φ (Matrix.of fun a b => (1 : Matrix (κ × α) (κ × α) ℂ) (i,a) (j,b)) =
      Matrix.of fun a b => (1 : Matrix (κ × β) (κ × β) ℂ) (i,a) (j,b) := by
  by_cases h : i = j
  · subst h
    have h₁ : (Matrix.of fun a b => (1 : Matrix (κ × α) (κ × α) ℂ) (i,a) (i,b)) = 1 := by
      ext a b; simp [Matrix.one_apply]
    have h₂ : (Matrix.of fun a b => (1 : Matrix (κ × β) (κ × β) ℂ) (i,a) (i,b)) = 1 := by
      ext a b; simp [Matrix.one_apply]
    rw [h₁,h₂,map_one]
  · have h₁ : (Matrix.of fun a b => (1 : Matrix (κ × α) (κ × α) ℂ) (i,a) (j,b)) = 0 := by
      ext a b; simp [Matrix.one_apply,h]
    have h₂ : (Matrix.of fun a b => (1 : Matrix (κ × β) (κ × β) ℂ) (i,a) (j,b)) = 0 := by
      ext a b; simp [Matrix.one_apply,h]
    rw [h₁,h₂,map_zero]

/-- A star homomorphism applied to the second factor. -/
def amplify (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Mat α →⋆ₐ[ℂ] Mat β) :
    Matrix (κ × α) (κ × α) ℂ →⋆ₐ[ℂ] Matrix (κ × β) (κ × β) ℂ where
  toFun X := Matrix.of fun p q => φ (Matrix.of fun a b => X (p.1,a) (q.1,b)) p.2 q.2
  map_one' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [of_apply,one_entry]
    rfl
  map_mul' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h : (Matrix.of fun a b => (X*Y) (i,a) (j,b)) =
        ∑ k, (Matrix.of fun a b => X (i,a) (k,b)) * (Matrix.of fun a b => Y (k,a) (j,b)) := by
      ext a b
      simp only [of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
    rw [of_apply,h,map_sum]
    simp only [map_mul,Matrix.mul_apply,Matrix.sum_apply,of_apply,Fintype.sum_prod_type]
  map_zero' := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h : (Matrix.of fun a b => (0 : Matrix (κ × α) (κ × α) ℂ) (i,a) (j,b)) = 0 := rfl
    rw [of_apply,h,map_zero]
    rfl
  map_add' X Y := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h : (Matrix.of fun a b => (X+Y) (i,a) (j,b)) =
        (Matrix.of fun a b => X (i,a) (j,b)) + Matrix.of fun a b => Y (i,a) (j,b) := rfl
    rw [of_apply,h,map_add]
    rfl
  commutes' z := by
    have h (β : Type) [Fintype β] [DecidableEq β] (i j : κ) :
        (Matrix.of fun a b => (algebraMap ℂ (Matrix (κ × β) (κ × β) ℂ) z) (i,a) (j,b)) =
          z • Matrix.of fun a b => (1 : Matrix (κ × β) (κ × β) ℂ) (i,a) (j,b) := by
      ext a b
      simp [Algebra.algebraMap_eq_smul_one]
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [of_apply,h,map_smul,one_entry,← h]
    rfl
  map_star' X := by
    ext ⟨i,a⟩ ⟨j,b⟩
    have h : (Matrix.of fun a b => (star X) (i,a) (j,b)) =
        star (Matrix.of fun a b => X (j,a) (i,b)) := rfl
    rw [of_apply,h,map_star]
    rfl

/-- The same map with the factors in the other order. -/
def amplifyLeft (κ : Type) [Fintype κ] [DecidableEq κ] (φ : Mat α →⋆ₐ[ℂ] Mat β) :
    Matrix (α × κ) (α × κ) ℂ →⋆ₐ[ℂ] Matrix (β × κ) (β × κ) ℂ :=
  ((reindexStarAlgEquiv ℂ ℂ (Equiv.prodComm κ β)).toStarAlgHom.comp (amplify κ φ)).comp
    (reindexStarAlgEquiv ℂ ℂ (Equiv.prodComm α κ)).toStarAlgHom

variable (φ : Mat α →⋆ₐ[ℂ] Mat β)

lemma amplify_entry (X : Matrix (κ × α) (κ × α) ℂ) (i j : κ) (a b : β) :
    amplify κ φ X (i,a) (j,b) = φ (Matrix.of fun a b => X (i,a) (j,b)) a b := rfl

lemma amplifyLeft_entry (X : Matrix (α × κ) (α × κ) ℂ) (i j : κ) (a b : β) :
    amplifyLeft κ φ X (a,i) (b,j) = φ (Matrix.of fun a b => X (a,i) (b,j)) a b := rfl

end Amplify

variable (φ : Mat α →⋆ₐ[ℂ] Mat β)

namespace Fundamental

lemma physical_image (M : ℕ → Block (Mat α)) (n : ℕ) :
    physical (φ.toAlgHom.mapMatrix ∘ M) n = amplifyLeft (Fin 2) φ (physical M n) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [amplifyLeft_entry]
  change ((2:ℂ)⁻¹^n • φ (M n i j)) a b = φ ((2:ℂ)⁻¹^n • M n i j) a b
  rw [map_smul]

end Fundamental

lemma amplify_slot {r : ℕ} (i : Fin r) (X : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
    thA i (amplifyLeft (Fin 2) φ X) = amplifyLeft (Cfg 2 r) φ (thA i X) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [amplifyLeft_entry,thA_apply,thA_apply]
  by_cases h : y = Function.update x i (y i)
  · have he : (Matrix.of fun a b => thF i X (a,x) (b,y)) =
        Matrix.of fun a b => X (a,x i) (b,y i) := by
      ext a b
      exact ite_eq_left h
    rw [he]
    exact ite_eq_left h
  · have he : (Matrix.of fun a b => thF i X (a,x) (b,y)) = 0 := by
      ext a b
      exact ite_eq_right h
    rw [he,map_zero]
    exact ite_eq_right h

namespace Polar
open Filter Topology

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {X : A × A}

lemma iterates_map (f : A →⋆ₐ[ℂ] B) (X : A × A) (n : ℕ) :
    iterates (Prod.map f f X) n = Prod.map f f (iterates X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterates,iterates,ih]
    simp only [update,delta,Prod.map,map_sub,map_smul,map_mul,map_one]

/-- The polar iteration commutes with a star homomorphism where it converges. -/
lemma normalize_map (f : A →⋆ₐ[ℂ] B) (h : ‖delta X‖ ≤ 1/2) :
    normalize (Prod.map f f X) = Prod.map f f (normalize X) := by
  have hc : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le f x
  refine Tendsto.limUnder_eq ?_
  have he : iterates (Prod.map f f X) = Prod.map f f ∘ iterates X :=
    funext fun n => iterates_map f X n
  rw [he]
  exact ((hc.prodMap hc).tendsto _).comp (converge h)

end Polar

namespace Symmetric
open Fundamental
variable {p s : ℕ} {M : ℕ → Block (Mat α)}

lemma coefficients_image (M : ℕ → Block (Mat α)) (s : ℕ) (i : Fin s) (n : ℕ) :
    coefficients (φ.toAlgHom.mapMatrix ∘ M) s i n =
      amplifyLeft (Cfg 2 s) φ (coefficients M s i n) := by
  rw [coefficients,coefficients,physical_image,amplify_slot]

lemma fuse_image (M : ℕ → Block (Mat α)) (s m : ℕ) (z : ℂ) :
    Doublet.fuse (coefficients (φ.toAlgHom.mapMatrix ∘ M) s) label m z =
      amplifyLeft (Cfg 2 s) φ (Doublet.fuse (coefficients M s) label m z) := by
  rw [Doublet.fuse,Doublet.fuse,map_list_prod,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply,Doublet.trunc,map_sum,map_smul,coefficients_image]

/-- The contraction to the symmetric space is a combination of the entries in the register. -/
lemma contraction_slice (s : ℕ) (Y : PairM β (Cfg 2 s)) (i j : SymIdx 2 s) :
    (Matrix.of fun a b => (contraction β s Y) (i,a) (j,b)) =
      ∑ x, ∑ y, (star (symJ 2 s x i) * symJ 2 s y j) • Matrix.of fun a b => Y (a,x) (b,y) := by
  ext a b
  change ((inclusion β s)ᴴ * Y * inclusion β s) (i,a) (j,b) = _
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,inclusion,conjTranspose_apply,of_apply,
    apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),Finset.sum_comm]
  simp only [ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma contraction_image (s : ℕ) (X : PairM α (Cfg 2 s)) :
    contraction β s (amplifyLeft (Cfg 2 s) φ X) = amplify (SymIdx 2 s) φ (contraction α s X) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [amplify_entry,contraction_slice s X i j]
  have h' := congrFun (congrFun (contraction_slice s (amplifyLeft (Cfg 2 s) φ X) i j) a) b
  rw [of_apply] at h'
  rw [h']
  simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply]
  rfl

lemma trial_image (M : ℕ → Block (Mat α)) (p s : ℕ) (z : ℂ) :
    trial (φ.toAlgHom.mapMatrix ∘ M) p s z = amplify (SymIdx 2 s) φ (trial M p s z) := by
  rw [trial,fuse_image,contraction_image,trial]

lemma polished_image {z : ℂ} (h : ‖Polar.delta (Doublet.reflected (trial M p s) z)‖ ≤ 1/2) :
    polished (φ.toAlgHom.mapMatrix ∘ M) p s z = amplify (SymIdx 2 s) φ (polished M p s z) := by
  have he : Doublet.reflected (trial (φ.toAlgHom.mapMatrix ∘ M) p s) z =
      Prod.map (amplify (SymIdx 2 s) φ) (amplify (SymIdx 2 s) φ)
        (Doublet.reflected (trial M p s) z) := by
    simp only [Doublet.reflected,trial_image,Prod.map,map_star]
  change (Polar.normalize (Doublet.reflected (trial (φ.toAlgHom.mapMatrix ∘ M) p s) z)).2 = _
  rw [he,Polar.normalize_map _ h]
  rfl

end Symmetric

namespace Cartesian.Family
open Symmetric Fundamental

variable {ι ι' : Type} {F : Family ι (Mat α)} {F' : Family ι' (Mat β)}
  {t : Finset ι} {t' : Finset ι'} {m n m' n' r r' L p s : ℕ} {K b u : ℝ}

/-- Two intervals agree under a star homomorphism. -/
structure Matches (φ : Mat α →⋆ₐ[ℂ] Mat β) (F : Family ι (Mat α)) (t : Finset ι) (m n : ℕ)
    (F' : Family ι' (Mat β)) (t' : Finset ι') (m' n' : ℕ) : Prop where
  spin : ∀ a, φ (Q F.S m n a) = Q F'.S m' n' a
  charge : ∀ a, φ (F.corrected t m n a) = F'.corrected t' m' n' a

lemma image_basis (q : Cartesian (Mat α)) :
    φ.toAlgHom ∘ basis q = basis (φ ∘ q) := by
  funext a
  cases a <;> simp [basis]

lemma image_double (q : Cartesian (Mat α)) :
    φ.toAlgHom ∘ double q = double (φ ∘ q) := by
  have h := image_basis φ q
  funext a
  have ha := congrFun h a
  simp only [Function.comp_apply] at ha
  simp only [double,level,Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,map_smul,ha]

lemma Matches.series {φ : Mat α →⋆ₐ[ℂ] Mat β} (g : Matches φ F t m n F' t' m' n')
    (h : F.Tested t r) (h' : F'.Tested t' r') (hm : m ≤ n) (hm' : m' ≤ n') :
    F'.stepSeries t' m' n' (fun _ => 1) =
      φ.toAlgHom.mapMatrix ∘ F.stepSeries t m n (fun _ => 1) := by
  have k := (h.solution hm fun _ => 1).map φ.toAlgHom
  have k' := h'.solution hm' fun _ => 1
  have hq : φ.toAlgHom ∘ total F.encoded.site m n = total F'.encoded.site m' n' := by
    have e₁ : total F.encoded.site m n = basis (Q F.S m n) := (basis_Q F m n).symm
    have e₂ : total F'.encoded.site m' n' = basis (Q F'.S m' n') := (basis_Q F' m' n').symm
    rw [e₁,e₂,image_basis]
    exact congrArg basis (funext g.spin)
  have hz : φ.toAlgHom ∘ F.encoded.parameter m n (F.active t m n) (fun _ => 1) =
      F'.encoded.parameter m' n' (F'.active t' m' n') (fun _ => 1) := by
    rw [parameter_eq,parameter_eq]
    have e := congrArg double (funext g.charge : φ ∘ F.corrected t m n = F'.corrected t' m' n')
    rw [← e,← image_double]
    funext a
    exact map_neg φ _
  rw [hq,hz] at k
  exact k'.unique k

variable [Nonempty α] [Nonempty β]

/-- The unitary matrices of matching intervals correspond to each other. -/
theorem Matches.value {φ : Mat α →⋆ₐ[ℂ] Mat β} (g : Matches φ F t m n F' t' m' n')
    (h : F.Tested t r) (h' : F'.Tested t' r') (hw : F.Windows t L K) (hw' : F'.Windows t' L K)
    (hR : Ready L K b p s) (hm : m ≤ n) (hn : n-m = n'-m') (hm' : m' ≤ n') {z : ℂ}
    (hz : ‖z‖ ≤ 1/2) :
    (h'.intervals hw' hR).value m' n' z =
      amplify (SymIdx 2 s) φ ((h.intervals hw hR).value m n z) := by
  by_cases he : m < n ∧ n-m ≤ L
  · have he' : m' < n' ∧ n'-m' ≤ L := by omega
    have e₁ : (h'.intervals hw' hR).value m' n' =
      polished (F'.stepSeries t' m' n' (fun _ => 1)) p s := ite_eq_left he'
    have e₂ : (h.intervals hw hR).value m n =
      polished (F.stepSeries t m n (fun _ => 1)) p s := ite_eq_left he
    rw [e₁,e₂,g.series h h' hm hm',polished_image φ
      ((h.approximation hw hR hm he.2).small z hz)]
  · rw [(h'.intervals hw' hR).elsewhere _ _ (by omega),
      (h.intervals hw hR).elsewhere _ _ he,map_one]

end Cartesian.Family

end Kpz.Yangian.Corrected
