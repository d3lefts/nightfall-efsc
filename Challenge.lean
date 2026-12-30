module
public import Mathlib
@[expose] public section
open scoped BigOperators NumberField

/-! Effective finite structural classification. The cutoff is a concrete natural-number expression. The finite catalogue is quantified existentially, with exact geometric membership. No external proof dependency is imported. -/

namespace Nightfall.PoweredClosure

section
variable {K : Type*} [Field K]
variable {D J : Type*} [Fintype D] [DecidableEq D]

def param (a : J → K) (E : J → D → ℤ) (x : D → Kˣ) (j : J) : K :=
  a j * ∏ i, ((x i ^ E j i : Kˣ) : K)

def affineClosure (S : Set (J → K)) : Set (J → K) :=
  {z | ∀ P : MvPolynomial J K, (∀ x ∈ S, MvPolynomial.eval x P = 0) →
    MvPolynomial.eval z P = 0}

end
end Nightfall.PoweredClosure

namespace Nightfall.PoweredClosure

section
variable {K J I D L : Type*} [Field K] [Fintype D] [DecidableEq D]

def admissible (q n : ℕ) (b : I → Kˣ) : Prop :=
  ∀ i, ∃ u : Kˣ, u ^ q = 1 ∧ u ^ n = b i

end
end Nightfall.PoweredClosure

namespace Nightfall.PoweredClosure
open NumberField
section
variable {K D J : Type*} [Field K] [NumberField K] [Fintype D] [Fintype J]

noncomputable def polynomialCollisionSystem (P : J → MvPolynomial D K) (j : J) :
    MvPolynomial (D ⊕ D) K :=
  MvPolynomial.rename Sum.inl (P j) - MvPolynomial.rename Sum.inr (P j)

end
end Nightfall.PoweredClosure

namespace Nightfall.FiniteClassification

section


def assembleSupport {I K : Type*} [DecidableEq I] [MonoidWithZero K]
    (S : Finset I) (u : S → Kˣ) (i : I) : K :=
  if h : i ∈ S then (u ⟨i,h⟩ : K) else 0

end
end Nightfall.FiniteClassification

namespace Nightfall.FiniteClassification

section
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [DecidableEq K]

structure LaurentPiece (K : Type*) [Field K] (n : ℕ) where
  dimension : ℕ
  phase : Fin n → K
  exponent : Fin n → Fin dimension → ℤ
  deriving DecidableEq

def LaurentPiece.points {n : ℕ} (p : LaurentPiece K n) : Set (Fin n → K) :=
  Set.range (Nightfall.PoweredClosure.param p.phase p.exponent)

end
end Nightfall.FiniteClassification

namespace Nightfall.Flagship
open Module NumberField
section
variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

abbrev TorusCharacterPoint (D K : Type) [Field K] :=
  (D → ℤ) →ₗ[ℤ] Additive Kˣ

noncomputable def torusPoint (x : D → Kˣ) : TorusCharacterPoint D K :=
  (Pi.basisFun ℤ D).constr ℤ (fun i => Additive.ofMul (x i))

structure SplitCoset (D K : Type) [Field K] where
  basis : Basis D ℤ (D → ℤ)
  fixed : Finset D
  phase : D → Additive Kˣ

def SplitCoset.Holds (C : SplitCoset D K) (p : TorusCharacterPoint D K) : Prop :=
  ∀ i ∈ C.fixed, p (C.basis i) = C.phase i

def systemTerms (P : J → MvPolynomial D K) : Finset (D →₀ ℕ) :=
  Finset.univ.biUnion (fun j => (P j).support)

def systemCoefficient (P : J → MvPolynomial D K) (j : J) (i : systemTerms P) : K :=
  (P j).coeff i.val

noncomputable def coefficientCoordinates (pb : PowerBasis ℚ K) (P : J → MvPolynomial D K)
    (j : J) (i : systemTerms P) (d : Fin pb.dim) : ℚ :=
  pb.basis.repr (systemCoefficient P j i) d

def coordinateSupport (x : D → K) : Finset D :=
  Finset.univ.filter (fun i => x i ≠ 0)

def supportedUnits (x : D → K) : coordinateSupport x → Kˣ :=
  fun i => Units.mk0 (x i.val) (Finset.mem_filter.mp i.property).2

def poweredPolynomialSolutions (P : J → MvPolynomial D K) (n : ℕ) : Set (D → K) :=
  {z | ∃ x : D → K, (∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0) ∧
    (fun i => x i ^ n) = z}

end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module
section
variable {D K : Type} [Field K] [NumberField K] [Fintype D] [DecidableEq D]

noncomputable def SplitCoset.paramPhase (C : SplitCoset D K) (j : D) : K :=
  ∏ i ∈ C.fixed, ((C.phase i).toMul ^ C.basis.repr ((Pi.basisFun ℤ D) j) i : Kˣ).val

noncomputable def SplitCoset.paramExponent (C : SplitCoset D K) (j i : D) : ℤ :=
  if i ∈ C.fixed then 0 else C.basis.repr ((Pi.basisFun ℤ D) j) i

noncomputable def SplitCoset.fixedPhase (C : SplitCoset D K) (i : D) : Kˣ :=
  if i ∈ C.fixed then (C.phase i).toMul else 1

def affinePad (S : Finset D) (x : S → K) (j : D) : K :=
  if h : j ∈ S then x ⟨j,h⟩ else 0

end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField
section
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

def cauchyB {d : ℕ} (c : Fin d → ℤ) : ℕ :=
  1 + ∑ i, (c i).natAbs

def coordinateHeight {d : ℕ} (B : ℕ) (r : Fin d → ℚ) : ℕ :=
  ∑ i, (max (r i).num.natAbs (r i).den + i.val * B + 2)

def discMajorant (degree B : ℕ) : ℕ := (((2*B)^2)^degree)^degree

end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField
section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

def presentationCoefficient {m : ℕ} (pb : PowerBasis ℚ K)
    (r : J → Fin m → Fin pb.dim → ℚ) (j : J) (i : Fin m) : K :=
  ∑ k : Fin pb.dim, (r j i k : K) * pb.gen ^ k.val

end
end Nightfall.Flagship

namespace Nightfall.Flagship

section
variable {K D I J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype D]
  [DecidableEq D] [Fintype I] [DecidableEq I] [Fintype J]

noncomputable def plainMonomial (e : D → ℕ) : MvPolynomial D K :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1

end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField
section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

noncomputable def presentationPolynomial {m d : ℕ} (pb : PowerBasis ℚ K)
    (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ) (j : J) :
    MvPolynomial (Fin d) K :=
  ∑ i : Fin m, MvPolynomial.C (presentationCoefficient pb r j i) * plainMonomial (α i)

def indexOf {m : ℕ} (S : Finset (Fin m)) : Fin S.card ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField
section
variable {I J : Type} [Fintype I] [Fintype J]

/-- The frozen effective threshold, with ABC's scale written as ordinary integer arithmetic. -/
def publicationEffectiveThreshold (degree terms discBound : ℕ) (H : J → I → ℕ) : ℕ :=
  let t := max degree terms
  let g (s : ℕ) := 2 ^ 2 ^ ((s + 1) * s)
  2 ^ g (t + 14) * (1 + discBound + g (t + 5)^terms *
    (1 + terms + ∑ j, ∑ i, H j i))
end

section
variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]

noncomputable def publicationPolynomialThreshold (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (P : J → MvPolynomial D K) : ℕ :=
  publicationEffectiveThreshold pb.dim (systemTerms P).card (discMajorant pb.dim (cauchyB c))
    (fun j i => coordinateHeight (cauchyB c) (coefficientCoordinates pb P j i))
end

section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]

def publicationPresentationThreshold {m : ℕ} (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (r : J → Fin m → Fin pb.dim → ℚ) : ℕ :=
  publicationEffectiveThreshold pb.dim m (discMajorant pb.dim (cauchyB c))
    (fun j i => coordinateHeight (cauchyB c) (r j i))
end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField Nightfall.PoweredClosure
section
variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]
theorem publication_collision_dichotomy [Nonempty D]
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial D K) :
    let C := polynomialCollisionSystem P
    let N := publicationPolynomialThreshold pb c C
    let F : (D → K) → J → K := fun x j => MvPolynomial.eval x (P j)
    let q := NumberField.Units.torsionOrder K
    (∀ n, 0 < n → ∃ x y : D → K, x ≠ y ∧
      F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
    (∀ n, 0 < n → N ≤ n →
      (Function.Injective (fun x : D → K => F (fun i => x i ^ n)) ↔ n.Coprime q)) := by sorry
end
end Nightfall.Flagship

namespace Nightfall.Flagship
open Module NumberField Nightfall.FiniteClassification Nightfall.PoweredClosure
section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]
theorem publication_finite_catalogue {d : ℕ}
    (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (hc : pb.gen ^ pb.dim + ∑ i : Fin pb.dim, (c i : K) * pb.gen ^ i.val = 0)
    (P : J → MvPolynomial (Fin d) K) :
    ∃ (m : ℕ) (r : J → Fin m → Fin pb.dim → ℚ) (α : Fin m → Fin d → ℕ)
      (C : (S : Finset (Fin d)) → Finset (LaurentPiece K S.card)),
      let N := max (publicationPresentationThreshold pb c r)
        (publicationPolynomialThreshold pb c P)
      let q := NumberField.Units.torsionOrder K
      let Vn (n : ℕ) (x : Fin d → K) :=
        ∀ j, MvPolynomial.eval (fun i => x i ^ n) (P j) = 0
      let U (S : Finset (Fin d)) (x : S → Kˣ) := fun k => (x (indexOf S k) : K)
      let F (x : Fin d → K) := fun j => MvPolynomial.eval x (P j)
      let R := polynomialCollisionSystem P
      let Nc := publicationPolynomialThreshold pb c R
      (∀ j, presentationPolynomial pb r α j = P j) ∧
      (∀ x n, N ≤ n → (Vn n x ↔
        ∃ t ∈ C (coordinateSupport x), U (coordinateSupport x) (fun k => supportedUnits x k ^ n) ∈ t.points)) ∧
      (∀ (S : Finset (Fin d)) (x : S → Kˣ),
        (∃ t ∈ C S, U S x ∈ t.points) ↔
          ∃ z : SplitCoset S K, (∀ i, q • z.phase i = 0) ∧
            (∀ (u : S → Kˣ) j,
              MvPolynomial.eval (affinePad S (param z.paramPhase z.paramExponent u)) (P j) = 0) ∧
            z.Holds (torusPoint x)) ∧
      (∀ x n m, N ≤ n → N ≤ m → n % q = m % q → (Vn n x ↔ Vn m x)) ∧
      (∀ (S : Finset (Fin d)) n, N ≤ n →
        ((∃ x : S → Kˣ, Vn n (assembleSupport S x)) ↔
          ∃ x : S → Kˣ, (∀ i, ((x i : K) ^ q = 1)) ∧ Vn n (assembleSupport S x))) ∧
      (∃ B : (S : Finset (Fin d)) → Finset (SplitCoset S K),
        ∀ n, N ≤ n → affineClosure (poweredPolynomialSolutions P n) =
          {z | ∃ (S : Finset (Fin d)) (k : SplitCoset S K), k ∈ B S ∧
            z ∈ affineClosure {b : Fin d → K |
              admissible q (n.gcd q) k.fixedPhase ∧
              ∃ u : S → Kˣ, affinePad S (param k.paramPhase k.paramExponent u) = b}}) ∧
      (0 < d → ((∀ n, 0 < n → ∃ x y : Fin d → K, x ≠ y ∧
        F (fun i => x i ^ n) = F (fun i => y i ^ n)) ∨
        (∀ n, 0 < n → Nc ≤ n →
          (Function.Injective (fun x : Fin d → K => F (fun i => x i ^ n)) ↔ n.Coprime q)))) := by sorry
end
end Nightfall.Flagship
