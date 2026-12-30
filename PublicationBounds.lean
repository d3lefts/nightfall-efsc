module
public import FrozenFlagship
@[expose] public section
open scoped BigOperators NumberField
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
open Module NumberField
section
variable {I J : Type} [Fintype I] [Fintype J]
theorem effectiveThreshold_publication_eq (degree terms discBound : ℕ) (H : J → I → ℕ) :
    effectiveThreshold degree terms discBound H = publicationEffectiveThreshold degree terms discBound H := by
  simp only [effectiveThreshold, thresholdA, thresholdLevel, publicationEffectiveThreshold,
    GrowthScale.slowest_apply]
end

section
variable {K D J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype D] [DecidableEq D] [Fintype J]
theorem polynomialThreshold_publication_eq (pb : PowerBasis ℚ K) (c : Fin pb.dim → ℤ)
    (P : J → MvPolynomial D K) :
    polynomialThreshold pb.dim c P (coefficientCoordinates pb P) =
      publicationPolynomialThreshold pb c P := by
  unfold polynomialThreshold publicationPolynomialThreshold
  rw [effectiveThreshold_publication_eq]
end

section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype J]
theorem presentationThreshold_publication_eq {m : ℕ} (pb : PowerBasis ℚ K)
    (c : Fin pb.dim → ℤ) (r : J → Fin m → Fin pb.dim → ℚ) :
    presentationThreshold pb c r = publicationPresentationThreshold pb c r := by
  unfold presentationThreshold publicationPresentationThreshold
  rw [effectiveThreshold_publication_eq]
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
      (Function.Injective (fun x : D → K => F (fun i => x i ^ n)) ↔ n.Coprime q)) := by
  simpa only [polynomialThreshold_publication_eq] using polynomial_injectivity_dichotomy pb c hc P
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
          (Function.Injective (fun x : Fin d → K => F (fun i => x i ^ n)) ↔ n.Coprime q)))) := by
  obtain ⟨m, r, α, h⟩ := frozen_flagship pb c hc P
  refine ⟨m, r, α, executableSupportedCatalogue pb c (presentationCoefficient pb r) α, ?_⟩
  simpa only [presentationThreshold_publication_eq, polynomialThreshold_publication_eq,
    presentationRoots_card pb c hc] using h
end
end Nightfall.Flagship

#print axioms Nightfall.Flagship.publication_collision_dichotomy
#print axioms Nightfall.Flagship.publication_finite_catalogue
