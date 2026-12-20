import Target

open Matrix Finset
open scoped BigOperators Matrix
namespace WitnessRemoval

abbrev G := GaussianInt
abbrev X := Fin 4 × Fin 4

def ii : G := ⟨0,1⟩

def doubledBasis (b : Fin 5) : Matrix (Fin 4) (Fin 4) G :=
  ![(2 : G) • (1 : Matrix (Fin 4) (Fin 4) G),
    !![1,1,1,1; 1,1,-1,-1; 1,-1,1,-1; 1,-1,-1,1],
    !![1,1,1,1; ii,ii,-ii,-ii; ii,-ii,ii,-ii; -1,1,1,-1],
    !![1,1,1,1; 1,1,-1,-1; ii,-ii,ii,-ii; -ii,ii,ii,-ii],
    !![1,1,1,1; ii,ii,-ii,-ii; 1,-1,1,-1; -ii,ii,ii,-ii]] b

def shiftG : Matrix X X G :=
  ∑ l : Fin 4, Matrix.single (l,l+2) (l,l+2) (1:G)

def projectorG (α : Fin 5) (i : Fin 4) : Matrix (Fin 4) (Fin 4) G :=
  Matrix.vecMulVec (fun x => doubledBasis α x i) (fun x => star (doubledBasis α x i))

def witnessG (T : Finset (Fin 5)) : Matrix X X G :=
  ((4 : G)*((T.card:G)+3)) • 1 - (16:G) • shiftG -
    (T.erase 0).sum (fun α => ∑ i : Fin 4,
      Matrix.kronecker (projectorG α i) ((projectorG α i).map star))

def pt {R : Type*} (A : Matrix X X R) : Matrix X X R :=
  Matrix.of fun x y => A (x.1,y.2) (y.1,x.2)

def rankOne {R : Type*} [Mul R] [Star R] (v : X → R) : Matrix X X R :=
  Matrix.vecMulVec v (star v)

def differenceG (x y : X) (z : X) : G :=
  (if z=x then 1 else 0) - (if z=y then 1 else 0)

def decompAG : Matrix X X G :=
  rankOne (differenceG (0,0) (2,2)) + rankOne (differenceG (1,1) (3,3))

def decompBG : Matrix X X G :=
  rankOne (differenceG (0,1) (1,0)) + rankOne (differenceG (0,3) (3,0)) +
  rankOne (differenceG (1,2) (2,1)) + rankOne (differenceG (2,3) (3,2))

def bellG (l : Fin 16) (x : X) : G :=
  let a := l.val / 4
  let b := l.val % 4
  if x.2.val = x.1.val ^^^ a then
    if (b &&& x.1.val) = 1 ∨ (b &&& x.1.val) = 2 then -1 else 1
  else 0

def support : Finset (Fin 16) := {0,5,8,10,11,12}
def supportPT : Finset (Fin 16) := {3,4,8,9,10,12}
def kept : Finset (Fin 5) := {0,1,2,3}

def rhoG : Matrix X X G := ∑ l ∈ support, rankOne (bellG l)
def rhoPTG : Matrix X X G := ∑ l ∈ supportPT, rankOne (bellG l)

def diagG (x : X) : G := if x.1=x.2 then 1 else 0

lemma doubled_unitary : ∀ b : Fin 5, ∀ i j : Fin 4,
    ((doubledBasis b)ᴴ * doubledBasis b) i j = if i=j then 4 else 0 := by decide

lemma doubled_unbiased : ∀ b c : Fin 5, b ≠ c → ∀ i j : Fin 4,
    (((doubledBasis b)ᴴ * doubledBasis c) i j).norm = 4 := by decide

lemma full_decompositionG : ∀ x y : X,
    witnessG univ x y = (16:G) • (decompAG + pt decompBG) x y := by
  have h : ∀ a b c d : Fin 4, witnessG univ (a,b) (c,d) =
      (16:G) • (decompAG + pt decompBG) (a,b) (c,d) := by decide
  rintro ⟨a,b⟩ ⟨c,d⟩
  exact h a b c d

lemma transpose_row_0 : ∀ b c d : Fin 4,
    pt rhoG (0,b) (c,d) = rhoPTG (0,b) (c,d) := by decide

lemma transpose_row_1 : ∀ b c d : Fin 4,
    pt rhoG (1,b) (c,d) = rhoPTG (1,b) (c,d) := by decide

lemma transpose_row_2 : ∀ b c d : Fin 4,
    pt rhoG (2,b) (c,d) = rhoPTG (2,b) (c,d) := by decide

lemma transpose_row_3 : ∀ b c d : Fin 4,
    pt rhoG (3,b) (c,d) = rhoPTG (3,b) (c,d) := by decide

lemma rho_transposeG : ∀ x y : X, pt rhoG x y = rhoPTG x y := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  fin_cases a
  · exact transpose_row_0 b c d
  · exact transpose_row_1 b c d
  · exact transpose_row_2 b c d
  · exact transpose_row_3 b c d

lemma full_negativeG : star diagG ⬝ᵥ (witnessG univ *ᵥ diagG) = (-128:G) := by decide

lemma reduced_traceG : Matrix.trace (witnessG kept * rhoG) = (-32:G) := by decide

end WitnessRemoval
