import GaussianCertificate

open Matrix Finset
open scoped BigOperators Matrix ComplexConjugate
namespace WitnessRemoval

abbrev ofG := GaussianInt.toComplex

def embed {n : Type*} [Fintype n] [DecidableEq n] : Matrix n n G →+* Matrix n n ℂ :=
  ofG.mapMatrix

lemma embed_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n G) (x y : n) : embed M x y = ofG (M x y) := rfl

lemma embed_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n G) :
    embed Mᴴ = (embed M)ᴴ := by
  ext i j
  exact GaussianInt.toComplex_star _

lemma embed_smul {n : Type*} [Fintype n] [DecidableEq n] (a : G) (M : Matrix n n G) :
    embed (a • M) = ofG a • embed M := by
  ext i j
  exact map_mul ofG _ _

lemma embed_pt (M : Matrix X X G) : embed (pt M) = pt (embed M) := rfl

noncomputable def basis (b : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • embed (doubledBasis b)

lemma gram_basis (b c : Fin 5) :
    (basis b)ᴴ * basis c = (1/4:ℂ) • embed ((doubledBasis b)ᴴ * doubledBasis c) := by
  unfold basis
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, ← embed_conjTranspose,
    ← map_mul, smul_smul]
  norm_num

theorem basis_unitary (b : Fin 5) : basis b ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [star_eq_conjTranspose, gram_basis]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, embed_apply, doubled_unitary]
  by_cases h : i=j <;> simp [Matrix.one_apply,h,map_ofNat ofG]

theorem basis_zero : basis 0 = 1 := by
  unfold basis doubledBasis
  change (1/2:ℂ) • embed ((2:G) • (1 : Matrix (Fin 4) (Fin 4) G)) = 1
  rw [embed_smul,map_one,map_ofNat,smul_smul]
  norm_num

lemma map_normSq (z : G) : Complex.normSq (ofG z) = z.norm := by
  rw [GaussianInt.toComplex_def₂,Complex.normSq_apply,Zsqrtd.norm]
  push_cast
  ring

theorem basis_unbiased (b c : Fin 5) (h : b≠c) (i j : Fin 4) :
    ‖((basis b)ᴴ * basis c) i j‖^2 = 1/4 := by
  rw [gram_basis]
  simp only [Matrix.smul_apply,smul_eq_mul,embed_apply,norm_mul,mul_pow,Complex.sq_norm,
    map_normSq,doubled_unbiased b c h i j]
  norm_num

noncomputable def projectorC (b : Fin 5) (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec (fun x => basis b x i) (fun x => star (basis b x i))

lemma projectorC_scaled (b : Fin 5) (i : Fin 4) :
    projectorC b i = (1/4:ℂ) • embed (projectorG b i) := by
  ext x y
  simp [projectorC, basis, projectorG, vecMulVec_apply, embed_apply,
    map_mul, star_mul, GaussianInt.toComplex_star]
  ring

lemma conjugate_embed {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n G) :
    (embed M).map star = embed (M.map star) := by
  ext i j
  exact (GaussianInt.toComplex_star _).symm

lemma embed_kronecker (A B : Matrix (Fin 4) (Fin 4) G) :
    embed (Matrix.kronecker A B) = Matrix.kronecker (embed A) (embed B) := by
  ext i j
  exact map_mul ofG _ _

lemma kronecker_term_scaled (b : Fin 5) (i : Fin 4) :
    Matrix.kronecker (projectorC b i) ((projectorC b i).map star) =
      (1/16:ℂ) • embed (Matrix.kronecker (projectorG b i) ((projectorG b i).map star)) := by
  rw [projectorC_scaled, embed_kronecker]
  ext a d
  simp [Matrix.smul_apply, embed_apply, GaussianInt.toComplex_star]
  rw [map_ofNat]
  ring

def shiftC : Matrix X X ℂ :=
  ∑ l : Fin 4, Matrix.single (l,l+2) (l,l+2) (1:ℂ)

lemma shiftC_eq_embed : shiftC = embed shiftG := by
  ext i j
  simp [shiftC, shiftG, embed_apply, Matrix.sum_apply, Matrix.single_apply]

noncomputable def witnessC (T : Finset (Fin 5)) : Matrix X X ℂ :=
  (((4:ℂ)+(T.card:ℂ)-1)/(4:ℂ)) • 1 - shiftC -
    (T.erase 0).sum (fun α => ∑ i : Fin 4,
      Matrix.kronecker (projectorC α i) ((projectorC α i).map star))

theorem witnessC_scaled (T : Finset (Fin 5)) :
    witnessC T = (1/16:ℂ) • embed (witnessG T) := by
  unfold witnessC witnessG
  rw [shiftC_eq_embed]
  simp_rw [kronecker_term_scaled, ← Finset.smul_sum, map_sub, embed_smul, map_one, map_mul,
    map_ofNat, map_add, map_natCast, map_sum, smul_sub, smul_smul]
  have h₁ : (((4:ℂ)+(T.card:ℂ)-1)/(4:ℂ)) =
      1/16 * (4 * ((T.card:ℂ)+3)) := by ring
  rw [h₁]
  norm_num [map_ofNat ofG]

end WitnessRemoval

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
namespace WitnessRemoval

lemma rankOne_psd (v : X → ℂ) : (rankOne v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma trace_rankOne_nonnegative (A : Matrix X X ℂ) (hA : A.PosSemidef) (v : X → ℂ) :
    0 ≤ (A * rankOne v).trace := by
  rw [rankOne, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact hA.dotProduct_mulVec_nonneg v

lemma trace_sum_rankOne_nonnegative {ι : Type*}
    (A : Matrix X X ℂ) (hA : A.PosSemidef) (s : Finset ι) (v : ι → X → ℂ) :
    0 ≤ (A * ∑ i ∈ s, rankOne (v i)).trace := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_nonneg (fun i _ => trace_rankOne_nonnegative A hA (v i))

def transposePair : X × X ≃ X × X where
  toFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  invFun ij := ((ij.1.1,ij.2.2),(ij.2.1,ij.1.2))
  left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

lemma trace_pt (A B : Matrix X X ℂ) : (pt A * B).trace = (A * pt B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h := Equiv.sum_comp transposePair (fun ij =>
    A ij.1 ij.2 * pt B ij.2 ij.1)
  simpa only [Fintype.sum_prod_type, transposePair, Equiv.coe_fn_mk, pt, Matrix.of_apply]
    using h

theorem negative_ppt_excludes_decomposition (W : Matrix X X ℂ)
    (s t : Finset (Fin 16)) (v : Fin 16 → X → ℂ)
    (hpt : pt (∑ i ∈ s, rankOne (v i)) = ∑ i ∈ t, rankOne (v i))
    (hneg : (W * ∑ i ∈ s, rankOne (v i)).trace = (-2:ℂ)) :
    ¬ ∃ A B : Matrix X X ℂ, A.PosSemidef ∧ B.PosSemidef ∧ W=A+pt B := by
  rintro ⟨A,B,hA,hB,rfl⟩
  rw [add_mul,Matrix.trace_add,trace_pt,hpt] at hneg
  have hleft := trace_sum_rankOne_nonnegative A hA s v
  have hright := trace_sum_rankOne_nonnegative B hB t v
  have hsum := add_nonneg hleft hright
  rw [hneg] at hsum
  norm_num at hsum

end WitnessRemoval

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder
namespace WitnessRemoval

lemma embed_rankOne (v : X → G) : embed (rankOne v) = rankOne (ofG ∘ v) := by
  ext i j
  simp only [rankOne,embed_apply,vecMulVec_apply,Pi.star_apply,map_mul,Function.comp_apply]
  rw [GaussianInt.toComplex_star,Complex.star_def]

lemma decompA_psd : (embed decompAG).PosSemidef := by
  unfold decompAG
  simp_rw [map_add,embed_rankOne]
  exact (rankOne_psd _).add (rankOne_psd _)

lemma decompB_psd : (embed decompBG).PosSemidef := by
  unfold decompBG
  simp_rw [map_add,embed_rankOne]
  exact (((rankOne_psd _).add (rankOne_psd _)).add (rankOne_psd _)).add (rankOne_psd _)

theorem decomp_full :
    witnessC univ = embed decompAG + pt (embed decompBG) := by
  have hg : witnessG univ = (16:G) • (decompAG + pt decompBG) := by
    apply Matrix.ext
    intro i j
    exact full_decompositionG i j
  rw [witnessC_scaled,hg,embed_smul,map_add,embed_pt,smul_smul,map_ofNat]
  norm_num

theorem full_not_psd : ¬ (witnessC univ).PosSemidef := by
  intro hpsd
  let v : X → ℂ := ofG ∘ diagG
  have hn := congrArg ofG full_negativeG
  have he (i : X) : ofG ((witnessG univ *ᵥ diagG) i) = (embed (witnessG univ) *ᵥ v) i :=
    RingHom.map_mulVec ofG _ _ _
  have hl (i : X) : (ofG ∘ star diagG) i = (star v) i := GaussianInt.toComplex_star _
  have hh : star v ⬝ᵥ (embed (witnessG univ) *ᵥ v) = (-128:ℂ) := by
    have h₁ : ofG ∘ (witnessG univ *ᵥ diagG) = embed (witnessG univ) *ᵥ v := funext he
    rw [RingHom.map_dotProduct,funext hl,h₁,map_neg,map_ofNat] at hn
    exact hn
  have h := hpsd.dotProduct_mulVec_nonneg v
  rw [witnessC_scaled,smul_mulVec,dotProduct_smul,hh,smul_eq_mul] at h
  norm_num at h

lemma rhoC_sum :
    embed rhoG = ∑ i ∈ support, rankOne (ofG ∘ bellG i) := by
  unfold rhoG
  simp_rw [map_sum,embed_rankOne]

lemma rhoPTC_sum :
    embed rhoPTG = ∑ i ∈ supportPT, rankOne (ofG ∘ bellG i) := by
  unfold rhoPTG
  simp_rw [map_sum,embed_rankOne]

lemma rhoC_partialTranspose : pt (embed rhoG) = embed rhoPTG := by
  have he : pt rhoG = rhoPTG := Matrix.ext rho_transposeG
  rw [← embed_pt,he]

lemma reduced_traceC : (witnessC kept * embed rhoG).trace = (-2:ℂ) := by
  have hn := congrArg ofG reduced_traceG
  have hmap (M : Matrix X X G) : ofG M.trace = (embed M).trace :=
    AddMonoidHom.map_trace ofG M
  rw [hmap,map_mul,map_neg,map_ofNat] at hn
  rw [witnessC_scaled,Matrix.smul_mul,Matrix.trace_smul,hn,smul_eq_mul]
  norm_num

theorem reduced_not_decomposable :
    ¬ ∃ A B : Matrix X X ℂ, A.PosSemidef ∧ B.PosSemidef ∧ witnessC kept=A+pt B := by
  apply negative_ppt_excludes_decomposition (witnessC kept) support supportPT
    (fun i => ofG ∘ bellG i)
  · rw [← rhoC_sum, ← rhoPTC_sum]
    exact rhoC_partialTranspose
  · rw [← rhoC_sum]
    exact reduced_traceC

end WitnessRemoval
