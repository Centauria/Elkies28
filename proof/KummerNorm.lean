import NormalDescent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

open WeierstrassCurve Polynomial

namespace Elkies28.KummerNorm

noncomputable section

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- The norm of `x - X` in the two-division algebra is evaluation of the
corresponding cubic at `x` -- no splitting field or explicit roots are needed. -/
theorem norm_Cx_sub_X_eval_f (x : K) :
    Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) = W.f.eval x := by
  classical
  let pb := AdjoinRoot.powerBasis W.f_ne_zero
  have hmin : minpoly K pb.gen = W.f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic W.monic_f
  have hbasis : Algebra.norm K (AdjoinRoot.mk W.f (C x - X)) =
      (Algebra.leftMulMatrix pb.basis
        (algebraMap K W.A x - pb.gen)).det := by
    apply Algebra.norm_eq_matrix_det
  have hmat : Algebra.leftMulMatrix pb.basis
        (algebraMap K W.A x - pb.gen) =
      Matrix.scalar _ x - Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [map_sub]
    refine congrArg (· - Algebra.leftMulMatrix pb.basis pb.gen) ?_
    calc
      Algebra.leftMulMatrix pb.basis (algebraMap K W.A x) =
          (LinearMap.toMatrix pb.basis pb.basis)
            (Algebra.lsmul K K W.A x) := by
        exact congrArg (LinearMap.toMatrix pb.basis pb.basis)
          (Algebra.lmul_algebraMap K x)
      _ = Matrix.scalar (Fin pb.dim) x := by
        exact Algebra.toMatrix_lsmul pb.basis x
  rw [hbasis, hmat, ← Matrix.eval_charpoly,
    charpoly_leftMulMatrix, hmin]

/-- Consequently, a point of the curve has square class norm under the
Kummer map in any splitting field. -/
theorem norm_Cx_sub_X_square {x y : K} (hxy : W.Equation x y) :
    IsSquare (Algebra.norm K (AdjoinRoot.mk W.f (C x - X))) := by
  rw [norm_Cx_sub_X_eval_f W x, (W.equation_iff_eval_f_eq_sq x y).mp hxy]
  exact ⟨y, by rw [pow_two]⟩

#print axioms Elkies28.KummerNorm.norm_Cx_sub_X_eval_f
#print axioms Elkies28.KummerNorm.norm_Cx_sub_X_square

/-- The classes whose algebraic norm is a square in the base field.
This is a genuine smaller candidate inside the global Kummer approximation; it
is not yet the elliptic bad-place local Selmer subgroup. -/
noncomputable def NormSquaredSelmer : Subgroup W.M :=
  (Units.modPow.map (Algebra.norm K) 2).ker

/-- The Kummer representative `x - X` has trivial norm class. -/
theorem μX_mem_normSquaredSelmer {x y : K} (hnz : W.f.eval x ≠ 0)
    (hxy : W.Equation x y) :
    W.μX x ∈ NormSquaredSelmer W := by
  rw [NormSquaredSelmer, MonoidHom.mem_ker, W.μX_of_eval_f_ne_zero hnz]
  show Units.modPow.map (Algebra.norm K) 2
    ((W.isUnit_mk_sub_X_of_eval_f_ne_zero hnz).unit : W.M) = 1
  rw [Units.modPow.map_mk]
  apply (Units.modPow.mk_eq_one_iff_isSquare).mpr
  change IsSquare (Algebra.norm K (AdjoinRoot.mk W.f (C x - X)))
  exact norm_Cx_sub_X_square W hxy

#print axioms Elkies28.KummerNorm.NormSquaredSelmer
#print axioms Elkies28.KummerNorm.μX_mem_normSquaredSelmer

end

end Elkies28.KummerNorm
