/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.PathDivergence

/-!
# Axiom checks for the adaptive path divergence chain rule

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability in
#print axioms FinDist.compProd_support_subset_iff
open MathEconLib.Probability in
#print axioms FinDist.klDivReal_compProd
open MathEconLib.Probability in
#print axioms FinDist.klDiv_compProd
open MathEconLib.Probability in
#print axioms FinDist.two_mul_tvDist_sq_le_klDivReal
open MathEconLib.Probability in
#print axioms FinDist.tvDist_le_sqrt_klDivReal_div_two
open MathEconLib.Probability in
#print axioms FinDist.abs_expect_sub_le_mul_tvDist
open MathEconLib.Probability in
#print axioms FinDist.pathLaw_support_subset_iff
open MathEconLib.Probability in
#print axioms FinDist.klDiv_pathLaw
open MathEconLib.Probability in
#print axioms FinDist.klDiv_pathLaw_ne_top_iff
open MathEconLib.Probability in
#print axioms FinDist.klDivReal_pathLaw
open MathEconLib.Probability in
#print axioms FinDist.abs_expect_pathLaw_sub_le
open MathEconLib.Probability in
#print axioms FinDist.abs_expect_pathLaw_sub_le_of_forall_klDiv_le

open MathEconLib.Probability in
#print axioms FinDist.tvDist_eq_tv
open MathEconLib.Probability in
#print axioms FinDist.expect_sub_le_tv_mul_of_span_le
