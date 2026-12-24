/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import MathEconLib.Probability.FinDist.OverlapCertificate
import MathEconLibTest.Probability.OverlapCertificate

/-!
# Axiom checks for the restricted-overlap certificate

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability in
#print axioms FinDist.expect_sq_le_probEvent_mul_expect_sq
open MathEconLib.Probability in
#print axioms FinDist.sq_sum_mul_probEvent_le
open MathEconLib.Probability in
#print axioms FinDist.sq_sum_mul_probEvent_le_union
open MathEconLib.Probability in
#print axioms FinDist.sq_sum_mul_probEvent_div_le
open MathEconLib.Probability in
#print axioms FinDist.sum_mul_sq_div_le_probEvent_of_row_le
open MathEconLib.Probability in
#print axioms FinDist.card_mul_sq_div_le_probEvent_of_row_le
open MathEconLib.Probability in
#print axioms FinDist.sum_mul_probEvent_le_of_row_le_probEvent
open MathEconLib.Probability in
#print axioms FinDist.sq_sum_mul_probEvent_le_of_overlap_system
open MathEconLib.Probability in
#print axioms FinDist.sq_sum_probEvent_eq_of_clusters
open MathEconLib.Probability in
#print axioms FinDist.card_mul_sq_div_eq_probEvent_of_clusters
open MathEconLib.Probability in
#print axioms FinDist.probEvent_lt_one_sub_prod_of_identical
open MathEconLibTest.OverlapCertificate in
#print axioms identical_heads_lt_independent
open MathEconLibTest.OverlapCertificate in
#print axioms row_cap_needs_nonneg_floor
open MathEconLibTest.OverlapCertificate in
#print axioms cluster_certificate_exact
