/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.Probability.AdaptiveVoteBuyingLottery

/-!
# Axiom checks for adaptive vote buying

Kept in a non-`module` test file because Lean does not allow `#print axioms`
inside a `module`. Expected: only `propext`, `Classical.choice`, `Quot.sound`.
-/

open MathEconLib.Probability.VoteTree in
#print axioms adaptive_buying_dichotomy
open MathEconLib.Probability.VoteTree in
#print axioms forcing_at_l2_price
open MathEconLib.Probability.VoteTree in
#print axioms dictation_loss_eq
open MathEconLib.Probability.VoteTree in
#print axioms tilt_tails_le
open MathEconLib.Probability.VoteTree in
#print axioms tilt_cost_le
open MathEconLib.Probability.VoteTree in
#print axioms buyNamedLeader_forces_tails
open MathEconLib.Probability.VoteTree in
#print axioms advance_contracts_cost
