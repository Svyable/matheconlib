/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
AI-assisted research example, prepared with OpenAI Codex.
-/
module
import StorageOrder
import EnergyLib.Storage.Bids
open EnergyLib.Foundations.Planning
-- Equal prices permit reversed choices.
example : IsMaxOn (fun t => storageArbitrageMargin t 81 100 (81/100))
    (Set.Icc 0 100) 100 ∧ IsMaxOn (fun t => storageArbitrageMargin t 81 100 (81/100))
    (Set.Icc 0 100) 0 ∧ ¬ (100 : ℝ) ≤ 0 := by
  norm_num [EnergyLib.Storage.Bids.optimal_iff (show (100 : ℝ) ∈ Set.Icc 0 100 by norm_num),
    EnergyLib.Storage.Bids.optimal_iff (show (0 : ℝ) ∈ Set.Icc 0 100 by norm_num)]
-- Strict price drop with changing cap.
example : IsMaxOn (fun t => storageArbitrageMargin t 2 3 1) (Set.Icc 0 2) 2 ∧
    IsMaxOn (fun t => storageArbitrageMargin t 1 3 1) (Set.Icc 0 1) 1 ∧ ¬ (2 : ℝ) ≤ 1 := by
  norm_num [EnergyLib.Storage.Bids.optimal_iff (show (2 : ℝ) ∈ Set.Icc 0 2 by norm_num),
    EnergyLib.Storage.Bids.optimal_iff (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)]
