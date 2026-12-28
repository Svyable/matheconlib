/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Benson
-/
import MathEconLib.ValueDistribution.PriceLevels.LogSurplus
import MathEconLib.ValueDistribution.PriceLevels.LogUniqueness
import MathEconLib.ValueDistribution.PriceLevels.PowerMean
import MathEconLib.ValueDistribution.PriceLevels.SellerProfit
import MathEconLib.ValueDistribution.PriceLevels.Surplus

/-! Prints the statements and the axioms of the main price-level results. -/

open MathEconLib.PriceLevels

#check @expect_log_le
#check @exists_price_ge_geometric_mean
#check @isGreatest_logGap
#print axioms isGreatest_logGap
#print axioms exists_price_ge_geometric_mean
#print axioms one_sub_logGap_mem_Icc
#print axioms tendsto_logGap
#print axioms tendsto_mul_one_sub_logGap
#print axioms isGreatest_powerGap
#print axioms tendsto_powerGap
#print axioms isGreatest_surplus
#print axioms tendsto_surplusExcess
#print axioms postedRevenue_levelDist_levelValue
#print axioms levelValue_strictMono
#check @support_eq_of_expect_log_eq
#check @valueMass_eq_of_expect_log_eq
#print axioms support_eq_of_expect_log_eq
#print axioms valueMass_eq_of_expect_log_eq
#print axioms expect_log_lt_of_card_le
#print axioms exists_price_ge_exp_neg_one_add_inv
#print axioms exists_sellerProfit_ge_geometric_mean
