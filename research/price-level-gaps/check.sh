#!/usr/bin/env bash
# Axiom audit for research/price-level-gaps: every named theorem uses standard axioms only.
# Run from the repository root with: lake env bash research/price-level-gaps/check.sh
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'version 4.36.0'
cd "$tmp"
lean -DwarningAsError=true --stdin <<'LEAN' | tee axioms.log
import MathEconLib.ValueDistribution.PriceLevels.LogSurplus
import MathEconLib.ValueDistribution.PriceLevels.LogUniqueness
import MathEconLib.ValueDistribution.PriceLevels.PowerMean
import MathEconLib.ValueDistribution.PriceLevels.SellerProfit
import MathEconLib.ValueDistribution.PriceLevels.Surplus

#print axioms MathEconLib.PriceLevels.isGreatest_logGap
#print axioms MathEconLib.PriceLevels.exists_price_ge_geometric_mean
#print axioms MathEconLib.PriceLevels.one_sub_logGap_mem_Icc
#print axioms MathEconLib.PriceLevels.tendsto_logGap
#print axioms MathEconLib.PriceLevels.tendsto_mul_one_sub_logGap
#print axioms MathEconLib.PriceLevels.exists_price_ge_exp_neg_one_add_inv
#print axioms MathEconLib.PriceLevels.support_eq_of_expect_log_eq
#print axioms MathEconLib.PriceLevels.valueMass_eq_of_expect_log_eq
#print axioms MathEconLib.PriceLevels.expect_log_lt_of_card_le
#print axioms MathEconLib.PriceLevels.isGreatest_powerGap
#print axioms MathEconLib.PriceLevels.tendsto_powerGap
#print axioms MathEconLib.PriceLevels.isGreatest_surplus
#print axioms MathEconLib.PriceLevels.tendsto_surplusExcess
#print axioms MathEconLib.PriceLevels.postedRevenue_levelDist_levelValue
#print axioms MathEconLib.PriceLevels.levelValue_strictMono
#print axioms MathEconLib.PriceLevels.exists_sellerProfit_ge_geometric_mean
LEAN
python3 - <<'PY'
import pathlib, re
expected = {
    'MathEconLib.PriceLevels.isGreatest_logGap',
    'MathEconLib.PriceLevels.exists_price_ge_geometric_mean',
    'MathEconLib.PriceLevels.one_sub_logGap_mem_Icc',
    'MathEconLib.PriceLevels.tendsto_logGap',
    'MathEconLib.PriceLevels.tendsto_mul_one_sub_logGap',
    'MathEconLib.PriceLevels.exists_price_ge_exp_neg_one_add_inv',
    'MathEconLib.PriceLevels.support_eq_of_expect_log_eq',
    'MathEconLib.PriceLevels.valueMass_eq_of_expect_log_eq',
    'MathEconLib.PriceLevels.expect_log_lt_of_card_le',
    'MathEconLib.PriceLevels.isGreatest_powerGap',
    'MathEconLib.PriceLevels.tendsto_powerGap',
    'MathEconLib.PriceLevels.isGreatest_surplus',
    'MathEconLib.PriceLevels.tendsto_surplusExcess',
    'MathEconLib.PriceLevels.postedRevenue_levelDist_levelValue',
    'MathEconLib.PriceLevels.levelValue_strictMono',
    'MathEconLib.PriceLevels.exists_sellerProfit_ge_geometric_mean',
}
log = pathlib.Path('axioms.log').read_text()
rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
if len(rows) != len(expected) or {k for k, _ in rows} != expected:
    raise SystemExit('missing or duplicate declarations')
for k, s in rows:
    if not set(s.replace(' ', '').replace('\n', '').split(',')) - {''} <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit((k, s))
print(f'{len(rows)} named transitive axiom audits: standard only')
PY
