# Fixed-prior call replay

The isolated workflow checks out a8590b9efe1b763a03df15b62fe409c9a2eb487f from [PR 1983](https://github.com/matheconlib/matheconlib/pull/1983). Its Git tree d1464a6c0124f9ddf141988367287ab1ccb59127 matches the merge test. The replay targets the compressed-call example and FixedPrior. StrikeInterval is separate.

The key regression is a uniform error of 4/9 for a crossing partition versus 11/24 for the best contiguous one.
