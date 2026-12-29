# ID52 — continuous quantity commitment

Native MEL exact base 6bca3e19a81f1622a5ed7b868824c1e825463816, Cournot.Linear blob4962714e704c78873f8edb360c3e3593bd42c68a. Daniel Lyng's [finite-grid Stackelberg proof](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/EconlibExamples/GameTheory/Stackelberg.lean) motivates the classical continuum comparison and explicitly excludes continuous actions. The new certificate uses MEL native Cournot profit and symmetric Nash theorems and does not port or duplicate Daniel's grid code. Mathematical source Stackelberg (1934), Marktform und Gleichgewicht; no priority claim. Design discussion [MEL #193](https://github.com/matheconlib/matheconlib/issues/193), milestone 8; no upstream proposal or publication.

Global follower nonnegative response, active/inactive loss identity and unique best response; leader unique global commitment including shutdown; exact leader gain, follower loss and surplus gain; active realized price nonnegative if common cost nonnegative. Truncated-price zero-cost off-path falsifier. Not a generic extensive-game implementation or empirical welfare statement.

Verification pending at initial candidate.
