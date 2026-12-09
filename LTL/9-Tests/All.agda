{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.9-Tests.All -- every fast test, so that  agda LTL/9-Tests/All.agda
-- checks them all.  The slow benchmarks are in LTL/9-Benchmarks/.

module LTL.9-Tests.All where

import LTL.9-Tests.GraphTests
import LTL.9-Tests.StateTests
import LTL.9-Tests.DecideTests
import LTL.9-Tests.PrettyTests
