{-# OPTIONS --safe --without-K --exact-split #-}

-- LTL.Tests.All -- every fast test, so that  agda LTL/Tests/All.agda
-- checks them all.  The slow benchmarks are in LTL/Benchmarks/.

module LTL.Tests.All where

import LTL.Tests.GraphTests
import LTL.Tests.StateTests
import LTL.Tests.DecideTests
import LTL.Tests.PrettyTests
