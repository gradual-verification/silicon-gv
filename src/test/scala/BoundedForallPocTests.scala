// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

package viper.silicon.tests

import java.nio.file.Paths
import org.scalatest.BeforeAndAfterAll
import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.matchers.should.Matchers
import viper.silicon.{Silicon, SiliconFrontend}
import viper.silicon.state.runtimeChecks
import viper.silver.reporter.NoopReporter
import viper.silver.verifier.Success

class BoundedForallPocTests extends AnyFunSuite with Matchers with BeforeAndAfterAll {

  private var silicon: Silicon = _
  private var frontend: SiliconFrontend = _

  override def beforeAll(): Unit = {
    silicon = new Silicon(NoopReporter, Seq("startedBy" -> "BoundedForallPocTests"))
    silicon.parseCommandLine(Seq(Silicon.dummyInputFilename))
    silicon.start()
    frontend = new SiliconFrontend(NoopReporter)
    frontend.init(silicon)
  }

  private val pocCases = Seq(
    ("Full coverage ([0, 10) covered by [0, 10))", "full_cover.vpr"),
    ("Partial split ([2, 7) subtracted from [0, 10))", "partial_split.vpr"),
    ("Adjacent stitch ([0, 5) + [5, 10) covering [0, 10))", "multi_stitch.vpr"),
    ("Symbolic split (0 <= k <= n, [0, k) subtracted from [0, n))", "symbolic_bounds.vpr"),
    ("Partial body (drops proven conjunct, keeps x + i > 1)", "partial_body.vpr"),
    ("Two Foralls on same interval ([0, 10) P && Q leaves only R)", "two_foralls_same_interval.vpr"),
    ("Incomparable symbolic bounds (m vs n keeps [0, n) unsplit)", "incomparable_symbolic.vpr")
  )

  pocCases.foreach { case (label, fileName) =>
    test(s"PoC: $label") {
      runtimeChecks.reset
      val fe = frontend
      val filePath = Paths.get("src/test/resources/boundedForall", fileName)
      fe.reset(filePath)
      fe.runTo(fe.Verification)
      val emittedChecks = runtimeChecks.getChecks.values.flatten.map(_.checks).toSeq

      println(s"=== PoC: $label ($fileName) ===")
      println(s"  Verification: ${fe.result}")
      println(s"  TermDifference runtime check(s): ${emittedChecks.mkString(" && ")}")

      fe.result should be (Success)
    }
  }
}
