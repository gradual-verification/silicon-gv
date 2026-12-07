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
import viper.silver.ast
import viper.silver.reporter.NoopReporter
import viper.silver.verifier.{Success, VerificationResult}

class BoundedForallEndToEndTests extends AnyFunSuite with Matchers with BeforeAndAfterAll {

  private var silicon: Silicon = _
  private var frontend: SiliconFrontend = _

  override def beforeAll(): Unit = {
    silicon = new Silicon(NoopReporter, Seq("startedBy" -> "BoundedForallEndToEndTests"))
    silicon.parseCommandLine(Seq(Silicon.dummyInputFilename))
    silicon.start()
    frontend = new SiliconFrontend(NoopReporter)
    frontend.init(silicon)
  }

  override def afterAll(): Unit = {
    // ProverStdIO registers a JVM shutdown hook; avoid blocking on worker pool teardown here.
  }

  private def verifyVprFile(fileName: String): (VerificationResult, Seq[ast.Exp]) = {
    runtimeChecks.reset
    val fe = frontend
    val filePath = Paths.get("src/test/resources/boundedForall", fileName)
    fe.reset(filePath)
    fe.runTo(fe.Verification)
    val emittedChecks = runtimeChecks.getChecks.values.flatten.map(_.checks).toSeq
    (fe.result, emittedChecks)
  }

  test("End-to-end: fully covered bounded Forall produces no runtime check") {
    val (result, checks) = verifyVprFile("full_cover.vpr")
    result should be (Success)
    checks.forall(_ == ast.TrueLit()()) should be (true)
  }

  test("End-to-end: partially covered bounded Forall splits into residual intervals") {
    val (result, checks) = verifyVprFile("partial_split.vpr")
    result should be (Success)
    val foralls = checks.flatMap(_.deepCollect { case f: ast.Forall => f })
    val intervals = foralls.map(f => (f.lower, f.upper))
    intervals should contain theSameElementsAs Seq(
      (Seq(ast.IntLit(0)()), Seq(ast.IntLit(2)())),
      (Seq(ast.IntLit(7)()), Seq(ast.IntLit(10)()))
    )
  }

  test("End-to-end: symbolic bounds split 0 <= k <= n") {
    val (result, checks) = verifyVprFile("symbolic_bounds.vpr")
    result should be (Success)
    val foralls = checks.flatMap(_.deepCollect { case f: ast.Forall => f })
    foralls should have size 1
    foralls.head.lower.map(_.toString) should be (Seq("k"))
    foralls.head.upper.map(_.toString) should be (Seq("n"))
  }

  test("End-to-end: adjacent preconditions [0, 5) and [5, 10) discharge [0, 10)") {
    val (result, checks) = verifyVprFile("multi_stitch.vpr")
    result should be (Success)
    checks.forall(_ == ast.TrueLit()()) should be (true)
  }

  test("End-to-end: partial body conjuncts drop proven x + i != 0") {
    val (result, checks) = verifyVprFile("partial_body.vpr")
    result should be (Success)
    val foralls = checks.flatMap(_.deepCollect { case f: ast.Forall => f })
    foralls should have size 1
    foralls.head.lower should be (Seq(ast.IntLit(0)()))
    foralls.head.upper should be (Seq(ast.IntLit(10)()))
    foralls.head.exp.toString should include ("> 1")
    foralls.head.exp.toString should not include ("== 0")
  }

  test("End-to-end: incomparable symbolic bounds m vs n keep [0, n) unsplit") {
    val (result, checks) = verifyVprFile("incomparable_symbolic.vpr")
    result should be (Success)
    val foralls = checks.flatMap(_.deepCollect { case f: ast.Forall => f })
    foralls should have size 1
    foralls.head.lower should be (Seq(ast.IntLit(0)()))
    foralls.head.upper.map(_.toString) should be (Seq("n"))
  }
}
