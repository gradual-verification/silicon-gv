// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

package viper.silicon.tests

import org.scalatest.BeforeAndAfterAll
import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.matchers.should.Matchers
import viper.silicon.Config
import viper.silicon.logger.SymbExLogger
import viper.silicon.state.Identifier
import viper.silicon.state.terms._
import viper.silicon.supporters.TermDifference
import viper.silicon.verifier.{DefaultMainVerifier, Verifier}
import viper.silver.reporter.StdIOReporter

class TermDifferenceTests extends AnyFunSuite with Matchers with BeforeAndAfterAll {

  private var verifier: DefaultMainVerifier = _

  private var i: Var = _
  private var j: Var = _
  private var k: Var = _
  private var m: Var = _
  private var n: Var = _

  private var pFun: Function = _
  private var qFun: Function = _

  private def p(x: Term): Term = App(pFun, Seq(x))
  private def q(x: Term): Term = App(qFun, Seq(x))

  private def boundedForall(v: Var, lo: Term, hi: Term, body: Term): Quantification =
    Quantification(Forall, Seq(v), body, Seq.empty, "", false, None, Seq(lo), Seq(hi))

  override def beforeAll(): Unit = {
    val config = new Config(Seq())
    Verifier.config = config
    verifier = new DefaultMainVerifier(config, StdIOReporter(), SymbExLogger.ofConfig(config))
    verifier.start()
    verifier.decider.prover.emit("(set-option :print-success true)")
    i = Var(Identifier("i"), sorts.Int, false)
    j = Var(Identifier("j"), sorts.Int, false)
    k = verifier.decider.fresh("k", sorts.Int, None)
    m = verifier.decider.fresh("m", sorts.Int, None)
    n = verifier.decider.fresh("n", sorts.Int, None)
    pFun = verifier.decider.fresh("P", Seq(sorts.Int), sorts.Bool)
    qFun = verifier.decider.fresh("Q", Seq(sorts.Int), sorts.Bool)
  }

  override def afterAll(): Unit = {
    if (verifier != null) {
      verifier.stop()
    }
  }

  private def withScope(body: => Unit): Unit = {
    verifier.decider.pushScope()
    try {
      body
    } finally {
      verifier.decider.popScope()
    }
  }

  test("Full coverage with alpha-renaming eliminates bounded Forall") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), IntLiteral(10), p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), IntLiteral(10), p(i))
      val residual = TermDifference.termDifference(decider, target)

      residual should be (True)
    }
  }

  test("Line sweep splits [0, 10) around active precondition [2, 7)") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(2), IntLiteral(7), p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), IntLiteral(10), p(i))
      val residual = TermDifference.termDifference(decider, target)

      val conjuncts = residual.topLevelConjuncts
      conjuncts should have size 2

      val intervals = conjuncts.collect {
        case Quantification(Forall, Seq(_), _, _, _, _, _, Seq(lo), Seq(hi)) => (lo, hi)
      }
      intervals should contain theSameElementsAs Seq(
        (IntLiteral(0), IntLiteral(2)),
        (IntLiteral(7), IntLiteral(10))
      )
    }
  }

  test("Multi-precondition stitch [0, 5) and [5, 10) eliminates [0, 10)") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), IntLiteral(5), p(j)), None, None)
      decider.assume(boundedForall(j, IntLiteral(5), IntLiteral(10), p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), IntLiteral(10), p(i))
      val residual = TermDifference.termDifference(decider, target)

      residual should be (True)
    }
  }

  test("Symbolic bounds with provable split 0 <= k <= n leave [k, n)") {
    withScope {
      val decider = verifier.decider
      decider.assume(And(AtMost(IntLiteral(0), k), AtMost(k, n)), None, None)
      decider.assume(boundedForall(j, IntLiteral(0), k, p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), n, p(i))
      val residual = TermDifference.termDifference(decider, target)

      val conjuncts = residual.topLevelConjuncts
      conjuncts should have size 1
      conjuncts.head match {
        case Quantification(Forall, Seq(_), _, _, _, _, _, Seq(lo), Seq(hi)) =>
          lo should be (k)
          hi should be (n)
        case other =>
          fail(s"Expected bounded Forall on [k, n), got $other")
      }
    }
  }

  test("Incomparable symbolic endpoint m is safely ignored without unsound splitting") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), m, p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), n, p(i))
      val residual = TermDifference.termDifference(decider, target)

      val conjuncts = residual.topLevelConjuncts
      conjuncts should have size 1
      conjuncts.head match {
        case Quantification(Forall, Seq(_), _, _, _, _, _, Seq(lo), Seq(hi)) =>
          lo should be (IntLiteral(0))
          hi should be (n)
        case other =>
          fail(s"Expected unsplit bounded Forall on [0, n), got $other")
      }
    }
  }

  test("Partial body simplification drops proven conjuncts inside Forall body") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), n, p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), n, And(p(i), q(i)))
      val residual = TermDifference.termDifference(decider, target)

      val conjuncts = residual.topLevelConjuncts
      conjuncts should have size 1
      conjuncts.head match {
        case Quantification(Forall, Seq(v), body, _, _, _, _, Seq(lo), Seq(hi)) =>
          lo should be (IntLiteral(0))
          hi should be (n)
          body should be (q(v))
        case other =>
          fail(s"Expected simplified bounded Forall with body Q(v), got $other")
      }
    }
  }

  test("Empty interval [5, 3) is eliminated") {
    withScope {
      val decider = verifier.decider
      val target = boundedForall(i, IntLiteral(5), IntLiteral(3), p(i))
      val residual = TermDifference.termDifference(decider, target)

      residual should be (True)
    }
  }

  test("checkgv returns simplified residual Forall under imprecise mode") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), IntLiteral(5), p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), IntLiteral(10), p(i))
      val (status, runtimeCheck) = decider.checkgv(isImprecise = true, target, Some(1000))

      status should be (true)
      runtimeCheck shouldBe defined
      val intervals = runtimeCheck.get.topLevelConjuncts.collect {
        case Quantification(Forall, Seq(_), _, _, _, _, _, Seq(lo), Seq(hi)) => (lo, hi)
      }
      intervals should contain theSameElementsAs Seq((IntLiteral(5), IntLiteral(10)))
    }
  }

  test("Overlapping preconditions [0, 6) and [4, 10) eliminate [0, 10)") {
    withScope {
      val decider = verifier.decider
      decider.assume(boundedForall(j, IntLiteral(0), IntLiteral(6), p(j)), None, None)
      decider.assume(boundedForall(j, IntLiteral(4), IntLiteral(10), p(j)), None, None)

      val target = boundedForall(i, IntLiteral(0), IntLiteral(10), p(i))
      val residual = TermDifference.termDifference(decider, target)

      residual should be (True)
    }
  }
}
