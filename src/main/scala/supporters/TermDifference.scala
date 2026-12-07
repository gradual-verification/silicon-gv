package viper.silicon.supporters

import viper.silicon.state.terms
import viper.silicon.state.profilingInfo
import viper.silicon.decider.Decider
import viper.silicon.verifier.Verifier

object TermDifference {

  def visitor(expansionPhase: terms.Term => terms.Term, excludedTerms: Seq[String], term: terms.Term): terms.Term = term match {
    case terms.Null if excludedTerms.contains("Null") => expansionPhase(term)
    case terms.Null => term
    case terms.False if excludedTerms.contains("False") => expansionPhase(term)
    case terms.False => term
    case terms.True if excludedTerms.contains("True") => expansionPhase(term)
    case terms.True => term
    case terms.IntLiteral(_) if excludedTerms.contains("IntLiteral") => expansionPhase(term)
    case terms.IntLiteral(i) => term
    case terms.Unit if excludedTerms.contains("Unit") => expansionPhase(term)
    case terms.Unit => term
    case terms.First(_) if excludedTerms.contains("First") => expansionPhase(term)
    case terms.First(t) => terms.First(visitor(expansionPhase, excludedTerms, t))
    case terms.Second(_) if excludedTerms.contains("Second") => expansionPhase(term)
    case terms.Second(t) => terms.Second(visitor(expansionPhase, excludedTerms, t))
    case terms.Combine(_, _) if excludedTerms.contains("Combine") => expansionPhase(term)
    case terms.Combine(t0, t1) => terms.Combine(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Plus(_, _) if excludedTerms.contains("Plus") => expansionPhase(term)
    case terms.Plus(t0, t1) => terms.Plus(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Minus(_, _) if excludedTerms.contains("Minus") => expansionPhase(term)
    case terms.Minus(t0, t1) => terms.Minus(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Div(_, _) if excludedTerms.contains("Div") => expansionPhase(term)
    case terms.Div(t0, t1) => terms.Div(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Times(_, _) if excludedTerms.contains("Times") => expansionPhase(term)
    case terms.Times(t0, t1) => terms.Times(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Mod(_, _) if excludedTerms.contains("Mod") => expansionPhase(term)
    case terms.Mod(t0, t1) => terms.Mod(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Not(_) if excludedTerms.contains("Not") => expansionPhase(term)
    case terms.Not(t) => terms.Not(visitor(expansionPhase, excludedTerms, t))
    case terms.Or(_) if excludedTerms.contains("Or") => expansionPhase(term)
    case terms.Or(ts) => terms.Or(ts.map(term => visitor(expansionPhase, excludedTerms, term)))
    case terms.And(_) if excludedTerms.contains("And") => expansionPhase(term)
    case terms.And(ts) => terms.And(ts.map(term => visitor(expansionPhase, excludedTerms, term)))
    case terms.Implies(_, _) if excludedTerms.contains("Implies") => expansionPhase(term)
    case terms.Implies(t0, t1) => terms.Implies(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Iff(_, _) if excludedTerms.contains("Iff") => expansionPhase(term)
    case terms.Iff(t0, t1) => terms.Iff(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Equals(_, _) if excludedTerms.contains("Equals") => expansionPhase(term)
    case terms.Equals(t0, t1) => terms.Equals(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Less(_, _) if excludedTerms.contains("Less") => expansionPhase(term)
    case terms.Less(t0, t1) => terms.Less(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.AtMost(_, _) if excludedTerms.contains("AtMost") => expansionPhase(term)
    case terms.AtMost(t0, t1) => terms.AtMost(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.AtLeast(_, _) if excludedTerms.contains("AtLeast") => expansionPhase(term)
    case terms.AtLeast(t0, t1) => terms.AtLeast(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Greater(_, _) if excludedTerms.contains("Greater") => expansionPhase(term)
    case terms.Greater(t0, t1) => terms.Greater(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Ite(_, _, _) if excludedTerms.contains("Ite") => expansionPhase(term)
    case terms.Ite(t0, t1, t2) => terms.Ite(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1), visitor(expansionPhase, excludedTerms, t2))
    case terms.Var(_, _, _) if excludedTerms.contains("Var") => expansionPhase(term)
    case terms.Var(name, sort, b0) => terms.Var(name, sort, b0)
    case terms.SortWrapper(_, _) if excludedTerms.contains("SortWrapper") => expansionPhase(term)
    case terms.SortWrapper(t, sort) => terms.SortWrapper(visitor(expansionPhase, excludedTerms, t), sort)
    case terms.App(_, _) if excludedTerms.contains("App") => expansionPhase(term)
    case terms.App(applicable, args) => terms.App(applicable, args.map(arg => visitor(expansionPhase, excludedTerms, arg)))
    case terms.ArrayAt(_, _) if excludedTerms.contains("ArrayAt") => expansionPhase(term)
    case terms.ArrayAt(t0, t1) => terms.ArrayAt(visitor(expansionPhase, excludedTerms, t0), visitor(expansionPhase, excludedTerms, t1))
    case terms.Lookup(_, _, _) if excludedTerms.contains("Lookup") => expansionPhase(term)
    case terms.Lookup(a, b, t0) => terms.Lookup(a, b, visitor(expansionPhase, excludedTerms, t0))
    case q: terms.Quantification if excludedTerms.contains("Quantification") => expansionPhase(q)
    case q: terms.Quantification => q
    case _ => term
  }

  def eliminateImplications(symbolicValue: terms.Term): terms.Term = symbolicValue match {
    case terms.Implies(t0, t1) =>
      terms.Or(Seq(
        visitor(eliminateImplications, Seq("Implies", "Iff"), terms.Not(t0)),
        visitor(eliminateImplications, Seq("Implies", "Iff"), t1)))
    case terms.Iff(t0, t1) =>
      terms.And(Seq(
        terms.Or(Seq(
          visitor(eliminateImplications, Seq("Implies", "Iff"), terms.Not(t0)),
          visitor(eliminateImplications, Seq("Implies", "Iff"), t1))),
        terms.Or(Seq(
          visitor(eliminateImplications, Seq("Implies", "Iff"), t0),
          visitor(eliminateImplications, Seq("Implies", "Iff"), terms.Not(t1))))))
    case _ => visitor(eliminateImplications, Seq("Implies", "Iff"), symbolicValue)
  }

  def pushNegations(symbolicValue: terms.Term): terms.Term = symbolicValue match {
    case terms.Not(terms.And(ts)) => terms.Or(ts.map(term => pushNegations(terms.Not(term))))
    case terms.Not(terms.Or(ts)) => terms.And(ts.map(term => pushNegations(terms.Not(term))))
    case terms.Not(t) => terms.Not(visitor(pushNegations, Seq("Not"), t))
    case _ => visitor(pushNegations, Seq("Not"), symbolicValue)
  }

  def eliminateNestedOrs(symbolicValue: terms.Term): terms.Term = symbolicValue match {
    case terms.Or(_) => terms.Or(returnOrBodies(symbolicValue))
    case _ => visitor(eliminateNestedOrs, Seq("Or"), symbolicValue)
  }

  def returnOrBodies(symbolicValue: terms.Term): Seq[terms.Term] = symbolicValue match {
    case terms.Or(ts) => ts.foldRight(Seq[terms.Term]())((term, restTerms) =>
        term match {
          case terms.Or(vs) => returnOrBodies(terms.Or(vs)) ++: restTerms
          case _ => visitor(eliminateNestedOrs, Seq("Or"), term) +: restTerms
        })
  }

  // this must get called when an or is encountered, possibly or probably
  def pullAnds(symbolicValue: terms.Term): terms.Term = eliminateNestedOrs(symbolicValue) match {
    case terms.Or(ts) => 
      ts.find(term => term match {
        case terms.And(_) => true
        case _ => false
      }) match {
        case None => terms.Or(ts.map(term => visitor(pullAnds, Seq("Or"), term)))
        // this branch must be taken when that or term contains an and term, maybe
        case Some(t) => expandAnds(t, ts.filterNot(term => term == t))
      }
    case t => visitor(pullAnds, Seq("Or"), t)
  }

  def expandAnds(andTerm: terms.Term, orContents: Seq[terms.Term]): terms.Term = andTerm match {
    case terms.And(ts) => terms.And(ts.map(term => pullAnds(terms.Or(term +: orContents))))
  }

  def eliminateNestedAnds(symbolicValue: terms.Term): terms.Term = symbolicValue match {
    case terms.And(_) => terms.And(returnAndBodies(symbolicValue))
    case _ => visitor(eliminateNestedAnds, Seq("And"), symbolicValue)
  }

  def returnAndBodies(symbolicValue: terms.Term): Seq[terms.Term] = symbolicValue match {
    case terms.And(ts) => ts.foldRight(Seq[terms.Term]())((term, restTerms) =>
        term match {
          case terms.And(_) => returnAndBodies(term) ++: restTerms
          case _ => visitor(eliminateNestedAnds, Seq("And"), term) +: restTerms
        })
  }

  def expandConjuncts(symbolicValue: terms.Term): Seq[terms.Term] = {
    eliminateNestedAnds(pullAnds(pushNegations(eliminateImplications(symbolicValue)))).topLevelConjuncts
  }

  def reduceConjuncts(symbolicValueConjuncts: Seq[terms.Term]): terms.Term = {
    terms.And(symbolicValueConjuncts)
  }

  // testing transform
  val makeVarInt: String => terms.Var = (varName: String) => terms.Var(viper.silicon.state.Identifier(varName), terms.sorts.Int, false)
  val makeVarBool: String => terms.Var = (varName: String) => terms.Var(viper.silicon.state.Identifier(varName), terms.sorts.Bool, false)

  val simpleImplicationTerm = terms.Implies(makeVarBool("x"), makeVarBool("y"))

  val simpleNegationTerm = terms.Not(makeVarBool("x"))

  val moreComplexNegationTerm = terms.Not(simpleImplicationTerm)

  // 3
  val moreComplexImplicationTerm = terms.Iff(terms.Implies(makeVarBool("a"), makeVarBool("e")), moreComplexNegationTerm)

  val evenMoreComplexNegationTerm = terms.Not(moreComplexNegationTerm)

  val evenMoreComplexNegationTermForRealThisTime = terms.Not(moreComplexImplicationTerm)

  // 10
  val termWithIgnoredTerms =
    terms.Iff((
      terms.Plus((terms.Var(viper.silicon.state.Identifier("k"), terms.sorts.Int, false), makeVarInt("w"))),
      terms.Not(terms.Implies(
        terms.Plus((
          terms.Not(moreComplexImplicationTerm),
          terms.Not(evenMoreComplexNegationTermForRealThisTime))),
        terms.Not(evenMoreComplexNegationTerm)))))

  // 24
  val moreComplexTermWithIgnoredTerms = terms.Implies(terms.Plus(termWithIgnoredTerms, evenMoreComplexNegationTermForRealThisTime), termWithIgnoredTerms)

  def testCNFTransform(): Unit = {

    println(pushNegations(eliminateImplications(simpleImplicationTerm)))

    println(pushNegations(eliminateImplications(simpleNegationTerm)))

    println(pushNegations(eliminateImplications(moreComplexNegationTerm)))

    println(pushNegations(eliminateImplications(moreComplexImplicationTerm)))

    println(pushNegations(eliminateImplications(evenMoreComplexNegationTerm)))

    println(pushNegations(eliminateImplications(evenMoreComplexNegationTermForRealThisTime)))

    println(pushNegations(eliminateImplications(termWithIgnoredTerms)))

    println(pullAnds(pushNegations(eliminateImplications(evenMoreComplexNegationTermForRealThisTime))))

    println(pullAnds(pushNegations(eliminateImplications(termWithIgnoredTerms))))

    println(eliminateNestedAnds(pullAnds(pushNegations(eliminateImplications(termWithIgnoredTerms)))))

    println(moreComplexTermWithIgnoredTerms)

    println(pushNegations(eliminateImplications(moreComplexTermWithIgnoredTerms)))

    println(eliminateNestedAnds(pullAnds(pushNegations(eliminateImplications(moreComplexTermWithIgnoredTerms)))))

    println(eliminateNestedAnds(eliminateNestedAnds(pullAnds(pushNegations(eliminateImplications(moreComplexTermWithIgnoredTerms))))))
  }

  private case class BoundedForallInterval(boundVar: terms.Var, lo: terms.Term, hi: terms.Term, body: terms.Term)

  /** Extracts single-variable bounded Forall quantifiers from active path conditions.
    *
    * NOTE: This scans all terms in `solver.pcs.assumptions` (O(P)), which is potentially
    * inefficient if path conditions grow large. If this becomes a bottleneck, maintain a
    * scoped collection of active bounded Foralls directly in `LayeredPathConditionStack`.
    */
  private def extractActiveForalls(assumptions: Iterable[terms.Term]): Seq[BoundedForallInterval] = {
    assumptions.toSeq.flatMap(_.topLevelConjuncts).collect {
      case terms.Quantification(terms.Forall, Seq(v), body, _, _, _, _, Seq(lo), Seq(hi)) =>
        BoundedForallInterval(v, lo, hi, body)
    }
  }

  /** Inserts `candidate` into a provably sorted endpoint `chain` if it fits uniquely and is not already present. */
  private def insertProvableEndpoint(solver: Decider, timeout: Int, chain: Seq[terms.Term], candidate: terms.Term): Seq[terms.Term] = {
    if (chain.exists(ep => ep == candidate || solver.check(terms.Equals(ep, candidate), timeout))) {
      return chain
    }
    chain.sliding(2).zipWithIndex.collectFirst {
      case (Seq(left, right), idx)
        if solver.check(terms.And(terms.AtMost(left, candidate), terms.AtMost(candidate, right)), timeout) =>
        val (prefix, suffix) = chain.splitAt(idx + 1)
        (prefix :+ candidate) ++ suffix
    }.getOrElse(chain)
  }

  /** Simplifies a single-variable bounded Forall using a line sweep over provably intersecting active Foralls. */
  private def simplifyBoundedForall(solver: Decider, q: terms.Quantification, timeout: Int): Seq[terms.Term] = {
    val qVar = q.vars.head
    val qLo = q.lower.head
    val qHi = q.upper.head

    if (solver.check(terms.AtLeast(qLo, qHi), timeout)) {
      return Seq.empty
    }

    val activeForalls = extractActiveForalls(solver.pcs.assumptions)

    val endpoints = activeForalls
      .flatMap(af => Seq(af.lo, af.hi))
      .foldLeft(Seq(qLo, qHi))((chain, ep) => insertProvableEndpoint(solver, timeout, chain, ep))

    val vFresh = solver.fresh("td_q", terms.sorts.Int, None)
    val instantiatedBody = q.body.replace(Seq(qVar), Seq(vFresh))

    endpoints.sliding(2).flatMap {
      case Seq(a, b) =>
        if (a == b || solver.check(terms.AtLeast(a, b), timeout)) {
          Seq.empty
        } else {
          val covering = activeForalls.filter { af =>
            solver.check(terms.And(terms.AtMost(af.lo, a), terms.AtMost(b, af.hi)), timeout)
          }

          solver.pushScope()
          val residualBody = try {
            solver.assume(terms.And(terms.AtLeast(vFresh, a), terms.Less(vFresh, b)), None, None)
            covering.foreach { af =>
              solver.assume(af.body.replace(Seq(af.boundVar), Seq(vFresh)), None, None)
            }
            termDifference(solver, instantiatedBody, asserting = false)
          } finally {
            solver.popScope()
          }

          if (residualBody == terms.True) {
            Seq.empty
          } else {
            val restoredBody = residualBody.replace(Seq(vFresh), Seq(qVar))
            Seq(q.copy(body = restoredBody, lower = Seq(a), upper = Seq(b)))
          }
        }
      case _ => Seq.empty
    }.toSeq
  }

  // we'll need to add profiling here; every time a conjunct is eliminated, we
  // should record (or take note of) it
  def termDifference(solver: Decider, symbolicValue: terms.Term, asserting: Boolean = false): terms.Term = {

    val timeout = Verifier.config.checkTimeout.toOption match {
      case None => 1000
      case Some(verifierTimeoutValue) => verifierTimeoutValue
    }

    // we (hopefully) have a conjunct elimination site here
    reduceConjuncts(
      expandConjuncts(symbolicValue).foldRight(Seq[terms.Term]())((term, acc) => {
        if (solver.check(term, timeout)) {
          if (asserting) {
            profilingInfo.incrementEliminatedConjuncts
          }
          acc
        } else {
          term match {
            case q @ terms.Quantification(terms.Forall, Seq(_), _, _, _, _, _, Seq(_), Seq(_)) =>
              val residual = simplifyBoundedForall(solver, q, timeout)
              if (residual.isEmpty && asserting) {
                profilingInfo.incrementEliminatedConjuncts
              }
              residual ++ acc
            case _ =>
              term +: acc
          }
        }
      }))

    // var symbolicValueConjuncts = expandConjuncts(symbolicValue)
    
    // for (term <- symbolicValueConjuncts) {
    //   if (solver.check(term, 1000)) {
    //     symbolicValueConjuncts = symbolicValueConjuncts
    //       .filterNot(possibleRedundantTerm => possibleRedundantTerm == term)
    //   }
    // }

    // reduceConjuncts(symbolicValueConjuncts)
  }
}
