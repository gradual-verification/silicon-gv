import viper.silicon.tests.SiliconTests

class Issue74Tests extends SiliconTests {
  override val testDirectories: Seq[String] = Seq("issue74")

  override val commandLineArguments: Seq[String] = Seq(
    "--timeout", "300" /* seconds */
  )
}
