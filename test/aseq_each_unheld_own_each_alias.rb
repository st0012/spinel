# An own ArithmeticSequence#each, reached through a constant of another
# name: the walk's value is still the step call's receiver.
AS = Enumerator::ArithmeticSequence
class AS
  def each(&b) = super(&b)
end
p (1..5).step(2).each { }
p 10.step(1, -3).each { }
p ((1..9) % 2).each { }
