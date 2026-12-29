# A program's own ArithmeticSequence#each that calls super: the walk's
# value is the step call's receiver, as Enumerator#each gives it.
class Enumerator::ArithmeticSequence
  def each(&b) = super(&b)
end
p (1..5).step(2).each { }
p 1.step(5, 2).each { }
p 1.0.step(2.0, 0.5).each { }
