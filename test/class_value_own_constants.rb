# A class's own `def self.constants` answers for it when the class is a value
# the run decides (a block parameter, a method parameter, a Hash value), and
# a class without one still answers Module#constants beside it.
class A
  X = 1
  def self.constants(*a) = [:mine, a]
end
class D
  W = 1
end
module M; Q = 1; end
class E < A; Y = 2; end
class F < D; Z = 3; end
[A, D, E, F, M].each { |c| p c.constants }
[A, D, E, F, M].each { |c| p c.constants(false) }
def cc(c) = c.constants
def cf(c) = c.constants(false)
[A, D, E, F].each { |c| p cc(c); p cf(c) }
v = [D, A][ARGV.size]
p v.constants
p v.constants(false)
h = { k: A, j: F }
p h[:k].constants, h[:j].constants
p [A, D].map(&:constants)
p A.constants, D.constants, E.constants, F.constants
