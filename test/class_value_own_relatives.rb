# A class method of the program's own under a reflection name (constants,
# ancestors, superclass, included_modules), from a module it extends or its
# singleton class, answers for a class value; other classes keep Module's answer.
module Lister
  def constants(*) = "from module"
end
class A; X = 1; extend Lister; end
class B; Y = 1; class << self; def constants = 42; end; end
class C; Z = 1; end
[A, B, C].each { |c| p c.constants }
def cc(c) = c.constants
[A, B, C].each { |c| p cc(c) }
class P; def self.ancestors = :pa; def self.superclass = :ps; def self.included_modules = :pi; end
class Q; include Comparable; end
[P, Q].each { |c| p c.ancestors, c.superclass, c.included_modules }
def an(c) = c.ancestors
p an(P), an(Q)
class R; X = 1; def self.ancestors = [:mine]; end
class S; W = 1; end
[R, S].each { |c| p c.ancestors }
def ra(c) = c.ancestors
p ra(R), ra(S)
