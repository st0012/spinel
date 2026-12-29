# A called literal's visibility word reaches the class body's defs only where
# the class body runs it, and a class reached through a constant that holds
# no Proc does not change Proc's own [] or call.
Q = Class.new
class Q
  def [](*) = 1
  def call = 2
end

class A
  lambda { private }[]
  def a = 1
end
p A.private_method_defined?(:a)

class B
  x = -> { private; 5 }.call
  def b = 1
  p x
end
p B.private_method_defined?(:b)

class Other; end
class C
  Other.class_eval { -> { private }[] }
  def c = 1
end
p C.public_method_defined?(:c)

class D
  class_eval { lambda { private }.call }
  def d = 1
end
p D.public_method_defined?(:d)

# Proc gets its own []: the word of a [] call does not run, and the defs in a
# begin or a block keep the word of the body.
module GivesIndex
  def self.included(base) = base.class_eval { def [](*) = :own }
end
class Proc
  include GivesIndex
end
class F
  private
  -> { public }.call
  begin
    def f1 = 1
  end
  [1].each { def f2 = 2 }
  lambda { private }[]
  def f3 = 3
end
p F.public_method_defined?(:f1), F.public_method_defined?(:f2), F.public_method_defined?(:f3)
