# The program gives Proc its own `[]` through a module's included hook, so
# `lambda { private }[]` runs that method instead of the literal, and the
# defs after it stay public.
module GivesIndex
  def self.included(base)
    base.class_eval do
      def [](*) = :own
    end
  end
end
class Proc
  include GivesIndex
end

class A
  x = lambda { private }[]
  def a = 1
  p x
end
p A.private_method_defined?(:a)

class B
  lambda { private }.call
  def b = 1
end
p B.private_method_defined?(:b)

# A constant that holds Proc without the text Proc gives it `[]` too.
L = -> {}.class
class L
  def [](*) = :own2
end
class D
  private
  lambda { public }[]
  def d = 1
end
p D.private_method_defined?(:d)
