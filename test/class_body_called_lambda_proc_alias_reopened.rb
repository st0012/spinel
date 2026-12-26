# A constant that holds Proc reopens it: its own [] runs, not the literal
P = Proc
class P; def [](*) = :own; end
class A
  lambda { private }[]
  def a = 1
end
p A.private_method_defined?(:a)
class Proc
  attr_reader :yield
end
class B
  -> { private }.yield
  def b = 1
end
p B.private_method_defined?(:b)
