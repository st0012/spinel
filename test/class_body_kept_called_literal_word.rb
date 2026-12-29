# A called literal with a bare visibility word that Spinel cannot rewrite as a
# tap runs its word where the program runs it: the defs after it take it.
class A
  [1].each { lambda { private }[] }
  def a = 1
end
p A.private_method_defined?(:a)

class B
  x = [-> { private }[], 1]
  def b = 1
  p x
end
p B.private_method_defined?(:b)

class C
  private
  [1].each { -> { public }[] }
  def c1 = 1
  if true
    def c2 = 2
  end
end
p C.public_method_defined?(:c1), C.public_method_defined?(:c2)

class D
  2.times { |i| -> { protected }.call if i == 1 }
  def d = 1
  public
  def d2 = 2
end
p D.protected_method_defined?(:d), D.public_method_defined?(:d2)

module M
  [1].each { -> { private }[] }
  def m = 1
end
p M.private_method_defined?(:m)
