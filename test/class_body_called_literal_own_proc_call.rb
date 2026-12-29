# Proc's own `[]` calls the literal itself, so the word runs and the defs
# after it are private; where it does not call it, they stay public.
class Proc
  def [](*a) = a.empty? ? call : :skipped
end

class A
  lambda { private }[]
  def a = 1
end
p A.private_method_defined?(:a)

class B
  y = lambda { private }[1]
  def b = 1
  p y
end
p B.private_method_defined?(:b)
