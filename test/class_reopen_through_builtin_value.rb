# `class Q` where the constant Q holds a builtin class reopens that class:
# also through a chain of constants, `.class` of a literal, `.itself`, and a
# constant of a module that holds a top-level class.
P = Proc
Q = P
class Q
  def via_chain = :chain
end
p(-> {}.via_chain)

R = [].class
class R
  def via_class = :array
end
p [1].via_class

L = -> {}.class
class L
  def [](*) = :own
end
p(-> { 1 }[])

X = Hash.itself
class X
  def via_itself = :hash
end
p({}.via_itself)

module M
  S = ::String
  class S
    def via_module = :string
  end
end
p "a".via_module
p Q.equal?(Proc), M::S.equal?(String)
