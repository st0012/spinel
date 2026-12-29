# `class Q` where the constant Q holds a builtin class reopens that class:
# also through a chain of constants, `.class` of a literal, `.itself`, and a
# constant of a module that holds a top-level class.
P = Proc
Q = P
class Q
  def via_chain = :chain
end

R = [].class
class R
  def via_class = :array
  def self.made = :made
end

L = -> {}.class
class L
  def [](*) = :own
end

X = Hash.itself
class X
  def via_itself = :hash
end

module M
  S = ::String
  class S
    def via_module = :string
  end
end

p(-> {}.via_chain)
p [1].via_class, R.made, R.new.via_class
p(-> { 1 }[])
p({}.via_itself)
p "a".via_module
p Q.equal?(Proc), R.equal?(Array), L.equal?(Proc), X.equal?(Hash), M::S.equal?(String)
p R.method_defined?(:via_class), X.instance_methods(false).include?(:via_itself)
