# A method the program adds to Object or Kernel does not hide a builtin
# class's own method of the same name. A boxed value of such a class
# (Integer#to_s, Exception#message, Random#rand, Struct#length), and an
# object of a program class under one, answers with the builtin's method,
# as CRuby's lookup finds it first. Any other value takes the reopening's.
module Kernel; def size = :ks; end
class Object
  def message = "omsg"
  def to_s = "O"
  def length = :ol
  def rand(*a) = :objrand
  def first = :obj_first
end
class MyErr < StandardError; end
class OwnErr < StandardError; def message = "own"; end
class Plain; end
S = Struct.new(:a, :b)

p [RuntimeError.new("r"), MyErr.new("m"), OwnErr.new("x"), Plain.new, nil, 3].map { |v| v.message }
p [1, 2.5, :s, "str", nil, true, Plain.new, [1], {a: 1}].map { |v| v.to_s }
p [[1, 2], "abc", {a: 1}, S.new(1, 2), Plain.new, nil].map { |v| v.length }
p [[1, 2], "ab", Plain.new, nil].map { |v| v.size }
p [Random.new(1), nil].map { |o| o.rand.class }
p [S.new(1, 2), [5, 6], :sym].map { |v| v.first }
def via(x) = x.message
p via(RuntimeError.new("viam")), via(Plain.new)
r = []
[3, Plain.new].each { |v| 2.times { r << v.size } }
p r
