# A general Array passed to a parameter an RBS signature declares as
# Array[String], which the method puts in a local Array and then keeps
# through the block parameter of a walk over that Array: the later append
# through the global reaches the copy made at the call, not the caller's
# array. It compiled and silently printed ["b", :s], not ["b", "k", :s].
class StrBox
  attr_reader :items
  def initialize = @items = ["b"]
end
$k = nil
# @rbs (Array[String]) -> void
def keep(a)
  t = [a]
  t.each { |x| $k = x }
  nil
end
def fill(x) = x << :s
sb = StrBox.new
keep(sb.items)
$k << "k"
fill(sb.items)
p sb.items
