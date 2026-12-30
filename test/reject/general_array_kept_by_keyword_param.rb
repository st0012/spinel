# A general Array passed to a parameter an RBS signature declares as
# Array[String], which the method hands as a keyword argument to a method
# that keeps it in a global: the later append through the global reaches the
# copy made at the call, not the caller's array. It compiled and silently
# printed ["b", :s], not ["b", "k", :s].
class StrBox
  attr_reader :items
  def initialize = @items = ["b"]
end
$k = nil
def stash(v:) = $k = v
# @rbs (Array[String]) -> void
def keep(a) = stash(v: a)
def fill(x) = x << :s
sb = StrBox.new
keep(sb.items)
$k << "k"
fill(sb.items)
p sb.items
