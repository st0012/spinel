# A general Array passed to a parameter an RBS signature declares as
# Array[String], which the method keeps in a global: the argument is rebuilt
# as an Array[String] at the call, a copy, so a later append through the
# global would not reach the caller's array. It compiled and silently
# printed ["b", :s], not ["b", "k", :s].
class StrBox
  attr_reader :items
  def initialize = @items = ["b"]
end
$k = nil
# @rbs (Array[String]) -> void
def keep(a) = $k = a
def fill(x) = x << :s
sb = StrBox.new
keep(sb.items); $k << "k"
fill(sb.items)
p sb.items
