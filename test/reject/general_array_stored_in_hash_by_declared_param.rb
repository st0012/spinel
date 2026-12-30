# A general Array passed to a parameter an RBS signature declares as
# Array[String], which the method puts in a Hash and appends to there: the
# append reaches the copy made at the call, not the caller's array. It
# compiled and silently printed ["b", :s], not ["b", "e", :s].
class StrBox
  attr_reader :items
  def initialize = @items = ["b"]
end
# @rbs (Array[String]) -> void
def keep(a) = {k: a}[:k] << "e"
def fill(x) = x << :s
sb = StrBox.new
keep(sb.items)
fill(sb.items)
p sb.items
