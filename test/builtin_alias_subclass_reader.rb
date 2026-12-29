# An alias of a String method in a String subclass keeps naming String's
# method when a class below defines an attr_reader of the old name, as a
# def there already did: the call through the alias was renamed to the old
# name and read the subclass's attribute.
class Text < String
  alias_method :loud, :upcase
  alias quiet downcase
end
class Sub < Text
  attr_reader :upcase
  def initialize(s); super(s); @upcase = "iv"; end
end
module R; attr_reader :downcase; end
class Sub2 < Text
  include R
  def initialize(s); super(s); @downcase = "md"; end
end
s = Sub.new("hi")
p s.loud, s.upcase, s.quiet
p Sub2.new("HeY").quiet, Sub2.new("HeY").loud, Sub2.new("HeY").downcase
x = [Sub.new("a"), Text.new("b")][ARGV.size]
p x.loud
p Text.new("q").loud
def via(t) = t.loud
p via(Sub.new("m")), via(Text.new("n"))
