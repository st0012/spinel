# values_at on a boxed value that has no values_at (a String, a Symbol, a
# number, nil, true, a Range, a Regexp, a Rational) raises NoMethodError.
# A Hash, an Array, a Struct, a MatchData and a program's object answer.
class Foo
  def values_at(*i) = "foo"
end
S = Struct.new(:a, :b)
vals = [Foo.new, "hello", :sym, 5, nil, 1.5, true, 1..3, {a: 1, 0 => :z}, [7, 8],
        S.new(1, 2), /x/, 3r, "abc".match(/(b)(c)/)]
vals.each do |x|
  begin
    p x.values_at(0)
  rescue NoMethodError => e
    puts e.message
  end
end
