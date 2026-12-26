# A lazy chain's take, drop and first raise ArgumentError for a negative
# count, and a nil with_index offset counts from 0, as in CRuby. The counts
# come boxed from an Array read, so their type is known only at run time.
def t
  p yield
rescue ArgumentError, TypeError => e
  puts "#{e.class}: #{e.message}"
end

c = [-1, nil][0]
z = [0, 1][0]
s = ["1", 3][0]
d = [nil, 1][0]

t { (1..10).lazy.map { |x| x * 2 }.take(c).to_a }
t { (1..10).lazy.map { |x| x * 2 }.drop(c).first(2) }
t { (1..10).lazy.select(&:even?).first(c) }
t { [1, 2, 3].lazy.take(c).to_a }
t { [1, 2, 3].lazy.map { |x| x * 2 }.first(c) }
t { (1..10).lazy.take(-1).to_a }
t { (1..10).lazy.first(-2) }
t { (1..10).lazy.drop(-3).first(2) }
t { (1..4).lazy.take(c).drop(c).to_a }
t { (1..10).lazy.take(z).to_a }
t { (1..10).lazy.first(z) }
t { (1..10).lazy.select(&:odd?).drop(z).take(2).to_a }

t { (1..10).lazy.with_index(nil).first(2) }
t { (1..10).lazy.with_index(d).first(2) }
t { (1..10).lazy.with_index(s).first(2) }
t { (1..10).lazy.with_index(-3).first(2) }
t { (1..3).lazy.with_index(d).map { |x, i| x * i }.to_a }
