# An arithmetic sequence's each with a block answers the sequence, also when
# the sequence is not held in a variable; break still answers its value.
acc = []
r = (1..10).step(3).each { |x| acc << x }
p r, acc
p 1.step(10, 3).each { }
p 10.step(1, -4).each { |x| acc << x }
p (1.0..2.0).step(0.5).each { |x| acc << x }
p acc
p ((1..10) % 4).each { }
def f = (1..6).step(2).each { |x| x * 2 }
p f
p (1..10).step(3).each { |x| break x * 100 if x > 3 }
p 1.step(7, 3).each { |x| next x }.class
s = 0
(1..100).step(7).each { |x| s += x }
p s
v = [(1..4).step(2).each { }, 0]
p v
p((1..4).step(2).each { }.size)
h = { k: 1.step(5, 2).each { } }
p h
p (1..3).step(1).each { }.to_a
x = if s > 0 then (2..8).step(3).each { } else nil end
p x
n = 10
def f(n) = (1..n).step(3).each { |x| x }
p f(10)
p (1..n).step(2).each { |x| n = 5 if x > 3 }
n = 10
a = (1..n).step(4).each { |x| }
p a
m = 3
p 1.step(n, m).each { |x| x + 1 }
p (1..10).step(3).each { |x| break :b if x == 7 }
p (1..10).step(3).each { |x| [1].each { break } }
def g = (0.0..1.0).step(0.25).each { }
p g
p [1, 2].map { |k| (1..k).step(1).each { } }

# A closure the block calls may write a local the step reads: the sequence keeps the value the walk had.
n = 10
inc = -> { n = 3 }
p (1..n).step(2).each { |x| inc.() }
m = 1
pr = proc { m = 5 }
r = (1..12).step(m).each { |x| pr.call if x == 1 }
p r.to_a, r.size, m

# The block writes the step's local.
m = 1
r = (0..2).step(m).each { |x| m = x }
p r.begin
def float_step(m)
  r = (0.0..1.0).step(m).each { |x| m = 9 }
  r.begin
end
p float_step(0.5)

# Each operand runs once.
$calls = 0
def lim; $calls += 1; 7; end
p 1.step(lim, 3).each { }, $calls
class Holder
  def initialize(n) = @n = n
  def run = (1..@n).step(4).each { }
end
p Holder.new(9).run

# A break in a nested block leaves only that block.
p (1..6).step(2).each { |x| [1].each { break } }
