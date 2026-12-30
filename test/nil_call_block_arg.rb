# A block argument that is a call answering nil passes no block, and the
# call still runs. A class builder's `&proc { }` block is the class body.
$runs = 0
def none = ($runs += 1; nil)
p [1, 2].map(&none).class
p [].each(&none)
p [3, 1].sort(&none)
p({a: 1}.each(&none).class)
p $runs

class Box
  def proc(&b) = nil
end
K = Class.new(&proc { def hi = :hi })
p K.new.hi
S = Struct.new(:a, &proc { def dbl = a * 2 })
p S.new(4).dbl
