# A program's own `proc` answers what it answers in `m(&proc { })`,
# and a block argument that is a call answering nil passes no block.
class Box
  def proc(&b) = nil
  def go = [1, 2].map(&proc { |v| v * 10 }).class
end
p Box.new.go

class Other
  def proc(&b) = nil
end
p [1, 2].map(&proc { |v| v + 1 })

$runs = 0
def none = ($runs += 1; nil)
p [1, 2].map(&none).class
p [].each(&none)
p [3, 1].sort(&none)
p $runs
