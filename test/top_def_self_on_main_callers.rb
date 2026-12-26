# Top-level defs that read self stay compiled where every caller runs them
# on main: the top level, a block or lambda there, and another top-level
# def. A top-level def that reads no self is called from anywhere.
def count = (@c = (@c || 0) + 1)
def who = [self.class, count]
p who
p who
l = -> { count }
p l.call
[1].each { p count }
def run_it = yield
run_it { p count }
def outer = count
p outer

def helper(x) = x * 2
class A
  def go = helper(3)
end
p A.new.go
o = Object.new
p o.instance_eval { helper(4) }
