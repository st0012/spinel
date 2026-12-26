# A top-level def reads self through another top-level def it calls; a
# class's method calls the first one.
def count = (@c = (@c || 0) + 1)
def who = [self.class, count]
class Foo
  def go = who
end
p who
p Foo.new.go
