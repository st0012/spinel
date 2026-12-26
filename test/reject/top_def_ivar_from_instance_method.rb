# A top-level def that reads an instance variable, called with no receiver
# from an instance method: CRuby runs it on the instance, so @foo is 5.
def get_foo
  @foo
end
class A
  def initialize = @foo = 5
  def go = get_foo
end
p A.new.go
