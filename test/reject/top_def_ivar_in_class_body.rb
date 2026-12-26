# A top-level def that reads an instance variable, called in a class body:
# self is the class there.
def get_foo = @foo
class A
  @foo = 1
  p get_foo
end
