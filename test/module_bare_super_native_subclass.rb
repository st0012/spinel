# A bare super in a module's method reaches the native class's method
# when a subclass of StringIO or StringScanner includes the module.
require "stringio"
require "strscan"

module Loud
  def write(x) = super
end
class LoudIO < StringIO
  include Loud
end
io = LoudIO.new
io.write "a"
io.puts "b"
io << "c"
p io.string

module Bang
  def write(x)
    x = "#{x}!"
    super(x)
  end
end
module Tag
  def write(x) = super
end
class TagIO < StringIO
  include Bang
  include Tag
end
t = TagIO.new
t.write "x"
p t.string

module Many
  def write(*parts) = super
end
class ManyIO < StringIO
  include Many
end
m = ManyIO.new
p m.write("a", "b", "c")
p m.string

module Scan
  def getch = super
  def peek(n) = super
end
class Lexer < StringScanner
  include Scan
end
l = Lexer.new("abc123")
p l.getch
p l.peek(3)
