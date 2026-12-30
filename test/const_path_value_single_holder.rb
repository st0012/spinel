# A constant path under a value or a call (`m::Foo`, `pick(1)::Inner`)
# reads the constant from that value, also when only one module of the
# program holds a constant of that name.
module Ext; class Foo; def who = "ext"; end; end
module Oth; end
def f(m) = m::Foo.new.who
puts f(Ext)
begin; puts f(Oth); rescue NameError => e; puts "NE #{e.message}"; end

module A; module Inner; D = :a; def self.hi = "a-hi"; end; end
module C; end
def pick(i) = i == 0 ? A : C
p pick(0)::Inner::D
r = begin; pick(1)::Inner::D; rescue NameError => e; "NE #{e.message}"; end
p r
r = begin; pick(1)::Inner.hi; rescue NameError => e; "NE #{e.message}"; end
p r
r = begin; pick(1)::Inner; rescue NameError => e; "NE #{e.message}"; end
p r

# a block parameter and self as the value
[Ext, Oth].each do |m|
  r = begin; m::Foo.name; rescue NameError => e; "NE #{e.message}"; end
  p r
end
module Ext; def self.foo_name = self::Foo.name; end
p Ext.foo_name
