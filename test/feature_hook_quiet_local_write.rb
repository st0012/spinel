# A class-body mixin whose hook writes a literal to a local beside its super runs the mixin
module M1
  def self.append_features(base, opt = nil)
    x = 1
    super(base)
  end
  def hi = :m1
end
class A1; include M1; end
p A1.new.hi, A1.include?(M1)

module M2
  def self.append_features(base, opt = nil)
    x = 1
    y = x
    s = "s"
    super(base)
  end
  def self.included(b) = puts("included in #{b}")
  def hi = :m2
end
class A2; include M2; end
class B2; include M2; end
p A2.new.hi, B2.ancestors.include?(M2)

module M3
  def self.prepend_features(base, opt = nil)
    f = 1.5
    super(base)
  end
  def hi = :m3
end
class A3; def hi = :a3; prepend M3; end
p A3.new.hi

module M4
  class << self
    def append_features(base, opt = :x)
      q = :s
      super(base)
    end
  end
  def hi = :m4
end
class A4; include M4; end
K4 = Class.new { include M4 }
p A4.new.hi, K4.new.hi
