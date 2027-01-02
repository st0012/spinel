# An == that the program gives Object is not Rational#==: a typed Array
# still finds a Rational needle by Integer#== and Float#==.
class Object
  def ==(o) = false
end

class Pt
  def initialize(x) = @x = x
end

p [1, 2].include?(2r)
p [1.0, 2.0].index(2r)
p [1.5, 2.0].rindex(3/2r)
p [1, 2].include?(Rational(4, 2))
p [1, 2].include?(5r)
p [1, 2].index(3r)
p [1, 2].include?(2)
p [1, 2].include?(2.0)
p [1, 2].include?(Pt.new(2))
p [3r].include?(3)
xs = [1, 2, 3]
p xs.include?(3r) ? :yes : :no
p xs.index(Rational(6, 2))
