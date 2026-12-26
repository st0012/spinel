# spinel: reject-unsupported: a `return` in a parameter default (the default runs where the method is called)
# CRuby returns :early from dflt. Spinel spells the default where dflt is
# called, so the return left the caller and nothing was printed.
def dflt(a, b = (return :early; 1)); [a, b]; end
p dflt(1), dflt(1, 2)
puts "after"
