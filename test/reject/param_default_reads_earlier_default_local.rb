# spinel: reject-unsupported: a parameter default that reads a local an earlier default writes
# CRuby keeps y = 10 in the method's frame for b's default. Spinel gives
# each default its own locals, so b read nil.
def n(a = (y = 10), b = y)
  [a, b]
end
p n
