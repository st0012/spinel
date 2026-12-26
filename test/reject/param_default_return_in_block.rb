# spinel: reject-unsupported: a `return` in a parameter default (the default runs where the method is called)
# A return in a block of the default returns from the method too.
def ret_blk(v = [1].each { return :r }) = v
p ret_blk
p 1
