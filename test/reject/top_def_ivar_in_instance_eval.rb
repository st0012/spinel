# A top-level def that writes an instance variable, run in an instance_eval
# block on another object: CRuby uses that object's @z.
def usesiv = @z = (@z || 0) + 1
p usesiv
o = Object.new
p o.instance_eval { usesiv }
p o.instance_eval { @z }
