# A program that changes Enumerable or one of Enumerator's own subclasses
# through a constant that holds it (`E = Enumerable; module E`) changes
# what reflection on those sequences answers, as a reopening by name does.
E = Enumerable
module E
  def begin = "mine"
end
a = [(1..10).step(3), 1]
p a[0].respond_to?(:begin)

F = E
module F
  def twice = 2
end
p a[0].respond_to?(:twice), [1.step(9, 4), 0][0].respond_to?(:twice)
