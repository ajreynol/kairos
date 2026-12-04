(set-logic ALL)
(declare-const x Int)
(assert (exists ((x Int)) (let ((y x)) (! (= y x) :named n))))
(check-sat)
