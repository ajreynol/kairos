(set-logic UFLIA)
(declare-const x Int)
(assert (forall ((x Int)) (! (> x 0) :named n)))
(check-sat)
