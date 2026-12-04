(set-logic UFLIA)
(define-fun f ((x Int)) Bool (! (> x 0) :named n))
(check-sat)
