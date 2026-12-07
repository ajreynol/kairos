; A define-fun's parameter x is free in the let value, and rebound under it.
(set-logic ALL)
(declare-fun P (Int) Bool)
(define-fun g ((x Int)) Bool (let ((y (P x))) (exists ((x Int)) y)))
(check-sat)
