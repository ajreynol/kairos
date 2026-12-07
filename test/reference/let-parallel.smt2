(set-logic QF_UF)
(declare-const p Bool)
(assert (let ((p (not p)) (q p)) (and p q)))
(check-sat)
