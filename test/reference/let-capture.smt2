; The let value (P x) is used under a binder of x. Read with capture this
; is unsatisfiable (cap.cpc refutes it), but in SMT-LIB it is satisfiable.
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(assert (not (forall ((x Int)) (let ((y (P x))) (forall ((x Int)) (or y (not (P x))))))))
(check-sat)
