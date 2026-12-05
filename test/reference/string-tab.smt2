(set-logic QF_SLIA)
(assert (not (= (str.len "a	b") 3)))
(check-sat)
