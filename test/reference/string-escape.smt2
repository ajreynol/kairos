(set-logic QF_SLIA)
(assert (not (= (str.len "a\u{9}b") 3)))
(check-sat)
