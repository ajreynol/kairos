; |Bool| is a symbol of its own, not the sort Bool, as in Ethos.
(set-logic ALL)
(declare-const |Bool| Bool)
(assert |Bool|)
(assert (not |Bool|))
(check-sat)
