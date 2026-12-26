From L3 Require lin3e368_origin.
From Coq Require Import Arith Lia.
From L3 Require Import lin3e504_hist lin3e505_pay lin3e505_survive lin3e506_prefix lin3e502_date lin3h05_origin lin3h15_base lin3h15_e504_hist lin3e504_class lin3h15_e504_class lin3h15_e505_pay lin3h15_e505_survive lin3h15_e506_prefix.
Ltac both := unfold lin3h15_e506_prefix.paymentChecks, lin3e506_prefix.paymentChecks, lin3h15_base.first_date,
 lin3h05_origin.first_dateO, lin3e502_date.first_date, lin3h15_e505_survive.atAge, lin3e505_survive.atAge,
 lin3h15_e505_pay.canLand, lin3e505_pay.canLand, lin3h15_e505_pay.exitPay, lin3e505_pay.exitPay,
 lin3h15_e504_class.writes, lin3e504_class.writes, lin3h15_e504_hist.old, lin3e504_hist.old,
 lin3h15_e504_hist.due, lin3e504_hist.due, irr.
Lemma due_regular ka Q : @lin3h15_e504_hist.due false ka Q=lin3e504_hist.due ka Q.
Proof. both. reflexivity. Qed.
Lemma payments_regular ka : lin3e506_prefix.paymentChecks ka -> @lin3h15_e506_prefix.paymentChecks false ka.
Proof. both. cbn [lin3e368_origin.origin Nat.mul Nat.add]. exact (fun H=>H). Qed.
