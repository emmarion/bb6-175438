From L3 Require lin3e565_seed lin3e584_row lin3e587_edge lin3e592_base lin3e634_seed lin3e637_depth lin3e641_band lin3e642_clock lin3e642_pay lin3e644_row lin3e644_width lin3e783_restore lin3e783_service lin3e783_test lin3e783_width.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e565_seed lin3e584_row lin3e634_seed lin3e637_depth lin3e642_pay lin3e642_clock lin3e644_row lin3e783_test lin3e783_service lin3e783_restore lin3e587_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e570_row.rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow lin3e570_row.present.
From L3 Require Import lin3e592_base lin3e641_band lin3e644_width lin3e783_width.
Local Open Scope nat_scope.
Local Opaque profile deepState finalPrice lin3e630_seed.fourFund next_input lin3e570_row.rowPrice.
Lemma weaker_terms k i r a B :
 rowFacts k i r a B -> rowTerms k i r a B.
Proof.
 intros ((Credit & V & Low) & C & O).
 split;[|exact (conj C O)]. split;[exact Credit|]. split;[|exact Low].
 unfold priorDiv. unfold deep_div in V.
 eapply Z.divide_trans;[|exact V]. apply quad_div. lia.
Qed.
Lemma covered_age k i a r B :
 let d:=profile k i in
 1<=i -> k=i+a+6 -> rowTerms k i r a B ->
 lin3e587_edge.inRange d r (horizon a 10-1).
Proof.
 intros d L K H. rewrite left_clock. split;[exact (proj2 (proj2 (proj1 H)))|].
 pose proof (proj1 (input_rules k i r a B 5 L K H)) as D.
 exact (credit_high k _ _ _ a (visits_left a-1) ltac:(lia) (proj1 (proj1 H)) D eq_refl
    ltac:(unfold visits_left;lia)).
Qed.
Lemma step_terms k i r b B :
 let d:=profile k i in let y:=next_input d r 5 in
 1<=i -> k=i+S b+6 -> rowTerms k i r (S b) B ->
 exists C,rowTerms k (S i) y b C.
Proof.
 intros d y L K H.
 destruct (input_service k i r (S b) B L K H) as (_ & _ & _ & G).
 pose proof (left_enough b).
 assert (M:13<=visits_left (S b)) by (rewrite last_age;unfold thirdDate;lia).
 pose proof (return_facts k i r b B ltac:(lia) H (G 5 ltac:(lia)) (G 9 M)) as T.
 eexists. exact (weaker_terms _ _ _ _ _ T).
Qed.
