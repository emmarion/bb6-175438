From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e38_up lin3e137_cnt lin3e368_origin lin3e216_room lin3e213_train lin3e233_train lin3e366_train lin3e368_opening lin3e374_dates lin3e236_fresh lin3e236_deposit lin3e259_block lin3e241_size lin3e377_date lin3e244_cap lin3e243_affine lin3e243_range lin3e245_window lin3e245_fire lin3e245_last lin3e245_fund lin3e245_test lin3e246_frozen lin3e244_loop lin3e380_train lin3e380_budget lin3e251_loaded lin3e251_deposit lin3e379_expose lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma loaded_price n xs r h u a :
 let ka:=level n in let st:=freshL xs a in
 let z:=visits ka r u 3 st in let d:=shift3 ka (3+u) r in
 6+length xs+u<=h -> series3 ka r h -> lifts3 ka 3 ->
 (p4 (odd4 n)<=Z.of_nat a)%Z -> aligned3 ka (shift3 ka u r) st ->
 length (rsOf z)=S (S (length xs)) /\
 passes3 ka 3 d z /\ funded3 ka a z /\ fits3 ka d z.
Proof.
 intros ka st z d Room F L V A.
 pose proof (fill3_guards n xs r h u a 3 ltac:(lia) F L V A) as (T & U).
 pose proof (start3_length ka r u xs a) as X.
 pose proof (two_shapes ka r (S u) (start3 ka r u xs a) I) as (_ & _ & _ & _ & Y).
 assert (Len:length (rsOf z)=S (S (length xs))) by exact (eq_trans Y (f_equal S X)).
 exact (conj Len (conj T (conj U (series_cap ka r h (3+u) (rsOf z) F ltac:(lia))))).
Qed.
Lemma regular_price n :
 let ka:=level n in let e:=exitHeight n in
 front4 ka+5<=e /\ odd4 n<=e.
Proof.
 intros ka e.
 pose proof (shape_room n).
 unfold e,exitHeight,upperSizeD,sizeD,z3,front4,fourthSize,ka.
 split;[lia|].
 assert (U:odd4 n<=fourthSize (level n)).
 { destruct (le_dec (odd4 n) (fourthSize (level n))) as [A|B];[exact A|].
   pose proof (compare_p4 (fourthSize (level n)) (odd4 n) ltac:(lia)).
   pose proof (separate4 n). cbv zeta in H1.
   pose proof (four_pos (front3 (level n))). pose proof (four_pos (odd4 n)). lia. }
 unfold fourthSize in U. lia.
Qed.
Lemma room32 n :
 let irr:=branch n in
 1<=n -> 2*(pairsB irr 8 16+64)<=cntA (S n) irr.
Proof.
 intros irr N. pose proof (kL_closed (S n)) as C.
 replace (S n+2) with (4+(n-1)) in C by lia.
 rewrite Nat2Z.inj_add,Z.pow_add_r in C by lia.
 change (4^Z.of_nat 4)%Z with 256%Z in C.
 pose proof (pow4_lin (n-1)). unfold pairsB,pairsAt,lin3e368_origin.origin,cntA.
 destruct irr,(Nat.even (S n));lia.
Qed.
