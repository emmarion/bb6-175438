From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e502_date lin3e548_count lin3e699_bound lin3e699_pin lin3e699_space lin3e702_case lin3e705_end lin3e705_gate lin3e707_token lin3e707_train lin3e708_row lin3e709_stock lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e35_kap lin3e83_law lin3e137_cnt lin3e221_loop lin3e502_date lin3e548_count.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K cntA lin3e696_room.lastRoom.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e699_bound lin3e699_space lin3e699_pin lin3e702_case lin3e705_gate lin3e705_end lin3e708_row lin3e709_stock lin3e223_place lin3e20_zone lin3e707_train lin3e707_token.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent pK.
Lemma remaining_stock n q :
 let k:=level n in 7<=k -> lowerBand k q -> 4<=stock n q.
Proof.
 intros k K H.
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as E.
 destruct (turn_spec k K) as (L & _ & B).
 pose proof (charge_late k _ (B (q-1) ltac:(lia))) as U.
 pose proof (stack_size n) as A. fold k in A.
 pose proof (mature_room k K) as T. rewrite correct_date in T.
 pose proof (psize k ltac:(lia)) as P.
 destruct (fourth_room n q K H) as (_ & _ & N & _).
 pose proof (proj2 (turns_spec _ _ N)) as Z.
 unfold leftCount in Z. destruct (Nat.even (cntA (S n) false));unfold stock,tailPairs,pK in *;lia.
Qed.
Lemma high_space n q :
 let k:=level n in 7<=k -> lowerBand k q ->
 upperP k+12<=sweepSize n q /\
 sweepSize n q+upperP k+2<=(4*upperP k+16)^2.
Proof.
 intros k K H.
 pose proof (remaining_stock n q K H) as U.
 pose proof (proj2 (object_series n q _ K H (N.le_refl _))) as B.
 pose proof (proj1 (large_scale k ltac:(lia))) as F.
 unfold sweepSize,ceiling,upperP,Pnx,PK in *. fold k in B |- *.
 rewrite Nat.pow_2_r in B |- *. nia.
Qed.
