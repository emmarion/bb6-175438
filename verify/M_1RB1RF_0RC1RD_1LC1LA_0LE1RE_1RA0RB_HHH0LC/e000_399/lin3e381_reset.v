From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e38_up lin3e34_tr lin3e236_fresh lin3e236_deposit lin3e40_l3 lin3e377_expose lin3e377_date lin3e244_cap lin3e244_move lin3e243_place lin3e243_affine lin3e243_range lin3e244_five lin3e244_loop lin3e250_gaps lin3e250_reset lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma full_aligned n r a :
 let ka:=level n in let z:=both3 ka r a in
 series3 ka r 7 -> (p4 (shape n)<=Z.of_nat a)%Z ->
 aligned3 ka (shift3 ka 4 r) z /\ length (rsOf z)=2.
Proof.
 intros ka z F Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (seed_marked ka (shape n) a K (shape_room n) Y) as V.
 pose proof (proj1 (next_zone ka r 7 1 (freshL [] a) K F ltac:(lia)
    ltac:(change (0+1<=7);lia) (conj V (proj1 (F 1 ltac:(lia)))) I)) as Al.
 change (aligned3 ka (shift3 ka 2 r) (post3 ka (shift3 ka 1 r) a)) in Al.
 destruct (two_shapes ka r 2 (post3 ka (shift3 ka 1 r) a) I) as (A & B & J & _ & Len).
 assert (M:length (rsOf (post3 ka (shift3 ka 1 r) a))=1) by reflexivity.
 destruct (next_zone ka r 7 2 (post3 ka (shift3 ka 1 r) a) K F ltac:(lia) ltac:(change (1+2<=7);lia) Al A) as (T & _).
 destruct (next_zone ka r 7 3 (advance3 ka (shift3 ka 2 r) (post3 ka (shift3 ka 1 r) a)) K F ltac:(lia) ltac:(rewrite J,M;lia) T B) as (U & _).
 split;[exact U|exact Len].
Qed.
Definition rowAgain ka r a y :=
 reset3 ka (shift3 ka 4 r) (rsOf (both3 ka r a)) (N.of_nat y).
Lemma upper_again n r a y :
 let ka:=level n in let z:=rowAgain ka r a y in
 series3 ka r 7 -> (p4 (shape n)<=Z.of_nat a)%Z ->
 (p4 (shape n)<=Z.of_nat y)%Z ->
 aligned3 ka (shift3 ka 5 r) z /\ length (rsOf z)=2.
Proof.
 intros ka z F Y P.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (full_aligned n r a F Y) as (Al & Len). fold ka in Al,Len.
 pose proof (proj2 (seed_marked ka (shape n) y K (shape_room n) P)) as Price.
 change (B0of (front3 ka) (M3K ka)<=Z.of_N (N.of_nat (y-2)))%Z in Price.
 replace (N.of_nat (y-2)) with (N.of_nat y-2)%N in Price by lia.
 pose proof (series_cap ka r 7 4 (rsOf (both3 ka r a)) F ltac:(lia)) as B.
 destruct (reset3_ok ka _ _ _ K Al B (F 5 ltac:(lia)) Price) as (A & E & _).
 exact (conj A (eq_trans E Len)).
Qed.
