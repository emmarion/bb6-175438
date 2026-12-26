From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e361_train lin3e485_same lin3e485_clock lin3e220_merge lin3e213_pair lin3e487_bound lin3e489_prove lin3e364_carry lin3e222_child lin3e222_values lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem climb_fixed ka l Xs t r rho m :
 6<=ka -> 4100<=reserve10 ka -> paidM ka 10 3 rho m ->
 short_space (PK ka) (gap_at_six ka) ->
 (12*p4 (sizeM ka)<=Z.of_nat t)%Z ->
 let w:=reserve10 ka in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t))%Z /\
 exists s u, childNumbers ka 10 3 w s u /\
 mergedM ka l Xs w (WOv (sizeM ka) *> [S0]^^t *> r) rho m -[tm]->+
 ascent ka l Xs s u t r.
Proof.
 intros K W P F T w. assert (H:3<=ka) by lia.
 pose proof (proj2 (falls_all ka K F)) as A.
 pose proof (test_bound ka K F) as C. pose proof (four_pos (sizeM ka)).
 destruct (gap_child ka (S (sizeM ka)) t H (le_n _) ltac:(rewrite fourS;lia)) as (L & _ & V).
 split;[exact V|].
 destruct (window_child ka 10 3 w rho m (ka+4) (ka+5) 0 H W P A
   ltac:(unfold w;lia) (child_window ka K W A)) as (ct & s & inc & Check & Y).
 exists s,(inc+m)%N. split.
 - exact (child_values _ _ _ _ _ _ _ _ _ W P Check Y).
 - exact (climb_child ka rho m w t l Xs r ct s inc Check L).
Qed.
