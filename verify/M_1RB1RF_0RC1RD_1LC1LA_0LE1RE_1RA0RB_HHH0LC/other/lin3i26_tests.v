From L3 Require lin3e38_win lin3e92_crossz.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_kap lin3e83_law lin3e223_place lin3e224_class lin3e224_margin lin3e221_next lin3e228_loop lin3e492_quick lin3e495_res lin3e498_short lin3e498_num lin3e498_cross.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition openH ka := if ka =? 15 then ka+8 else ka+9.
Definition openTest ka :=
 (next_test_at ka 9 2 6 && next_test_at ka 17 4 6 &&
 (let '(a,b):=high_test ka 9 0 (openH ka) in a && b) && (upper_res ka 9 0 1 =? 3)%Z)%bool.
Lemma open_tests ka : 8<=ka<=17 ->
 next_test_at ka 9 2 6=true /\ next_test_at ka 17 4 6=true /\
 high_test ka 9 0 (openH ka)=(true,true) /\ upper_res ka 9 0 1=3%Z.
Proof.
 intro K. assert (A:forallb openTest (seq 8 10)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in A. specialize (A ka ltac:(apply in_seq;lia)).
 unfold openTest in A. destruct (high_test ka 9 0 (openH ka)) as [a b].
 rewrite !Bool.andb_true_iff in A. destruct A as (((A1 & A2) & A3 & A4) & A5).
 subst a b. split;[exact A1|]. split;[exact A2|]. split;[reflexivity|].
 apply Z.eqb_eq. exact A5.
Qed.
Lemma open_width ka d : 8<=ka -> d<=9 -> 2*S (ka+d)<=P0K ka.
Proof.
 intros K D. pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Lemma open_height ka : 8<=ka -> 2*S (openH ka)<=P0K ka.
Proof.
 intro K. unfold openH. destruct (ka =? 15);apply open_width;lia.
Qed.
Lemma open_window ka : 8<=ka<=17 ->
 highWindow ka (openH ka) (ka+5) (upper_res ka 9 0 (S (openH ka))).
Proof.
 intro K. apply (proj1 (high_numeric ka 9 0 (openH ka) ltac:(lia)
   ltac:(unfold upperP,openH;pose proof (lin3e38_win.P2_ka ka ltac:(lia));destruct (ka =? 15);lia))).
 exact (proj1 (proj2 (proj2 (open_tests ka K)))).
Qed.
Lemma window17 ka : 6<=ka -> (window ka 17 2 2 <-> ka<=17).
Proof.
 intro K. unfold window,largeExp,margin,smallIndex.
 pose proof (lin3e92_crossz.pK_big ka ltac:(lia)). lia.
Qed.
