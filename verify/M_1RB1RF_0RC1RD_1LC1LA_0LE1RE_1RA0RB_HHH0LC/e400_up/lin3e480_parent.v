From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e197_bounds lin3e197_dash lin3e197_span lin3e91_chain lin3e204_end lin3e356_parent lin3e328_base lin3e358_parent lin3e358_entry.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem parent_here n0 gd R d :
 (0<=d)%Z -> room_after n0 gd d ->
 regular_window (S n0) (Fb1R (S n0)) R d (DthAt (S n0) (Fb1R (S n0)) false gd R).
Proof.
 intros D Room. unfold room_after in Room. cbv zeta in Room. set (m:=S n0) in *. set (Fb:=Fb1R m).
 set (ka:=S m+2) in *. set (p:=P0K ka) in *.
 destruct (exit_base m false) as (X & n & h & b & K & c & x & Z & j & O & Run).
 pose proof O as ((_ & Birth & C & _ & F) & Drop & Spec).
 assert (A:3<=ka) by (unfold ka;lia).
 assert (I:S 0<=i0K ka) by (unfold i0K;lia).
 pose proof (enabled ka 0 c A ltac:(lia) C) as P.
 set (l:=resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2)))).
 specialize (Room c C).
 destruct (parent_return p (left_gap ka 0 c) Z j gd x _ (3+n) l R P Spec Drop F
  ltac:(clear - D Room;lia)) as (y & Y & Path).
 pose proof (wide_floor _ _ P) as U. fold p in U.
 assert (Far:far_enough ka y).
 { pose proof (PZ ka A). pose proof (lZ ka A). apply far_large with (wide p).
   - unfold p,wide,PbK. lia.
   - unfold top_exit in Y. clear - U Y. unfold wide in *. lia. }
 set (g:=Z.to_nat (Z.of_nat gd-toll p (left_gap ka 0 c))).
 destruct (parent_sum ka 0 X n h b K c x Z j y A I O Far l (lin3e197_span.behind (wide p) g R))
   as (u & B & Lo & Mod & Back).
 exists c,x,y,u,g. split;[exact Birth|]. split;[exact C|]. split;[exact Drop|].
 split;[exact Y|]. split;[exact (conj Lo B)|]. split;[exact Mod|].
 split;[unfold g;clear - D Room;lia|].
 eapply progress_trans;[exact (Run Fb gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 unfold leave. cbv zeta. rewrite app_assoc. exact Path.
Qed.
