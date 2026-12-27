From L3 Require Import d0_to_e12_ret e105_to_e608_balance e197_bounds_to_dash e197_to_e213_contact e206_to_e742_upper e208_to_e356_parent
 e36_to_e78_old e74_to_e196_spill.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e407_stack lin3e35_kap lin3e36_res.
Import lin3e407_stack lin3e137_cnt lin3e16_res lin3e197_bounds lin3e197_dash lin3e197_guard lin3e197_span lin3e204_end lin3e328_base lin3e356_parent
 lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem initial_parent m Fb gd R d lim src :
 let ka:=S m+2 in let p:=P0K ka in
 (0<=d)%Z -> (forall c, c<=4 -> (lin3e197_span.toll p (left_gap ka 0 c)+d<=Z.of_nat gd)%Z) ->
 (Z.of_nat gd<=fst lim /\ Z.of_nat gd mod 4=snd lim)%Z ->
 src = DthAt m Fb false gd R ->
 regular_window_tag m Fb R d lim src.
Proof.
 intros ka p D Room Top Start.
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
 set (g:=Z.to_nat (Z.of_nat gd-lin3e197_span.toll p (left_gap ka 0 c))).
 destruct (parent_sum ka 0 X n h b K c x Z j y A I O Far l (lin3e197_span.behind (wide p) g R))
   as (u & B & Lo & Mod & Back).
 exists c,x,y,u,g. split;[exact Birth|]. split;[exact C|]. split;[exact Drop|].
 split;[exact Y|]. split;[exact (conj Lo B)|]. split;[exact Mod|].
 pose proof (toll_floor _ _ P) as Toll. fold p in Toll.
 pose proof (toll_mod p (left_gap ka 0 c)) as Zero.
 split;[unfold tagged,g;clear - D Room Toll Top Zero;lia|].
 rewrite Start.
 eapply progress_trans;[exact (Run Fb gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 unfold leave. cbv zeta. rewrite app_assoc. exact Path.
Qed.
