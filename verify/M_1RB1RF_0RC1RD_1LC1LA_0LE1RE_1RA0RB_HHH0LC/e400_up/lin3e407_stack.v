From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3d25_train lin3w_wipe lin3d27_death lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e137_cnt lin3e17_any lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3c3_marker lin3e204_marker lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e212_bill lin3e197_bounds lin3e197_span lin3e12_place lin3e203_ret lin3e204_end lin3e359_turn lin3e359_cross lin3e359_end lin3e359_walk lin3e359_return lin3e356_width lin3e328_base lin3e356_parent lin3e197_guard lin3e105_skel lin3e197_dash lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tagged (lim:Z*Z) d g :=
 (d<=Z.of_nat g<=fst lim /\ Z.of_nat g mod 4=snd lim)%Z.
Lemma debit_tag lim d g cost budget :
 tagged lim d g -> (0<=cost<=budget)%Z -> (budget<=d)%Z ->
 (cost mod 4=0)%Z ->
 tagged lim (d-budget) (Z.to_nat (Z.of_nat g-cost)).
Proof. unfold tagged. lia. Qed.
Lemma toll_mod p G : (lin3e197_span.toll p G mod 4=0)%Z.
Proof. unfold lin3e197_span.toll,afterE. rewrite p4S'. lia. Qed.
Lemma return_mod q p J : (debtR q (returnV p J) mod 4=0)%Z.
Proof. unfold debtR,returnV,afterDd. rewrite p4S'. lia. Qed.
Definition regular_window_tag m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 tagged lim d g /\
 src -[tm]->+ dead ka 0 x y
 (resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2))))
 u (lin3e197_span.behind (wide p) g R).
Theorem regular_parent_tag m Fb gd R d lim src :
 let ka:=S m+2 in let p:=P0K ka in
 (0<=d)%Z -> (forall c, c<=4 -> (lin3e197_span.toll p (left_gap ka 0 c)+d<=Z.of_nat gd)%Z) ->
 (Z.of_nat gd<=fst lim /\ Z.of_nat gd mod 4=snd lim)%Z ->
 src -[tm]->+ DthAt m Fb false gd R ->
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
 eapply progress_trans;[exact Start|].
 eapply progress_trans;[exact (Run Fb gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 unfold leave. cbv zeta. rewrite app_assoc. exact Path.
Qed.
Definition regular_four_at_tag m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in
 exists c x y u g, birth_cost p c /\ c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 tagged lim d g /\
 exists b W n, birth_cost p b /\ b<=4 /\ length W=2*p+3 /\ Ew W=arriveV ka 2 /\
 (Z.of_nat n<=65*p4 (S p))%Z /\
 n+cl K1 [0] W+gap4 ka 2 u b+3=u+pair_width ka 2 /\
 src -[tm]->+ arrival4 ka 2 u b W n (residual m false (Lres m Fb))
 (restE (S (PbK ka)) (endI ka 0 x y) (lin3e197_span.behind (wide p) g R)).
Theorem regular_four_more_tag m Fb R d lim src : 1<=m -> regular_window_tag m Fb R d lim src -> regular_four_at_tag m Fb R d lim src.
Proof.
 intros M (c & x & y & u & g & B & C & D & Y & U & T & G & Run).
 set (ka:=S m+2) in *. assert (I:S 2<=i0K ka) by (clear - M ka;unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));unfold ka in *;lia).
 destruct (lin3e212_bill.metered ka 2 u ltac:(unfold ka;clear - M;lia) I U) as (b & W & n & A & F & L & V & N & P).
 exists c,x,y,u,g. split;[exact B|]. split;[exact C|]. split;[exact D|].
 split;[exact Y|]. split;[exact U|]. split;[exact T|]. split;[exact G|].
 exists b,W,n. split;[exact A|]. split;[exact F|]. split;[exact L|]. split;[exact V|].
 split;[exact N|]. split;[exact (arrival_width _ _ _ _ _ _ P)|].
 eapply progress_trans;[exact Run|]. unfold dead. unfold ka. rewrite (lin3e205_pair.next m false). apply P.
Qed.
Definition regular_stack_tag m Fb R d lim src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists c x y u b v h, c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\ b<=4 /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 let J:=inputV ka 0 x y u b in
 windowV p J /\
 (Z.of_nat v=Z.of_nat (u+pair_width ka 2+first_cost p (beyondDb ka 0 x y)+fee p)
    +returnV p J+p4 (S q)-4*Z.of_nat q-6)%Z /\
 (p4 (S q)<=Z.of_nat v /\ tagged lim (d-power q) h)%Z /\
 src -[tm]->+ lin3w_wipe.CHr (residual m false (Lres m Fb)) [2;v] [Tp] (trainE q h R).
Theorem regular_stack_law_tag m Fb R d lim src : 1<=m ->
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_four_at_tag m Fb R d lim src -> regular_stack_tag m Fb R d lim src.
Proof.
 intros M Pow (c & x & y & u & g & _ & C & D & Y & U & Mod & ((Far & Max) & Tag) &
   b & X & n & _ & B & L & E & _ & Width & Path).
 set (ka:=S m+2) in *. set (p:=P0K ka) in *.
 assert (H:3<=ka) by (unfold ka;lia).
 assert (K:S (S (S 0))<=i0K ka).
 { unfold i0K. pose proof (Nat.div_le_mono 3 ka 2 ltac:(lia) H) as T.
   change (3/2) with 1 in T. lia. }
 assert (P:10<=p) by (unfold p;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 destruct (regular_marker ka 0 c x y u b X n H K C D Y U B L E) as (A & Run).
 set (J:=inputV ka 0 x y u b) in *.
 set (l:=residual m false (Lres m Fb)) in *.
 destruct (Run l (trainR (dtr (wide p-1)) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> R)))
  as (W & G & j & RepW & Cost & Turn).
 destruct (regular_return p J W G g P A RepW (Z.le_trans _ _ _ Pow Far)) as (Paid & Next).
 destruct (Next l j R) as (v & Price & Lo & Back).
 exists c,x,y,u,b. exists v,(remR (next_size p) (returnV p J) g).
 split;[exact C|]. split;[exact D|]. split;[exact Y|]. split;[exact B|].
 split;[exact U|]. split;[exact Mod|]. split;[exact A|].
 split.
 - fold ka p J. fold p in Cost. clear - Width Price Cost. lia.
 - split;[split;[exact Lo|fold ka p J;apply debit_tag;[exact (conj (conj Far Max) Tag)|exact Paid|exact Pow|apply return_mod]]|].
   eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Turn|exact Back].
Qed.
