From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3d25_train lin3w_wipe lin3d27_death lin3e35_kap lin3e36_res lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e196_short lin3c3_marker lin3e205_pair lin3e208_gaps lin3e197_bounds lin3e197_dash lin3e197_span lin3e12_place lin3e203_ret lin3e359_turn lin3e359_cross lin3e359_end lin3e359_walk lin3e359_return lin3e358_four lin3e356_width lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regular_stack m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 exists c x y u b v h, c<=4 /\ drop_spec p (left_gap ka 0 c) x /\
 Z.of_nat y=top_exit p (left_gap ka 0 c) /\ b<=4 /\
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z /\
 (Z.of_nat u mod 4=(Z.of_nat (atB ka 0)+Z.of_nat x+3) mod 4)%Z /\
 let J:=inputV ka 0 x y u b in
 windowV p J /\
 (Z.of_nat v=Z.of_nat (u+pair_width ka 2+first_cost p (beyondDb ka 0 x y)+fee p)
    +returnV p J+p4 (S q)-4*Z.of_nat q-6)%Z /\
 (p4 (S q)<=Z.of_nat v /\ d-power q<=Z.of_nat h)%Z /\
 src -[tm]->+ lin3w_wipe.CHr (residual m false (Lres m Fb)) [2;v] [Tp] (trainE q h R).
Theorem regular_stack_law m Fb R d src : 1<=m ->
 (power (next_size (P0K (S m+2)))<=d)%Z ->
 regular_four_at m Fb R d src -> regular_stack m Fb R d src.
Proof.
 intros M Pow (c & x & y & u & g & _ & C & D & Y & U & Mod & Far &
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
 - split;[split;[exact Lo|unfold remR;fold ka p J;clear - Far Paid;lia]|].
   eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Turn|exact Back].
Qed.
