(* lin3xs6_z_e734_frozen: lin3e734_frozen WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e734_frozen. *)
From L3 Require lin3e107_sweep lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e51_vbf lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e723_intro lin3e723_train lin3e723_word lin3e727_six lin3xs6_z_e727_six lin3e734_hold lin3xs6_z_e734_hold lin3e734_train lin3xs6_z_e734_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e107_sweep lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e723_word lin3e723_train lin3e723_intro lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e734_hold lin3xs6_z_e734_hold lin3e734_train lin3xs6_z_e734_train lin3e93_sweep.
From L3 Require Import lin3e734_frozen.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
Local Open Scope nat_scope.
Definition beforeB r P q := margin r (p4 (Pnx P)) KV 1 q 1.
Theorem variable_B r P q s g :
 (1<=r)%Z -> ChSz P -> wideEnough P q -> priceB P g -> beforeB r P q s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ funding r true (Pnx P) (q+PEof P) (residueB P g) a.
Proof.
 intros Pos Word W Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_frozen P M) as T.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (variable_frozen r _ q (2*P+3) s g Pos F Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 destruct (variable_train r P q v Pos W J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 destruct (variable_false r _ (q+(2*P+2)) u (g-frozenCost P)%N Pos F ltac:(lia) (Z.le_trans _ _ _ B U)
   ltac:(lia) G) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+PEof P) with (q+(2*P+2)+2) by (unfold PEof;lia). exact K.
Qed.
