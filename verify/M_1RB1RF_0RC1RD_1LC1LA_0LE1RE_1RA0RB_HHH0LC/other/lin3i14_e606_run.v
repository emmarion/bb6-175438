From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e476_step lin3e525_depth lin3e525_relay lin3e540_touch lin3e583_pass lin3e583_start lin3i14_e602_drive lin3i14_e606_visit lin3r_rules.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e525_relay lin3e540_touch.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward.
From L3 Require Import lin3i14_e602_drive lin3e583_pass lin3e583_start lin3e525_depth lin3e525_relay.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e529_rows.quote.
From L3 Require Import lin3i14_e606_visit.
Local Open Scope nat_scope.
Theorem marked_run n Fb bare u f Q q a p z b e w c :
 let k:=level n in let I:=reserve_at bare u in
 (0<q -> lin3e525_relay.roomAt n (Q+q-1)) -> e+3<=I ->
 routeActions (upperP k) (atDate k) Q q a p z b e w ->
 measured n Fb bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->* dst /\ measured n Fb bare u g (Q+q) b e w dst.
Proof.
 revert f Q a p z c. induction q as [|q IH];intros f Q a p z c k I L Cap A Y.
 - destruct A as (-> & -> & ->). rewrite Nat.add_0_r. exists f,c.
   exact (conj (le_n _) (conj eq_refl (conj (evstep_refl _ _) Y))).
 - destruct A as (g & h & t & V & F).
   pose proof (route_steps _ _ _ _ _ _ _ _ _ _ F) as H.
   specialize (L ltac:(lia)).
   pose proof (earlier_room n Q (Q+S q-1) ltac:(lia) L) as R.
   destruct (marked_visit n Fb bare u f Q a p z g h t c R ltac:(lia) V Y)
     as (f1 & s & U & R1 & D & E).
   replace (Q+S q) with (S Q+q) in L |- * by lia.
   destruct (IH f1 (S Q) g h t s (fun _=>L) Cap F E) as (f2 & dst & W & R2 & P & B).
   exists f2,dst. split;[lia|]. split;[exact (eq_trans R2 R1)|]. split;[|exact B].
   eapply evstep_trans;[|exact P]. apply progress_evstep. exact D.
Qed.
