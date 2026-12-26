From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e221_loop lin3e331_unit lin3e37_lean lin3e608_fold lin3e702_case lin3e705_end lin3e705_gate lin3e706_join lin3e707_law lin3e707_start lin3e708_row lin3e709_finish lin3e709_stock lin3e710_exact lin3e710_plan lin3e710_rear lin3e710_single lin3e91_chain lin3e93_sweep lin3e96_ind lin3e9_inv lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn.
From L3 Require Import lin3e702_case lin3e705_gate lin3e96_ind lin3e705_end lin3e706_join lin3e707_start lin3e37_lean lin3e107_cfold lin3e91_chain lin3e608_fold lin3e331_unit lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e707_law lin3e708_row lin3e709_finish lin3e709_stock lin3e9_inv lin3e710_exact lin3e710_plan lin3e710_single lin3e710_rear lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Definition exposed k q := externalGap k q :: headGaps k q.
Definition atHead n q R dst :=
 let k:=level n in
 exists d W G t,atGap k (Nat.even (stock n q)) (sweepSize n q) d /\ Rep d W G /\
 dst=counted (S n) d W G t (fun r=>trailR (exposed k q) (den R r)).
Theorem pass_exact n q R c :
 let k:=level n in let m:=S n in let g:=externalGap k q in
 7<=k -> lowerBand k q -> Nat.even m=true -> leftCount m=1 ->
 (L6K k<=g)%N ->
 atFold m (Fb1R m) 3 (L6K k) (behind n q g (trailRuns (headGaps k q) R)) c ->
 exists dst,c -[tm]->* dst /\ atHead n q R dst.
Proof.
 intros k m g K H E L P (W & t & V & ->).
 destruct (lead_pass m (Fb1R m) E L) as (a & J & F).
 destruct (read_stock n q g a K H E L P F) as (d & obj & len & D & A & Eq).
 pose proof (StepOKC_trans _ _ _ _ _ _ _ (vtrainC_ok _ _ _ J) D) as Run.
 destruct (Run _ _ V (Lpin m) t (trailR (exposed k q) (den R 0inf)))
    as (Y & G & u & B & X & _).
 specialize (Eq (trailRuns (headGaps k q) R)).
 rewrite trailRuns_den in Eq.
 change (den (behind n q g (trailRuns (headGaps k q) R)) 0inf=
   obj (trailR (exposed k q) (den R 0inf))) in Eq.
 rewrite <-Eq,<-markers in X.
 eexists. split;[exact X|]. exists d,Y,G,u. exact (conj A (conj B eq_refl)).
Qed.
Theorem trail_to_head n q R c :
 let k:=level n in let m:=S n in let g:=externalGap k q in
 7<=k -> lowerBand k q -> Nat.even m=true -> leftCount m=1 ->
 (L6K k<=g)%N ->
 readyWith n (Fb1R m) q g (trailRuns (headGaps k q) R) c ->
 exists dst,c -[tm]->+ dst /\ atHead n q R dst.
Proof.
 intros k m g K H E L P Start.
 destruct (fourth_room n q K H) as (A & I & N & T).
 destruct (fourth_amount k q K H) as (Exp & Bill).
 fold k in T. rewrite <-T in Exp,Bill.
 destruct (keep_trail n _ (tailPairs q) (tailBase k q) (tailWait q) c _ _
   A ltac:(unfold tailWait;lia) I N Exp Bill P Start) as (x & U & B).
 destruct (keep_single n _ _ _ _ x _ _ E L I N B) as (y & V & F).
 destruct (pass_exact n q R y K H E L P F) as (dst & W & D).
 exists dst. split;[|exact D].
 exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ U V) W).
Qed.
