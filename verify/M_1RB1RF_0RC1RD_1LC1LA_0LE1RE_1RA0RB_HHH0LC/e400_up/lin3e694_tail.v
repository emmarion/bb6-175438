From BusyCoq Require Individual62 TM.
From L3 Require lin3e107_cfold lin3e136_fs lin3e138_frz1c lin3e138_life1 lin3e17_val lin3e213_train lin3e472_return lin3e476_step lin3e51_sweepv lin3e611_tail lin3e611_train lin3e691_cross lin3e692_band lin3e693_count lin3e693_space lin3e694_gain lin3e93_sweep lin3e98_frz0 lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_train lin3e17_val lin3e107_cfold lin3e138_frz1c lin3e476_step lin3e472_return lin3e51_sweepv lin3e138_life1 lin3e136_fs.
Import ListNotations.
From L3 Require Import lin3e611_train lin3e611_tail lin3e691_cross lin3e692_band lin3e693_space lin3e693_count lin3e98_frz0 lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 bres lin3k_phi.Lp.
From L3 Require Import lin3e694_gain.
Local Open Scope nat_scope.
Definition onePaid e p J M v :=
 let y:=endSize (S e) p in
 (p4 (S (S (p+e)))<=Z.of_nat v /\
 Z.of_nat (S v)+Z.of_nat (length (fb1L p 0))=
 Z.of_nat (M+length (fz1L p (Nfz p+0))+olen1 (OA (dtsN p) 0))+
 finalDrive e p J-4*Z.of_nat y)%Z.
Theorem finish_one e p J M l src :
 frozenScale e p -> driveBand e J ->
 exposed e J M l (right_at true (S p)) src ->
 exists v,src -[tm]->+ behindV (endSize (S e) p) l v /\ onePaid e p J M v.
Proof.
 intros A B (W & G & n & R & Size & ->).
 destruct (counted_drive e p J 0 A B W G R l n 0inf) as (Y & h & m & RepY & Run & Count).
 rewrite zinf in Run.
 change (right_at true (S p)) with (frozen_tail (S p)).
 unfold frozen_tail. replace (S p-1) with p by lia.
 pose proof (vobjXC_ok (awakeDrive e p J) (OA (dtsN p) 0) _ (after_debit e p J A B)) as F.
 pose proof (gain_drive e p J A B) as H.
 pose proof (four_pos (S (S (p+e)))).
 assert (U:3<=endSize (S e) p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize (S e) p) (finalDrive e p J)
    ltac:(lia) F ltac:(lia) Y h RepY l [] m) as ([|v] & Path & E);[lia|].
 exists v. split.
 - eapply evstep_progress_trans;[exact Run|]. unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
 - change (clS (KE,[0],e,J) W) with (cl KE [0] W) in Count.
   unfold onePaid. lia.
Qed.
