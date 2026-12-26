(* lin3xs6_z_i44_rear: lin3i44_rear WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i44_rear. *)
From L3 Require lin3b2_rle lin3e111_conv lin3e123_tg lin3e213_train lin3e216_room lin3e727_six lin3xs6_z_e727_six lin3e758_cash lin3e758_meter lin3xs6_z_e758_meter lin3e93_sweep lin3i03_meter lin3i44_wake lin3xs6_z_i44_wake.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e111_conv lin3e213_train lin3e216_room lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3b2_rle lin3e123_tg lin3e93_sweep.
From L3 Require Import lin3e758_meter lin3xs6_z_e758_meter lin3e93_sweep lin3e758_cash lin3i03_meter.
From L3 Require Import lin3i44_rear.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Local Open Scope nat_scope.
Local Opaque p4.
Local Open Scope nat_scope.
Local Opaque lin3e683_rank.rank vmk vtrain vend lin3e126_foldz.vendV lin3e131_foldw.vfrzW lin3e133_foldv.vfrzV.
Local Open Scope nat_scope.
Local Opaque cash delta expense.
Local Open Scope nat_scope.
Local Transparent cash delta expense.
Local Open Scope nat_scope.
Theorem met_releaseR r e M n P q b (R:list run) c :
 (1<=r)%Z -> q+16<=e -> (M<=p4 (e-7))%Z ->
 metAt M n (fun s=>funding r false P q b s) (den R) c -> lin3xs6_z_i44_wake.measuredRearR r e n P q b R c.
Proof.
 intros Rr L U (s & W & G & t & H & A & E & X).
 exists s,W,G,t. refine (conj H (conj A (conj E _))).
 destruct (funded_low _ _ _ _ _ _ Rr H) as [D J].
 unfold meter,cash in X. rewrite D,p4_addZ in X.
 pose proof (compare_p4 (q+9) (e-7) ltac:(lia)) as Y. rewrite p4_addZ in Y.
 change (p4 2) with 16%Z in X. change (p4 9) with 262144%Z in Y.
 replace (e-5) with (S (S (e-7))) by lia. rewrite !fourS. pose proof (p4_pos q). lia.
Qed.
