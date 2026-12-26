From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e197_guard.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e606_gate lin3e93_sweep lin3e573_guard lin3e91_sweep lin3e96_ind lin3e107_cfold lin3e91_chain lin3e608_map lin3e608_exact.
Import ListNotations.
From L3 Require Import lin3e608_fold lin3e608_transfer lin3e618_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 minGap thrD.
Theorem fold_amount m bare p total J src :
 foldGate m bare p total J src ->
 exists gate t,src -[tm]->* gate /\ stamped m bare p t gate /\
 stampedGap m bare p t=entryGap m bare p total J /\
 chargeDigit t=chargeDigit (Z.of_nat total+J).
Proof.
 intros [q s W G n obj len h I R A S0a H P B|q s W G n obj len c r I R A X O Q C Cost F].
 - destruct (marker_exact m s obj len h q I W G n A S0a H (proj1 R) P)
     as (c & Run & Form & E).
   unfold mass in B. rewrite <-E in B.
   eexists. eexists. split;[exact (progress_evstep _ _ _ Run)|].
   split;[exact (markerGate m q c R Form B)|]. split;[|exact (marker_digit c q _ E)].
   unfold stampedGap,entryGap,foldChange,mass. unfold aO in E.
   rewrite N2Z.inj_add in E. change (Z.of_N (4+3*1)) with 7%Z in E. lia.
 - destruct (X W G A (Lpin m) n 0inf) as (Y & D & a & Rep0 & Run & E).
   eexists. eexists. split;[exact Run|]. split;[exact (frozenGate m q c r I Y D a R O Q C Cost F Rep0)|].
   unfold entryGap,mass. rewrite <-E. split;[|reflexivity].
   change (Z.of_nat (a+cl K1 [] Y+N.to_nat D)+I-4*Z.of_nat q-6+minGap m-thrD m=
     Z.of_nat (a+cl K1 [] Y+N.to_nat D)+I+(-6-4*Z.of_nat q)+minGap m-thrD m)%Z. ring.
Qed.
Theorem exact_fields m bare q total I src :
 3<=m -> c0 -[tm]->+ src -> foldGate m bare q total I src ->
 nextHeight (level m)+3<=reserve_at bare q ->
 exists gd dst,src -[tm]->+ dst /\ Z.of_nat gd=entryGap m bare q total I /\
 LevelInv m bare q gd (sweepDigit bare (total mod 4) (bres I)) dst.
Proof.
 intros M B F L. destruct (fold_amount _ _ _ _ _ _ F) as (gate & t & Run & G & E & D).
 destruct (sweep_amount _ _ _ _ _ M (progress_evstep_trans _ _ _ _ B Run) G L)
   as (gd & dst & P & H & A).
 rewrite mark_digit,D,finite_charge in A.
 exists gd,dst. exact (conj (evstep_progress_trans _ _ _ _ Run P) (conj (eq_trans H E) A)).
Qed.
