From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e331_unit lin3e608_fold lin3e714_train lin3e715_pass lin3e715_saved lin3e727_object lin3e727_six lin3e735_only lin3e735_read lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e96_ind lin3e107_cfold lin3e608_fold lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token lin3e570_row.rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e727_object lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vtrain lin3e566_law.thirdValue lin3e570_row.rowFund lin3e653_start.horizonY lin3e565_tail.thirdLength.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Transparent lin3e570_row.rowPrice.
From L3 Require Import lin3e735_only lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e729_slots.oldSlots scanning.
From L3 Require Import lin3e715_pass lin3e735_read lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt p4 readingNext.
Local Transparent vtrain.
Lemma bridge_train b P q s gs :
 (1<=b)%Z -> 128<=P -> 64<=q -> q+length gs<=limit P ->
 0<length gs -> Forall (taggedGap P) gs -> leftover b P q s ->
 exists d,vtrain s gs=Some d /\ funding b false P (q+length gs-1) 3 d.
Proof.
 intros B L Q U N G H. destruct G as [|g gs A V];cbn [length] in *;[lia|].
 destruct (rejoin b P q s g B L ltac:(lia) H A) as (u & E & J).
 replace (q+S (length gs)-1) with (q+length gs) by lia.
 cbn [vtrain]. rewrite E.
 exact (same_phase b P gs B L V q u Q ltac:(lia) J).
Qed.
Local Transparent readingNext.
Theorem bridge_marks n b P q gs T c :
 (1<=b)%Z -> 128<=P -> 64<=q -> q+length gs<=limit P ->
 0<length gs -> Forall (taggedGap P) gs ->
 readingNext n b P q (trailRuns gs T) c ->
 exists dst,c -[tm]->* dst /\ scanning n b false P (q+length gs-1) T dst.
Proof.
 intros B L Q U N G (s & W & A & t & H & D & ->).
 destruct (bridge_train _ _ _ _ _ B L Q U N G H) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ D (Lpin n) t (den T 0inf))
   as (W1 & G1 & t1 & F & Run & _).
 rewrite <-lin3e331_unit.markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj V (conj F eq_refl)).
Qed.
