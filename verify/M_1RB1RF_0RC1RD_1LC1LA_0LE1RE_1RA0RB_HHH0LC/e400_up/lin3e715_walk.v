From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e608_fold lin3e702_case lin3e707_token lin3e707_train lin3e708_row lin3e709_stock lin3e712_rest lin3e713_room lin3e714_law lin3e714_reserve lin3e714_train lin3e714_unit lin3e715_mark lin3e715_pass lin3e715_saved lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e663_drift.forced lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
Local Transparent lin3e663_drift.forced.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e223_place lin3e702_case lin3e96_ind lin3e707_train lin3e35_kap lin3e107_cfold lin3e608_fold lin3e331_unit lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e708_row lin3e709_stock lin3e20_zone lin3e707_token lin3e712_rest lin3e713_room lin3e714_reserve lin3e714_train lin3e714_unit lin3e714_law lin3e715_mark lin3e715_pass lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Definition joinedSize n q := sweepSize n q+upperP (level n)+4+18.
Definition joinedSweep n q T dst :=
 let k:=level n in
 exists d W G t,margin 9 (p4 (upperP k)) KE 1 (joinedSize n q) 3 d /\
 Rep d W G /\ dst=counted (S n) d W G t (den T).
Theorem read_previous n q s :
 let k:=level n in let P:=upperP k in let w:=sweepSize n q in
 7<=k -> lowerBand k q ->
 outputPhase 9 P (Nat.even (stock n q)) w 3 s ->
 exists d,vtrain s (previousGaps k q)=Some d /\
 margin 9 (p4 P) KE 1 (joinedSize n q) 3 d.
Proof.
 intros k P w K H A.
 destruct (saved_gaps k q K) as (Len & G). rewrite (proj1 (preceding_count k q K H)) in Len.
 pose proof (proj1 (large_scale k ltac:(lia))) as F.
 assert (B:128<=P) by (unfold P,upperP,Pnx,PK;lia).
 pose proof (proj1 (high_space n q K H)) as L. fold k P w in L.
 assert (U:w+P+4+length (previousGaps k q)<=limit P).
 { pose proof (proj2 (object_series n q _ K H (N.le_refl _))) as D.
   rewrite Len. unfold w,sweepSize,limit,P,upperP,Pnx,ceiling,PK in D |- *.
   fold k in D |- *. rewrite Nat.pow_2_r in D |- *. nia. }
 destruct (phase_join 9 P (Nat.even (stock n q)) w s (previousGaps k q) ltac:(lia) B ltac:(lia) U ltac:(lia) G A) as (d & E & V).
 rewrite Len in V. exists d. exact (conj E V).
Qed.
Theorem through_previous n q T c :
 let k:=level n in 7<=k -> lowerBand k q ->
 pastUnit n q T c -> exists dst,c -[tm]->* dst /\ joinedSweep n q T dst.
Proof.
 intros k K H (s & W & G & t & B & A & ->).
 destruct (read_previous n q s K H B) as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin (S n)) t (den T 0inf)) as (W1 & G1 & t1 & F & Run & Eq).
 rewrite <-markers in Run.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj V (conj F eq_refl)).
Qed.
