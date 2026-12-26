From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e227_upper lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e283_age lin3e313_peel lin3e313_column lin3e287_test lin3e317_prefix lin3e317_dated lin3e313_travel lin3e314_here lin3e318_three lin3e318_probe lin3e315_witness lin3e318_select lin3e318_path.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma target_row h D z Q r :
 target h D z Q r=(D h,cash h D z Q r,amount h D z Q r).
Proof.
 revert D z Q r. induction h;intros D z Q r;[reflexivity|].
 exact (IHh (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)).
Qed.
Definition resolution n N l Rt m D A z Q top c h :=
 let r:=currentR (level n) A Q in let rows:=D 0::row_tail m D in
 let ss:=rows_at rows z Q r top in
 let d:=D h in let u:=cash h D z Q r in let b:=amount h D z Q r in
 let j:=choice d u b in
 wide d -> rapid d ->
 decision d u b /\
 (exists mid dst, trip h c mid /\ at_target (d,u,b) rows ss h Rt mid /\
   mid -[tm]->* dst /\ at_choice d u b h rows ss Rt dst) /\
 (forall g, h=S g -> (tollL (dP d)<=outR d u j)%Z ->
    returned n N l Rt m D A z Q top c g j).
Local Opaque currentR DatedInv returned choice outR located.
Theorem resolve n N l Rt m D v A z Q top c h :
 let r:=currentR (level n) A Q in let rows:=D 0::row_tail m D in
 let ss:=rows_at rows z Q r top in
 D 0=lowD (level n) v -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c -> h<=m ->
 located (target h D z Q r) h rows ss Rt c ->
 (forall g cut, h=S g -> guard_at h D z Q r cut ->
   returned n N l Rt m D A z Q top c g cut) ->
 resolution n N l Rt m D A z Q top c h.
Proof.
 intros r rows ss V L T B At Step.
 pose proof (dated_witness m D n N l Rt A z Q top c h (ex_intro _ v V) L T B) as E.
 fold r rows ss in E. rewrite target_row in At,E.
 unfold resolution. cbv zeta. fold r rows ss. intros W H.
 destruct (reach_decision _ _ _ _ _ _ _ _ E At W H) as [Dec Path].
 refine (conj Dec (conj Path _)). intros g Eq Toll.
 destruct Dec as (_ & J & Ext & _).
 exact (Step g _ Eq (conj W (conj J (conj Ext Toll)))).
Qed.
