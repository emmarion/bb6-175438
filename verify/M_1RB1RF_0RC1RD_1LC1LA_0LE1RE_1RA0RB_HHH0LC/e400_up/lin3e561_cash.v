From L3 Require lin3e34_tr lin3e41_tow lin3e525_tick lin3e545_layout.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e545_layout.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma credited d r rs : budgeted d r rs -> 0<=lastPaid (dP d) r rs.
Proof.
 intros ((_ & _ & _ & L & _) & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP d) r rs<>[]).
 { intro H. pose proof (more (dP d) r rs). rewrite H in H0. discriminate. }
 assert (I:In (last (newL (dP d) r rs) 0) (newL (dP d) r rs)).
 { pose proof (app_removelast_last 0 F) as Y.
   rewrite Y at 2. apply in_or_app. right. left. reflexivity. }
 exact (Z.le_trans _ _ _ L (proj1 (proj1 (B _ I)))).
Qed.
