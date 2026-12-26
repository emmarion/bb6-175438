From L3 Require lin3e257_gate lin3e34_tr lin3e39_inst lin3e41_tow lin3e525_tick lin3e530_ledger lin3e545_layout.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e545_layout.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma last_bounded f rs r :
 budgeted f r rs -> last (newL (dP f) r rs) 0<=dM f.
Proof.
 intros (_ & _ & _ & B). rewrite Forall_forall in B.
 assert (F:newL (dP f) r rs<>[]).
 { intro H. pose proof (more (dP f) r rs). rewrite H in H0. discriminate. }
 apply (fun X=>proj2 (proj1 (B (last (newL (dP f) r rs) 0) X))).
 pose proof (app_removelast_last 0 F) as Y.
 rewrite Y at 2. apply in_or_app. right. left. reflexivity.
Qed.
Local Transparent outR.
Lemma out_eq ka d r u m :
 dlam d=lam3 -> dkap d=kap3K ka ->
 outR d (inputAt lam3 (kap3K ka) r u) m=passAt lam3 (kap3K ka) r u m.
Proof. intros L K. unfold outR. rewrite L,K. reflexivity. Qed.
Local Opaque outR lam3 kap3K.
