From L3 Require lin3e34_tr lin3e530_ledger lin3e545_layout lin3e551_read lin3e552_scan lin3e552_start.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e545_layout lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e552_scan lin3e552_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e552_scan lin3e552_start lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition exactCount h z :=
 let '(m,G,a,b):=visible z in 2*m+spare a=h.
Lemma keep_count P r h z w :
 z<>[] -> exactCount h z -> observed P r z w -> exactCount (S h) w.
Proof.
 intros N H V. destruct V as [G a|f rs G b t F g c v D B|f rs G g b t F c v D B].
 - contradiction.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,more. cbn [spare] in *. lia.
 - unfold exactCount in *. rewrite visible_row in H. rewrite visible_row,same. cbn [spare] in *. lia.
Qed.
Definition onLedger P l c r h z :=
 recorded P l c r h z /\ exactCount h z.
Theorem ledger_shape P l c r h z :
 onLedger P l c r h z ->
 exists G a b t,z=lvOf P (ledger l c r h (h/2),G,a,b)::t /\ 2*(h/2)+spare a=h.
Proof.
 intros [(rs & G & a & b & t & -> & D & Y & J) B].
 unfold exactCount in B. rewrite visible_row in B.
 assert (M:length rs=h/2).
 { pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   destruct a;cbn [spare] in B;lia. }
 exists G,a,b,t. rewrite M in Y,B. rewrite Y. split;[reflexivity|exact B].
Qed.
