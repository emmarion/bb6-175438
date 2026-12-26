From L3 Require lin3e221_loop lin3e257_measured lin3e258_scale lin3e259_block lin3e283_live lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e313_column lin3e313_stop lin3e314_clock lin3e314_here lin3e314_select lin3e38_k2 lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_scale lin3e259_block lin3e221_loop lin3e283_scheme lin3e283_test lin3e283_live lin3e257_measured lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e313_column lin3e313_stop lin3e314_here lin3e314_clock lin3e314_select.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque target lin3e313_entry.entered located.
Theorem dated_location k (D:nat->ldat) e n N l Rt A z Q top c :
 let ka:=level n in let r:=currentR ka A Q in
 let rows:=D 0::row_tail k D in let ss:=rows_at rows z Q r top in
 let h:=reject_height k D z Q r in
 (exists v, D 0=lowD ka v) -> TowD rows -> uniform k D ->
 internal k z Q -> ~canPay rows e z Q r top ->
 DatedInv n N l Rt rows A z Q top c ->
 h<=k /\ located (target h D z Q r) h rows ss Rt c.
Proof.
 intros ka r rows ss h [v V] L G U N0 [X T].
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (locate k D e st t z Q r top Rt c L K (proj1 T) R X G U
   (relay_input n N (pairsAt A Q) (indexAt A Q) (waitingAt A Q) l Rt
     (D 0) (row_tail k D) st t c ltac:(rewrite V;reflexivity) (proj2 (proj2 T))) N0).
Qed.
