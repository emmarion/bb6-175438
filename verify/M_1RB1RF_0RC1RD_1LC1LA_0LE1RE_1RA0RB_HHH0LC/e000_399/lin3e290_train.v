From L3 Require lin3e257_budget lin3e257_gate lin3e271_full lin3e288_class lin3e290_route lin3e34_tr lin3e41_cyc lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_cyc lin3e257_budget.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e34_tr lin3e271_full lin3e288_class lin3e290_route.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3e27_merge.PEc lin3e27_merge.OGc newL lin3e39_link.rbG lin3e39_link.rdG.
Theorem linked_train d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newL P r rs) 0 in
 LvD d -> betweenD d e s u -> Firstd d r rs -> roomR d r (length rs) ->
 exists b c, valid_exit d b /\ valid_exit d c /\ b<=x /\ g=train_cost P b c.
Proof.
 intros s P x D (xs & Y & H & N & _ & L) F R.
 unfold s in L.
 destruct L as [E|(a & Fa & Ca & [E|(b & Fb & Cb & [E|(c & Fc & Cc & E)])])].
 - discriminate.
 - unfold plS in E. discriminate.
 - unfold mgS in E. discriminate.
 - unfold plS in E.
   set (la:=newL P a xs) in *.
   set (lb:=newL P b la) in *.
   set (lc:=newL P c (removelast lb)) in *.
   injection E as Eq _ J _. change (rs=lc) in Eq. subst rs.
   destruct (cycG_vals _ _ _ _ _ _ _ _ _ _ _ D xs Y a b c r H N Fa Ca Fb Cb Fc Cc F R)
     as (_ & B & _ & _ & X & _ & _ & _ & Ia & Ib & _).
   exists (last lb 0),(last lc 0).
   split;[exact (last_valid d la b D (proj1 Ia) Fb Cb)|].
   split;[exact (last_valid d (removelast lb) c D (proj1 Ib) Fc Cc)|].
   split.
   + unfold x. fold P in B,X. fold la in B,X. fold lb in B,X. fold lc in X. rewrite B,X.
     apply last_monotone;[exact (proj1 (proj2 D))|].
     exact (Forall_last_ne _ 0 xs (proj2 (proj2 (proj2 (proj1 H)))) N).
   + exact J.
Qed.
