From L3 Require lin3e223_place lin3e227_relay lin3e525_tick lin3h15_base.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
From L3 Require Import lin3e525_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3h15_base.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Fixpoint bills ka Q q z z' : Prop :=
 match q with
 | O=>z=z'
 | S p=>exists t, Rise (upperP ka) (balanceAt ka (20-3*lineOg+8*Q) (3-lineOg+2*Q)) z t /\
                   bills ka (S Q) p t z'
 end.
End Line.
