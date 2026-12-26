From L3 Require lin3e237_amount lin3e511_scale lin3e515_fund lin3e516_origin lin3e516_price.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e511_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token lin3e512_range.payout lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_fund lin3e237_amount.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due lin3e223_place.upperP.
From L3 Require Import lin3e516_origin.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e516_price.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 budget3.
Local Transparent budget3.
Theorem full_amount ka d : (60<=ka)%nat -> (1<=d)%nat -> (spanT (S (S d))<=ka)%nat ->
 remainder ka d=budget3 ka (anchor ka d).
Proof.
 intros K D H.
 pose proof (gap_formula ka (S (S d)) _ ltac:(lia) H (refund_rich ka d K H)) as G.
 rewrite (refund_formula ka d D ltac:(unfold spanT in *;lia)) in G.
 rewrite (proj2 (proj2 (proj2 (proj2 (anchor_rows ka d ltac:(lia) D))))) in G.
 fold (remainder ka d) in G. unfold budget3. rewrite <-G. lia.
Qed.
Local Opaque budget3.
