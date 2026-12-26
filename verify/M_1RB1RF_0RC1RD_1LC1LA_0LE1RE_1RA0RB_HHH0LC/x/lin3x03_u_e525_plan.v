From L3 Require lin3e505_clock lin3h15_base lin3h15_e505_clock lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3x03_pay lin3x03_u_e525_charge.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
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
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e504_hist.due.
From L3 Require Import lin3h15_base lin3h15_e505_step lin3h15_e505_clock lin3h15_e525_depth.
Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Local Opaque lin3h15_e504_hist.due.
Local Opaque lin3h15_e504_hist.due.
Local Transparent lin3h15_e504_hist.due.
From L3 Require Import lin3h15_e525_plan.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation root_tick := (@lin3x03_u_e525_charge.root_tick LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem generated_bills ka Q q v z w z' :
 6<=ka -> matureLine ka -> 40+16*(Q+q)<=12*ka -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K ML. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (root_tick ka Q v z t K ML ltac:(lia) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) by lia.
   destruct (IH (S Q) _ t ltac:(lia) (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
End Line.
