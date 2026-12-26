From L3 Require lin3e223_place lin3e38_fin lin3e503_direct lin3e505_clock lin3e505_cross lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_ok lin3h15_e505_pay lin3h15_e505_survive lin3h15_e505_turn lin3h15_e506_prefix lin3x03_pay.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e505_cross lin3e223_place lin3e38_fin.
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
From L3 Require Import lin3e505_cross.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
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
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_ok lin3h15_e505_pay lin3h15_e505_turn lin3h15_e505_survive lin3h15_e506_prefix.
Local Opaque due.
Local Opaque due.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Local Notation paid_since := (@lin3h15_e505_turn.paid_since LINE_).
Local Notation old_exact := (@lin3h15_e505_survive.old_exact LINE_).
Local Notation payments_iff := (@lin3h15_e506_prefix.payments_iff LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Lemma root_legacy ka Q v : 6<=ka -> matureLine ka -> ordinary Q v -> legacy ka Q v.
Proof.
 intros K ML O. apply (proj2 (old_exact _ _ _ K O)).
 intros d D H. assert (PC:paymentChecks ka).
 { exact (lin3x03_pay.every_payments ka K). }
 exact (proj1 (payments_iff ka) PC Q ltac:(unfold clean;lia) d D H).
Qed.
Theorem root_ready ka Q m G a b :
 6<=ka -> matureLine ka -> 40+16*S Q<=12*ka -> ordinary Q (m,G,a,b) ->
 legal (upperP ka) (lo2K ka) (M2K ka) (due ka Q) (writes ka Q m) /\
 match a with
 | Some _ => merge_test (upperP ka) (D02K ka) (exitPay ka Q m)
 | None=>True end.
Proof.
 intros K ML H O. pose proof (old_enough _ _ O) as M.
 destruct (root_legacy _ _ _ K ML O) as [A X].
 split.
 - apply safe_row;[exact K|exact H|exact M|].
   intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   + exact (proj1 (paid_since ka Q j K H D)).
   + apply A;lia.
 - destruct a as [g|];[|exact I].
   destruct (le_dec (first_date ka+m) Q) as [D|D].
   + exact (proj2 (paid_since ka Q m K H D)).
   + apply X;lia.
Qed.
End Line.
