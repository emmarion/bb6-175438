From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e257_budget lin3e257_gate lin3e505_clock lin3e511_open lin3e525_tick lin3h15_base lin3h15_e504_ok lin3h15_e505_pay lin3h15_e505_survive lin3h15_e505_turn lin3h15_e506_prefix lin3h15_e507_lift lin3h15_regular.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e255_tick lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_open.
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
From L3 Require Import lin3e525_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h15_e504_ok lin3h15_e505_pay lin3h15_e505_turn lin3h15_e505_survive lin3h15_e506_prefix lin3h15_regular lin3h15_e507_lift.
Local Opaque lin3h15_e504_hist.due.
Local Opaque lin3h15_e504_hist.due.
Local Opaque lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation mature_first := (@lin3h15_base.mature_first LINE_).
Local Notation old_exact := (@lin3h15_e505_survive.old_exact LINE_).
Local Notation payments_iff := (@lin3h15_e506_prefix.payments_iff LINE_).
Definition call ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
   (exists i j k, enough (root ka i j k) u g gf) /\
   Rise (Pnx (upperP ka)) (further (upperP ka) u g gf) z z'
 | _,_=>z'=z
 end.
Lemma call_send ka Q v z z' : call ka Q v z z' -> send ka Q v z z'.
Proof.
 destruct v as [[[m G] [a|]] [b|]];try exact (fun H=>H).
 intros [A X]. split;[exact A|]. exact (rise_sound _ _ _ _ X _).
Qed.
Lemma root_legacy ka Q v : 6<=ka -> matureLine ka -> ordinary Q v -> legacy ka Q v.
Proof.
 intros K ML O. apply (proj2 (old_exact _ _ _ K O)).
 intros d D H. assert (PC:paymentChecks ka).
 { destruct ML as [Z|Z].
   - apply (regular_case (fun L0=>@paymentChecks L0 ka) Z).
     destruct (le_dec 20 ka) as [T|T];[exact (payments_regular ka (lin3e511_open.all_payments ka T))|].
     unfold paymentChecks. intros d' D'. rewrite (@lin3h15_base.mature_first false ka (or_introl eq_refl) ltac:(lia)) in D'. lia.
   - unfold paymentChecks. intros d' D'. rewrite (mature_first ka (or_intror Z) ltac:(lia)) in D'. lia. }
 exact (proj1 (payments_iff ka) PC Q ltac:(unfold clean;lia) d D H).
Qed.
End Line.
