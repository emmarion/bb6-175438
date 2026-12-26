From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e257_budget lin3e257_gate lin3e502_date lin3e504_ok lin3e505_clock lin3e505_pay lin3e505_survive lin3e505_turn lin3e506_prefix lin3e511_open lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e255_tick lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_pay lin3e504_ok lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_turn lin3e505_clock lin3e505_survive.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e506_prefix lin3e511_open.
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
From L3 Require Import lin3e505_survive lin3e525_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e505_pay lin3e505_turn lin3e505_clock lin3e505_survive.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition call ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
   (exists i j k, enough (root ka i j k) u g gf) /\
   Rise (Pnx (upperP ka)) (further (upperP ka) u g gf) z z'
 | _,_=>z'=z
 end.
Lemma root_legacy ka Q v : 6<=ka -> ordinary Q v -> legacy ka Q v.
Proof.
 intros K O. apply (proj2 (old_exact _ _ _ K O)).
 intros d D H. assert (L:20<=ka).
 { unfold first_date in D. pose proof (Nat.Div0.mul_div_le (ka-12) 8). lia. }
 exact (proj1 (payments_iff ka) (all_payments ka L) Q ltac:(unfold clean;lia) d D H).
Qed.
