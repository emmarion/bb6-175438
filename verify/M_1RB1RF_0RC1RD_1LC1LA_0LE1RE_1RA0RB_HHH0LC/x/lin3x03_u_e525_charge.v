From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e41_cyc lin3e41_tow lin3e505_clock lin3e525_pass lin3e525_tick lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e507_lift lin3h15_e525_root lin3x03_pay lin3x03_u_e525_root.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e41_tow lin3e255_tick.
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
From L3 Require Import lin3e525_pass lin3e505_clock.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e41_cyc.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e507_lift lin3h15_e525_root.
Local Opaque due.
Local Opaque due.
Local Opaque due.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation choose_move := (@lin3h15_e507_lift.choose_move LINE_).
Local Notation call_send := (@lin3h15_e525_root.call_send LINE_).
Local Notation root_legacy := (@lin3x03_u_e525_root.root_legacy LINE_).
Local Notation root_ready := (@lin3x03_u_e525_root.root_ready LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem root_tick ka Q v z z' :
 6<=ka -> matureLine ka -> 40+16*S Q<=12*ka -> ordinary Q v -> fundsAt ka Q v ->
 call ka Q v z z' ->
 fundsAt ka (S Q) (advance ka Q v) /\
 Rise (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z').
Proof.
 intros K ML H O B C.
 pose proof (old_enough Q _ O) as M.
 split.
 - exact (proj1 (choose_move ka Q v z z' K H M B (root_legacy _ _ _ K ML O)
       (call_send _ _ _ _ _ C))).
 - destruct v as [[[m G] a] b]. change (m<=Q) in M.
   destruct (root_ready _ _ _ _ _ _ K ML H O) as [L F].
   assert (W:forall i j k,budgeted (root ka i j k) (due ka Q) (writes ka Q m)).
   { assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))). }
   set (rs:=writes ka Q m) in *.
   destruct a as [g|].
   + assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m)
       by exact (last_out _ _ _ K M).
     destruct b as [gf|];destruct B as (E & B);subst G.
     * destruct C as ((i & j & k & Pay) & A).
       rewrite <-Y in F,Pay,A.
       pose proof (RiseCarry (root ka i j k) (due ka Q) rs g gf z z' (W i j k)
           (conj eq_refl B) F Pay A) as R.
       change (dP (root ka i j k)) with (upperP ka) in R.
       unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
       exact R.
     * change (z'=z) in C. subst z'. rewrite <-Y in F.
       pose proof (RiseMerge (root ka 0 0 0) (due ka Q) rs g z (W 0 0 0) (conj eq_refl B) F) as R.
       change (dP (root ka 0 0 0)) with (upperP ka) in R.
       unfold mgS,rs in R. rewrite last_out,drop_row in R by assumption. exact R.
   + change (z'=z) in C. subst z'.
     pose proof (RisePlace (root ka 0 0 0) (due ka Q) rs G b z (W 0 0 0) B) as R.
     change (dP (root ka 0 0 0)) with (upperP ka) in R.
     unfold plS,rs in R. rewrite last_out,rewrite_row in R by assumption. exact R.
Qed.
End Line.
