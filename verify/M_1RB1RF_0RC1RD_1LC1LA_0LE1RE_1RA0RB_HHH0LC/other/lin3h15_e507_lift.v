From L3 Require lin3e223_place lin3e255_tick lin3e257_budget lin3e257_forget lin3e257_gate lin3e38_fin lin3e503_direct lin3e505_step lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_turn lin3h15_e507_choose.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e223_place lin3e38_fin lin3e255_tick lin3e257_gate lin3e257_budget lin3e257_forget.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_turn lin3h15_e507_choose.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation move_place := (@lin3h15_e505_step.move_place LINE_).
Local Notation move_merge := (@lin3h15_e505_step.move_merge LINE_).
Local Notation paid_since := (@lin3h15_e505_turn.paid_since LINE_).
Local Notation chosen_carry := (@lin3h15_e507_choose.chosen_carry LINE_).
Definition send ka Q (v:fields) z z' :=
 let '(m,G,a,b):=v in
 match a,b with
 | Some g,Some gf=>let u:=exitPay ka Q m in
     (exists a h k, enough (root ka a h k) u g gf) /\ emit (upperP ka) u g gf z z'
 | _,_=>z'=z
 end.
Theorem choose_move ka Q v z z' :
 6<=ka -> 40+16*S Q<=12*ka -> markers v<=Q ->
 fundsAt ka Q v -> legacy ka Q v -> send ka Q v z z' ->
 moved ka Q v z z'.
Proof.
 destruct v as [[[m G] a] b]. intros K H M B [A X] F. change (m<=Q) in M.
 assert (L:canLand ka Q m).
 { intros j J. destruct (le_dec (first_date ka+j) Q) as [D|D].
   - exact (proj1 (paid_since ka Q j K H D)).
   - apply A;lia. }
 destruct a as [g|].
 - assert (R:merge_test (upperP ka) (D02K ka) (exitPay ka Q m)).
   { destruct (le_dec (first_date ka+m) Q) as [D|D].
     - exact (proj2 (paid_since ka Q m K H D)).
     - apply X;lia. }
   destruct b as [gf|].
   + destruct F as ((a & h & k & D) & U).
     exact (chosen_carry ka Q m G g gf z z' a h k K H M B L R D U).
   + change (z'=z) in F. subst z'. exact (move_merge ka Q m G g z K H M B L R).
 - change (z'=z) in F. subst z'. exact (move_place ka Q m G b z K H M B L).
Qed.
End Line.
