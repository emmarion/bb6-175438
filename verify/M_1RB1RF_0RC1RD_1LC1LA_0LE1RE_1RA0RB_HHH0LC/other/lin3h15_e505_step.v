From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e30_carry lin3e34_tr lin3e38_fin lin3e503_direct lin3e505_raw lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_pay.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e505_raw lin3e223_place lin3e38_fin lin3e257_budget lin3e257_measured.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Definition frame ka Q (v:fields) : lst :=
 let '(m,G,a,b):=v in (writes ka Q m,G,a,b).
Definition line ka Q v z := lvOf (upperP ka) (frame ka Q v)::z.
Definition fundsAt ka Q v := lin3e34_tr.GI (upperP ka) (M2K ka) (frame ka Q v).
Definition advance ka Q v := localNext (lowD ka 3) (due ka Q) v.
Definition moved ka Q v z z' :=
 let w:=advance ka Q v in
 fundsAt ka (S Q) w /\
 forall X, AscV (upperP ka) X (due ka Q) (line ka Q v z)
         (Z.to_N X) (line ka (S Q) w z').
Lemma move_place ka Q m G b z :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,None,b) -> canLand ka Q m ->
 moved ka Q (m,G,None,b) z z.
Proof.
 intros K H M B A. pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 pose proof (fun X=>raw_place P _ _ _ _ _ _ _ _ _ V P4 X _ _ G b z B L) as T.
 cbv zeta in T. fold (upperP ka) in T. unfold P in T.
 rewrite (last_out ka Q m K M),rewrite_row in T by assumption.
 split;[exact (proj2 (T 0))|intro X;exact (proj1 (T X))].
Qed.
Lemma move_merge ka Q m G g z :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,Some g,None) -> canLand ka Q m ->
 merge_test (upperP ka) (D02K ka) (exitPay ka Q m) ->
 moved ka Q (m,G,Some g,None) z z.
Proof.
 intros K H M B A F. pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 destruct B as (E & B). subst G.
 pose proof (fun X=>raw_merge P _ _ _ _ _ _ _ _ _ V P4 X _ _ g z (conj eq_refl B) L) as T.
 cbv zeta in T. unfold P in T.
 rewrite (last_out ka Q m K M),drop_row in T by assumption.
 split;[exact (proj2 (T 0 F))|intro X;exact (proj1 (T X F))].
Qed.
End Line.
