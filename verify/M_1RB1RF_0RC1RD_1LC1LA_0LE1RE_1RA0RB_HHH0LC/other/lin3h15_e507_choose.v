From L3 Require lin3e19_cert lin3e20_zone lin3e223_place lin3e255_tick lin3e257_div lin3e257_gate lin3e27_law lin3e30_e2c lin3e34_tr lin3e35_cst lin3e36_deb lin3e38_fin lin3e41_tow lin3e503_direct lin3e505_raw lin3e505_step lin3h15_base lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e19_cert lin3e20_zone lin3e27_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e505_raw lin3e223_place lin3e38_fin lin3e41_tow lin3e255_tick lin3e257_div lin3e257_gate lin3e30_e2c lin3e36_deb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_step lin3e35_cst lin3h15_base lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation safe_row := (@lin3h15_e505_pay.safe_row LINE_).
Lemma chosen_carry ka Q m G g gf z z' a h k :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (m<=Q)%nat ->
 fundsAt ka Q (m,G,Some g,Some gf) -> canLand ka Q m ->
 let u:=exitPay ka Q m in
 merge_test (upperP ka) (D02K ka) u ->
 enough (root ka a h k) u g gf -> emit (upperP ka) u g gf z z' ->
 moved ka Q (m,G,Some g,Some gf) z z'.
Proof.
 intros K H M B A u F ((Y & W & C) & D & E & R) U.
 pose proof (safe_row ka Q m K H M A) as L.
 set (P:=upperP ka) in *.
 assert (P4:(4<=P)%nat) by (unfold P,upperP,Pnx;lia).
 pose proof (lvk2_K ka ltac:(lia)) as V. fold (upperP ka) P in V.
 destruct B as (J & B). subst G.
 set (d:=root ka a h k) in *.
 assert (T0:debB (2*P+3)=true) by (apply debB_all;lia).
 assert (H0:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 pose proof (fun X=>raw_carry P _ _ _ _ _ _ _ _ _ V P4 X _ _ g gf z
    (dkc d) (djc d) (dkk d) (Z.to_N (token P u g)) z' (conj eq_refl B) L T0) as T.
 cbv zeta in T. unfold P in T.
 rewrite (last_out ka Q m K M),drop_row in T by assumption.
 fold P u in T.
 destruct (exact_fees P u g) as (X1 & X2).
 assert (J:B0of P (M2K ka)<=Z.of_N (Z.to_N (token P u g)-2)).
 { change (B0of P (M2K ka)<=token P u g-2) in R. clear - R. lia. }
 pose proof (fun X=>T X F Y W C D H0 _ _ X1 X2 U J) as T1.
 split;[exact (proj2 (T1 0))|intro X;exact (proj1 (T1 X))].
Qed.
End Line.
