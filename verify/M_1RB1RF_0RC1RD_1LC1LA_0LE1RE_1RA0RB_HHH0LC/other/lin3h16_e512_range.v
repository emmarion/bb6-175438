From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e504_age.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K.
From L3 Require Import lin3e38_sz.
Local Open Scope Z_scope.
Local Opaque kap2K.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e224_cross.
Local Open Scope Z_scope.
Local Opaque kap2K.
Local Open Scope Z_scope.
Local Opaque kap2K.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e504_band lin3e38_fin lin3e229_hit.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e512_range lin3h15_base lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_survive lin3h16_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e512_guard.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Definition payout ka d := exitPay ka (2*d+3) (S (S d)).
Lemma payout_age ka d : (6<=ka)%nat ->
 payout ka d=aged ka (S (S d)) (due ka (S d)).
Proof.
 intro K. unfold payout. rewrite written_exit by lia. unfold atAge.
 replace (2*d+3-S (S d))%nat with (S d) by lia.
 replace (2*d+3-S d)%nat with (S (S d)) by lia. reflexivity.
Qed.
Local Opaque aged due.
Lemma payment_grows ka d j : (6<=ka)%nat -> (40+8*(j+j+d)<=12*ka)%nat ->
 aged ka j (due ka d)<=aged ka (S j) (due ka (S d)).
Proof.
 intros K H. destruct (aged_band ka d j K H) as (_ & _ & V).
 assert (N:0<=vL lam2 (kap2K ka) (due ka d)) by
   (exact (proj2 (proj2 (due_band ka d K ltac:(lia))))).
 assert (M:vL lam2 (kap2K ka) (aged ka j (due ka d))<=
           vL lam2 (kap2K ka) (aged ka j (due ka (S d)))).
 { rewrite !aged_mass. apply Z.mul_le_mono_nonneg_l;[pose proof (two_rates j);lia|].
   rewrite due_step by exact K. clear - N. unfold vL,lam2 in *. lia. }
 rewrite age_more. clear - M V.
 unfold vL,muL,lam2 in *. lia.
Qed.
Theorem payout_range ka d : spanW ka d -> fullRange ka d (payout ka d).
Proof.
 unfold spanW,spanT. intro K. rewrite payout_age by lia.
 unfold fullRange,realHit,qHigh. apply hit_band;[apply regP2;lia| | | |].
 - split;[|apply payment_grows;lia].
   pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S (S d)) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
Qed.
End Line.
