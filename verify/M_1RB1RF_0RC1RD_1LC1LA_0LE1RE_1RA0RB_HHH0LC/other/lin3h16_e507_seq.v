From L3 Require lin3e0_fastphi lin3e223_place lin3e227_upper lin3e229_hit lin3e229_test lin3e257_budget lin3e27_merge lin3e38_fin lin3e38_sz lin3e9_inv lin3e9_unit lin3h15_base lin3h15_e504_band lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_survive lin3h16_e507_bill.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e227_upper lin3e38_fin lin3e257_budget lin3e229_hit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e229_test lin3e229_hit lin3e38_sz.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h15_e504_update lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_survive lin3h16_e507_bill.
Section Line.
Context {LINE_ : Line}.
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Definition fee ka d :=
 let P:=upperP ka in let b:=exitPay ka (2*d+1) (S d) in let c:=exitPay ka (2*d+2) (S d) in
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 Z.to_N (gz G+4*c-KR P-tollL P).
Lemma exit_positive ka Q j :
 (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (j<=Q)%nat ->
 0<=exitPay ka Q j.
Proof.
 intros K H J. rewrite <-mark_out by exact K.
 pose proof (proj1 (written_band ka (S Q) j K H ltac:(lia))) as B.
 unfold lo2K in B. unfold mark. lia.
Qed.
Theorem fee_hit ka d u :
 (6<=ka)%nat -> (40+16*(2*d+3)<=12*ka)%nat ->
 hitValue (upperP ka) u (Z.of_N (fee ka d))=realHit ka d u.
Proof.
 intros K H. unfold fee. cbv zeta.
 rewrite (priced_gap ka _ _ ltac:(lia)
   (exit_positive ka (2*d+1) (S d) K ltac:(lia) ltac:(lia))
   (exit_positive ka (2*d+2) (S d) K ltac:(lia) ltac:(lia))).
 rewrite hit_closed by (apply regP2;lia).
 rewrite !written_exit by lia. unfold atAge,realHit.
 replace (2*d+1-S d)%nat with d by lia.
 replace (2*d+2-S d)%nat with (S d) by lia.
 replace (2*d+1-d)%nat with (S d) by lia.
 replace (2*d+2-S d)%nat with (S d) by lia. reflexivity.
Qed.
Definition phaseThree ka d G g :=
 advance ka (2*d+2) (advance ka (2*d+1) (S d,G,Some g,None)).
Theorem phase_fee ka d G g :
 exists f, phaseThree ka d G g=((S (S d)),(6*lin3e0_fastphi.LpF (upperP ka))%N,
    Some (fee ka d),Some f).
Proof.
 unfold phaseThree,advance. cbn [localNext]. eexists. reflexivity.
Qed.
End Line.
