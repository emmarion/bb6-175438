From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e35_kap lin3e27_geo lin3e38_k2 lin3e511_scale lin3e504_age lin3e504_hist.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K.
From L3 Require Import lin3e20_zone lin3e223_place lin3e38_sz.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e507_bill.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e224_cross.
Local Open Scope Z_scope.
Local Opaque kap2K.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e507_seq.
Local Open Scope Z_scope.
Local Opaque kap2K.
From L3 Require Import lin3e505_survive lin3e505_pay lin3e504_band lin3e38_fin lin3e42_fast lin3e229_hit lin3e257_div lin3e274_return lin3e34_tr lin3e512_guard.
Local Open Scope Z_scope.
Local Opaque kap2K.
Definition payout ka d := exitPay ka (2*d+3) (S (S d)).
Lemma payout_age ka d : (6<=ka)%nat ->
 payout ka d=aged ka (S (S d)) (due ka (S d)).
Proof.
 intro K. unfold payout. rewrite written_exit by lia. unfold atAge.
 replace (2*d+3-S (S d))%nat with (S d) by lia.
 replace (2*d+3-S d)%nat with (S (S d)) by lia. reflexivity.
Qed.
Lemma age_more ka j x :
 aged ka (S j) x=muL lam2*aged ka j x+4*kap2K ka.
Proof. reflexivity. Qed.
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
Theorem payout_range ka d : (spanT d<=ka)%nat -> fullRange ka d (payout ka d).
Proof.
 unfold spanT. intro K. rewrite payout_age by lia.
 unfold fullRange,realHit,qHigh. apply hit_band;[apply regP2;lia| | | |].
 - split;[|apply payment_grows;lia].
   pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S (S d)) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
Qed.
Lemma payout_reserve ka d : (spanT d<=ka)%nat ->
 let t:=token (upperP ka) (payout ka d) (fee ka d) in
 2<=t /\ B0of (upperP ka) (M2K ka)<=t-2.
Proof.
 intro K. pose proof (payout_range ka d K) as [_ R]. unfold spanT in K.
 apply return_reserve.
 - exact (regA_PL ka 1 ltac:(lia)).
 - unfold M2K,upperP. pose proof (Z.mul_div_le (4^Z.of_nat (Pnx (PK ka))-(12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - unfold payout. apply exit_positive;lia.
 - rewrite fee_hit by lia. exact R.
Qed.
