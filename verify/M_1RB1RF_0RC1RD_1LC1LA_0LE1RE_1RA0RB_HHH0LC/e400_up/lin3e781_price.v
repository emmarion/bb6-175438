From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e39_sz lin3e237_value lin3e229_hit lin3e257_div lin3e271_full lin3e42_fast lin3e259_origin lin3e213_train.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_geo lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_merge lin3e549_fee lin3e302_pure lin3e27_law lin3e16_child lin3e227_upper lin3m2_ahalf lin3e565_pass lin3e549_weight lin3e570_row lin3e570_slots lin3e570_block lin3e630_seed lin3e634_seed lin3e635_phase lin3e635_ready lin3e635_step lin3e781_origin lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR PEc OGc CD.
Lemma first_affine d r :
 let P:=dP d in let l:=dlam d in let k:=dkap d in
 RegA P -> fourFund d r 1 ->
 Sh0G l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) (anchor d r 5) (Z.of_N (keptAt d r 1)).
Proof.
 intros P l k R B.
 pose proof (odd_rich d r 1 R B) as Rich.
 destruct B as [F _].
 pose proof (proj1 (proj1 (F 1%nat ltac:(lia)))) as D.
 pose proof (proj1 (price_bounds d r 2 (F 2%nat ltac:(lia)))) as A.
 pose proof (proj1 (price_bounds d r 3 (F 3%nat ltac:(lia)))) as C.
 destruct (first_shape d r (proj1 (proj2 D))) as (B3 & B4 & X).
 fold l k in B3,B4,X. rewrite X. apply origin_equation.
 change (4096*(p4 P*p4 P)<=Z.of_N (keptAt d r 1)) in Rich.
 set (T:=feeAt d r 1).
 assert (E:Z.of_N (keptAt d r 1)=token P (rowPrice d r 4) T-2).
 { unfold keptAt,returnGap in Rich |- *. change (1+3)%nat with 4%nat in *.
   fold P T in Rich |- *. pose proof (four_pos P). nia. }
 rewrite E. replace (token P (rowPrice d r 4) T-2-4) with
   (token P (rowPrice d r 4) T-6) by ring.
 rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3,T,feeAt. rewrite (train_price d _ _ D A C).
 rewrite B4,B3. unfold hitCost. fold P. ring.
Qed.
Theorem first_weight d r :
 let l:=dlam d in let k:=dkap d in let P:=dP d in
 RegA P -> fourFund d r 1 -> fourFund d r 5 ->
 lamNext l*upMass d (next_input d r 1)=
 factor P l*vL l k (anchor d r 5).
Proof.
 intros l k P Reg B F.
 pose proof (first_affine d r Reg B) as E.
 pose proof (proj1 (proj1 (proj1 F 5%nat ltac:(lia)))) as D.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (toRow_exact d (anchor d r 5) (keptAt d r 1) D Reg
   (odd_prices d r 5 ltac:(lia) eq_refl F) (odd_rich d r 1 Reg B)) as R.
 unfold next_input. change (1+4)%nat with 5%nat.
 rewrite (odd_sent d r 5 _ L ltac:(lia) eq_refl).
 unfold linkPhi in R. cbv zeta in R. fold P l k in R.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (anchor d r 5) (Z.of_N (keptAt d r 1)) _ (FF_LfG P) E R) as H.
 unfold factor,upMass. fold P l k. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
