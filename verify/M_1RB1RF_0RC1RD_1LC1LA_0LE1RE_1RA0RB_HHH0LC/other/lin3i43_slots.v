From L3 Require lin3e105_skel lin3e257_budget lin3e271_full lin3e288_reserve lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e525_tick lin3e565_seed lin3e566_stream lin3e570_row lin3e735_plain lin3f27_link lin3h101_row lin3h42_rect lin3i38_kept lin3i41_prices lin3i42_link lin3i43_rows.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e39_inst lin3e271_full lin3e525_tick lin3e38_lvl.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h42_rect.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3h22_values.amountAt.
Lemma fields_pair d r h : (2<=dlam d)%Z ->
 cutFields d r h 3=(S (S (thirdDate h/2)),sixGap (dP d),
   Some (train_cost (dP d) (rowPrice d r (S (thirdDate h))) (rowPrice d r (S (S (thirdDate h))))),
   Some (save (dP d) (rowGap d r h) (rowPrice d r (thirdDate h)) (rowPrice d r (S (thirdDate h))))).
Proof.
 intro L.
 change (cutFields d r h 3) with (lin3e257_budget.localNext d (rowIn d r (S (S (thirdDate h)))) (cutFields d r h 2)).
 rewrite (lin3i41_prices.fields_word d r h L). unfold lin3e257_budget.localNext.
 replace (S (thirdDate h/2)) with (S (S (thirdDate h))/2)%nat at 2.
 - rewrite (lin3i41_prices.out_price d r _ L). reflexivity.
 - change (S (S (thirdDate h))) with (2+thirdDate h)%nat.
   replace (2+thirdDate h)%nat with (thirdDate h+1*2)%nat by lia. rewrite Nat.div_add by lia. lia.
Qed.
Lemma coord_res k d i : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> forall y,(dlam d*y+dkap d) mod 4=3.
Proof. intros Hk El Ek y. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i Hk y). Qed.
Lemma coord_mod k d i : dP d=PL k (S i) -> (dP d mod 4=0)%nat.
Proof. intro Ep. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma coord_lam d i : dlam d=lamT i -> 2<=dlam d.
Proof. intro El. rewrite El. exact (lin3e40_w4.lamT_ge i). Qed.
Theorem slot_fee k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (9+4*h<=U)%nat -> (4+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 1) /\
 lin3e105_skel.rN (hold (dP d) (rowGap d (x 0%nat) h) (rowPrice d (x 0%nat) (thirdDate h)))=3%nat.
Proof.
 intros Hk El Ek Ep R HU HK.
 destruct (lin3i41_prices.guard_fee d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as (Fr & Rn).
 split;[|exact Rn].
 rewrite (lin3i41_prices.fields_fee d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact Fr].
Qed.
Theorem slot_word k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (10+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 2).
Proof.
 intros Hk El Ek Ep R HU HK.
 pose proof (lin3i41_prices.guard_word d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as G.
 rewrite (lin3i41_prices.fields_word d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|exact G].
Qed.
Theorem slot_pair k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (11+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 3).
Proof.
 intros Hk El Ek Ep R HU HK.
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d (x 0%nat) h)).
 { exact (lin3i41_prices.gap_token d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 assert (Hh:(S (S (thirdDate h))/2<=K)%nat).
 { unfold thirdDate. replace (S (S (9+4*h))) with (1+(5+2*h)*2)%nat by lia. rewrite Nat.div_add by lia.
   change (1/2)%nat with 0%nat. lia. }
 destruct (lin3i41_prices.guard_pair d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) _ (thirdDate h) Tk
   ltac:(unfold thirdDate;lia) ltac:(unfold thirdDate;lia) Hh) as (_ & G).
 rewrite (fields_pair d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[reflexivity|exact G].
Qed.
