From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e0_to_e0_fastphi e111_conv_to_int
 e112_to_e216_room e122_to_i44_rear e134_to_i06_rear e15_to_e17_bval e20_to_xh4_ser e221_to_e308_gate e331_to_e709_stage e33_to_e108_tow
 e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e702_to_xu6_ser e708_to_v21_tight e83_to_e105_model e89_to_e701_range f01_to_f03_head
 f10_to_f10_stage.
From BusyCoq Require BB62 Helper.
From L3 Require lin3xu6_core lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle lin3d28_dd lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e35_kap lin3e707_cost lin3e105_skel lin3e93_sweep lin3k_phi lin3b1_jump lin3xe0_trail lin3xv8_fstep.
Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_walk lin3e707_token lin3e108_l1 lin3e12_ret lin3e20_zone lin3d31_child lin3e714_reserve
 lin3f10_guard lin3i03_meter lin3e331_unit lin3e105_skel lin3e93_sweep lin3f10_train lin3k_phi lin3b1_jump lin3xe0_trail lin3xv8_fstep lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The register reading of a fallen head. fallTrain: the token, the blocks that the fall left (bs, latest first: read in reverse), then the dead
   train of Lf+1 markers. For any chain of falls and either head digit. *)
Definition fallTrain (t:Z) (bs:list N) (Lf:nat) : list N := [Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)++dtsN (S Lf).
Lemma fall_denE k t bs Lf g R2 : (1<=Lf)%nat ->
 den (fallObjE k t bs Lf g [] R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (fallTrain t bs Lf)) (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intro L1. unfold fallObjE. unfold fallRuns. rewrite trailRuns_den,trRuns_den,endRuns_den.
 cbn [lin3e20_zone.trailRuns]. rewrite markers.
 unfold fallGs. change (lin3e24_law.frB (PK k-1) 0) with (@nil N). cbn [rev List.map app].
 unfold fallTrain.
 assert (E:exists x,Lf=S x) by (exists (Lf-1);lia). destruct E as (x & E). rewrite E.
 rewrite (dts_train (S x)) by lia.
 rewrite <-!lin3d31_child.trainR_app.
 rewrite !map_app. cbn [List.map app dtsN].
 replace (N.to_nat (Z.to_N t-2)) with (N.to_nat (Z.to_N (t-2))) by lia.
 replace (N.of_nat (6*Lp (S x))) with (6*LpF (S x))%N by (rewrite LpF_eq,LpN_eq;lia).
 rewrite <-!app_assoc. reflexivity.
Qed.
Lemma fall_head k n t u os m T b0 bs Lf g :
 lin3f11_walk.seriesL k n t u os -> 1<=Lf -> S Lf<=PK k -> length bs+Lf+1=PK k+m ->
 Forall (broad k) ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 lin3xt6_core.headed k g n t u (S m) (fun R=>runsL k os (fallObjE k T (b0::bs) Lf g [] R)).
Proof.
 intros L L1 Lp Lb FB B0 Rs.
 exists os,(fallTrain T (b0::bs) Lf),(fallObjE k T (b0::bs) Lf g []).
 split;[exact L|]. split;[|split;[reflexivity|intro R;apply fall_denE;exact L1]].
 exists ([Z.to_N (T-2)]++List.map (fun b=>(b-2)%N) (rev bs)),(b0-2)%N,(S Lf).
 split;[unfold fallTrain;cbn [rev];rewrite map_app,<-!app_assoc;reflexivity|].
 split;[rewrite length_app,length_map,length_rev;cbn [length];lia|]. auto.
Qed.
