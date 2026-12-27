From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d44_to_e24_end_p1 e103_to_xv8_ftr
 e105_to_e107_skel e105_to_e707_train e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e200_to_i39_walk e202_to_i05_turn e20_to_ex5_tie
 e331_pack_to_pack e33_to_e115_p10 e477_to_f03_head e51_to_e93_frz e708_to_e709_stage e708_to_x04_series e741_to_v11_wordall e83_to_e89_tokj
 e84_to_e714_step e89_to_e701_range f11_to_f80_f12_child v16_to_xt6_lser xe0_to_xw6b_land.
From BusyCoq Require BB62 Helper.
From L3 Require lin3e9_inv lin3xe0_num.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle lin3d28_dd lin3e17_val.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e93_sweep lin3k_phi lin3b1_jump lin3xe0_step lin3xe0_trail lin3xv8_fstep.
Import lin3e0_fastphi lin3e108_l1s lin3e35_kap lin3e707_train lin3e709_render lin3e709_stage lin3e709_walk lin3e707_token lin3e707_cost lin3e108_l1
 lin3e12_ret lin3e20_zone lin3d31_child lin3v21_tight lin3e714_reserve lin3f10_guard lin3f10_body lin3f10_stage lin3f10_cycle lin3f13_dead
 lin3h96_walk lin3i03_meter lin3e709_body lin3e331_unit lin3e105_skel lin3e93_sweep lin3e111_marg lin3v21_walk lin3e37_lean lin3f10_train lin3k_phi
 lin3b1_jump lin3e92_inv lin3e83_law lin3xd2_trunc lin3xe0_step lin3xe0_trail lin3xe0_walk lin3xv8_ftr lin3xv8_fstep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
(* The register reading of a nested late object. fallTrain: the token, the blocks that the fall left (bs, latest first: read in reverse), then the dead
   train of Lf+1 markers. fall_denE and fall_readE hold for any chain of falls. Head digit 1 (pinch, fold, line). *)
Definition fallTrain (t:Z) (bs:list N) (Lf:nat) : list N := [Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)++dtsN (S Lf).
Lemma fall_denE k t bs Lf g R2 : (1<=Lf)%nat ->
 den (lin3xv8_fstep.fallObjE k t bs Lf g [] R2) 0inf=
 lin3d25_train.trainR (List.map N.to_nat (fallTrain t bs Lf)) (Dd *> [S0]^^(N.to_nat g) *> den R2 0inf).
Proof.
 intro L1. unfold lin3xv8_fstep.fallObjE. unfold lin3xv8_ftr.fallRuns. rewrite trailRuns_den,trRuns_den,endRuns_den.
 cbn [lin3e20_zone.trailRuns]. rewrite markers.
 unfold lin3xv8_ftr.fallGs. change (lin3e24_law.frB (PK k-1) 0) with (@nil N). cbn [rev List.map app].
 unfold fallTrain.
 assert (E:exists x,Lf=S x) by (exists (Lf-1);lia). destruct E as (x & E). rewrite E.
 rewrite (dts_train (S x)) by lia.
 rewrite <-!lin3d31_child.trainR_app.
 rewrite !map_app. cbn [List.map app dtsN].
 replace (N.to_nat (Z.to_N t-2)) with (N.to_nat (Z.to_N (t-2))) by lia.
 replace (N.of_nat (6*Lp (S x))) with (6*LpF (S x))%N by (rewrite LpF_eq,LpN_eq;lia).
 rewrite <-!app_assoc. reflexivity.
Qed.
Theorem fall_readE r k t b0 bs Lf j h q s :
 rOK r -> 3<=k -> j<>KV -> 64<=q -> q+length bs+3+Lf<=lin3e707_train.ceiling k -> S Lf<=PK k ->
 Forall (broad k) ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs)) -> broad k (b0-2)%N -> rN (b0-2)%N=2 ->
 snugR r k j h q 2 s ->
 exists d,vtrain s (fallTrain t (b0::bs) Lf)=Some d /\ snugR r k j h (q+length bs+3+Lf) 2 d.
Proof.
 intros R0 K J Q C Lp0 FB B0 Rs F.
 assert (Ln:length ([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs))=1+length bs) by (rewrite length_app,length_map,length_rev;reflexivity).
 destruct (broad_train_r r k j h _ (b0-2)%N R0 K J FB B0 q 2 s Q ltac:(rewrite Ln;lia) F) as (b & Eb & D).
 rewrite Rs,Ln in D.
 destruct (units_read_r r k j h (S Lf) R0 K J Lp0 (q+(1+length bs)+1) b ltac:(lia) D) as (d & V & Tt).
 exists d. split.
 - unfold fallTrain. cbn [rev]. rewrite map_app. cbn [List.map].
   replace ([Z.to_N (t-2)]++(List.map (fun b=>(b-2)%N) (rev bs)++[(b0-2)%N])++dtsN (S Lf)) with ((([Z.to_N (t-2)]++List.map (fun b=>(b-2)%N) (rev bs))++[(b0-2)%N])++dtsN (S Lf)) by (rewrite <-!app_assoc;reflexivity).
   rewrite vtrain_app,Eb. exact V.
 - replace (q+length bs+3+Lf) with (q+(1+length bs)+1+S Lf) by lia. exact Tt.
Qed.
