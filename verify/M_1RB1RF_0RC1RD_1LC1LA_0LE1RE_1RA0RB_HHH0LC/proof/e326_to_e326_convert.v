(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle e0_to_e0_fastphi e121_to_e202_path e210_to_e690_price e21_to_e196_balance e22_to_e57_ev
 e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From L3 Require lin3e108_l1s.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e326_tokens.
Import lin3b2_rle lin3e221_blocks lin3e212_merge lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv
 lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s.
Lemma closed_blocks ka i n : (3<=ka)%nat -> (1<=n)%nat ->
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 blocks ka i n=rev (Z.to_N (tok1 ka i)::map (fB (P0K ka)) (rzC ka i n)).
Proof.
 intros K N V T. unfold blocks,values. cbn [map]. f_equal. f_equal.
 rewrite <- (blocks_closed ka K i n N V T),map_map.
 rewrite <- (map_id (map (fB (P0K ka)) (rzC ka i n))) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Theorem truncated_walk ka nn a n Gx R l :
 (3<=ka)%nat -> fitsK ka nn -> (4<=a<=nn)%nat -> (1<=n)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 TrL ka a n Gx [] R l (walkS l (blocks ka i n) (Gx+2)%N (den R 0inf)).
Proof.
 intros K F Ha Hn i Hv Hc. rewrite closed_blocks by assumption.
 destruct (arr_vals ka nn (a-2) K F ltac:(lia)) as (sf & nf & _ & _ & _ & _ & Et). fold i in Et.
 unfold TrL,TrS,InvS. cbn [runsT runsL]. fold i.
 exists (Z.to_N (tok1 ka i)). split.
 { exists (@nil N),(Gx+2)%N,R. split;[constructor|]. split;[lia|]. split;[reflexivity|].
   replace (Gx+2-2)%N with Gx by lia. reflexivity. }
 split;[lia|]. split;[destruct n;[lia|discriminate]|].
 split;[exact (trG_closed ka K i n Hn Hv Hc)|]. split.
 - unfold rzC. destruct n;[lia|]. cbn [seq map hd].
   pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold valOKh,expOK in *;lia)) as E.
   pose proof (R30_tok ka nn K F (a-4) ltac:(lia)) as U.
   replace (i0K ka+(a-4+2))%nat with i in U by (unfold i;lia). rewrite U. lia.
 - pose proof (L30_tok ka nn K F (a-2) ltac:(lia)) as U.
   fold i in U. rewrite U. rewrite Z2N.id by lia. reflexivity.
Qed.
End lin3e326_tokens.

Module lin3e704_hidden.
Import lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret lin3e221_blocks lin3e20_asc lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv
 lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s lin3e103_asc lin3e326_tokens.
Theorem hidden_trail ka nn a n Gx R l Bs b Rr :
 (3<=ka)%nat -> fitsK ka nn -> (4<=a<=nn)%nat -> (1<=n)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 ge2 Bs -> (2<=b)%N ->
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den Rr 0inf)=[S0]^^(N.to_nat Gx) *> den R 0inf ->
 TrL ka a n Gx [] R l (Walk (ls l (btoks (blocks ka i n))) Bs b Rr).
Proof.
 intros K F Ha Hn i Hv Hc Ge B E0. rewrite Walk_ls. rewrite closed_blocks by assumption.
 destruct (arr_vals ka nn (a-2) K F ltac:(lia)) as (sf & nf & _ & _ & _ & _ & Et). fold i in Et.
 unfold TrL,TrS,InvS. cbn [runsT runsL]. fold i.
 exists (Z.to_N (tok1 ka i)). split.
 { exists Bs,b,Rr. exact (conj Ge (conj B (conj eq_refl E0))). }
 split;[lia|]. split;[destruct n;[lia|discriminate]|].
 split;[exact (trG_closed ka K i n Hn Hv Hc)|]. split.
 - unfold rzC. destruct n;[lia|]. cbn [seq map hd].
   pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold valOKh,expOK in *;lia)) as E.
   pose proof (R30_tok ka nn K F (a-4) ltac:(lia)) as U.
   replace (i0K ka+(a-4+2))%nat with i in U by (unfold i;lia). rewrite U. lia.
 - pose proof (L30_tok ka nn K F (a-2) ltac:(lia)) as U.
   fold i in U. rewrite U. rewrite Z2N.id by lia. reflexivity.
Qed.
End lin3e704_hidden.

Module lin3e326_convert.
Import lin3b2_rle lin3e221_place lin3e221_full lin3e25_stop lin3e35_kap lin3e36_res lin3e35_cst lin3e37_lean lin3e0_fastphi lin3e213_pair lin3e220_choice.
Local Open Scope nat_scope.
Lemma frozen_runs ka i t w R :
 exists Rt, frozenM ka i t w (den R 0inf)=den Rt 0inf.
Proof.
 unfold frozenM.
 pose proof (WOvR_den (sizeM ka) ((S0,N.of_nat (residueM ka i (2+t) w))::R) 0inf) as E.
 cbn [den] in E. rewrite Nat2N.id in E. eexists. symmetry. exact E.
Qed.
Lemma ample_trail ka m : 3<=ka -> sufficient ka m -> (L6K ka<=N.of_nat (m+3))%N.
Proof.
 intros K [_ H]. unfold fixedCost in H. rewrite (KR_K ka K) in H.
 rewrite LpF_eq. pose proof (LpN_lin (PK ka)). lia.
Qed.
End lin3e326_convert.
