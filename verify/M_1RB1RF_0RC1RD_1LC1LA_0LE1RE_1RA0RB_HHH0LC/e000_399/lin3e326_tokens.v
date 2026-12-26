From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_blocks lin3e212_merge lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
