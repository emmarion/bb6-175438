From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle lin3e9_inv lin3e9_ret.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_blocks lin3e20_asc lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e103_asc lin3e326_tokens.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
