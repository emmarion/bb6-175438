From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_loop lin3e227_relay lin3e223_cycle lin3e255_tick lin3e223_place lin3e221_loop lin3e236_push lin3e236_turns lin3e229_test lin3e137_cnt lin3e369_depth lin3e368_origin lin3e227_above lin3e230_loop lin3e228_two lin3e359_return lin3e25_body lin3e216_room lin3e36_res lin3r_round lin3r_rules lin3e230_fire lin3e371_end lin3e372_split lin3e236_fresh lin3e236_deposit lin3e237_affine lin3e237_amount lin3e237_cycle lin3e238_cross lin3e239_point lin3e239_band lin3e239_edge lin3e240_guard lin3e242_limit lin3e197_span.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e377_walk lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fin_out frozen e g r : Fin r -> Fin (rearOut frozen e g r).
Proof.
 intro F. destruct frozen.
 - unfold rearOut,lin3e197_span.behind. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. apply Fin_app. apply Fin_pow. exact F.
 - unfold rearOut,trainE. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact F.
Qed.
Definition restored n irr k i t l rs y h u frozen p g r src :=
 let ka:=level n in let q:=even4 ka in let e:=endSize frozen q p in
 let D:=debt4 ka u h in let B:=mass4 ka u h in
 let xs:=after3 ka i t rs y in
 length xs=S (S (length rs)) /\
 exists a v b Rt dst,
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (Z.of_nat v=returnToken frozen q p D B /\ p4 e<=Z.of_nat v)%Z /\
 (Z.of_nat b=returnFar frozen q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 savedRear v (rearOut frozen e b r)=den Rt 0inf /\
 (15*(Z.of_N a-6)=give3 ka (last rs 0%Z))%Z /\
 synced ka (last xs 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last xs 0%Z) (Z.of_nat (N.to_nat a-2))=(lam3*u+kap3K ka)%Z /\
 (15*(lam3*u+kap3K ka)=signed3 ka (last xs 0%Z) (Z.of_nat (N.to_nat a-2)))%Z /\
 src -[tm]->+ dst /\
 TowerBoth n irr (fourMore k) (fourth nextEight i) (fourth twoExtra t) l Rt
    [root ka 0 0 0] [freshL xs (N.to_nat a)] dst.
Theorem restore_both n irr k i t l rs y h u frozen p g r src :
 let ka:=level n in let left:=restAt ka irr (cntA (S n) irr) k l in
 let q:=even4 ka in let j:=thrice nextEight i in let v:=thrice twoExtra t in
 i0K ka+4<=firstIndex irr k -> relayIndex irr k j ->
 2*fourMore k<=cntA (S n) irr -> window ka j v 2 ->
 rs<>[] -> fullRow ka i t rs y 3 ->
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) ->
 scales4 q p -> (needFar frozen q p<=Z.of_nat g)%Z -> Fin r ->
 stopped4 ka 0 0 i t left rs y h u (rearIn frozen p g r) src ->
 restored n irr k i t l rs y h u frozen p g r src.
Proof.
 intros ka left q j v I0 Id J W R (Len & _ & Pass & H) Sync Scale Paid F
   (u0 & gf & w & x & Bs & rho & m & s & inc & E & C & L & T & M & Y &
   (Signed & _ & Amount & S0a & Eq) & Band & Ready & ->).
 set (st:=triple ka i t rs y) in *.
 set (a:=deposit s m inc) in *.
 set (e:=endSize frozen q p).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (proj1 (cycle_values ka i t rs y K R H)) as X.
 replace (i+24) with j in Pass by (unfold j,thrice,twice,nextEight;lia).
 replace (t+6) with v in Pass by (unfold v,thrice,twice,twoExtra;lia).
 unfold passesU in Pass. rewrite E in Pass. destruct Pass as (_ & Limit & _). rewrite <-E in Limit.
 destruct (deposit_room n _ _ _ _ _ _ (proj1 M) Limit) as (Gate & _ & Cap).
 destruct H as (_ & _ & _ & HA & Fit).
 destruct (exit_both frozen q p (debt4 ka u h) (mass4 ka u h) g
   (ls (ls (relayLeft ka 0 0 j v left) (btoks Bs)) (btoks [a])) r Scale Paid Band Ready)
    as (y' & b & Val & Far & Run).
 assert (Y0:2<=y').
 { assert (A:1<=e) by (unfold e,endSize,finalSize,endHeight;destruct frozen;lia).
   pose proof (compare_p4 _ _ A) as V. change (4<=p4 e)%Z in V.
   fold e in Val. clear - Val V. lia. }
 assert (A0:(2<=a)%N) by (unfold a,deposit,bigToken;lia).
 destruct (rejoin_both n irr k j v l st w x Bs a y' _ I0 Id J W HA Fit C L T A0 Y0 Cap
   (fin_out frozen e b r F)) as (Count & Rt & dst & Rear & Walk & Row).
 split;[exact (eq_trans Count Len)|].
 exists a. exists y',b,Rt,dst. split;[exact Gate|]. split;[exact Val|]. split;[exact Far|].
 split;[exact Rear|]. split;[exact Amount|]. fold ka. rewrite X.
 replace (Z.of_nat (N.to_nat a-2)) with (Z.of_N a-2)%Z by lia.
 split;[exact S0a|]. split;[exact (Eq Sync)|]. split.
 - symmetry. exact (signed_step _ _ _ _ _ Sync Signed Amount).
 - exact (conj (evstep_progress_trans _ _ _ _ Run Walk) Row).
Qed.
