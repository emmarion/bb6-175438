From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e50_btrain lin3e52_even lin3h84_ice lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e136_fs lin3e402_end lin3e402_band lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition iceOut (one:bool) y (t:Z) l B dst :=
 exists X, if one then
   dst=lin3w_wipe.CHr l [] (repeat Tp X) (lin3e52_even.fzV (3+y) 0inf) /\
   (Z.of_nat X=Z.of_nat (B+14)+64*t+152-4*Z.of_nat (3+y))%Z
 else
   dst=died (S y) l X /\
   (Z.of_nat X=Z.of_nat (B+14)+16*t+16+p4 (S (2+y))-4*Z.of_nat (2+y)-4)%Z.
Lemma db_one y t g :
 (Z.of_nat y+8<=t+2)%Z -> (32*Z.of_nat y+72<=Z.of_N g)%Z -> bres t=2 ->
 vend (K1,[],y,t) false g=Some (KV,[],3+y,(64*t+152-Z.of_N g)%Z).
Proof.
 intros A B M. unfold vend,lval. cbv zeta. rewrite M. cbn [Nat.even hv].
 change (Z.of_nat 2) with 2%Z.
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
Lemma db_even y t g :
 (0<=t)%Z -> bres t=2 ->
 vend (KE,[0],y,t) false g=Some (K1,[0],2+y,(16*t+16-Z.of_N g)%Z).
Proof.
 intros A M. unfold vend,lval. cbv zeta. rewrite M. cbn [hv].
 change (Z.of_nat 2) with 2%Z.
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
Theorem finish_ice q p I W G l n :
 let y:=p+S q in let t:=trv p (pairV q p I) in let s:=outV q p I in
 far_scale q p -> enoughV q p I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e50_btrain.Db *> 0inf) -[tm]->+ dst /\
 iceOut (Nat.eqb (bres I) 1) y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros y t s Scale E R.
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (AE & A1).
 fold y t in Low,High,AE,A1.
 assert (M:bres t=2).
 { unfold t. destruct p as [|p];[destruct Scale;lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 p)).
 pose proof (four_pos p) as P0.
 assert (Eq:Z.of_N g=(2*p4 p)%Z) by (unfold g;lia).
 assert (N1:(0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold s,outV,branchK,branchH in R |- *. fold y t in R |- *.
 destruct (Nat.eqb (bres I) 1).
 - pose proof (db_one y t g ltac:(lia) ltac:(lia) M) as Test.
   destruct (freeze_V_blank _ _ _ (3+y) (64*t+152-Z.of_N g)%Z ltac:(lia)
     (vendC_ok _ _ _ _ Test) ltac:(lia) W G R l [] n) as (X & Run & Price).
   eexists. split.
   + rewrite zinf in Run. exact Run.
   + exists X. split;[reflexivity|]. rewrite Price. cbn [length endc]. change (length lin3e50_btrain.Db) with 14. lia.
 - pose proof (db_even y t g ltac:(lia) M) as Test.
   destruct (death_1_blank _ _ _ (2+y) (16*t+16-Z.of_N g)%Z ltac:(lia) 0
     (vendC_ok _ _ _ _ Test) ltac:(lia) W G R l n) as (X & Run & Price).
   eexists. split.
   + rewrite zinf in Run. exact Run.
   + exists X. split;[unfold died;replace (2+y-1) with (S y) by lia;reflexivity|].
     rewrite Price. change (length (endc false)) with 14. lia.
Qed.
Definition ice_paid q e p I b j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 let J:=(valueD x I-Z.of_nat b)%Z in
 iceOut (Nat.eqb (b mod 4) 1) (p+S z) (trv p (pairV z p J)) l
  (j+trainMass (S (S x))+14+b+trainMass (S (S p))) dst.
Theorem ice_exit q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (lin3h84_ice.iceFar (S (S p))) src ->
 exists dst, src -[tm]->+ dst /\ ice_paid q e p I b j l dst.
Proof.
 intros Scale Size Top Mid (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (lin3e50_btrain.Db *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,dts_dtsN in Run. rewrite Nat2N.id in Count.
 destruct (finish_ice _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split.
 - rewrite Eq. unfold lin3h84_ice.iceFar. exact (evstep_progress_trans _ _ _ _ Run Move).
 - assert (H:bres (valueD x I-Z.of_nat b)=b mod 4).
   { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
     pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
   rewrite Count,H in Out. unfold ice_paid. fold x z.
   replace (j+trainMass (S (S x))+14+b) with (n+cl KV [0] W+g) by lia.
   exact Out.
Qed.
